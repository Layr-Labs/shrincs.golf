import ShrincsGolfCandidate.M167_2832.Machine.Base
import ShrincsGolfCandidate.M167_2832.SchemeCorrect

/-!
# `M167_2832` Pure Ideal Invariants & Unconditional Query Boundedness (`SgIdealInv.lean`)

Provides:
1. `IdealInv` (branch-universal postcondition on `OracleComp HashSpec`) + `ExecSim.with_idealInv`.
2. `allQueriesBounded_execute`: EVERY query emitted by `Riscv.execute image steps s` automatically
   satisfies `q.blocks ≤ MEMORY_BYTES / 64`.
3. `L3HeapInMerkle`, `idealInv_buildL3HeapM`, `idealInv_bgsSignFtsM`, `idealInv_signHtLayerM`.
4. `signAttemptParsedM` / `signTryLoopParsed` / `signIdealParsed` (returning `Option ParsedSig`
   before `encodeSig`), `signIdeal_eq_map_parsed`, and `idealInv_signIdealParsed` proving every
   produced `ParsedSig` satisfies `Codec.Encodable`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Base

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### 1. `IdealInv` & `ExecSim.with_idealInv` -/

/-- Branch-universal postcondition: every leaf of `oa` satisfies `Q`. -/
def IdealInv {α : Type} (Q : α → Prop) (oa : OracleComp HashSpec α) : Prop :=
  OracleComp.construct Q (fun _ _ next => ∀ v, next v) oa

@[simp] theorem idealInv_pure {α : Type} (Q : α → Prop) (a : α) :
    IdealInv Q (pure a : OracleComp HashSpec α) ↔ Q a := Iff.rfl

@[simp] theorem idealInv_hQuery (Q : BitVec 256 → Prop) (q : Query) :
    IdealInv Q (hQuery q) ↔ ∀ v, Q v := Iff.rfl

theorem idealInv_bind {α β : Type} {P : α → Prop} {Q : β → Prop}
    {oa : OracleComp HashSpec α} {f : α → OracleComp HashSpec β}
    (hoa : IdealInv P oa) (hf : ∀ a, P a → IdealInv Q (f a)) :
    IdealInv Q (oa >>= f) := by
  induction oa using OracleComp.inductionOn with
  | pure a => simpa using hf a hoa
  | query_bind q k ih =>
    rw [bind_assoc]
    exact fun v => ih v (hoa v)

theorem idealInv_mono {α : Type} {P Q : α → Prop} {oa : OracleComp HashSpec α}
    (hPQ : ∀ a, P a → Q a) (h : IdealInv P oa) : IdealInv Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => exact hPQ a h
  | query_bind q k ih => exact fun v => ih v (h v)

private theorem idealInv_true {α : Type} (oa : OracleComp HashSpec α) : IdealInv (fun _ => True) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => trivial
  | query_bind _ _ ih => exact fun v => ih v

private theorem idealInv_of_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) :
    IdealInv Q (pure a : OracleComp HashSpec α) := h

theorem ExecSim.with_idealInv {β : Type} {R : Execution → β → Nat → Nat → Prop} {Q : β → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (hsim : ExecSim R exec ideal) (hinv : IdealInv Q ideal) :
    ExecSim (fun e b blks calls => R e b blks calls ∧ Q b) exec ideal := by
  induction hsim with
  | pure h => exact .pure ⟨h, hinv⟩
  | query_bind _ ih => exact .query_bind fun a => ih a (hinv a)

attribute [irreducible] IdealInv

/-! ### 2. Unconditional `AllQueriesBounded (Riscv.execute image steps s)` -/

theorem hashInput_blocks_le {s : MachineState} (hv : hashArgumentsValid s = true) :
    (hashInput s).blocks ≤ MEMORY_BYTES / 64 := by
  unfold hashArgumentsValid rangeValid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨_, ⟨hpos, hmod⟩⟩, hrng⟩, _⟩, _⟩ := hv
  have hle : (s.getReg .x11).toNat ≤ MEMORY_BYTES := by omega
  change ((s.getReg .x11).toNat / 64 - 1) + 1 ≤ MEMORY_BYTES / 64
  omega

private theorem allQueriesBounded_bind_local {α β : Type} {p : OracleComp HashSpec α}
    {k : α → OracleComp HashSpec β} (hp : AllQueriesBounded p) (hk : ∀ a, AllQueriesBounded (k a)) :
    AllQueriesBounded (p >>= k) := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hk a
  | query_bind q f ih =>
    rw [bind_assoc]
    exact ⟨hp.1, fun v => ih v (hp.2 v)⟩

theorem allQueriesBounded_execute (image : Image) :
    ∀ (steps : Nat) (s : MachineState), AllQueriesBounded (Riscv.execute image steps s) := by
  intro steps
  induction steps with
  | zero => intro s; trivial
  | succ steps ih =>
    intro s
    unfold Riscv.execute
    split
    · trivial
    · by_cases h0 : (s.getReg .x5 = 0 && hashArgumentsValid s) = true
      · rw [if_pos h0]
        have hv : hashArgumentsValid s = true := (Bool.and_eq_true_iff.mp h0).2
        exact allQueriesBounded_bind_local (p := HashSpec.query (hashInput s))
          ⟨hashInput_blocks_le hv, fun _ => trivial⟩
          (fun ans => allQueriesBounded_bind_local (ih (writeHash s ans)) (fun _ => trivial))
      · rw [if_neg h0]; split_ifs <;> trivial
    · rename_i instr _ _
      cases ordinaryStep s instr with
      | none => trivial
      | some nxt => exact allQueriesBounded_bind_local (ih nxt) (fun _ => trivial)

/-! ### 3. Pure Node-Range Helpers -/

theorem inMerkle_zero {e : Nat} : InMerkle e 0 := Nat.mul_pos (mHi_pos e) (by positivity)
theorem inChain_zero  : InChain 0  := by unfold InChain CHAIN_RADIX HI_A LO_C; decide
theorem inStep1_zero  : InStep1 0  := by unfold InStep1 STEP1_RADIX HI_1 LO_C; decide

theorem inChain_chainNodeOf (v : BitVec 256) : InChain (chainNodeOf v) := by
  have h1 := (BitVec.extractLsb' 0 121 v).isLt
  have h2 := Nat.mod_lt (BitVec.extractLsb' 128 64 v).toNat (by decide : 0 < HI_A)
  unfold InChain chainNodeOf CHAIN_RADIX HI_A LO_C at *
  rw [BitVec.toNat_ofNat]; omega

theorem inStep1_step1NodeOf (v : BitVec 256) : InStep1 (step1NodeOf v) := by
  have h1 := (BitVec.extractLsb' 0 121 v).isLt
  have h2 := Nat.mod_lt (BitVec.extractLsb' 128 64 v).toNat (by decide : 0 < HI_1)
  unfold InStep1 step1NodeOf STEP1_RADIX HI_1 LO_C at *
  rw [BitVec.toNat_ofNat]; omega

theorem inChain_seedNode (v : BitVec 128) : InChain (seedNode v) := by
  have hv := v.isLt
  unfold InChain seedNode CHAIN_RADIX HI_A LO_C
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans hv (by decide : 2 ^ 128 < 2 ^ 129))]; omega

theorem inStep1_of_inChain {nd : Node} (h : InChain nd) : InStep1 nd := by
  unfold InChain InStep1 CHAIN_RADIX STEP1_RADIX HI_A HI_1 LO_C at *; omega

theorem inChain_of_inMerkle {e : Nat} {nd : Node} (h : InMerkle e nd) : InChain nd :=
  lt_of_lt_of_le h ((merkleRadix_le e).trans (by decide))

theorem inStep1_seedNode (v : BitVec 128) : InStep1 (seedNode v) :=
  inStep1_of_inChain (inChain_seedNode v)

theorem inMerkle_lt128 {e : Nat} {nd : Node} (h : InMerkle e nd) : nd.toNat < 2 ^ 128 :=
  lt_trans h (merkleRadix_lt e)

private theorem getD_node_pred {P : Node → Prop} (h0 : P 0) {ls : List Node}
    (h : ∀ x ∈ ls, P x) (j : Nat) : P (ls.getD j 0) := by
  by_cases hj : j < ls.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact h ls[j] (List.getElem_mem hj)
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hj), Option.getD_none]
    exact h0

/-- `l` has length `n`, and its entry `j` is a Merkle node with `e (off + j)` extra calls. -/
def NodesIn (e : Nat → Nat) (off n : Nat) (l : List Node) : Prop :=
  l.length = n ∧ ∀ j, InMerkle (e (off + j)) (l.getD j 0)

private theorem NodesIn.nil (e : Nat → Nat) (off : Nat) : NodesIn e off 0 [] := ⟨rfl, fun _ => inMerkle_zero⟩

private theorem NodesIn.append {e : Nat → Nat} {off n m : Nat} {a b : List Node}
    (ha : NodesIn e off n a) (hb : NodesIn e (off + n) m b) : NodesIn e off (n + m) (a ++ b) := by
  obtain ⟨rfl, ha⟩ := ha
  refine ⟨by rw [List.length_append, hb.1], fun j => ?_⟩
  by_cases hj : j < a.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj, ← List.getD_eq_getElem?_getD]; exact ha j
  · have h := hb.2 (j - a.length)
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
    rwa [show off + a.length + (j - a.length) = off + j by omega] at h

private theorem NodesIn.snoc {e : Nat → Nat} {n : Nat} {a : List Node} {x : Node}
    (ha : NodesIn e 0 n a) (hx : InMerkle (e n) x) : NodesIn e 0 (n + 1) (a ++ [x]) :=
  ha.append ⟨rfl, fun j => by
    cases j with
    | zero => simpa using hx
    | succ j => exact inMerkle_zero⟩

private theorem NodesIn.congr {e e' : Nat → Nat} {off off' n : Nat} {l : List Node} (h : NodesIn e off n l)
    (he : ∀ j < n, e' (off' + j) = e (off + j)) : NodesIn e' off' n l :=
  ⟨h.1, fun j => by
    by_cases hj : j < n
    · rw [he j hj]; exact h.2 j
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.1]; omega)]; exact inMerkle_zero⟩

private theorem NodesIn.drop_one {e : Nat → Nat} {n : Nat} {l : List Node} (h : NodesIn e 0 n l) :
    NodesIn e 1 (n - 1) (l.drop 1) :=
  ⟨by rw [List.length_drop, h.1], fun j => by
    have := h.2 (1 + j)
    rw [Nat.zero_add] at this
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_drop] using this⟩

/-! ### 4. `L3HeapInMerkle` & `idealInv_buildL3HeapM` -/

/-- Extra calls of the nodes of heap level `k`: leaf nodes are hashed once, the nodes above them twice. -/
def l3LvlExtra (k : Nat) : Nat := if k = 0 then 0 else 1

theorem htNodeExtra_l3 {h : Nat} (hh : h < 8) : htNodeExtra 3 h = l3LvlExtra (h + 1) := by
  unfold htNodeExtra l3LvlExtra; rw [if_neg (by decide), if_pos hh, if_neg (Nat.succ_ne_zero h)]

def L3HeapInMerkle (hp : L3Heap) : Prop :=
  hp.levels.length = 9 ∧
  ∀ k < 9, (hp.level k).length = 2 ^ (9 - k) ∧ ∀ j < 2 ^ (9 - k), InMerkle (l3LvlExtra k) ((hp.level k).getD j 0)

theorem L3HeapInMerkle.level0_lt128 {hp : L3Heap} (h : L3HeapInMerkle hp) :
    ∀ j < 512, ((hp.level 0).getD j 0).toNat < 2 ^ 128 :=
  fun j hj => inMerkle_lt128 ((h.2 0 (by decide)).2 j hj)

theorem L3HeapInMerkle.topLeft_inMerkle {hp : L3Heap} (h : L3HeapInMerkle hp) :
    InMerkle 1 hp.topLeft := (h.2 8 (by decide)).2 0 (by decide)

theorem L3HeapInMerkle.topRight_inMerkle {hp : L3Heap} (h : L3HeapInMerkle hp) :
    InMerkle 1 hp.topRight := (h.2 8 (by decide)).2 1 (by decide)

theorem L3HeapInMerkle.topSib_inMerkle {hp : L3Heap} (h : L3HeapInMerkle hp) (lf3 : Nat) :
    InMerkle authTopExtra (hp.topSib lf3) := by
  unfold L3Heap.topSib; split_ifs
  · exact h.topRight_inMerkle
  · exact h.topLeft_inMerkle

theorem L3HeapInMerkle.auth0_inMerkle {hp : L3Heap} (h : L3HeapInMerkle hp) (lf3 : Nat) (hlf : lf3 < 512) :
    InMerkle 0 (hp.auth0 lf3) := by
  unfold L3Heap.auth0
  exact (h.2 0 (by decide)).2 (lf3 ^^^ 1) (Nat.xor_lt_two_pow hlf (by decide : (1 : Nat) < 2 ^ 9))

theorem L3HeapInMerkle.authMid_inMerkle {hp : L3Heap} (h : L3HeapInMerkle hp) (lf3 : Nat) (hlf : lf3 < 512) :
    (hp.authMid lf3).length = 7 ∧ ∀ x ∈ hp.authMid lf3, InMerkle 1 x := by
  unfold L3Heap.authMid
  refine ⟨by simp, ?_⟩
  intro x hx
  simp only [List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  have hdiv : lf3 / 2 ^ (j + 1) < 2 ^ (9 - (j + 1)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 9 - (j + 1) + (j + 1) = 9 by omega]
    exact hlf
  have h1 : (1 : Nat) < 2 ^ (9 - (j + 1)) := by
    have : 2 ^ 1 ≤ 2 ^ (9 - (j + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact (h.2 (j + 1) (by omega)).2 _ (Nat.xor_lt_two_pow hdiv h1)

private theorem idealInv_buildL3LeavesM (skSeed : BitVec 128) :
    ∀ rem acc, (∀ x ∈ acc, InMerkle 0 x) →
      IdealInv (fun ls => ls.length = acc.length + rem ∧ ∀ x ∈ ls, InMerkle 0 x) (buildL3LeavesM skSeed rem acc) := by
  intro rem; induction rem with
  | zero =>
    intro acc hacc; rw [buildL3LeavesM, idealInv_pure]
    exact ⟨by simp, fun x hx => hacc x (List.mem_reverse.mp hx)⟩
  | succ rem ih =>
    intro acc hacc
    rw [buildL3LeavesM]; dsimp only
    have hstep : ∀ raw, IdealInv (fun ls => ls.length = acc.length + (rem + 1) ∧ ∀ x ∈ ls, InMerkle 0 x)
        (buildL3LeavesM skSeed rem (merkleNodeOf 0 raw :: acc)) := fun raw =>
      idealInv_mono (fun ls ⟨hl, hm⟩ => ⟨by simp only [List.length_cons] at hl; omega, hm⟩)
        (ih (merkleNodeOf 0 raw :: acc) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'; exact inMerkle_merkleNodeOf 0 raw; exact hacc x hx'))
    split_ifs
    · exact idealInv_bind (idealInv_true _) (fun ⟨r, _⟩ _ => by simp only [pure_bind]; exact hstep r)
    · exact idealInv_bind (idealInv_true _) (fun raw _ => hstep raw)

private theorem idealInv_htMerklePairL3M (h : Nat) :
    ∀ cur idx acc, (∀ x ∈ acc, InMerkle (htNodeExtra 3 h) x) →
      IdealInv (fun ls => ls.length = acc.length + cur.length / 2 ∧ ∀ x ∈ ls, InMerkle (htNodeExtra 3 h) x)
        (htMerklePairL3M h idx cur acc) := by
  intro cur; induction cur using List.twoStepInduction with
  | nil =>
    intro idx acc hacc; rw [htMerklePairL3M, idealInv_pure]
    exact ⟨by simp, fun x hx => hacc x (List.mem_reverse.mp hx)⟩
  | singleton a =>
    intro idx acc hacc; rw [htMerklePairL3M, idealInv_pure]
    exact ⟨by simp, fun x hx => hacc x (List.mem_reverse.mp hx)⟩
  | cons_cons l r rest ih =>
    intro idx acc hacc
    rw [htMerklePairL3M]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ?_)
    exact idealInv_mono (fun ls ⟨hl, hm⟩ => ⟨by simp only [List.length_cons] at hl ⊢; omega, hm⟩)
      (ih (idx + 1) (merkleNodeOf (htNodeExtra 3 h) ans :: acc) (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'; exact inMerkle_merkleNodeOf (htNodeExtra 3 h) ans; exact hacc x hx'))

private theorem idealInv_buildL3LevelsM :
    ∀ rem h cur acc,
      rem + h = 8 → cur.length = 2 ^ (9 - h) → acc.length = h + 1 →
      (∀ k ≤ h, (acc.reverse.getD k []).length = 2 ^ (9 - k) ∧ ∀ x ∈ acc.reverse.getD k [], InMerkle (l3LvlExtra k) x) →
      IdealInv (fun lvls => lvls.length = 9 ∧ ∀ k < 9, (lvls.getD k []).length = 2 ^ (9 - k) ∧ ∀ x ∈ lvls.getD k [], InMerkle (l3LvlExtra k) x)
        (buildL3LevelsM rem h cur acc) := by
  intro rem; induction rem with
  | zero =>
    intro h cur acc hrh _ hacc hinv
    have hh : h = 8 := by omega
    subst hh
    simp only [buildL3LevelsM, idealInv_pure, List.length_reverse]
    exact ⟨hacc, fun k hk => hinv k (by omega)⟩
  | succ rem ih =>
    intro h cur acc hrh hcur hacc hinv
    rw [buildL3LevelsM]
    refine idealInv_bind (idealInv_htMerklePairL3M h cur 0 [] (by simp)) (fun nxt ⟨hnlen, hnm⟩ => ?_)
    have hnlen' : nxt.length = 2 ^ (9 - (h + 1)) := by
      rw [hnlen, List.length_nil, Nat.zero_add, hcur, show 9 - h = (9 - (h + 1)) + 1 by omega, pow_succ]
      omega
    exact ih (h + 1) nxt (nxt :: acc) (by omega) hnlen' (by simp [hacc]) (fun k hk => by
      rw [List.reverse_cons]
      by_cases hkh : k ≤ h
      · have hlt : k < acc.reverse.length := by rw [List.length_reverse, hacc]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
        exact hinv k hkh
      · have hkeq : k = h + 1 := by omega
        subst hkeq
        have hlenR : acc.reverse.length = h + 1 := by rw [List.length_reverse, hacc]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenR, Nat.sub_self]
        rw [htNodeExtra_l3 (by omega)] at hnm
        exact ⟨hnlen', hnm⟩)

theorem idealInv_buildL3HeapM (skSeed : BitVec 128) (computeRoot : Bool) :
    IdealInv (fun res => L3HeapInMerkle res.1) (buildL3HeapM skSeed computeRoot) := by
  unfold buildL3HeapM
  refine idealInv_bind (idealInv_buildL3LeavesM skSeed 512 [] (by simp)) (fun lvl0 ⟨hl0, hm0⟩ => ?_)
  refine idealInv_bind (idealInv_buildL3LevelsM 8 0 lvl0 [lvl0] rfl (by simpa using hl0) rfl (fun k hk => by
    have hk0 : k = 0 := by omega
    subst hk0; simpa [l3LvlExtra] using And.intro hl0 hm0)) (fun lvls ⟨hlv, hmk⟩ => ?_)
  have hhp : L3HeapInMerkle ⟨lvls⟩ := ⟨hlv, fun k hk => by
    obtain ⟨hkl, hkm⟩ := hmk k hk
    refine ⟨hkl, fun j hj => ?_⟩
    change InMerkle (l3LvlExtra k) ((lvls.getD k []).getD j 0)
    exact getD_node_pred inMerkle_zero hkm j⟩
  cases computeRoot
  · simp only [Bool.false_eq_true, ↓reduceIte, idealInv_pure]; exact hhp
  · simp only [↓reduceIte]
    exact idealInv_bind (idealInv_true _) (fun _ _ => idealInv_of_pure hhp)

/-! ### 5. `idealInv_bgsSignFtsM` -/

private theorem idealInv_bgsGuardChainM_step1 (pos ri ow depth nodeIdx : Nat) :
    ∀ steps start nd, InStep1 nd →
      IdealInv InStep1 (bgsGuardChainM pos ri ow depth nodeIdx start steps nd) := by
  intro steps; induction steps with
  | zero => intro _ _ hnd; rw [bgsGuardChainM, idealInv_pure]; exact hnd
  | succ steps ih =>
    intro start nd _
    rw [bgsGuardChainM]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ih (start + 1) _ ?_)
    unfold bgsGuardRed; split_ifs
    · exact inStep1_step1NodeOf ans
    · exact inStep1_of_inChain (inChain_chainNodeOf ans)

private theorem idealInv_bgsGuardChainM_chain (pos ri ow depth nodeIdx : Nat)
    (hnot : ¬ (ri = 11 ∧ depth = 2)) :
    ∀ steps start nd, InChain nd →
      IdealInv InChain (bgsGuardChainM pos ri ow depth nodeIdx start steps nd) := by
  intro steps; induction steps with
  | zero => intro _ _ hnd; rw [bgsGuardChainM, idealInv_pure]; exact hnd
  | succ steps ih =>
    intro start nd _
    rw [bgsGuardChainM]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ih (start + 1) _ ?_)
    unfold bgsGuardRed; rw [if_neg (fun h => hnot ⟨h.1, h.2.1⟩)]
    exact inChain_chainNodeOf ans

private theorem idealInv_bgsGuardChainM_chain_end (pos ri ow depth nodeIdx : Nat) :
    ∀ steps start nd, (steps = 0 → InChain nd) → (steps ≥ 1 → start + steps ≥ 2) →
      IdealInv InChain (bgsGuardChainM pos ri ow depth nodeIdx start steps nd) := by
  intro steps; induction steps with
  | zero => intro start nd h0 _; rw [bgsGuardChainM, idealInv_pure]; exact h0 rfl
  | succ steps ih =>
    intro start nd _ hge
    rw [bgsGuardChainM]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ?_)
    cases steps with
    | zero =>
      have hs1 : start ≥ 1 := by omega
      simp only [bgsGuardChainM, idealInv_pure, bgsGuardRed]
      rw [if_neg (by omega)]
      exact inChain_chainNodeOf ans
    | succ steps' =>
      exact ih (start + 1) _ (by omega) (by omega)

private theorem idealInv_bgsGuardWithSave_r11 (pos ow lf : Nat) (saveE : Option Nat) (sd : BitVec 128) :
    IdealInv (fun res => InChain res.1 ∧ ∀ g, res.2 = some g → InStep1 g)
      (bgsGuardWithSave pos 11 ow 2 lf (capL 2) saveE (seedNode sd)) := by
  have hc2 : 2 ≤ capL 2 := by decide
  unfold bgsGuardWithSave
  cases saveE with
  | none =>
    refine idealInv_bind (idealInv_bgsGuardChainM_chain_end _ _ _ _ _ (capL 2) 0 _ (fun _ => inChain_seedNode sd) (by omega))
      (fun e he => idealInv_of_pure ⟨he, fun _ h => by cases h⟩)
  | some v =>
    by_cases hv : v = 0
    · subst hv
      refine idealInv_bind (idealInv_bgsGuardChainM_chain_end _ _ _ _ _ (capL 2 - 0) 0 _ (fun _ => inChain_seedNode sd) (by omega))
        (fun mid hmid => ?_)
      refine idealInv_bind (P := fun e => e = mid) (by simp [bgsGuardChainM]) (fun e he => ?_)
      subst he; exact idealInv_of_pure ⟨hmid, fun g hg => by cases hg; exact inStep1_of_inChain hmid⟩
    · refine idealInv_bind (idealInv_bgsGuardChainM_step1 _ _ _ _ _ _ 0 _ (inStep1_seedNode sd))
        (fun mid hmid => ?_)
      refine idealInv_bind (idealInv_bgsGuardChainM_chain_end _ _ _ _ _ v (capL 2 - v) mid (by omega)
        (fun _ => by omega))
        (fun e he => idealInv_of_pure ⟨he, fun g hg => by cases hg; exact hmid⟩)

private theorem idealInv_bgsRound11LeavesM (skSeed : BitVec 128) (pos ow : Nat)
    (act : Option Nat) (d2 : Nat) :
    ∀ rem acc sv, (∀ x ∈ acc, InChain x) → (∀ g, sv = some g → InStep1 g) →
      IdealInv (fun res => (∀ x ∈ res.1, InChain x) ∧ ∀ g, res.2 = some g → InStep1 g)
        (bgsRound11LeavesM skSeed pos ow act d2 rem acc sv) := by
  intro rem; induction rem with
  | zero => intro acc sv hacc hsv; simp only [bgsRound11LeavesM, idealInv_pure, List.mem_reverse]; exact ⟨hacc, hsv⟩
  | succ rem ih =>
    intro acc sv hacc hsv
    rw [bgsRound11LeavesM]
    refine idealInv_bind (idealInv_true _) (fun prf _ => ?_)
    refine idealInv_bind (idealInv_bgsGuardWithSave_r11 pos ow _ _ _) (fun ⟨e0, g0⟩ ⟨he0, hg0⟩ => ?_)
    refine idealInv_bind (idealInv_bgsGuardWithSave_r11 pos ow _ _ _) (fun ⟨e1, g1⟩ ⟨he1, hg1⟩ => ?_)
    refine ih (e1 :: e0 :: acc) _ (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'; exact he1
      rcases List.mem_cons.mp hx' with rfl | hx''; exact he0; exact hacc x hx'') (fun g hg => ?_)
    cases h1 : g1 with
    | some v1 => simp [h1] at hg; subst hg; exact hg1 v1 h1
    | none =>
      cases h0 : g0 with
      | some v0 => simp [h1, h0] at hg; subst hg; exact hg0 v0 h0
      | none => simp [h1, h0] at hg; exact hsv g hg

private theorem idealInv_bgsRoundGLLeavesM (pos ri ow : Nat) (nextRoots : List (Node × Node)) :
    ∀ rem acc, (∀ x ∈ acc, InChain x) →
      IdealInv (fun ls => ∀ x ∈ ls, InChain x) (bgsRoundGLLeavesM pos ri ow nextRoots rem acc) := by
  intro rem; induction rem with
  | zero => intro acc hacc; simp only [bgsRoundGLLeavesM, idealInv_pure, List.mem_reverse]; exact hacc
  | succ rem ih =>
    intro acc hacc; rw [bgsRoundGLLeavesM]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ih _ (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'; exact inChain_chainNodeOf ans; exact hacc x hx'))

private theorem idealInv_bgsEdgeGuardListM (pos ri ow d cap : Nat) (hnot : ¬ (ri = 11 ∧ d = 2))
    (sibPos : Option Nat) (ed : Nat) :
    ∀ j cur acc sv, (∀ x ∈ cur, InChain x) → (∀ x ∈ acc, InChain x) → (∀ g, sv = some g → InChain g) →
      IdealInv (fun res => (∀ x ∈ res.1, InChain x) ∧ ∀ g, res.2 = some g → InChain g)
        (bgsEdgeGuardListM pos ri ow d cap sibPos ed j cur acc sv) := by
  intro j cur; induction cur generalizing j with
  | nil => intro acc sv _ hacc hsv; simp only [bgsEdgeGuardListM, idealInv_pure, List.mem_reverse]; exact ⟨hacc, hsv⟩
  | cons nd rest ih =>
    intro acc sv hcur hacc hsv
    rw [bgsEdgeGuardListM]
    have hnd : InChain nd := hcur nd (List.mem_cons_self ..)
    have hsave : IdealInv (fun res => InChain res.1 ∧ ∀ g, res.2 = some g → InChain g)
        (bgsGuardWithSave pos ri ow d j cap (if sibPos = some j then some ed else none) nd) := by
      unfold bgsGuardWithSave; split_ifs
      · refine idealInv_bind (idealInv_bgsGuardChainM_chain _ _ _ _ _ hnot _ _ _ hnd) (fun mid hmid => ?_)
        refine idealInv_bind (idealInv_bgsGuardChainM_chain _ _ _ _ _ hnot _ _ _ hmid)
          (fun e he => idealInv_of_pure ⟨he, fun g hg => by cases hg; exact hmid⟩)
      · refine idealInv_bind (idealInv_bgsGuardChainM_chain _ _ _ _ _ hnot _ _ _ hnd)
          (fun e he => idealInv_of_pure ⟨he, fun _ h => by cases h⟩)
    refine idealInv_bind hsave (fun ⟨e, mid⟩ ⟨he, hmid⟩ => ?_)
    refine ih (j + 1) (e :: acc) _ (fun x hx => hcur x (List.mem_cons_of_mem _ hx))
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact he; exact hacc x hx')
      (fun g hg => by
        cases hm : mid with
        | some m => simp [hm] at hg; subst hg; exact hmid m hm
        | none => simp [hm] at hg; exact hsv g hg)

private theorem idealInv_bgsNodeMergeListM (pos ri ow d : Nat) :
    ∀ p cur acc,
      (∀ x ∈ acc, if ri = 0 ∧ d = 0 then InMerkle bgsRootExtra x else InChain x) →
      IdealInv (fun ls => ∀ x ∈ ls, if ri = 0 ∧ d = 0 then InMerkle bgsRootExtra x else InChain x)
        (bgsNodeMergeListM pos ri ow d p cur acc) := by
  intro p cur; induction cur using List.twoStepInduction generalizing p with
  | nil => intro acc hacc; simp only [bgsNodeMergeListM, idealInv_pure, List.mem_reverse]; exact hacc
  | singleton _ => intro acc hacc; simp only [bgsNodeMergeListM, idealInv_pure, List.mem_reverse]; exact hacc
  | cons_cons l r rest ih =>
    intro acc hacc; rw [bgsNodeMergeListM]
    refine idealInv_bind (idealInv_true _) (fun mh _ => ih (p + 1) _ (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · split_ifs with h0; exact inMerkle_merkleNodeOf _ mh; exact inChain_chainNodeOf mh
      · exact hacc x hx'))

private theorem idealInv_bgsLevelMergeM (pos ri ow d : Nat) (cur : List Node) (hcur : ∀ x ∈ cur, InChain x) :
    IdealInv (fun ls => ∀ x ∈ ls, if ri = 0 ∧ d = 0 then InMerkle bgsRootExtra x else InChain x)
      (bgsLevelMergeM pos ri ow d cur) := by
  unfold bgsLevelMergeM; by_cases h : ri ≠ 0 ∧ d = 0
  · rw [if_pos h]; exact idealInv_of_pure (fun x hx => by rw [if_neg (fun h0 => h.1 h0.1)]; exact hcur x hx)
  · rw [if_neg h]; exact idealInv_bgsNodeMergeListM pos ri ow d 0 cur [] (by simp)

private theorem idealInv_bgsClimbOwnerM (pos ri ow L : Nat) (hL : ri = 11 → L ≤ 2)
    (act : Option Nat) (digs : List Nat) :
    ∀ rem k cur edges, rem + k = L →
      (∀ x ∈ cur, if ri = 0 ∧ rem = 0 then InMerkle bgsRootExtra x else InChain x) →
      (∀ x ∈ edges, InChain x) →
      IdealInv (fun res =>
        (∀ x ∈ res.1, if ri = 0 then InMerkle bgsRootExtra x else InChain x) ∧
        (∀ x ∈ res.2, InChain x))
        (bgsClimbOwnerM pos ri ow L act digs rem k cur edges) := by
  intro rem; induction rem with
  | zero =>
    intro k cur edges _ hcur hedges
    simp only [bgsClimbOwnerM, idealInv_pure]
    exact ⟨fun x hx => by simpa using hcur x hx, hedges⟩
  | succ rem ih =>
    intro k cur edges hrk hcur hedges
    rw [bgsClimbOwnerM]
    have hcurC : ∀ x ∈ cur, InChain x := fun x hx => by
      have h := hcur x hx; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h; exact h
    have hnot : ¬ (ri = 11 ∧ L - 1 - k = 2) := fun ⟨h11, hd⟩ => by have := hL h11; omega
    refine idealInv_bind (idealInv_bgsEdgeGuardListM pos ri ow (L - 1 - k) (bgsRoundCap ri (L - 1 - k)) hnot
      _ _ 0 cur [] none hcurC (by simp) (fun _ h => by cases h)) (fun ⟨edgeOut, saved⟩ ⟨hedgeOut, hsaved⟩ => ?_)
    refine idealInv_bind (idealInv_bgsLevelMergeM pos ri ow (L - 1 - k) edgeOut hedgeOut) (fun nxt hnxt => ?_)
    refine ih (k + 1) nxt (saved.getD 0 :: edges) (by omega) (fun x hx => ?_) (fun x hx => ?_)
    · have h := hnxt x hx
      have hd0 : L - 1 - k = 0 ↔ rem = 0 := by omega
      by_cases hr0 : ri = 0 <;> by_cases hm0 : rem = 0
      · simp only [hr0, hm0, hd0.mpr hm0, and_self, ↓reduceIte] at h ⊢; exact h
      · simp only [hr0, hm0, hd0.not.mpr hm0, and_false, ↓reduceIte] at h ⊢; exact h
      · simp only [hr0, hm0, false_and, ↓reduceIte] at h ⊢; exact h
      · simp only [hr0, hm0, false_and, ↓reduceIte] at h ⊢; exact h
    · rcases List.mem_cons.mp hx with rfl | hx'
      · cases saved with | none => exact inChain_zero | some g => exact hsaved g rfl
      · exact hedges x hx'

private theorem idealInv_bgsBuildOwnerM (skSeed : BitVec 128) (pos ri ow : Nat)
    (nextRoots : List (Node × Node)) (act : Option Nat) (digs : List Nat) :
    IdealInv (fun res =>
      (if ri = 0 then InMerkle bgsRootExtra res.1.1 else InChain res.1.1) ∧
      (∀ g, res.2.1 = some g → InStep1 g) ∧
      (∀ x ∈ res.2.2, InChain x))
      (bgsBuildOwnerM skSeed pos ri ow nextRoots act digs) := by
  unfold bgsBuildOwnerM; dsimp only
  have hL : ri = 11 → bgsRoundL ri ≤ 2 := fun h => by subst h; decide
  have hLpos : bgsRoundL ri ≥ 1 := by unfold bgsRoundL; split_ifs <;> decide
  have hcont : ∀ (cur : List Node) (outGuard : Option Node),
      (∀ x ∈ cur, InChain x) → (∀ g, outGuard = some g → InStep1 g) →
      IdealInv (fun res =>
        (if ri = 0 then InMerkle bgsRootExtra res.1.1 else InChain res.1.1) ∧
        (∀ g, res.2.1 = some g → InStep1 g) ∧
        (∀ x ∈ res.2.2, InChain x))
        (do let (top, outEdges) ← bgsClimbOwnerM pos ri ow (bgsRoundL ri) act digs (bgsRoundL ri) 0 cur []
            pure ((top.getD 0 0, top.getD 1 0), outGuard, outEdges)) := by
    intro cur outGuard hcur hgd
    refine idealInv_bind (idealInv_bgsClimbOwnerM pos ri ow (bgsRoundL ri) hL act digs (bgsRoundL ri) 0 cur []
      (by omega) (fun x hx => by simp only [show bgsRoundL ri ≠ 0 by omega, and_false, ↓reduceIte]; exact hcur x hx) (by simp))
      (fun ⟨top, outEdges⟩ ⟨htop, hedges⟩ => idealInv_of_pure ⟨?_, hgd, hedges⟩)
    split_ifs with hr0
    · exact getD_node_pred inMerkle_zero (fun x hx => by simpa [hr0] using htop x hx) 0
    · exact getD_node_pred inChain_zero (fun x hx => by simpa [hr0] using htop x hx) 0
  by_cases h11 : ri = 11
  · rw [if_pos h11]; subst h11
    exact idealInv_bind (idealInv_bgsRound11LeavesM skSeed pos ow act _ 2 [] none (by simp) (fun _ h => by cases h))
      (fun ⟨cur, og⟩ ⟨hcur, hog⟩ => hcont cur og hcur hog)
  · rw [if_neg h11]; simp only [bind_assoc, pure_bind]
    exact idealInv_bind (idealInv_bgsRoundGLLeavesM pos ri ow nextRoots 16 [] (by simp))
      (fun ls hls => hcont ls none hls (fun _ h => by cases h))

private theorem idealInv_bgsBuildRoundOwnersM (skSeed : BitVec 128) (pos ri nOwners openOwner targetLeaf : Nat)
    (nextRoots : List (Node × Node)) (digs : List Nat) :
    ∀ rem roots gd eds,
      (∀ x ∈ roots, if ri = 0 then InMerkle bgsRootExtra x.1 else InChain x.1) →
      (∀ g, gd = some g → InStep1 g) →
      (∀ x ∈ eds, InChain x) →
      IdealInv (fun res =>
        (∀ x ∈ res.1, if ri = 0 then InMerkle bgsRootExtra x.1 else InChain x.1) ∧
        (∀ g, res.2.1 = some g → InStep1 g) ∧
        (∀ x ∈ res.2.2, InChain x))
        (bgsBuildRoundOwnersM skSeed pos ri nOwners openOwner targetLeaf nextRoots digs rem roots gd eds) := by
  intro rem; induction rem with
  | zero => intro roots gd eds hr hgd heds; simp only [bgsBuildRoundOwnersM, idealInv_pure, List.mem_reverse]; exact ⟨hr, hgd, heds⟩
  | succ rem ih =>
    intro roots gd eds hr hgd heds; rw [bgsBuildRoundOwnersM]
    refine idealInv_bind (idealInv_bgsBuildOwnerM skSeed pos ri _ nextRoots _ digs) (fun ⟨rt, owGd, owEds⟩ ⟨hrt, howGd, howEds⟩ => ?_)
    refine ih (rt :: roots) _ _
      (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact hrt; exact hr x hx')
      (fun g hg => by split_ifs at hg; exact howGd g hg; exact hgd g hg)
      (fun x hx => by split_ifs at hx; exact howEds x hx; exact heds x hx)

private theorem idealInv_bgsBuildMiddleRoundsM (skSeed : BitVec 128) (gd : GoodDigest) :
    ∀ rem nextRoots edgesAcc, (∀ x ∈ edgesAcc, InChain x) →
      IdealInv (fun res => ∀ x ∈ res.2, InChain x)
        (bgsBuildMiddleRoundsM skSeed gd rem nextRoots edgesAcc) := by
  intro rem; induction rem with
  | zero => intro _ edgesAcc he; rw [bgsBuildMiddleRoundsM, idealInv_pure]; exact he
  | succ rem ih =>
    intro nextRoots edgesAcc he; rw [bgsBuildMiddleRoundsM]
    refine idealInv_bind (idealInv_bgsBuildRoundOwnersM skSeed gd.posNat (rem + 1) 256 _ _ nextRoots _ 256 [] none []
      (by simp) (fun _ h => by cases h) (by simp)) (fun ⟨curRoots, _, eds⟩ ⟨_, _, heds⟩ => ?_)
    exact ih curRoots (eds ++ edgesAcc) (fun x hx => by
      rcases List.mem_append.mp hx with h1 | h2; exact heds x h1; exact he x h2)

/-- Extra calls of the few-time top-tree node at height `k` (height 0: the round-0 owner roots). -/
private def bgsHeightExtra : Nat → Nat
  | 0 => bgsRootExtra
  | k + 1 => bgsMerkleExtra k

private theorem idealInv_bgsMerklePairM (pos k : Nat) :
    ∀ p cur acc, (∀ x ∈ acc, InMerkle (bgsMerkleExtra k) x) →
      IdealInv (fun ls => ∀ x ∈ ls, InMerkle (bgsMerkleExtra k) x) (bgsMerklePairM pos k p cur acc) := by
  intro p cur; induction cur using List.twoStepInduction generalizing p with
  | nil => intro acc hacc; simp only [bgsMerklePairM, idealInv_pure, List.mem_reverse]; exact hacc
  | singleton _ => intro acc hacc; simp only [bgsMerklePairM, idealInv_pure, List.mem_reverse]; exact hacc
  | cons_cons l r rest ih =>
    intro acc hacc; rw [bgsMerklePairM]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ih (p + 1) _ (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'; exact inMerkle_merkleNodeOf _ ans; exact hacc x hx'))

private theorem idealInv_bgsMerkleReduceM (pos : Nat) :
    ∀ rem k idx cur auth, (∀ x ∈ cur, InMerkle (bgsHeightExtra k) x) → NodesIn bgsHeightExtra 0 k auth.reverse →
      IdealInv (fun res => (∀ x ∈ res.1, InMerkle (bgsHeightExtra (k + rem)) x) ∧
          NodesIn bgsHeightExtra 0 (k + rem) res.2)
        (bgsMerkleReduceM pos rem k idx cur auth) := by
  intro rem; induction rem with
  | zero => intro _ _ cur auth hcur hauth; simp only [bgsMerkleReduceM, idealInv_pure]; exact ⟨hcur, hauth⟩
  | succ rem ih =>
    intro k idx cur auth hcur hauth; rw [bgsMerkleReduceM]
    refine idealInv_bind (idealInv_bgsMerklePairM pos k 0 cur [] (by simp)) (fun nxt hnxt => ?_)
    rw [show k + (rem + 1) = k + 1 + rem by omega]
    exact ih (k + 1) (idx / 2) nxt (cur.getD (idx ^^^ 1) 0 :: auth) hnxt (by
      rw [List.reverse_cons]; exact hauth.snoc (getD_node_pred inMerkle_zero hcur _))

theorem idealInv_bgsSignFtsM (skSeed : BitVec 128) (gd : GoodDigest) :
    IdealInv (fun res =>
      InStep1 res.2.1 ∧ (∀ x ∈ res.2.2.1, InChain x) ∧ NodesIn wireMerkleExtra 0 4 res.2.2.2)
      (bgsSignFtsM skSeed gd) := by
  unfold bgsSignFtsM
  refine idealInv_bind (idealInv_bgsBuildRoundOwnersM skSeed gd.posNat 11 256 _ _ [] _ 256 [] none []
    (by simp) (fun _ h => by cases h) (by simp)) (fun ⟨roots11, gd11, eds11⟩ ⟨_, hgd11, heds11⟩ => ?_)
  refine idealInv_bind (idealInv_bgsBuildMiddleRoundsM skSeed gd 10 roots11 eds11 heds11)
    (fun ⟨roots1, edsMid⟩ hedsMid => ?_)
  refine idealInv_bind (idealInv_bgsBuildRoundOwnersM skSeed gd.posNat 0 16 _ _ roots1 _ 16 [] none []
    (by simp) (fun _ h => by cases h) (by simp)) (fun ⟨roots0, _, eds0⟩ ⟨hroots0, _, heds0⟩ => ?_)
  refine idealInv_bind (idealInv_bgsMerkleReduceM gd.posNat (BGS_U_LOG - 1) 0 gd.uInit.val (roots0.map Prod.fst) []
    (fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hroots0 p hp) (NodesIn.nil _ _))
    (fun ⟨top2, auth3⟩ ⟨htop2, hauth3⟩ => idealInv_of_pure ⟨?_, fun x hx => ?_, ?_⟩)
  · cases gd11 with | none => exact inStep1_zero | some g => exact hgd11 g rfl
  · rcases List.mem_append.mp hx with h1 | h2; exact heds0 x h1; exact hedsMid x h2
  · exact (hauth3.snoc (getD_node_pred inMerkle_zero htop2 _)).congr (n := 4)
      (fun j hj => by interval_cases j <;> rfl)

/-! ### 6. `idealInv_signHtLayerM` -/

private theorem wotsValidX_ne_step1Idx {l : Nat} {v : WotsDigits} (hv : wotsValidX l v)
    {c : Nat} (hc : c < htL l) (hne : c ≠ step1Idx l v) : wotsNat v c ≠ htW l - 2 := by
  intro heq
  have h1 := hv.2
  have hc22 : c < 22 := lt_of_lt_of_le hc (htL_le_22 l)
  have hvc : (v ⟨c, hc22⟩).val = htW l - 2 := by simpa [wotsNat, hc22] using heq
  have hfind : ∃ j, (List.range (htL l)).find? (fun i => wotsNat v i == htW l - 2) = some j := by
    cases hf : (List.range (htL l)).find? (fun i => wotsNat v i == htW l - 2) with
    | some j => exact ⟨j, rfl⟩
    | none =>
      have hall := List.find?_eq_none.mp hf c (List.mem_range.mpr hc)
      simp [heq] at hall
  obtain ⟨j, hj⟩ := hfind
  have hj_eq : j = step1Idx l v := by unfold step1Idx; dsimp only; rw [hj]; rfl
  have hj_lt : j < htL l := List.mem_range.mp (List.mem_of_find?_eq_some hj)
  have hj22 : j < 22 := lt_of_lt_of_le hj_lt (htL_le_22 l)
  have hj_val : (v ⟨j, hj22⟩).val = htW l - 2 := by
    have hp := List.find?_some hj; simp only [beq_iff_eq, wotsNat, hj22, ↓reduceDIte] at hp; exact hp
  have hneF : (⟨c, hc22⟩ : Fin 22) ≠ ⟨j, hj22⟩ := fun h => hne (by rw [← hj_eq]; exact congrArg Fin.val h)
  have hge2 : 2 ≤ wotsStep1Count l v := by
    unfold wotsStep1Count
    have hsub : ({⟨c, hc22⟩, ⟨j, hj22⟩} : Finset (Fin 22)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset (f := fun i : Fin 22 => if i.val < htL l ∧ (v i).val = htW l - 2 then 1 else 0) hsub
    rw [Finset.sum_pair hneF] at hle
    simp only [hc, hvc, hj_lt, hj_val, and_self, ↓reduceIte] at hle
    exact hle
  omega

private theorem idealInv_htChainM_step1 (layer tree lf ch : Nat) :
    ∀ steps start nd, InStep1 nd → IdealInv InStep1 (htChainM layer tree lf ch start steps nd) := by
  intro steps; induction steps with
  | zero => intro _ _ h; rw [htChainM, idealInv_pure]; exact h
  | succ steps ih =>
    intro start nd _; rw [htChainM]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ih (start + 1) _ ?_)
    unfold chainRed; split_ifs
    · exact inStep1_step1NodeOf ans
    · exact inStep1_of_inChain (inChain_chainNodeOf ans)

private theorem idealInv_htChainM_chain (layer tree lf ch : Nat) :
    ∀ steps start nd, (steps = 0 → InChain nd) → (steps ≥ 1 → start + steps ≥ 2) →
      IdealInv InChain (htChainM layer tree lf ch start steps nd) := by
  intro steps; induction steps with
  | zero => intro _ _ h0 _; rw [htChainM, idealInv_pure]; exact h0 rfl
  | succ steps ih =>
    intro start nd _ hge; rw [htChainM]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ?_)
    cases steps with
    | zero =>
      simp only [htChainM, idealInv_pure, chainRed]
      rw [if_neg (by omega)]; exact inChain_chainNodeOf ans
    | succ steps' => exact ih (start + 1) _ (by omega) (by omega)

private theorem idealInv_htChainM_pref (layer tree lf ch : Nat) (wdigs : WotsDigits)
    (hv : wotsValidX layer wdigs) (hch : ch < htL layer) (sd : BitVec 128) :
    IdealInv (fun m => InStep1 m ∧ (ch ≠ step1Idx layer wdigs → InChain m))
      (htChainM layer tree lf ch 0 (htW layer - 1 - wotsNat wdigs ch) (seedNode sd)) := by
  by_cases hne : ch = step1Idx layer wdigs
  · exact idealInv_mono (fun m hm => ⟨hm, fun h => absurd hne h⟩)
      (idealInv_htChainM_step1 _ _ _ _ _ 0 _ (inStep1_seedNode sd))
  · have hnd := wotsValidX_ne_step1Idx hv hch hne
    have hltW : wotsNat wdigs ch < htW layer := by
      have hc22 : ch < 22 := lt_of_lt_of_le hch (htL_le_22 layer)
      simpa [wotsNat, hc22] using hv.1.1 ⟨ch, hc22⟩
    have hpreNe1 : htW layer - 1 - wotsNat wdigs ch ≠ 1 := by omega
    exact idealInv_mono (fun m hm => ⟨inStep1_of_inChain hm, fun _ => hm⟩)
      (idealInv_htChainM_chain _ _ _ _ _ 0 _ (fun _ => inChain_seedNode sd) (fun h1 => by omega))

private theorem cons_mids_inv (layer : Nat) (wdigs : WotsDigits) (xs : List Node) (m : Node)
    (hxs : ∀ c < xs.length, InStep1 (xs.reverse.getD c 0) ∧ (c ≠ step1Idx layer wdigs → InChain (xs.reverse.getD c 0)))
    (hm : InStep1 m ∧ (xs.length ≠ step1Idx layer wdigs → InChain m)) :
    ∀ c < (m :: xs).length, InStep1 ((m :: xs).reverse.getD c 0) ∧ (c ≠ step1Idx layer wdigs → InChain ((m :: xs).reverse.getD c 0)) := by
  intro c hc; rw [List.reverse_cons]
  by_cases hlt : c < xs.length
  · have hltR : c < xs.reverse.length := by simpa using hlt
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hltR, ← List.getD_eq_getElem?_getD]
    exact hxs c hlt
  · have hceq : c = xs.length := by simp only [List.length_cons] at hc; omega
    subst hceq
    have hlenR : xs.reverse.length = xs.length := List.length_reverse
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlenR, Nat.sub_self]
    exact hm

private theorem idealInv_htLeafChainsM_some (layer tree lf : Nat) (a0 a1 a2 a3 : BitVec 128)
    (wdigs : WotsDigits) (hv : wotsValidX layer wdigs) :
    ∀ rem c endsAcc midsAcc, c + rem = htL layer →
      midsAcc.length = c →
      (∀ k < midsAcc.length, InStep1 (midsAcc.reverse.getD k 0) ∧
        (k ≠ step1Idx layer wdigs → InChain (midsAcc.reverse.getD k 0))) →
      IdealInv (fun res => res.2.length = htL layer ∧
        ∀ k < htL layer, InStep1 (res.2.getD k 0) ∧ (k ≠ step1Idx layer wdigs → InChain (res.2.getD k 0)))
        (htLeafChainsM layer tree lf a0 a1 a2 a3 (some wdigs) rem c endsAcc midsAcc) := by
  intro rem; induction rem with
  | zero =>
    intro c endsAcc midsAcc hsum hlen hinv
    have hl : midsAcc.length = htL layer := by omega
    simp only [htLeafChainsM, idealInv_pure, List.length_reverse]
    exact ⟨hl, fun k hk => hinv k (by omega)⟩
  | succ rem ih =>
    intro c endsAcc midsAcc hsum hlen hinv
    have hc : c < htL layer := by omega
    rw [htLeafChainsM]
    unfold htLeafOneChainM; dsimp only; simp only [bind_assoc, pure_bind]
    refine idealInv_bind (idealInv_htChainM_pref layer tree lf c wdigs hv hc _) (fun m ⟨hms, hmc⟩ => ?_)
    refine idealInv_bind (idealInv_true _) (fun e _ => ?_)
    exact ih (c + 1) (e :: endsAcc) (m :: midsAcc) (by omega) (by simp [hlen])
      (cons_mids_inv layer wdigs midsAcc m hinv (by rw [hlen]; exact ⟨hms, hmc⟩))

private theorem idealInv_htLeafPairsM_some (skSeed : BitVec 128) (layer tree lf : Nat)
    (wdigs : WotsDigits) (hv : wotsValidX layer wdigs) :
    IdealInv (fun res => res.2.length = htL layer ∧
      ∀ k < htL layer, InStep1 (res.2.getD k 0) ∧ (k ≠ step1Idx layer wdigs → InChain (res.2.getD k 0)))
      (htLeafPairsM skSeed layer tree lf (some wdigs)) := by
  unfold htLeafPairsM
  refine idealInv_bind (idealInv_true _) (fun prf0 _ => ?_)
  refine idealInv_bind (idealInv_true _) (fun prf1 _ => ?_)
  exact idealInv_htLeafChainsM_some layer tree lf _ _ _ _ wdigs hv (htL layer) 0 [] [] (by omega) rfl
    (fun k hk => by simp at hk)

private theorem idealInv_htLeafSkipChainsM (layer tree lf : Nat) (a0 a1 a2 a3 : BitVec 128)
    (wdigs : WotsDigits) (hv : wotsValidX layer wdigs) :
    ∀ rem c midsAcc, c + rem = htL layer →
      midsAcc.length = c →
      (∀ k < midsAcc.length, InStep1 (midsAcc.reverse.getD k 0) ∧
        (k ≠ step1Idx layer wdigs → InChain (midsAcc.reverse.getD k 0))) →
      IdealInv (fun ls => ls.length = htL layer ∧
        ∀ k < htL layer, InStep1 (ls.getD k 0) ∧ (k ≠ step1Idx layer wdigs → InChain (ls.getD k 0)))
        (htLeafSkipChainsM layer tree lf a0 a1 a2 a3 wdigs rem c midsAcc) := by
  intro rem; induction rem with
  | zero =>
    intro c midsAcc hsum hlen hinv
    have hl : midsAcc.length = htL layer := by omega
    simp only [htLeafSkipChainsM, idealInv_pure, List.length_reverse]
    exact ⟨hl, fun k hk => hinv k (by omega)⟩
  | succ rem ih =>
    intro c midsAcc hsum hlen hinv
    have hc : c < htL layer := by omega
    rw [htLeafSkipChainsM]
    refine idealInv_bind (idealInv_htChainM_pref layer tree lf c wdigs hv hc _) (fun m ⟨hms, hmc⟩ => ?_)
    exact ih (c + 1) (m :: midsAcc) (by omega) (by simp [hlen])
      (cons_mids_inv layer wdigs midsAcc m hinv (by rw [hlen]; exact ⟨hms, hmc⟩))

private theorem idealInv_htLeafSkipPairsM (skSeed : BitVec 128) (layer tree lf : Nat)
    (wdigs : WotsDigits) (hv : wotsValidX layer wdigs) :
    IdealInv (fun ls => ls.length = htL layer ∧
      ∀ k < htL layer, InStep1 (ls.getD k 0) ∧ (k ≠ step1Idx layer wdigs → InChain (ls.getD k 0)))
      (htLeafSkipPairsM skSeed layer tree lf wdigs) := by
  unfold htLeafSkipPairsM
  refine idealInv_bind (idealInv_true _) (fun prf0 _ => ?_)
  refine idealInv_bind (idealInv_true _) (fun prf1 _ => ?_)
  exact idealInv_htLeafSkipChainsM layer tree lf _ _ _ _ wdigs hv (htL layer) 0 [] (by omega) rfl
    (fun k hk => by simp at hk)

private theorem idealInv_htSubtreeM (skSeed : BitVec 128) (layer tree targetLf : Nat)
    (wdigs : WotsDigits) (hv : wotsValidX layer wdigs) (precompSib : Nat) (precompNode : Node)
    (hpre : InMerkle (htLeafExtra layer) precompNode) :
    ∀ h base,
      IdealInv (fun res =>
        InMerkle (htHeightExtra layer h) res.1 ∧
        (base ≤ targetLf → targetLf < base + 2 ^ h → NodesIn (htHeightExtra layer) 0 h res.2.1) ∧
        (∀ chs, res.2.2 = some chs →
          chs.length = htL layer ∧
          ∀ c < htL layer, InStep1 (chs.getD c 0) ∧ (c ≠ step1Idx layer wdigs → InChain (chs.getD c 0))))
        (htSubtreeM skSeed layer tree targetLf wdigs precompSib precompNode h base) := by
  intro h; induction h with
  | zero =>
    intro base; rw [htSubtreeM]
    split_ifs
    · exact idealInv_of_pure ⟨hpre, fun _ _ => NodesIn.nil _ _, fun _ h => by cases h⟩
    · unfold htLeafM; dsimp only; simp only [bind_assoc]
      refine idealInv_bind (idealInv_htLeafPairsM_some skSeed layer tree base wdigs hv)
        (fun ⟨_, mids⟩ ⟨hml, hmi⟩ => ?_)
      refine idealInv_bind (idealInv_true _) (fun raw _ => ?_)
      simp only [pure_bind, idealInv_pure]
      exact ⟨inMerkle_merkleNodeOf _ raw, fun _ _ => NodesIn.nil _ _, fun chs hc => by cases hc; exact ⟨hml, hmi⟩⟩
    · exact idealInv_bind (idealInv_true _) (fun ⟨raw, _⟩ _ => idealInv_of_pure ⟨inMerkle_merkleNodeOf _ raw, fun _ _ => NodesIn.nil _ _, fun _ h => by cases h⟩)
    · exact idealInv_bind (idealInv_true _) (fun raw _ => idealInv_of_pure ⟨inMerkle_merkleNodeOf _ raw, fun _ _ => NodesIn.nil _ _, fun _ h => by cases h⟩)
  | succ h ih =>
    intro base; rw [htSubtreeM]
    refine idealInv_bind (ih base) (fun ⟨lNd, lAuth, lCh⟩ ⟨hlM, hlA, hlC⟩ => ?_)
    refine idealInv_bind (ih (base + 2 ^ h)) (fun ⟨rNd, rAuth, rCh⟩ ⟨hrM, hrA, hrC⟩ => ?_)
    refine idealInv_bind (idealInv_true _) (fun raw _ => ?_)
    split_ifs with hin hleft
    · exact idealInv_of_pure ⟨inMerkle_merkleNodeOf _ raw, fun _ _ => (hlA hin.1 hleft).snoc hrM, hlC⟩
    · exact idealInv_of_pure ⟨inMerkle_merkleNodeOf _ raw,
        fun _ _ => (hrA (by omega) (by omega)).snoc hlM, hrC⟩
    · exact idealInv_of_pure ⟨inMerkle_merkleNodeOf _ raw, fun h1 h2 => (hin ⟨h1, by rw [pow_succ] at h2; omega⟩).elim, fun _ h => by cases h⟩

private theorem idealInv_searchLoop {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (P : β → Prop) (hdec : ∀ ans v, decode ans = some v → P v) :
    ∀ fuel ctr,
      IdealInv (fun res => ∀ c v, res = some (c, v) → c < ctr + fuel ∧ P v)
        (searchLoop inputs decode fuel ctr) := by
  intro fuel; induction fuel with
  | zero => intro ctr; simp [searchLoop]
  | succ fuel ih =>
    intro ctr; rw [searchLoop]
    refine idealInv_bind (idealInv_true _) (fun ans _ => ?_)
    cases hd : decode ans with
    | some v =>
      simp only [idealInv_pure]
      intro c v' h; cases h; exact ⟨by omega, hdec ans v hd⟩
    | none =>
      exact idealInv_mono (fun res hr c v h => by obtain ⟨hlt, hp⟩ := hr c v h; exact ⟨by omega, hp⟩) (ih (ctr + 1))

private theorem idealInv_searchLoopSkip {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (ok : β → Bool) (P : β → Prop) (hdec : ∀ ans v, decode ans = some v → P v) :
    ∀ fuel ctr k,
      IdealInv (fun res => ∀ c v, res = some (c, v) → c < ctr + fuel ∧ P v)
        (WotsSkip.searchLoopSkip inputs decode ok fuel ctr k) := by
  intro fuel; induction fuel with
  | zero => intro ctr k; simp [WotsSkip.searchLoopSkip]
  | succ fuel ih =>
    intro ctr k
    rw [WotsSkip.searchLoopSkip.eq_def]; dsimp only
    refine idealInv_bind (idealInv_true _) (fun ans _ => ?_)
    cases hd : decode ans with
    | none =>
      dsimp only
      refine idealInv_mono ?_ (ih (ctr + 1) k)
      intro res hr c v h; obtain ⟨hlt, hp⟩ := hr c v h; exact ⟨by omega, hp⟩
    | some v =>
      dsimp only
      cases hok : ok v with
      | true =>
        simp only [↓reduceIte, idealInv_pure]
        intro c v' h; cases h; exact ⟨by omega, hdec ans v hd⟩
      | false =>
        cases k with
        | zero => simp only [Bool.false_eq_true, ↓reduceIte, idealInv_pure]; intro _ _ h; cases h
        | succ k' =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine idealInv_mono ?_ (ih (ctr + 1) k')
          intro res hr c v h; obtain ⟨hlt, hp⟩ := hr c v h; exact ⟨by omega, hp⟩

private theorem splitStep1Chain_inv (ly : Nat) (wdigs : WotsDigits) (chs : List Node)
    (hinv : ∀ c < chs.length, InStep1 (chs.getD c 0) ∧ (c ≠ step1Idx ly wdigs → InChain (chs.getD c 0))) :
    InStep1 (splitStep1Chain ly wdigs chs).1 ∧ ∀ x ∈ (splitStep1Chain ly wdigs chs).2, InChain x := by
  unfold splitStep1Chain; dsimp only
  refine ⟨?_, ?_⟩
  · by_cases hlt : step1Idx ly wdigs < chs.length
    · exact (hinv _ hlt).1
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.not_lt.mp hlt), Option.getD_none]
      exact inStep1_zero
  · intro x hx
    simp only [List.mem_filterMap] at hx
    rcases hx with ⟨⟨nd, c⟩, hzip, hfilt⟩
    have hget : chs[c]? = some nd := (List.mem_zipIdx_iff_getElem? (l := chs)).mp hzip
    split_ifs at hfilt with hce
    cases hfilt
    have hclt : c < chs.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hget; cases hget
    have hnd : chs.getD c 0 = nd := by simp [List.getD_eq_getElem?_getD, hget]
    rw [← hnd]
    exact (hinv c hclt).2 hce

theorem idealInv_signHtLayerM (skSeed : BitVec 128) (l3Heap : L3Heap) (hl3 : L3HeapInMerkle l3Heap)
    (gd : GoodDigest) (ly : Nat) (hly : ly < 4) (curLeft curRight : Node) :
    IdealInv (fun res =>
      ∀ r a0 s1 chs mks lN rN, res = some (r, a0, s1, chs, mks, lN, rN) →
        r < htMaxCtr ly ∧ a0 < htAuth0HiRadix ly * 2 ^ 104 ∧
        InStep1 s1 ∧ (∀ x ∈ chs, InChain x) ∧
        NodesIn wireMerkleExtra (htMerkleOff ly) (if ly < 3 then htHeight ly - 1 else 7) mks)
      (signHtLayerM skSeed l3Heap gd ly curLeft curRight) := by
  unfold signHtLayerM; dsimp only
  have hlf3 : gd.htLeafAt 3 < 512 := lt_trans gd.lf3.isLt (by decide)
  have hlfLt : gd.htLeafAt ly < 2 ^ (htHeight ly - 1) + 2 ^ (htHeight ly - 1) := by
    refine lt_of_lt_of_le (gd_htLeafAt_lt gd hly) ?_
    have hcases : ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide
  have hcont : ∀ auth0 : Node, InMerkle (htLeafExtra ly) auth0 →
      IdealInv (fun res =>
        ∀ r a0 s1 chs mks lN rN, res = some (r, a0, s1, chs, mks, lN, rN) →
          r < htMaxCtr ly ∧ a0 < htAuth0HiRadix ly * 2 ^ 104 ∧
          InStep1 s1 ∧ (∀ x ∈ chs, InChain x) ∧
        NodesIn wireMerkleExtra (htMerkleOff ly) (if ly < 3 then htHeight ly - 1 else 7) mks)
        (match auth0Strip ly auth0 with
         | (a0Rem, targetT) => do
           let found ← WotsSkip.searchLoopSkip (fun ctr => wireHWots ly (htTree ly gd.posNat) (gd.htLeafAt ly) ctr curLeft curRight)
             (decodeHWotsTarget ly targetT) (WotsSkip.skipOK ly) (htMaxCtr ly) 0 WotsSkip.SKIP_K
           match found with
           | none => pure none
           | some (ctr, wdigs) =>
             if ly < 3 then
               let h := htHeight ly; let half := 2 ^ (h - 1)
               do let (lTop, lAuth, lCh) ← htSubtreeM skSeed ly (htTree ly gd.posNat) (gd.htLeafAt ly) wdigs ((gd.htLeafAt ly) ^^^ 1) auth0 (h - 1) 0
                  let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly (htTree ly gd.posNat) (gd.htLeafAt ly) wdigs ((gd.htLeafAt ly) ^^^ 1) auth0 (h - 1) half
                  let layerAuth := (if gd.htLeafAt ly < half then lAuth else rAuth) ++ [if gd.htLeafAt ly < half then rTop else lTop]
                  let layerChs := (if gd.htLeafAt ly < half then lCh else rCh).getD []
                  let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
                  pure (some (ctr, a0Rem, s1Nd, restChs, layerAuth.drop 1, lTop, rTop))
             else do
               let layerChs ← htLeafSkipM skSeed 3 0 (gd.htLeafAt ly) wdigs
               let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
               pure (some (ctr, a0Rem, s1Nd, restChs, l3Heap.authMid (gd.htLeafAt ly), 0, 0))) := by
    intro auth0 hauth0
    have ha0Lt : (auth0Strip ly auth0).1 < htAuth0HiRadix ly * 2 ^ 104 := auth0Strip_rem_lt hly hauth0
    refine idealInv_bind (idealInv_searchLoopSkip _ (decodeHWotsTarget ly (auth0Strip ly auth0).2) (WotsSkip.skipOK ly)
      (wotsValidX ly)
      (fun ans v h => ((decodeHWotsCarry_some_iff ly ans v _).mp ((decodeHWotsTarget_some_iff ly _ ans v).mp h)).1)
      (htMaxCtr ly) 0 WotsSkip.SKIP_K) (fun found hfound => ?_)
    cases found with
    | none => exact idealInv_of_pure (fun _ _ _ _ _ _ _ h => by cases h)
    | some p =>
      rcases p with ⟨ctr, wdigs⟩
      obtain ⟨hctr, hv⟩ := hfound ctr wdigs rfl
      have hctr' : ctr < htMaxCtr ly := by omega
      split_ifs with hlt3
      · refine idealInv_bind (idealInv_htSubtreeM skSeed ly _ _ wdigs hv _ auth0 hauth0 _ 0)
          (fun ⟨lTop, lAuth, lCh⟩ ⟨hlM, hlA, hlC⟩ => ?_)
        refine idealInv_bind (idealInv_htSubtreeM skSeed ly _ _ wdigs hv _ auth0 hauth0 _ _)
          (fun ⟨rTop, rAuth, rCh⟩ ⟨hrM, hrA, hrC⟩ => ?_)
        simp only [idealInv_pure]
        intro r a0 s1 chs mks lN rN heq; cases heq
        have hchsInv : ∀ c < ((if gd.htLeafAt ly < 2 ^ (htHeight ly - 1) then lCh else rCh).getD []).length,
            InStep1 (((if gd.htLeafAt ly < 2 ^ (htHeight ly - 1) then lCh else rCh).getD []).getD c 0) ∧
            (c ≠ step1Idx ly wdigs → InChain (((if gd.htLeafAt ly < 2 ^ (htHeight ly - 1) then lCh else rCh).getD []).getD c 0)) := by
          split_ifs
          · cases lCh with | none => intro c hc; simp at hc | some ls =>
            obtain ⟨hll, hli⟩ := hlC ls rfl; intro c hc; exact hli c (by simpa [hll] using hc)
          · cases rCh with | none => intro c hc; simp at hc | some ls =>
            obtain ⟨hrl, hri⟩ := hrC ls rfl; intro c hc; exact hri c (by simpa [hrl] using hc)
        have hsp := splitStep1Chain_inv ly wdigs _ hchsInv
        refine ⟨hctr', ha0Lt, hsp.1, hsp.2, ?_⟩
        have hAuth : NodesIn (htHeightExtra ly) 0 (htHeight ly - 1 + 1)
            ((if gd.htLeafAt ly < 2 ^ (htHeight ly - 1) then lAuth else rAuth) ++
              [if gd.htLeafAt ly < 2 ^ (htHeight ly - 1) then rTop else lTop]) := by
          split_ifs with hhalf
          · exact (hlA (Nat.zero_le _) (by omega)).snoc hrM
          · exact (hrA (by omega) (by omega)).snoc hlM
        exact hAuth.drop_one.congr (fun j hj => by
          rw [wireMerkleExtra_ht hly (by rw [if_pos hlt3]; exact hj), Nat.add_comm 1 j])
      · have hly3 : ly = 3 := by omega
        subst hly3
        unfold htLeafSkipM
        refine idealInv_bind (idealInv_htLeafSkipPairsM skSeed 3 0 _ wdigs hv) (fun layerChs ⟨hcl, hci⟩ => ?_)
        simp only [idealInv_pure]
        intro r a0 s1 chs mks lN rN heq; cases heq
        have hsp := splitStep1Chain_inv 3 wdigs layerChs (fun c hc => hci c (by omega))
        have hmid := hl3.authMid_inMerkle _ hlf3
        exact ⟨hctr', ha0Lt, hsp.1, hsp.2,
          NodesIn.congr (e := fun _ => 1) (off := 0) ⟨hmid.1, fun j => getD_node_pred inMerkle_zero hmid.2 j⟩
            (fun j hj => (wireMerkleExtra_ht hly hj).trans (htNodeExtra_l3 (Nat.lt_succ_of_lt hj)))⟩
  by_cases hly3 : ly = 3
  · rw [if_pos hly3]; subst hly3; simp only [pure_bind]
    exact hcont (l3Heap.auth0 (gd.htLeafAt 3)) (hl3.auth0_inMerkle _ hlf3)
  · rw [if_neg hly3]; simp only [bind_assoc, pure_bind]
    exact idealInv_bind (idealInv_true _) (fun ⟨raw, _⟩ _ => hcont (merkleNodeOf (htLeafExtra ly) raw) (inMerkle_merkleNodeOf _ raw))

/-! ### 7. Parsed-Signature Twin of `signIdeal` & `Encodable` Invariant -/

def signAttemptParsedM (skSeed : BitVec 128) (l3Heap : L3Heap) (r : RVal) (gd : GoodDigest) :
    OracleComp HashSpec (Sum Nat ParsedSig) := do
  let topSib := l3Heap.topSib gd.lf3.val
  let authTopRem := (authTopStrip topSib).1
  let ((bgsL, bgsR), step1Guard, bgsEdges, bgsMerkle) ← bgsSignFtsM skSeed gd
  match ← signHtLayerM skSeed l3Heap gd 0 bgsL bgsR with
  | none => pure (Sum.inl 0)
  | some (r0, a0, s0, c0, m0, l0, r0n) =>
    match ← signHtLayerM skSeed l3Heap gd 1 l0 r0n with
    | none => pure (Sum.inl 1)
    | some (r1, a1, s1, c1, m1, l1, r1n) =>
      match ← signHtLayerM skSeed l3Heap gd 2 l1 r1n with
      | none => pure (Sum.inl 2)
      | some (r2, a2, s2, c2, m2, l2, r2n) =>
        match ← signHtLayerM skSeed l3Heap gd 3 l2 r2n with
        | none => pure (Sum.inl 3)
        | some (r3, a3, s3, c3, m3, _, _) =>
          pure (Sum.inr (mkParsedSig r [r0, r1, r2, r3] authTopRem [a0, a1, a2, a3]
            [step1Guard, s0, s1, s2, s3]
            (bgsEdges ++ c0 ++ c1 ++ c2 ++ c3)
            (bgsMerkle ++ m0 ++ m1 ++ m2 ++ m3)))

def signTryLoopParsed (skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (r0 : RVal) :
    Nat → Nat → Nat → List Nat → List (Nat × Nat) → OracleComp HashSpec (Option ParsedSig)
  | 0, _, _, _, _ => pure none
  | fuel + 1, trial, rejCnt, badL3, badL2 => do
      let r := rAt r0 trial
      let hAns ← hQuery (wireHMsg r msg)
      let targetFn : Nat → Nat := fun lf3 => (authTopStrip (l3Heap.topSib lf3)).2
      match decodeHMsgTarget targetFn hAns with
      | none => signTryLoopParsed skSeed msg l3Heap r0 fuel (trial + 1) rejCnt badL3 badL2
      | some gd =>
          let lf3 := gd.lf3.val
          let lf2 := gd.lf2.val
          if badL3.contains lf3 || badL2.contains (lf3, lf2) then
            signTryLoopParsed skSeed msg l3Heap r0 fuel (trial + 1) rejCnt badL3 badL2
          else
            match ← signAttemptParsedM skSeed l3Heap r gd with
            | Sum.inr ps => pure (some ps)
            | Sum.inl failedLayer =>
                let badL3' := if failedLayer = 3 then lf3 :: badL3 else badL3
                let badL2' := if failedLayer = 2 then (lf3, lf2) :: badL2 else badL2
                let rejCnt' := rejCnt + 1
                if rejCnt' > REJ_CAP then pure none
                else signTryLoopParsed skSeed msg l3Heap r0 fuel (trial + 1) rejCnt' badL3' badL2'

def signIdealParsed (sk : SecretKey) (msg : Message) : OracleComp HashSpec (Option ParsedSig) := do
  let skSeed := skSeedOf sk
  let skPrf := skPrfOf sk
  let (l3Heap, _) ← buildL3HeapM skSeed false
  let prfR ← hQuery (wirePrfMsg skPrf msg)
  let r0 := rOfAns prfR
  signTryLoopParsed skSeed msg l3Heap r0 M_FTS 0 0 [] []

theorem signAttemptM_eq_map_parsed (skSeed : BitVec 128) (l3Heap : L3Heap) (r : RVal) (gd : GoodDigest) :
    Sum.map id encodeSig <$> signAttemptParsedM skSeed l3Heap r gd =
      signAttemptM skSeed l3Heap r gd := by
  unfold signAttemptParsedM signAttemptM
  simp only [map_bind]
  apply congrArg (Bind.bind _); funext ⟨⟨bgsL, bgsR⟩, step1Guard, bgsEdges, bgsMerkle⟩
  simp only [map_bind]; apply congrArg (Bind.bind _); funext res0; cases res0 with
  | none => simp
  | some v0 =>
    rcases v0 with ⟨r0, a0, s0, c0, m0, l0, r0n⟩
    simp only [map_bind]; apply congrArg (Bind.bind _); funext res1; cases res1 with
    | none => simp
    | some v1 =>
      rcases v1 with ⟨r1, a1, s1, c1, m1, l1, r1n⟩
      simp only [map_bind]; apply congrArg (Bind.bind _); funext res2; cases res2 with
      | none => simp
      | some v2 =>
        rcases v2 with ⟨r2, a2, s2, c2, m2, l2, r2n⟩
        simp only [map_bind]; apply congrArg (Bind.bind _); funext res3; cases res3 with
        | none => simp
        | some v3 => rcases v3 with ⟨r3, a3, s3, c3, m3, _, _⟩; simp

theorem signTryLoopMemo_eq_map_parsed (skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (r0 : RVal) :
    ∀ fuel trial rejCnt badL3 badL2,
      Option.map encodeSig <$> signTryLoopParsed skSeed msg l3Heap r0 fuel trial rejCnt badL3 badL2 =
        signTryLoopMemo skSeed msg l3Heap r0 fuel trial rejCnt badL3 badL2 := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _; simp [signTryLoopParsed, signTryLoopMemo]
  | succ fuel ih =>
    intro trial rejCnt badL3 badL2
    rw [signTryLoopParsed, signTryLoopMemo]
    simp only [map_bind]
    apply congrArg (Bind.bind _); funext hAns
    cases decodeHMsgTarget _ hAns with
    | none => exact ih (trial + 1) rejCnt badL3 badL2
    | some gd =>
      dsimp only
      by_cases hbad : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
      · rw [if_pos hbad, if_pos hbad]; exact ih (trial + 1) rejCnt badL3 badL2
      · rw [if_neg hbad, if_neg hbad, ← signAttemptM_eq_map_parsed, map_bind, bind_map_left]
        apply congrArg (Bind.bind _); funext res
        cases res with
        | inr ps => simp
        | inl fl =>
          simp only [Sum.map, Sum.elim_inl, Function.comp_apply, id_eq]
          by_cases hcap : rejCnt + 1 > REJ_CAP
          · rw [if_pos hcap, if_pos hcap]; simp
          · rw [if_neg hcap, if_neg hcap]; exact ih (trial + 1) (rejCnt + 1) _ _

theorem signIdeal_eq_map_parsed (sk : SecretKey) (msg : Message) :
    Option.map encodeSig <$> signIdealParsed sk msg = signIdeal sk msg := by
  unfold signIdealParsed signIdeal signIdealWithFuel
  simp only [map_bind]
  apply congrArg (Bind.bind _); funext ⟨l3Heap, _⟩
  simp only [map_bind]
  apply congrArg (Bind.bind _); funext prfR
  exact signTryLoopMemo_eq_map_parsed _ _ _ _ M_FTS 0 0 [] []

theorem idealInv_signAttemptParsedM (skSeed : BitVec 128) (l3Heap : L3Heap) (hl3 : L3HeapInMerkle l3Heap)
    (r : RVal) (gd : GoodDigest) :
    IdealInv (fun res => ∀ ps, res = Sum.inr ps → Encodable ps)
      (signAttemptParsedM skSeed l3Heap r gd) := by
  unfold signAttemptParsedM
  have hat : (authTopStrip (l3Heap.topSib gd.lf3.val)).1 < AUTH_TOP_HI_RADIX * 2 ^ 104 :=
    authTopStrip_rem_lt (hl3.topSib_inMerkle gd.lf3.val)
  refine idealInv_bind (idealInv_bgsSignFtsM skSeed gd) (fun ⟨⟨bgsL, bgsR⟩, s1G, bgsE, bgsM⟩ ⟨hs1G, hbE, hbM⟩ => ?_)
  refine idealInv_bind (idealInv_signHtLayerM skSeed l3Heap hl3 gd 0 (by decide) bgsL bgsR) (fun res0 h0 => ?_)
  cases res0 with
  | none => exact idealInv_of_pure (fun _ h => by cases h)
  | some v0 =>
    rcases v0 with ⟨r0, a0, s0, c0, m0, l0, r0n⟩
    obtain ⟨hr0, ha0, hs0, hc0, hm0⟩ := h0 r0 a0 s0 c0 m0 l0 r0n rfl
    refine idealInv_bind (idealInv_signHtLayerM skSeed l3Heap hl3 gd 1 (by decide) l0 r0n) (fun res1 h1 => ?_)
    cases res1 with
    | none => exact idealInv_of_pure (fun _ h => by cases h)
    | some v1 =>
      rcases v1 with ⟨r1, a1, s1, c1, m1, l1, r1n⟩
      obtain ⟨hr1, ha1, hs1, hc1, hm1⟩ := h1 r1 a1 s1 c1 m1 l1 r1n rfl
      refine idealInv_bind (idealInv_signHtLayerM skSeed l3Heap hl3 gd 2 (by decide) l1 r1n) (fun res2 h2 => ?_)
      cases res2 with
      | none => exact idealInv_of_pure (fun _ h => by cases h)
      | some v2 =>
        rcases v2 with ⟨r2, a2, s2, c2, m2, l2, r2n⟩
        obtain ⟨hr2, ha2, hs2, hc2, hm2⟩ := h2 r2 a2 s2 c2 m2 l2 r2n rfl
        refine idealInv_bind (idealInv_signHtLayerM skSeed l3Heap hl3 gd 3 (by decide) l2 r2n) (fun res3 h3 => ?_)
        cases res3 with
        | none => exact idealInv_of_pure (fun _ h => by cases h)
        | some v3 =>
          rcases v3 with ⟨r3, a3, s3, c3, m3, l3, r3n⟩
          obtain ⟨hr3, ha3, hs3, hc3, hm3⟩ := h3 r3 a3 s3 c3 m3 l3 r3n rfl
          simp only [idealInv_pure]; intro ps hps; cases hps
          refine ⟨?_, hat, ?_, ?_, ?_, ?_⟩
          · intro ⟨l, hl⟩; rcases l with _ | _ | _ | _ | l' <;> first | exact hr0 | exact hr1 | exact hr2 | exact hr3 | omega
          · intro ⟨l, hl⟩; rcases l with _ | _ | _ | _ | l' <;> first | exact ha0 | exact ha1 | exact ha2 | exact ha3 | omega
          · intro ⟨i, hi⟩; rcases i with _ | _ | _ | _ | _ | i' <;>
              first | exact hs1G | exact hs0 | exact hs1 | exact hs2 | exact hs3 | (unfold N_STEP1 at hi; omega)
          · intro ⟨i, _⟩
            refine getD_node_pred inChain_zero (fun x hx => ?_) i
            simp only [List.mem_append] at hx
            rcases hx with (((h | h) | h) | h) | h
            · exact hbE x h
            · exact hc0 x h
            · exact hc1 x h
            · exact hc2 x h
            · exact hc3 x h
          · intro ⟨j, _⟩
            have h := ((((hbM.append (m := 9) hm0).append (m := 9) hm1).append (m := 8) hm2).append (m := 7) hm3).2 j
            rwa [Nat.zero_add] at h

theorem idealInv_signTryLoopParsed (skSeed : BitVec 128) (msg : Message)
    (l3Heap : L3Heap) (hl3 : L3HeapInMerkle l3Heap) (r0 : RVal) :
    ∀ fuel trial rejCnt badL3 badL2,
      IdealInv (fun opt => ∀ ps, opt = some ps → Encodable ps)
        (signTryLoopParsed skSeed msg l3Heap r0 fuel trial rejCnt badL3 badL2) := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _; rw [signTryLoopParsed, idealInv_pure]; intro _ h; cases h
  | succ fuel ih =>
    intro trial rejCnt badL3 badL2; rw [signTryLoopParsed]
    refine idealInv_bind (idealInv_true _) (fun hAns _ => ?_)
    dsimp only
    cases decodeHMsgTarget _ hAns with
    | none => exact ih (trial + 1) rejCnt badL3 badL2
    | some gd =>
      dsimp only
      by_cases hbad : (badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val)) = true
      · rw [if_pos hbad]; exact ih (trial + 1) rejCnt badL3 badL2
      · rw [if_neg hbad]
        refine idealInv_bind (idealInv_signAttemptParsedM skSeed l3Heap hl3 _ gd) (fun res hres => ?_)
        cases res with
        | inr ps => exact idealInv_of_pure (fun ps' h => by cases h; exact hres ps rfl)
        | inl fl =>
          dsimp only
          by_cases hcap : rejCnt + 1 > REJ_CAP
          · rw [if_pos hcap]; exact idealInv_of_pure (fun _ h => by cases h)
          · rw [if_neg hcap]; exact ih (trial + 1) (rejCnt + 1) _ _

theorem idealInv_signIdealParsed (sk : SecretKey) (msg : Message) :
    IdealInv (fun opt => ∀ ps, opt = some ps → Encodable ps) (signIdealParsed sk msg) := by
  unfold signIdealParsed
  refine idealInv_bind (idealInv_buildL3HeapM _ false) (fun ⟨l3Heap, _⟩ hl3 => ?_)
  refine idealInv_bind (idealInv_true _) (fun prfR _ => ?_)
  exact idealInv_signTryLoopParsed _ msg l3Heap hl3 _ M_FTS 0 0 [] []

end ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv
