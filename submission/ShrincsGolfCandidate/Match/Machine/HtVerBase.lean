import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.FtsVerBase
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.Match.Machine.LeafMathSpecs
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.BudCode

/-! # `ht_verify`: frame, layer registers, small steps -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

/-! ### Code -/

/-- Indices from tree w's verifier, with the three inserted radix instructions. -/
def slIdx (i : Nat) : Nat := if i ≤ 44 then i else i + 3
def sl (i n : Nat) : List (BitVec 32) := (CODE_ht_verify.drop (slIdx i)).take n
/-- Address of instruction `i` (with inlined callees between the five pieces of `ht_verify`). -/
abbrev pcv (i : Nat) : Word :=
  let j := slIdx i
  if j ≤ 28 then VF_PC_ht_verify_0 + BitVec.ofNat 64 (4 * j)
  else if j ≤ 57 then VF_PC_ht_verify_1 + BitVec.ofNat 64 (4 * (j - 29))
  else if j ≤ 91 then VF_PC_ht_verify_2 + BitVec.ofNat 64 (4 * (j - 58))
  else if j ≤ 115 then VF_PC_ht_verify_3 + BitVec.ofNat 64 (4 * (j - 92))
  else VF_PC_ht_verify_4 + BitVec.ofNat 64 (4 * (j - 116))

abbrev slPiece (i n : Nat) : Prop :=
  let j := slIdx i
  j + n ≤ 28 ∨ (29 ≤ j ∧ j + n ≤ 57) ∨ (58 ≤ j ∧ j + n ≤ 91) ∨ (92 ≤ j ∧ j + n ≤ 115) ∨ (116 ≤ j ∧ j + n ≤ 148)

theorem code_sl (i n : Nat) (h : slPiece i n) : CodeAt verifyImage (pcv i) (sl i n) := by
  have hlen : CODE_ht_verify.length = 149 := rfl
  rcases h with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hpc : pcv i = VF_PC_ht_verify_0 + BitVec.ofNat 64 (4 * slIdx i) := by simp only [pcv, if_pos (show slIdx i ≤ 28 by omega)]
    rw [hpc]
    have hs := CodeAt.sub codeAt_VF_ht_verify_0 (slIdx i) n (by rw [List.length_take]; omega)
    have hc : ((CODE_ht_verify.take 28).drop (slIdx i)).take n = sl i n := by
      rw [sl, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rwa [hc] at hs
  · have hpc : pcv i = VF_PC_ht_verify_1 + BitVec.ofNat 64 (4 * (slIdx i - 29)) := by
      simp only [pcv, if_neg (show ¬ slIdx i ≤ 28 by omega), if_pos (show slIdx i ≤ 57 by omega)]
    rw [hpc]
    have hs := CodeAt.sub codeAt_VF_ht_verify_1 (slIdx i - 29) n (by rw [List.length_take, List.length_drop]; omega)
    have hc : (((CODE_ht_verify.drop 29).take 28).drop (slIdx i - 29)).take n = sl i n := by
      rw [sl, List.drop_take, List.drop_drop, show 29 + (slIdx i - 29) = slIdx i by omega, List.take_take, Nat.min_eq_left (by omega)]
    rwa [hc] at hs
  · have hpc : pcv i = VF_PC_ht_verify_2 + BitVec.ofNat 64 (4 * (slIdx i - 58)) := by
      simp only [pcv, if_neg (show ¬ slIdx i ≤ 28 by omega), if_neg (show ¬ slIdx i ≤ 57 by omega), if_pos (show slIdx i ≤ 91 by omega)]
    rw [hpc]
    have hs := CodeAt.sub codeAt_VF_ht_verify_2 (slIdx i - 58) n (by rw [List.length_take, List.length_drop]; omega)
    have hc : (((CODE_ht_verify.drop 58).take 33).drop (slIdx i - 58)).take n = sl i n := by
      rw [sl, List.drop_take, List.drop_drop, show 58 + (slIdx i - 58) = slIdx i by omega, List.take_take, Nat.min_eq_left (by omega)]
    rwa [hc] at hs
  · have hpc : pcv i = VF_PC_ht_verify_3 + BitVec.ofNat 64 (4 * (slIdx i - 92)) := by
      simp only [pcv, if_neg (show ¬ slIdx i ≤ 28 by omega), if_neg (show ¬ slIdx i ≤ 57 by omega), if_neg (show ¬ slIdx i ≤ 91 by omega), if_pos (show slIdx i ≤ 115 by omega)]
    rw [hpc]
    have hs := CodeAt.sub codeAt_VF_ht_verify_3 (slIdx i - 92) n (by rw [List.length_take, List.length_drop]; omega)
    have hc : (((CODE_ht_verify.drop 92).take 23).drop (slIdx i - 92)).take n = sl i n := by
      rw [sl, List.drop_take, List.drop_drop, show 92 + (slIdx i - 92) = slIdx i by omega, List.take_take, Nat.min_eq_left (by omega)]
    rwa [hc] at hs
  · have hpc : pcv i = VF_PC_ht_verify_4 + BitVec.ofNat 64 (4 * (slIdx i - 116)) := by
      simp only [pcv, if_neg (show ¬ slIdx i ≤ 28 by omega), if_neg (show ¬ slIdx i ≤ 57 by omega), if_neg (show ¬ slIdx i ≤ 91 by omega), if_neg (show ¬ slIdx i ≤ 115 by omega)]
    rw [hpc]
    have hs := CodeAt.sub codeAt_VF_ht_verify_4 (slIdx i - 116) n (by rw [List.length_take, List.length_drop]; omega)
    have hc : (((CODE_ht_verify.drop 116).take 32).drop (slIdx i - 116)).take n = sl i n := by
      rw [sl, List.drop_take, List.drop_drop, show 116 + (slIdx i - 116) = slIdx i by omega, List.take_take, Nat.min_eq_left (by omega)]
    rwa [hc] at hs

/-- One straight piece of `ht_verify`. -/
theorem stp {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (sl i n) (pcv i) 60 = some r) (h : slPiece i n) (s : MachineState)
    (hpc : s.pc = pcv i) (ho : r.obligs s) : Steps verifyImage s r.steps r.cycles (r.toState s) := symRun_sound hr (code_sl i n h) s hpc ho

/-! ### Simulation -/

theorem simPre {image : Image} {s t : MachineState} {k cyc m : Nat} {α : Type} {ideal : OracleComp HashSpec α} {P Q : MachineState → α → ExecCost → Prop}
    (hs : Steps image s k cyc t) (hr : SimRun image t ideal m P) (h : ∀ u a c, P u a c → Q u a ((ExecCost.mk k cyc 0 0).add c)) :
    SimRun image s ideal (k + m) Q :=
  (SimRun.steps_then hs hr).conseq le_rfl (by rintro u a c ⟨c', hp, _, rfl⟩ _; exact h u a c' hp)

theorem simPure {image : Image} {s t : MachineState} {k cyc : Nat} {α : Type} {Q : MachineState → α → ExecCost → Prop} (a : α)
    (hs : Steps image s k cyc t) (h : Q t a ⟨k, cyc, 0, 0⟩) : SimRun image s (pure a) k Q :=
  (SimRun.of_steps_val a hs).conseq le_rfl (by rintro u b c ⟨rfl, rfl, rfl⟩ _; exact h)

theorem costMono {c : ExecCost} {K B K' B' : Nat} (h : Cost c K B) (hK : K ≤ K') (hB : B ≤ B') : Cost c K' B' :=
  ⟨h.1.trans (by omega), h.2.trans hB⟩
theorem costAdd {c d : ExecCost} {K B K' B' : Nat} (h : Cost c K B) (h' : Cost d K' B') : Cost (c.add d) (K + K') (B + B') := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  simp only [Cost, ExecCost.add, Nat.mul_add]
  omega
theorem costSteps (k cyc : Nat) : Cost ⟨k, cyc, 0, 0⟩ cyc 0 := ⟨by simp, le_rfl⟩

/-! ### Addresses -/

theorem ofNat_valid {a : Nat} (h8 : a % 8 = 0) (hhi : a + 8 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_align8 h8 hhi

theorem ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => by
  have := congrArg BitVec.toNat e
  rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this
  exact h this

/-- A node at a numeric address. -/
def NdA (s : MachineState) (a : Nat) (nd : Node) : Prop :=
  s.getMem (BitVec.ofNat 64 a) = nodeLo0 nd ∧ s.getMem (BitVec.ofNat 64 (a + 8)) = nodeLo1 nd ∧
    s.getMem (BitVec.ofNat 64 (a + 16)) = BitVec.ofNat 64 (nodeHiBit nd)

theorem ndA_iff (s : MachineState) (a : Nat) (nd : Node) : NodeAt s (BitVec.ofNat 64 a) nd ↔ NdA s a nd := by
  unfold NodeAt NdA
  rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add, bv_ofNat_add]

/-! ### What the whole run needs, and the frame -/

structure Env (s0 : MachineState) (gd : GoodDigest) (p : ParsedSig) (authTop : Nat) : Prop where
  enc : Encodable p
  ro : RodataAt s0
  sig : SigInMem s0 p
  dig : DigMem s0 gd
  slots : SlotsInMem s0 gd.pos p
  top : TopSlot s0 authTop
  topOk : authTop * 2 ^ mBit 3 1 < MERKLE_RADIX
  dp : ∀ l < 4, DpInMem s0 (dpA l) (htW l) (htV l)
  sp8 : (s0.getReg .x2).toNat % 8 = 0
  spLo : 0x200000 + 208 ≤ (s0.getReg .x2).toNat
  spHi : (s0.getReg .x2).toNat + 144 ≤ RO_R0

abbrev rng (s0 : MachineState) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), ((s0.getReg .x2).toNat, (s0.getReg .x2).toNat + 144), stk s0 208]
abbrev Fr (s0 s : MachineState) : Prop := MemEqOutside (rng s0) s0 s

/-- Addresses that the whole run leaves alone. -/
def Saf (n : Nat) : Prop := (0x1060 ≤ n ∧ n < 0x1260) ∨ (0x1310 ≤ n ∧ n < 0x1360) ∨ (0x1380 ≤ n ∧ n < 0x1600) ∨ (0x1780 ≤ n ∧ n < 0x3600) ∨ (0x38d0 ≤ n ∧ n < 0x200000) ∨
  (0xfffa70 ≤ n ∧ n < 0x1000000)

/-- Stack pointer inside the routine (reused from `bgs_verify`). -/
def spn (s0 : MachineState) : Nat := (s0.getReg .x2).toNat

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

theorem Env.spn_spec (E : Env s0 gd p authTop) : spn s0 % 8 = 0 ∧ 0x2000d0 ≤ spn s0 ∧ spn s0 + 144 ≤ 0xfffa70 ∧ (s0.getReg .x2).toNat = spn s0 := by
  have h1 := E.sp8; have h2 := E.spLo; have h3 := E.spHi
  unfold spn; simp only [RO_R0] at h3; omega

theorem Env.get (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) (n : Nat) (hn : Saf n) :
    s.getMem (BitVec.ofNat 64 n) = s0.getMem (BitVec.ofNat 64 n) := by
  obtain ⟨h1, h2, h3, h4⟩ := E.spn_spec
  apply h
  intro r hr
  have hlt : n < 2 ^ 64 := by unfold Saf at hn; omega
  rw [bv_ofNat_toNat_of_lt hlt]
  unfold Saf at hn
  simp only [rng, stk, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [h4] <;> omega

theorem Env.node (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) (n : Nat) (nd : Node) (hn : NodeAt s0 (BitVec.ofNat 64 n) nd)
    (h0 : Saf n) (h1 : Saf (n + 8)) (h2 : Saf (n + 16)) : NdA s n nd := by
  obtain ⟨a, b, c⟩ := (ndA_iff _ _ _).1 hn
  exact ⟨(E.get h _ h0).trans a, (E.get h _ h1).trans b, (E.get h _ h2).trans c⟩

/-- Field `i` of the metadata row of layer `l`. -/
theorem Env.row (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) {l : Nat} (hl : l < 4) (i : Nat) (hi : i < 16) :
    s.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l + 8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := by
  rw [E.get h _ (by unfold Saf; omega), ← bv_ofNat_add]
  exact (E.ro.meta hl).get hl hi

/-- Memory changes inside one run. -/
theorem Fr.step {s t : MachineState} {rs : List (Nat × Nat)} (h : Fr s0 s) (hm : MemEqOutside rs s t) (hs : ∀ r ∈ rs, ∃ q ∈ rng s0, q.1 ≤ r.1 ∧ r.2 ≤ q.2) :
    Fr s0 t := fun a ha => (hm a fun r hr => by
      obtain ⟨q, hq, h1, h2⟩ := hs r hr
      have := ha q hq; omega).trans (h a ha)

/-! ### Registers that a layer keeps -/

structure LR (s0 : MachineState) (l tree lf : Nat) (t : MachineState) : Prop where
  x2 : t.getReg .x2 = BitVec.ofNat 64 (spn s0)
  x3 : t.getReg .x3 = 0x1000#64
  x8 : t.getReg .x8 = BitVec.ofNat 64 l
  x9 : t.getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128 * l)
  x18 : t.getReg .x18 = BitVec.ofNat 64 tree
  x19 : t.getReg .x19 = BitVec.ofNat 64 lf

theorem LR.keep {l tree lf : Nat} {s t : MachineState} {c : List Reg} (h : LR s0 l tree lf s) (hr : RegsPreserved c s t)
    (hc : ([.x2, .x3, .x8, .x9, .x18, .x19] : List Reg).all (fun r => !c.contains r) = true) : LR s0 l tree lf t := by
  have k : ∀ r ∈ ([.x2, .x3, .x8, .x9, .x18, .x19] : List Reg), t.getReg r = s.getReg r := fun r hm => hr r fun hcc => by
    have := List.all_eq_true.mp hc r hm
    simp at this; exact this hcc
  exact ⟨(k _ (by decide)).trans h.x2, (k _ (by decide)).trans h.x3, (k _ (by decide)).trans h.x8, (k _ (by decide)).trans h.x9, (k _ (by decide)).trans h.x18,
    (k _ (by decide)).trans h.x19⟩

theorem nrKeep {a b d : Reg} {nd : Node} {s t : MachineState} {c : List Reg} (h : NodeRegs s a b d nd) (hr : RegsPreserved c s t)
    (hc : ([a, b, d] : List Reg).all (fun r => !c.contains r) = true) : NodeRegs t a b d nd := by
  have k : ∀ r ∈ ([a, b, d] : List Reg), t.getReg r = s.getReg r := fun r hm => hr r fun hcc => by
    have := List.all_eq_true.mp hc r hm
    simp at this; exact this hcc
  exact ⟨(k _ (by simp)).trans h.1, (k _ (by simp)).trans h.2.1, (k _ (by simp)).trans h.2.2⟩

/-- Address of a field of the metadata row, as the code computes it. -/
theorem row_add (l i : Nat) : BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0xfffa70 + 128 * l + i) := bv_ofNat_add _ _

theorem and_one (n : Nat) : BitVec.ofNat 64 n &&& 1#64 = BitVec.ofNat 64 (n % 2) := by
  have h := bv_and_mask_eq (BitVec.ofNat 64 n) 1 (by decide)
  rw [show BitVec.ofNat 64 (2 ^ 1 - 1) = 1#64 from rfl] at h
  rw [h, BitVec.toNat_ofNat]
  congr 1
  omega

end ShrincsGolfCandidate.S2769.Machine.HtVer
