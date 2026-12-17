import ShrincsGolfCandidate.Match.Machine.Iface
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.Slot
import ShrincsGolfCandidate.Match.Machine.TreeLeafPos
import ShrincsGolfCandidate.Match.Machine.LeafMathSpecs
import ShrincsGolfCandidate.Match.Machine.Hash
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.Machine.FoldSpec
import ShrincsGolfCandidate.Match.Machine.TreeLeafFrame

section E1HtVerBase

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

def sl (i n : Nat) : List (BitVec 32) := (CODE_ht_verify.drop i).take n
/-- Address of instruction `i`. -/
abbrev pcv (i : Nat) : Word := BitVec.ofNat 64 (0x2044 + 4 * i)

theorem code_sl (i n : Nat) (h : i + n ≤ 244) : CodeAt verifyImage (pcv i) (sl i n) := by
  have h1 := CodeAt.sub codeAt_VF_ht_verify i n (by have : CODE_ht_verify.length = 244 := by decide +kernel
                                                    omega)
  rwa [show VF_PC_ht_verify = BitVec.ofNat 64 0x2044 from rfl, bv_ofNat_add] at h1

/-- One straight piece of `ht_verify`. -/
theorem stp {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (sl i n) (pcv i) 60 = some r) (h : i + n ≤ 244) (s : MachineState)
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
  topOk : authTop * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX
  dp : ∀ l < 4, DpInMem s0 (dpA l) (htW l) (htV l)
  sp8 : (s0.getReg .x2).toNat % 8 = 0
  spLo : 0x200000 + 208 ≤ (s0.getReg .x2).toNat
  spHi : (s0.getReg .x2).toNat ≤ RODATA_LO

abbrev rng (s0 : MachineState) : List (Nat × Nat) := [(0x1000, 0x1060), (0x1260, 0x1310), (0x1360, 0x1380), (0x1600, 0x1780), (0x3600, 0x38d0), stk s0 208]
abbrev Fr (s0 s : MachineState) : Prop := MemEqOutside (rng s0) s0 s

/-- Addresses that the whole run leaves alone. -/
def Saf (n : Nat) : Prop := n < 48 ∨ (0x1060 ≤ n ∧ n < 0x1260) ∨ (0x1310 ≤ n ∧ n < 0x1360) ∨ (0x1380 ≤ n ∧ n < 0x1600) ∨ (0x1780 ≤ n ∧ n < 0x3600) ∨
  (0x38d0 ≤ n ∧ n < 0x200000) ∨ (0xfffa70 ≤ n ∧ n < 0x1000000)

/-- Stack pointer inside the routine. -/
def spn (s0 : MachineState) : Nat := (s0.getReg .x2).toNat - 160

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

theorem Env.spn_spec (E : Env s0 gd p authTop) : spn s0 % 8 = 0 ∧ 0x200030 ≤ spn s0 ∧ spn s0 + 160 ≤ 0xfffa70 ∧ (s0.getReg .x2).toNat = spn s0 + 160 := by
  have h1 := E.sp8; have h2 := E.spLo; have h3 := E.spHi
  unfold spn; simp only [RODATA_LO] at h3; omega

theorem Env.get (E : Env s0 gd p authTop) {s : MachineState} (h : Fr s0 s) (n : Nat) (hn : Saf n) :
    s.getMem (BitVec.ofNat 64 n) = s0.getMem (BitVec.ofNat 64 n) := by
  obtain ⟨h1, h2, h3, h4⟩ := E.spn_spec
  apply h
  intro r hr
  have hlt : n < 2 ^ 64 := by unfold Saf at hn; omega
  rw [bv_ofNat_toNat_of_lt hlt]
  unfold Saf at hn
  simp only [rng, stk, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [h4] <;> omega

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
  x8 : t.getReg .x8 = BitVec.ofNat 64 l
  x9 : t.getReg .x9 = BitVec.ofNat 64 (0xfffa70 + 128 * l)
  x18 : t.getReg .x18 = BitVec.ofNat 64 tree
  x19 : t.getReg .x19 = BitVec.ofNat 64 lf

theorem LR.keep {l tree lf : Nat} {s t : MachineState} {c : List Reg} (h : LR s0 l tree lf s) (hr : RegsPreserved c s t)
    (hc : ([.x2, .x8, .x9, .x18, .x19] : List Reg).all (fun r => !c.contains r) = true) : LR s0 l tree lf t := by
  have k : ∀ r ∈ ([.x2, .x8, .x9, .x18, .x19] : List Reg), t.getReg r = s.getReg r := fun r hm => hr r fun hcc => by
    have := List.all_eq_true.mp hc r hm
    simp at this; exact this hcc
  exact ⟨(k _ (by decide)).trans h.x2, (k _ (by decide)).trans h.x8, (k _ (by decide)).trans h.x9, (k _ (by decide)).trans h.x18,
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

end E1HtVerBase

section E1HtVerChains

/-!
# `ht_verify`: the chains of one layer

Every chain is a call of `run_fold`: an ordinary chain below `foldA l`, an absorbing one from there on (`chI`). `runF` joins `RunFoldLow` and `RunFoldHigh`. The buffer keeps the ends so far; the
place of end 15 is zero until chain 15 has ended, as `EndsIn` needs it for layers 1 and 3.
-/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

/-! ### Hash calls -/

theorem ecall_fetch (i : Nat) (hi : i < 244) (hw : CODE_ht_verify[i]? = some 0x00000073#32) (s : MachineState) (hpc : s.pc = pcv i) :
    fetch verifyImage s = some (.base .ECALL) := by
  rw [CodeAt.fetch_at codeAt_VF_ht_verify i 0x00000073#32 hw s (by rw [hpc, show VF_PC_ht_verify = BitVec.ofNat 64 0x2044 from rfl, bv_ofNat_add]), decode_ecall]

/-- A hash call of `ht_verify` with its answer at `ADDR_HOUT`. -/
theorem hash_step {s : MachineState} (i src b : Nat) (q : Query) (hi : i < 244) (hw : CODE_ht_verify[i]? = some 0x00000073#32) (hpc : s.pc = pcv i)
    (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = BitVec.ofNat 64 src) (h11 : s.getReg .x11 = BitVec.ofNat 64 (64 * b)) (h12 : s.getReg .x12 = ADDR_HOUT)
    (hb : 1 ≤ b) (h8 : src % 8 = 0) (hr : src + 64 * b ≤ 0x1000000) (hq : hashInput s = q) (hqb : q.blocks = b) :
    SimRun verifyImage s (hQuery q) 1 (fun t a c => t.pc = pcv (i + 1) ∧ HoutAt t a ∧ (∀ r, t.getReg r = s.getReg r) ∧ MemEqOutside [(0x1000, 0x1060)] s t ∧
      Cost c 0 b) := by
  have hv := hashArgumentsValid_of s (BitVec.ofNat 64 src) ADDR_HOUT b h10 h11 h12 hb (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hr) (by decide) (by decide)
  refine (SimRun.of_hash (ecall_fetch i hi hw s hpc) h5 hv hq).conseq le_rfl ?_
  rintro t a c ⟨rfl, rfl⟩ _
  have hw4 := writeHash_getMem_words s a
  rw [h12] at hw4
  refine ⟨?_, fun j hj => ?_, fun r => writeHash_getReg _ _ _, fun x hx => ?_, ?_⟩
  · rw [writeHash_pc, hpc]
    exact (bv_ofNat_add _ 4).trans (congrArg _ (by omega))
  · interval_cases j
    · simpa using hw4.1
    · exact hw4.2.1
    · exact hw4.2.2.1
    · exact hw4.2.2.2
  · have h0 := hx (0x1000, 0x1060) (by simp)
    apply writeHash_getMem_ne <;> rw [h12] <;> rintro rfl <;> revert h0 <;> decide
  · simp only [Cost, hqb, le_refl, and_true, Nat.add_zero]

/-! ### Chain ends in the buffer -/

/-- Chain ends so far. The place of end 19 is zero until it is written. -/
structure EndsAt (s : MachineState) (es : List Node) : Prop where
  mem : ∀ i < es.length, s.getMem (BitVec.ofNat 64 (0x1610 + 16 * i)) = nodeLo0 (es.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (0x1618 + 16 * i)) = nodeLo1 (es.getD i 0)
  z : es.length ≤ 19 → s.getMem (BitVec.ofNat 64 0x1740) = 0#64 ∧ s.getMem (BitVec.ofNat 64 0x1748) = 0#64

theorem foldA_eq : ∀ l < 4, foldA l + 3 = htL l ∧ (foldA l = 18 ∧ foldM l = 9 ∨ foldA l = 19 ∧ foldM l = 10) := by decide

theorem EndsAt.input {s : MachineState} {l : Nat} {es : List Node} (h : EndsAt s es) (hl : l < 4) (he : es.length = foldA l) (h24 : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf es)) : EndsIn s l es where
  mem i hi := by
    by_cases hi' : i < es.length
    · exact h.mem i hi'
    · obtain ⟨-, h1 | h1⟩ := foldA_eq l hl
      · omega
      · obtain rfl : i = 19 := by omega
        rw [List.getD_eq_default _ _ (by omega)]
        exact h.z (by omega)
  hi := h24

/-! ### One chain -/

shrincs_block b109 := symRun { noAlias := true } (sl 109 18) (pcv 109) 60
shrincs_block b127 := symRun { noAlias := true } (sl 127 10) (pcv 127) 60

abbrev chClob : List Reg := [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x24, .x25, .x28, .x29, .x30, .x31]
abbrev chRng : List (Nat × Nat) := [(0x1000, 0x1060), (0x1600, 0x1780), (0x3600, 0x38d0)]

/-- Loop state before chain `c`. -/
structure ChI (s0 : MachineState) (l tree lf : Nat) (ds : List Nat) (c : Nat) (es : List Node) (s : MachineState) : Prop where
  fr : Fr s0 s
  lr : LR s0 l tree lf s
  digs : WDigs s ds (htL l)
  ends : EndsAt s es
  x20 : s.getReg .x20 = BitVec.ofNat 64 (htL l)
  x21 : s.getReg .x21 = BitVec.ofNat 64 (htW l - 1)
  x23 : s.getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l + c))
  x24 : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf es)
  x25 : s.getReg .x25 = BitVec.ofNat 64 c
  pair : foldA l < c → PairBlk s l tree (es.take (foldA l))

/-- Chain `c` after the ends `es`. -/
def chI (l tree lf : Nat) (es : List Node) (c st n : Nat) (x : Node) : OracleComp HashSpec Node :=
  if c < foldA l then htChainM l tree lf c st n x else foldChainM l tree lf c (es.take (foldA l)) st n x

/-- Own cycles of `run_fold` besides 25 for each step. -/
def fC (l c : Nat) : Nat := if c < foldA l then 32 else foldC l c

/-- The three routines of `ht_verify` that FoldSpec states. -/
structure FoldV : Prop where
  low : RunFoldLow verifyImage VF_PC_run_fold
  high : RunFoldHigh verifyImage VF_PC_run_fold
  buf : FoldBuf verifyImage VF_PC_fold_buf
  ok : FoldOk verifyImage VF_PC_fold_ok

/-- **`run_fold`** at any chain. -/
theorem runF (X : FoldV) {s : MachineState} {l tree lf c st n : Nat} {x : Node} {es : List Node} (hpc : s.pc = VF_PC_run_fold) (hl : l < 4) (hc : c < htL l) (hes : es.length = c) (hn : st + n = htW l - 1)
    (A : ChainArgs s l tree lf c st n x) (hE : EndsAt s es) (h24 : s.getReg .x24 = BitVec.ofNat 64 (hiMaskOf es)) (hP : foldA l < c → PairBlk s l tree (es.take (foldA l))) :
    SimRun verifyImage s (chI l tree lf es c st n x) (fC l c + 23 * n) fun t y k =>
      NodeRegs t .x10 .x11 .x12 y ∧ (foldA l ≤ c → PairBlk t l tree (es.take (foldA l))) ∧ Ret s t leafClob [(0x1000, 0x1060), (0x3600, 0x38d0)] ∧ Cost k (fC l c + 25 * n) n := by
  have hW : htW l ≤ 54 := (by decide : ∀ l < 4, htW l ≤ 54) l hl
  unfold chI fC
  by_cases h : c < foldA l
  · rw [if_pos h, if_pos h]
    refine (X.low s l tree lf c st n x hpc hl h (by omega) A).conseq (by omega) ?_
    rintro t y k ⟨h1, ⟨h2, h3, h4⟩, h5⟩ _
    exact ⟨h1, fun h' => absurd h' (by omega), ⟨h2, h3, fun a ha => h4 a fun r hr => ha r (by simp at hr; simp [hr])⟩, costMono h5 (by omega) le_rfl⟩
  · rw [if_neg h, if_neg h]
    refine (X.high s l tree lf c st n x (es.take (foldA l)) hpc hl (by omega) hc (by omega) (by rw [List.length_take]; omega) A ?_).conseq le_rfl ?_
    · split_ifs with e
      · rw [List.take_of_length_le (by omega)]; exact hE.input hl (by omega) h24
      · exact hP (by omega)
    · rintro t y k ⟨h1, h2, h3, h4⟩ _
      exact ⟨h1, fun _ => h2, h3, h4⟩

theorem htL_le : ∀ l < 4, htL l ≤ 22 ∧ 1 ≤ htL l ∧ htW l ≤ 54 ∧ 1 ≤ htW l ∧ 1 + htChainOff l + htL l ≤ 133 ∧ htN l ≤ 992 ∧ htV l ≤ 440 := by decide

theorem chain_one (V : Env s0 gd p authTop) (X : FoldV) {s : MachineState} {l tree lf c : Nat} {ds : List Nat} {es : List Node} (hl : l < 4) (hlf : lf < 1024) (hc : c < htL l)
    (hes : es.length = c) (hd : ds.getD c 0 < htW l) (hI : ChI s0 l tree lf ds c es s) (hpc : s.pc = pcv 109) :
    SimRun verifyImage s (chI l tree lf es c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (p.chainLike (1 + htChainOff l + c))) (28 + fC l c + 25 * ds.getD c 0)
      (fun t e k => t.pc = (if c + 1 < htL l then pcv 109 else pcv 137) ∧ ChI s0 l tree lf ds (c + 1) (es ++ [e]) t ∧ RegsPreserved chClob s t ∧
        MemEqOutside chRng s t ∧ Cost k (28 + fC l c + 25 * ds.getD c 0) (ds.getD c 0)) := by
  obtain ⟨hL, _, hW, _, hO, _, _⟩ := htL_le l hl
  -- arguments
  have e8 : BitVec.ofNat 64 (slotA (1 + htChainOff l + c)) + 8#64 = BitVec.ofNat 64 (slotA (1 + htChainOff l + c) + 8) := bv_ofNat_add _ _
  have e16 : BitVec.ofNat 64 (slotA (1 + htChainOff l + c)) + 16#64 = BitVec.ofNat 64 (slotA (1 + htChainOff l + c) + 16) := bv_ofNat_add _ _
  have e32 : BitVec.ofNat 64 (slotA (1 + htChainOff l + c)) + 32#64 = BitVec.ofNat 64 (slotA (1 + htChainOff l + (c + 1))) :=
    (bv_ofNat_add _ _).trans (congrArg _ (by unfold slotA; omega))
  have v0 := ofNat_valid (a := slotA (1 + htChainOff l + c)) (by unfold slotA; omega) (by unfold slotA; omega)
  have v8 := ofNat_valid (a := slotA (1 + htChainOff l + c) + 8) (by unfold slotA; omega) (by unfold slotA; omega)
  have v16 := ofNat_valid (a := slotA (1 + htChainOff l + c) + 16) (by unfold slotA; omega) (by unfold slotA; omega)
  obtain ⟨g0, g8, g16⟩ := V.node hI.fr (slotA (1 + htChainOff l + c)) _ (V.sig.chains (1 + htChainOff l + c) (by omega)) (by unfold Saf slotA; omega)
    (by unfold Saf slotA; omega) (by unfold Saf slotA; omega)
  have ed : BitVec.ofNat 64 c <<< 3 + 4704#64 = BitVec.ofNat 64 (0x1260 + 8 * c) := by
    rw [bv_shl_ofNat_eq c 3 (by decide) (by omega)]; exact (bv_ofNat_add _ _).trans (congrArg _ (by omega))
  have vd := ofNat_valid (a := 0x1260 + 8 * c) (by omega) (by omega)
  have gd' : s.getMem (BitVec.ofNat 64 (0x1260 + 8 * c)) = BitVec.ofNat 64 (ds.getD c 0) := by
    rw [← bv_ofNat_add]; exact hI.digs c hc
  have s3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have s1 := stp b109 (by decide) s hpc (by
    simp [Result.obligs, b109.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hI.x23, hI.x25, s3, e8, e16, ed, v0, v8, v16, vd])
  have r1 : RegsPreserved chClob s (b109.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b109.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u10 : NodeRegs (b109.res.toState s) .x10 .x11 .x12 (p.chainLike (1 + htChainOff l + c)) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Result.toState, SymState.toState_getReg, b109.res, RegFile.get, E.eval, BinOp.eval, hI.x23, e8, e16, g0, g8, g16]
  have u13 : (b109.res.toState s).getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0 := by
    rw [← packHdr0_fHt l lf c (by omega) (by omega) (by omega)]
    simp only [Result.toState, SymState.toState_getReg, b109.res, RegFile.get, E.eval, BinOp.eval, hI.lr.x8, hI.lr.x19, hI.x25]
    rfl
  have u14 : (b109.res.toState s).getReg .x14 = BitVec.ofNat 64 tree := hI.lr.x18
  have u16 : (b109.res.toState s).getReg .x16 = BitVec.ofNat 64 (ds.getD c 0) := by
    simp only [Result.toState, SymState.toState_getReg, b109.res, RegFile.get, E.eval, BinOp.eval, hI.x25, s3, ed, gd']
  have u15 : (b109.res.toState s).getReg .x15 = BitVec.ofNat 64 (htW l - 1 - ds.getD c 0) := by
    simp only [Result.toState, SymState.toState_getReg, b109.res, RegFile.get, E.eval, BinOp.eval, hI.x25, s3, ed, gd', hI.x21]
    exact bv_ofNat_sub (by omega) (by omega)
  have u23 : (b109.res.toState s).getReg .x23 = BitVec.ofNat 64 (slotA (1 + htChainOff l + (c + 1))) := by
    simp only [Result.toState, SymState.toState_getReg, b109.res, RegFile.get, E.eval, BinOp.eval, hI.x23, e32]
  have u17 : (b109.res.toState s).getReg .x17 = 0#64 := rfl
  have u24 : (b109.res.toState s).getReg .x24 = BitVec.ofNat 64 (hiMaskOf es) := hI.x24
  have u25 : (b109.res.toState s).getReg .x25 = BitVec.ofNat 64 c := hI.x25
  have u1 : (b109.res.toState s).getReg .x1 = pcv 127 := rfl
  have up : (b109.res.toState s).pc = VF_PC_run_fold := rfl
  generalize b109.res.toState s = u at *
  have uE : EndsAt u es := ⟨fun i hi => by rw [m1, m1]; exact hI.ends.mem i hi, fun h => by rw [m1, m1]; exact hI.ends.z h⟩
  have uP : foldA l < c → PairBlk u l tree (es.take (foldA l)) := fun h q hq => by simpa only [m1] using hI.pair h q hq
  have hr := runF X up hl hc hes (by omega) ⟨u10, u13, u14, u15, u16, u17⟩ uE u24 uP
  refine (SimRun.then_exists_steps (k := 10) (simPre s1 hr (Q := fun t e k => t.pc = u.getReg .x1 &&& ~~~1#64 ∧ NodeRegs t .x10 .x11 .x12 e ∧
      RegsPreserved leafClob u t ∧ (MemEqOutside [(0x1000, 0x1060), (0x3600, 0x38d0)] u t ∧ (foldA l ≤ c → PairBlk t l tree (es.take (foldA l)))) ∧ Cost k (18 + (fC l c + 25 * ds.getD c 0)) (ds.getD c 0)) ?_) (Q := _) ?_).conseq
    (by change 18 + (fC l c + 23 * _) + 10 ≤ _; omega) (fun _ _ _ h _ => h)
  · rintro t e k ⟨h1, h2, ⟨h3, h4, h5⟩, h6⟩
    exact ⟨h3, h1, h4, ⟨h5, h2⟩, costMono (costAdd (costSteps _ _) h6) (by change 18 + _ ≤ _; omega) (by omega)⟩
  · rintro t e k ⟨tp, tn, tr, ⟨tm, tP⟩, tc⟩ _
    have t25 := (tr .x25 (by decide)).trans u25
    have t24 := (tr .x24 (by decide)).trans u24
    have t20 := ((tr .x20 (by decide)).trans (r1 .x20 (by decide))).trans hI.x20
    have s4 : (4#64 : Word).toNat % 64 = 4 := rfl
    have ew : BitVec.ofNat 64 c <<< 4 + 5648#64 = BitVec.ofNat 64 (0x1610 + 16 * c) := by
      rw [bv_shl_ofNat_eq c 4 (by decide) (by omega)]; exact (bv_ofNat_add _ _).trans (congrArg _ (by omega))
    have ew8 : BitVec.ofNat 64 c <<< 4 + 5656#64 = BitVec.ofNat 64 (0x1618 + 16 * c) := by
      rw [bv_shl_ofNat_eq c 4 (by decide) (by omega)]; exact (bv_ofNat_add _ _).trans (congrArg _ (by omega))
    have w0 := ofNat_valid (a := 0x1610 + 16 * c) (by omega) (by omega)
    have w8 := ofNat_valid (a := 0x1618 + 16 * c) (by omega) (by omega)
    have s2 := stp b127 (by decide) t (by rw [tp, u1]; decide) (by
      simp [Result.obligs, b127.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, t25, s4, ew, ew8, w0, w8])
    have r2 : RegsPreserved chClob t (b127.res.toState t) := SymState.regsPreserved rfl t _
    have m2 : ∀ a, (b127.res.toState t).getMem a = if a = BitVec.ofNat 64 (0x1618 + 16 * c) then nodeLo1 e else
        if a = BitVec.ofNat 64 (0x1610 + 16 * c) then nodeLo0 e else t.getMem a := fun a => by
      simp only [Result.toState, SymState.toState_getMem, b127.res, memEval, Addr.eval, E.eval, BinOp.eval, t25, s4, ew, ew8, tn.1, tn.2.1]
    have rAll : RegsPreserved chClob s (b127.res.toState t) := (r1.trans tr (fun _ h => h) (by decide)).trans r2 (fun _ h => h) (fun _ h => h)
    have mAll : MemEqOutside chRng s (b127.res.toState t) := fun a ha => by
      have h1 := ha (0x1600, 0x1780) (by simp)
      rw [m2, if_neg, if_neg, tm a (fun r hr => by simp at hr; rcases hr with rfl | rfl; exacts [ha _ (by simp), ha _ (by simp)]), m1]
      · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega
      · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h1; omega
    refine ⟨_, _, _, by decide, s2, ?_, ⟨hI.fr.step mAll (by simp), hI.lr.keep rAll (by decide), ?_, ?_, (rAll .x20 (by decide)).trans hI.x20,
      (rAll .x21 (by decide)).trans hI.x21, ?_, ?_, ?_, ?_⟩, rAll, mAll, costMono (costAdd tc (costSteps _ _)) (by change _ + 10 ≤ _; omega) (by omega)⟩
    · simp only [Result.toState, SymState.toState_pc, b127.res, E.eval, BinOp.eval, CmpOp.eval, t25, t20]
      rw [show BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) from bv_ofNat_add _ _, bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
      simp only [decide_eq_true_eq]
    · intro i hi
      have := hI.digs i hi
      rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add] at this ⊢
      rw [mAll _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl <;> simp only <;> omega), this]
    · have mn : ∀ n, 0x1600 ≤ n → n < 0x1780 → (b127.res.toState t).getMem (BitVec.ofNat 64 n) =
          if n = 0x1618 + 16 * c then nodeLo1 e else if n = 0x1610 + 16 * c then nodeLo0 e else s.getMem (BitVec.ofNat 64 n) := fun n h1 h2 => by
        rw [m2, tm _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl <;> simp only <;> omega), m1]
        by_cases q1 : n = 0x1618 + 16 * c
        · rw [if_pos q1, if_pos (congrArg _ q1)]
        by_cases q2 : n = 0x1610 + 16 * c
        · rw [if_neg q1, if_pos q2, if_neg (ofNat_ne (by omega) (by omega) q1), if_pos (congrArg _ q2)]
        · rw [if_neg q1, if_neg q2, if_neg (ofNat_ne (by omega) (by omega) q1), if_neg (ofNat_ne (by omega) (by omega) q2)]
      refine ⟨fun i hi => ?_, fun hi => ?_⟩ <;> rw [List.length_append, List.length_singleton, hes] at hi
      · rw [mn _ (by omega) (by omega), mn _ (by omega) (by omega)]
        rcases Nat.lt_or_ge i c with h | h
        · rw [List.getD_append _ _ _ _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact hI.ends.mem i (by omega)
        · obtain rfl : i = c := by omega
          have : (es ++ [e]).getD i 0 = e := by subst hes; simp
          rw [this, if_neg (by omega), if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl⟩
      · rw [mn _ (by omega) (by omega), mn _ (by omega) (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact hI.ends.z (by omega)
    · exact (tr .x23 (by decide)).trans u23
    · simp only [Result.toState, SymState.toState_getReg, b127.res, RegFile.get, E.eval, BinOp.eval, t25, t24, tn.2.2]
      rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ← hes]
      exact hiMaskOf_or_append es e (by omega)
    · simp only [Result.toState, SymState.toState_getReg, b127.res, RegFile.get, E.eval, BinOp.eval, t25]
      exact bv_ofNat_add _ _
    · intro h q hq
      have hM : foldM l ≤ 10 := by obtain ⟨-, h | h⟩ := foldA_eq l hl <;> omega
      rw [List.take_append_of_le_length (by omega)]
      have k : ∀ n, 0x3600 ≤ n → n < 0x38d0 → (b127.res.toState t).getMem (BitVec.ofNat 64 n) = t.getMem (BitVec.ofNat 64 n) := fun n h1 h2 => by
        rw [m2, if_neg (ofNat_ne (by omega) (by omega) (by omega)), if_neg (ofNat_ne (by omega) (by omega) (by omega))]
      have := tP (by omega) q hq
      unfold pairA at this ⊢
      rw [k _ (by omega) (by omega), k _ (by omega) (by omega), k _ (by omega) (by omega), k _ (by omega) (by omega), k _ (by omega) (by omega), k _ (by omega) (by omega)]
      exact this

theorem sum_drop (ds : List Nat) (c : Nat) (h : c < ds.length) : (ds.drop c).sum = ds.getD c 0 + (ds.drop (c + 1)).sum := by
  rw [List.drop_eq_getElem_cons h, List.sum_cons, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Own cycles of the chains `c` to `c + n - 1` besides the steps, and their steps. -/
def fixC (l : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, c => 28 + fC l c + fixC l n (c + 1)
def stC (ds : List Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, c => ds.getD c 0 + stC ds n (c + 1)

theorem fixC_le : ∀ l < 4, fixC l (foldA l) 0 + fixC l 3 (foldA l) ≤ 1544 := by decide
theorem stC_drop (ds : List Nat) : ∀ n c, c + n ≤ ds.length → stC ds n c + (ds.drop (c + n)).sum = (ds.drop c).sum
  | 0, c, _ => by simp [stC]
  | n + 1, c, h => by
    have := stC_drop ds n (c + 1) (by omega)
    rw [stC, sum_drop ds c (by omega), ← this, show c + 1 + n = c + (n + 1) by omega]; omega

/-- `n` chains from `c` on. `F c'` is chain `c'` after the ends so far. -/
theorem chain_loop (V : Env s0 gd p authTop) (X : FoldV) {l tree lf : Nat} {ds : List Nat} (hl : l < 4) (hlf : lf < 1024) (hd : ∀ c < htL l, ds.getD c 0 < htW l) (F : Nat → OracleComp HashSpec Node) :
    ∀ (n c : Nat) (es : List Node) (s : MachineState), c + n ≤ htL l → es.length = c → ChI s0 l tree lf ds c es s → s.pc = (if c < htL l then pcv 109 else pcv 137) →
    (∀ c' r, c ≤ c' → c' < c + n → r.length = c' - c → F c' = chI l tree lf (es ++ r) c' (htW l - 1 - ds.getD c' 0) (ds.getD c' 0) (p.chainLike (1 + htChainOff l + c'))) →
    SimRun verifyImage s (seqM F n c) (fixC l n c + 25 * stC ds n c) (fun t r k => t.pc = (if c + n < htL l then pcv 109 else pcv 137) ∧ r.length = n ∧ ChI s0 l tree lf ds (c + n) (es ++ r) t ∧
      RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost k (fixC l n c + 25 * stC ds n c) (stC ds n c)) := by
  intro n
  induction n with
  | zero =>
    intro c es s _ _ hI hpc _
    exact (simPure _ (Steps.refl s) ⟨hpc, rfl, by rw [List.append_nil]; exact hI, fun _ _ => rfl, fun _ _ => rfl, costMono (costSteps 0 0) (Nat.zero_le _) le_rfl⟩).conseq (Nat.zero_le _) (fun _ _ _ h _ => h)
  | succ n ih =>
    intro c es s hn hes hI hpc hF
    rw [if_pos (by omega)] at hpc
    rw [seqM, hF c [] le_rfl (by omega) (by simp), List.append_nil]
    refine (SimRun.bind_flat (chain_one V X hl hlf (by omega) hes (hd c (by omega)) hI hpc) (m₂ := fixC l n (c + 1) + 25 * stC ds n (c + 1)) (fun t e k ht _ => ?_)).conseq
      (by rw [fixC, stC]; omega) (fun _ _ _ h _ => h)
    obtain ⟨q1, q2, q3, q4, q5⟩ := ht
    refine (SimRun.bind_flat (ih (c + 1) (es ++ [e]) t (by omega) (by simp [hes]) q2 q1 fun c' r h1 h2 h3 => ?_) (m₂ := 0) (fun u r k' hu _ => simPure _ (Steps.refl u) ?_)).conseq (by omega)
      (fun _ _ _ h _ => h)
    · rw [List.append_assoc]; exact hF c' ([e] ++ r) (by omega) (by omega) (by simp; omega)
    · obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hu
      rw [List.append_assoc] at w3
      rw [show c + 1 + n = c + (n + 1) by omega] at w1 w3
      exact ⟨w1, by simp [w2], w3, q3.trans w4 (fun _ h => h) (fun _ h => h), q4.trans w5, costMono (costAdd q5 (costAdd w6 (costSteps 0 0))) (by rw [fixC, stC]; omega) (by rw [stC]; omega)⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer

end E1HtVerChains

/-! # `ht_verify`: from the digits to the leaf node

`fold_ok` rejects a word before any chain. One block holds the three absorbing ends and the leaf nonce. -/

namespace ShrincsGolfCandidate.S2769.Machine.HtVer

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2769.Fold (foldA foldM FoldOK)
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

variable {s0 : MachineState} {gd : GoodDigest} {p : ParsedSig} {authTop : Nat}

shrincs_block b96 := symRun { noAlias := true } (sl 96 2) (pcv 96) 60
shrincs_block b98 := symRun { noAlias := true } (sl 98 1) (pcv 98) 60
shrincs_block b99 := symRun { noAlias := true } (sl 99 10) (pcv 99) 60
shrincs_block b137 := symRun { noAlias := true } (sl 137 2) (pcv 137) 60
shrincs_block b139 := symRun { noAlias := true } (sl 139 8) (pcv 139) 60
shrincs_block tipStep := symRun { noAlias := true } (CODE_nonce_merge.take 8) VF_PC_nonce_merge 60
shrincs_block b147 := symRun { noAlias := true } (sl 147 5) (pcv 147) 60

theorem leaf_hdr (l lf m n : Nat) (hm : m < 8) (hn : n < 128) :
    packHdr0 0 KIND_WOTS_LEAF l lf 0 0 m ||| (BitVec.ofNat 64 n <<< 33) =
      packHdr0 0 KIND_WOTS_LEAF l lf 0 n m := by
  have hi (x : Nat) : packHdr0 0 KIND_WOTS_LEAF l lf 0 x m =
      packHdr0 0 KIND_WOTS_LEAF l lf 0 x 0 ||| (BitVec.ofNat 64 m <<< 40) := by
    unfold packHdr0
    rw [bv_or_shift_eq_add (k := 40) (by omega) (by decide) (by omega)]
    exact congrArg _ (by omega)
  rw [hi, hi n, BitVec.or_assoc, BitVec.or_comm (BitVec.ofNat 64 m <<< 40), ← BitVec.or_assoc, hdr_nonce _ _ _ _ _ hn]

set_option maxHeartbeats 800000 in
theorem tip_store (V : Env s0 gd p authTop) {s : MachineState} {l tree lf A m : Nat}
    (hl : l < 4) (hf : lf < 1024) (hm : m < 8) (pc : s.pc = pcv 139) (hr : LR s0 l tree lf s)
    (fr : Fr s0 s) (hv : accessValid (BitVec.ofNat 64 A) 8 = true)
    (x10 : s.getReg .x10 = BitVec.ofNat 64 A) (x24 : s.getReg .x24 = BitVec.ofNat 64 m) :
    ∃ t, Steps verifyImage s 16 16 t ∧ t.pc = pcv 147 ∧ RegsPreserved [.x5,.x6,.x7] s t ∧
      (∀ a, a ≠ BitVec.ofNat 64 A → t.getMem a = s.getMem a) ∧
      t.getMem (BitVec.ofNat 64 A) = packHdr0 0 KIND_WOTS_LEAF l lf 0 (p.non l) m := by
  have hn : p.non l < 128 := by
    unfold ParsedSig.non; rw [dif_pos (by omega)]
    exact (V.enc.2.1 ⟨l, by omega⟩).trans (mNonce_lt l hl)
  have st := stp b139 (by decide) s pc (by simp [Result.obligs, b139.res, Oblig.all])
  set v := b139.res.toState s with he
  have vp : v.pc = VF_PC_nonce_merge := rfl
  have vr : RegsPreserved [.x5,.x6,.x7] s v := SymState.regsPreserved rfl s _
  have vm : ∀ a, v.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have v6 : v.getReg .x6 = packHdr0 0 KIND_WOTS_LEAF l lf 0 0 m := by
    rw [← packHdr0_wotsLeaf l lf m (by omega) (by omega) (by omega)]
    simp only [he, Result.toState_getReg, b139.res, RegFile.get, E.eval, BinOp.eval, hr.x8, hr.x19, x24]; rfl
  have v8 := (vr _ (by decide)).trans hr.x8
  have v10 := (vr _ (by decide)).trans x10
  clear_value v
  have an : (BitVec.ofNat 64 l <<< 3) + 6688#64 = BitVec.ofNat 64 (0x1a20 + 8*l) := by interval_cases l <;> rfl
  have gn : v.getMem (BitVec.ofNat 64 (0x1a20 + 8*l)) = BitVec.ofNat 64 (p.non l) := by
    rw [vm, V.get fr _ (by unfold Saf; omega), ← V.sig.nonce l (by omega)]
    exact congrArg _ (by interval_cases l <;> rfl)
  have vc : CodeAt verifyImage VF_PC_nonce_merge (CODE_nonce_merge.take 8) := by
    exact CodeAt.sub codeAt_VF_nonce_merge 0 8 (by decide)
  have st2 := symRun_sound tipStep vc v vp (by
    simp only [Result.obligs, tipStep.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, v10, v8, BitVec.reduceToNat, Nat.reduceMod, BitVec.add_zero, an, and_true]
    exact ⟨hv, ofNat_valid (by omega) (by omega)⟩)
  refine ⟨_,st.trans st2,rfl,vr.trans (SymState.regsPreserved rfl v _) (fun _ h => h) (fun _ h => h),?_,?_⟩
  · intro a ha
    simp [Result.toState, SymState.toState_getMem, tipStep.res, memEval, Addr.eval, E.eval, BinOp.eval, v10, ha, vm]
  · simp only [Result.toState, SymState.toState_getMem, tipStep.res, memEval, Addr.eval, E.eval, BinOp.eval, v10, v6, v8, BitVec.reduceToNat, Nat.reduceMod, BitVec.add_zero, an, gn, if_true]
    exact leaf_hdr _ _ _ _ hm hn

shrincs_block b153 := symRun { noAlias := true } (sl 153 1) (pcv 153) 60

abbrev lfClob : List Reg := .x20 :: .x21 :: chClob

/-- `fold_ok`, then the place of end 15 and the start of the loop. -/
theorem chains_init (V : Env s0 gd p authTop) (X : FoldV) {s : MachineState} {l tree lf : Nat} {ds : List Nat} (hl : l < 4) (hF : Fr s0 s) (hR : LR s0 l tree lf s)
    (hD : WDigs s ds (htL l)) (hds : ∀ c < htL l, ds.getD c 0 < htW l) (hpc : s.pc = pcv 96) :
    ∃ t k, k ≤ 50 ∧ Steps verifyImage s k k t ∧ RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ if FoldOK l ds then t.pc = pcv 109 ∧ ChI s0 l tree lf ds 0 [] t else t.pc = pcv 240 := by
  have hid : ∀ r ∈ lfClob, r ∈ lfClob := fun _ h => h
  obtain ⟨hL, _, hW, hW1, hO, _, _⟩ := htL_le l hl
  have hrow : ∀ {v : MachineState}, Fr s0 v → ∀ i < 16, v.getMem (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun hv i hi => by
    rw [bv_ofNat_add]; exact V.row hv hl i hi
  have hval : ∀ i < 16, accessValid (BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 (8 * i)) 8 = true := fun i hi => by
    rw [bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
  have s1 := stp b96 (by decide) s hpc (by
    simp only [Result.obligs, b96.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hR.x9, and_true]; exact hval 3 (by decide))
  have r1 : RegsPreserved lfClob s (b96.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b96.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have x10 : (b96.res.toState s).getReg .x10 = BitVec.ofNat 64 (htL l) := by
    refine Eq.trans ?_ (hrow hF 3 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b96.res, RegFile.get, E.eval, BinOp.eval, hR.x9]
  have x1 : (b96.res.toState s).getReg .x1 = pcv 98 := rfl
  have p1 : (b96.res.toState s).pc = VF_PC_fold_ok := rfl
  obtain ⟨u, k, hk, s2, u10, up, ur, um⟩ := X.ok _ l ds p1 hl x10 (fun i hi => (m1 _).trans (hD i hi)) (fun c hc => by have := hds c hc; omega)
  rw [x1, show pcv 98 &&& ~~~1#64 = pcv 98 by decide] at up
  have ru : RegsPreserved lfClob s u := r1.trans ur hid (by decide)
  have mu : ∀ a, u.getMem a = s.getMem a := fun a => (um a).trans (m1 a)
  have s3 := stp b98 (by decide) u up (by simp [Result.obligs, b98.res, Oblig.all])
  have r3 : RegsPreserved lfClob u (b98.res.toState u) := SymState.regsPreserved rfl u _
  have m3 : ∀ a, (b98.res.toState u).getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have p3 : (b98.res.toState u).pc = if FoldOK l ds then pcv 99 else pcv 240 := by
    simp only [Result.toState, SymState.toState_pc, b98.res, E.eval, BinOp.eval, CmpOp.eval, u10]
    by_cases h : FoldOK l ds <;> simp [h]
  have c3 : b98.res.steps = 1 ∧ b98.res.cycles = 1 := ⟨rfl, rfl⟩
  have c1 : b96.res.steps = 2 ∧ b96.res.cycles = 2 := ⟨rfl, rfl⟩
  rw [c1.1, c1.2] at s1
  rw [c3.1, c3.2] at s3
  generalize b98.res.toState u = v at *
  have rv : RegsPreserved lfClob s v := ru.trans r3 hid hid
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (m3 a).trans (mu a)
  by_cases hok : FoldOK l ds
  swap
  · rw [if_neg hok] at p3
    exact ⟨v, 2 + k + 1, by omega, (s1.trans s2).trans s3, rv, fun a _ => mv a, by rw [if_neg hok]; exact p3⟩
  rw [if_pos hok] at p3
  have hFv : Fr s0 v := hF.step (rs := chRng) (fun a _ => mv a) (by simp)
  have v9 := (rv .x9 (by decide)).trans hR.x9
  have ne : ∀ d n, d < 128 → n < 0x10000 → BitVec.ofNat 64 (0xfffa70 + 128 * l) + BitVec.ofNat 64 d ≠ BitVec.ofNat 64 n := fun d n h1 h2 => by
    rw [bv_ofNat_add]; exact ofNat_ne (by omega) (by omega) (by omega)
  have s4 := stp b99 (by decide) v p3 (by
    simp only [Result.obligs, b99.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, v9, and_true]
    exact ⟨ne 112 _ (by decide) (by decide), ne 112 _ (by decide) (by decide), hval 14 (by decide), ne 32 _ (by decide) (by decide), ne 32 _ (by decide) (by decide), hval 4 (by decide),
      ne 24 _ (by decide) (by decide), ne 24 _ (by decide) (by decide), hval 3 (by decide)⟩)
  have m4 : ∀ a, (b99.res.toState v).getMem a = if a = 0x1748#64 then 0#64 else if a = 0x1740#64 then 0#64 else v.getMem a := fun a => by
    simp only [Result.toState, SymState.toState_getMem, b99.res, memEval, Addr.eval, E.eval, BinOp.eval]; rfl
  have rt : RegsPreserved lfClob s (b99.res.toState v) := rv.trans (SymState.regsPreserved (clob := lfClob) rfl v _) hid hid
  have mt : MemEqOutside chRng s (b99.res.toState v) := fun a ha => by
    have h := ha (0x1600, 0x1780) (by simp)
    rw [m4, if_neg (by rintro rfl; revert h; decide), if_neg (by rintro rfl; revert h; decide), mv]
  refine ⟨_, 2 + k + 1 + 10, by omega, ((s1.trans s2).trans s3).trans s4, rt, mt, ?_⟩
  rw [if_pos hok]
  refine ⟨rfl, ⟨hF.step mt (by simp), hR.keep rt (by decide), fun i hi => ?_, ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ => ⟨?_, ?_⟩⟩, ?_, ?_, ?_, rfl, rfl, fun h => absurd h (Nat.not_lt_zero _)⟩⟩
  · have := hD i hi
    rw [show ADDR_WOTS_DIGS = BitVec.ofNat 64 0x1260 from rfl, bv_ofNat_add] at this ⊢
    rw [mt _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega)]; rcases hr with rfl | rfl | rfl <;> simp only <;> omega), this]
  · rw [m4, if_neg (by decide), if_pos rfl]
  · rw [m4, if_pos rfl]
  · refine Eq.trans ?_ (hrow hFv 3 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b99.res, RegFile.get, E.eval, BinOp.eval, v9]
  · have h4 := hrow hFv 4 (by decide)
    simp only [Result.toState, SymState.toState_getReg, b99.res, RegFile.get, E.eval, BinOp.eval, v9]
    refine (congrArg (· + 18446744073709551615#64) (Eq.trans ?_ h4)).trans ?_
    · rfl
    interval_cases l <;> rfl
  · refine Eq.trans ?_ (hrow hFv 14 (by decide))
    simp only [Result.toState, SymState.toState_getReg, b99.res, RegFile.get, E.eval, BinOp.eval, v9]

/-! ### Leaf hash -/

theorem hiMaskOf_append (xs : List Node) (ys : List Node) : hiMaskOf (xs ++ ys) = hiMaskOf xs + 2 ^ xs.length * hiMaskOf ys := by
  induction ys using List.reverseRecOn with
  | nil => simp [hiMaskOf]
  | append_singleton ys y ih =>
    rw [← List.append_assoc, hiMaskOf_append_singleton, hiMaskOf_append_singleton, ih, List.length_append, pow_add]; ring

theorem leaf_input {s : MachineState} {l tree lf n a : Nat} {ts : List Node} (hlen : ts.length = 3) (ha : a < 0x10000) (h10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (h11 : s.getReg .x11 = 64#64) (h8 : a % 8 = 0) (w0 : s.getMem (BitVec.ofNat 64 a) = packHdr0 0 KIND_WOTS_LEAF l lf 0 n (hiMaskOf ts))
    (w1 : s.getMem (BitVec.ofNat 64 (a + 8)) = BitVec.ofNat 64 tree)
    (hE : ∀ i < 3, s.getMem (BitVec.ofNat 64 (a + 16 + 16 * i)) = nodeLo0 (ts.getD i 0) ∧ s.getMem (BitVec.ofNat 64 (a + 24 + 16 * i)) = nodeLo1 (ts.getD i 0)) : hashInput s = wireFoldLeaf l tree lf n ts := by
  unfold wireFoldLeaf wireCircuit
  apply hashInput_eq_mkQuery s (BitVec.ofNat 64 a) 1 (by decide) _ h10 h11 (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  intro j hj
  rw [bv_ofNat_add]
  rcases j with _ | _ | k
  · simpa [TAG_CIRCUIT] using w0
  · simpa using w1
  · simp only [show ¬(k + 2 = 0) by omega, show ¬(k + 2 = 1) by omega, ↓reduceIte, show k + 2 - 2 = k by omega]
    obtain ⟨x, y⟩ := hE (k / 2) (by omega)
    have hk : k / 2 < ts.length := by omega
    rw [List.getD_eq_getElem _ _ hk] at x y
    unfold nodesPayloadWord
    rw [List.getElem?_eq_getElem hk]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [show a + 8 * (k + 2) = a + 16 + 16 * (k / 2) by omega, x]; simp [h]
    · rw [show a + 8 * (k + 2) = a + 24 + 16 * (k / 2) by omega, y]; simp [h]

/-- Leaf hash: the answer at `ADDR_HOUT`, the block address still in `a0`. -/
theorem leaf_hash (V : Env s0 gd p authTop) (X : FoldV) {s : MachineState} {l tree lf : Nat} {ds : List Nat} {es ts : List Node} (hl : l < 4) (hlf : lf < 1024) (hes : es.length = foldA l) (hts : ts.length = 3)
    (hI : ChI s0 l tree lf ds (htL l) (es ++ ts) s) (hpc : s.pc = pcv 137) :
    SimRun verifyImage s (hQuery (wireFoldLeaf l tree lf (p.non l) ts)) 31 (fun t a c => t.pc = pcv 153 ∧ HoutAt t a ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) ∧
      LR s0 l tree lf t ∧ RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c 30 1) := by
  have hid : ∀ r ∈ chClob, r ∈ chClob := fun _ h => h
  obtain ⟨hA, hA'⟩ := foldA_eq l hl
  have hm := hiMaskOf_lt_pow ts
  rw [hts] at hm
  obtain ⟨A, eA⟩ : ∃ A, A = 0x15d0 + 16 * htL l := ⟨_, rfl⟩
  have rA : 0x1720 ≤ A ∧ A ≤ 0x1730 ∧ A % 16 = 0 ∧ A + 16 = 0x1610 + 16 * foldA l := by omega
  have s1 := stp b137 (by decide) s hpc (by simp only [Result.obligs, b137.res, Oblig.all])
  have r1 : RegsPreserved chClob s (b137.res.toState s) := SymState.regsPreserved rfl s _
  have m1 : ∀ a, (b137.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u10 : (b137.res.toState s).getReg .x10 = BitVec.ofNat 64 (htL l) := by
    simp only [Result.toState, SymState.toState_getReg, b137.res, RegFile.get, E.eval, BinOp.eval, hI.x20]
  have u1 : (b137.res.toState s).getReg .x1 = pcv 139 := rfl
  have u24 : (b137.res.toState s).getReg .x24 = BitVec.ofNat 64 (hiMaskOf (es ++ ts)) := hI.x24
  obtain ⟨u, s2, v10, v24, vp, vr, vm⟩ := X.buf (b137.res.toState s) (htL l) rfl (by omega) (by omega) u10
  rw [u1, show pcv 139 &&& ~~~1#64 = pcv 139 by decide] at vp
  rw [← eA] at v10
  have v24 : u.getReg .x24 = BitVec.ofNat 64 (hiMaskOf ts) := by
    rw [v24, u24]
    apply BitVec.eq_of_toNat_eq
    have h1 := hiMaskOf_lt_pow (es ++ ts)
    have h2 := hiMaskOf_lt_pow es
    rw [List.length_append] at h1
    have h3 : hiMaskOf (es ++ ts) < 2 ^ 64 := h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt h3, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow, hiMaskOf_append, show htL l - 3 = es.length by omega,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h2, Nat.zero_add]
  have ru : RegsPreserved chClob s u := r1.trans vr hid (by decide)
  have mu : ∀ a, u.getMem a = s.getMem a := fun a => (vm a).trans (m1 a)
  have hR := hI.lr.keep ru (by decide)
  have e8 : BitVec.ofNat 64 A + 8#64 = BitVec.ofNat 64 (A + 8) := bv_ofNat_add _ _
  have o0 := ofNat_valid (a := A) (by omega) (by omega)
  have o8 := ofNat_valid (a := A + 8) (by omega) (by omega)
  obtain ⟨v, st, pv, rv, mv, wv⟩ := tip_store V hl hlf hm vp hR (hI.fr.step (rs := []) (fun a _ => mu a) (by simp)) o0 v10 v24
  have t10 := (rv _ (by decide)).trans v10
  have t18 := (rv _ (by decide)).trans hR.x18
  have s3 := stp b147 (by decide) v pv (by
    simp [Result.obligs, b147.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, t10, e8, o8])
  have r3 : RegsPreserved chClob u (b147.res.toState v) := rv.trans (SymState.regsPreserved (clob := chClob) rfl v _) (by decide) hid
  have m3 : MemEqOutside [(A, A + 16)] u (b147.res.toState v) := fun a ha => by
    have h := ha (A, A + 16) (by simp)
    refine Eq.trans (memEval_eq_of_ne _ _ _ ?_) (mv a ?_)
    · simp only [b147.res, List.forall_mem_cons, Addr.eval, E.eval, BinOp.eval, t10, e8]
      exact ⟨by rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; simp only at h; omega, by simp⟩
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h; simp only at h; omega
  have w0 : (b147.res.toState v).getMem (BitVec.ofNat 64 A) = packHdr0 0 KIND_WOTS_LEAF l lf 0 (p.non l) (hiMaskOf ts) := by
    simp only [Result.toState, SymState.toState_getMem, b147.res, memEval, Addr.eval, E.eval, BinOp.eval, t10, e8]
    rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact wv
  have w1 : (b147.res.toState v).getMem (BitVec.ofNat 64 (A + 8)) = BitVec.ofNat 64 tree := by
    simp only [Result.toState, SymState.toState_getMem, b147.res, memEval, Addr.eval, E.eval, BinOp.eval, t18, t10, e8, if_true]
  have hE : ∀ i < 3, (b147.res.toState v).getMem (BitVec.ofNat 64 (A + 16 + 16 * i)) = nodeLo0 (ts.getD i 0) ∧ (b147.res.toState v).getMem (BitVec.ofNat 64 (A + 24 + 16 * i)) = nodeLo1 (ts.getD i 0) := fun i hi => by
    obtain ⟨x, y⟩ := hI.ends.mem (foldA l + i) (by rw [List.length_append]; omega)
    rw [List.getD_append_right _ _ _ _ (by omega), show foldA l + i - es.length = i by omega] at x y
    rw [m3 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega), hr]; simp only; omega),
      m3 _ (by intro r hr; simp at hr; rw [bv_ofNat_toNat_of_lt (by omega), hr]; simp only; omega), mu, mu,
      show A + 16 + 16 * i = 0x1610 + 16 * (foldA l + i) by omega, show A + 24 + 16 * i = 0x1618 + 16 * (foldA l + i) by omega]
    exact ⟨x, y⟩
  have y5 : (b147.res.toState v).getReg .x5 = 0#64 := rfl
  have y10 : (b147.res.toState v).getReg .x10 = BitVec.ofNat 64 A := t10
  have y11 : (b147.res.toState v).getReg .x11 = BitVec.ofNat 64 (64 * 1) := rfl
  have y12 : (b147.res.toState v).getReg .x12 = ADDR_HOUT := rfl
  have p3 : (b147.res.toState v).pc = pcv 152 := rfl
  have pre := (((s1.trans s2).trans st).trans s3)
  have rw3 : RegsPreserved chClob s (b147.res.toState v) := ru.trans r3 hid hid
  have mw : MemEqOutside chRng s (b147.res.toState v) := fun x hx => by
    have h6 := hx (0x1600, 0x1780) (by simp)
    rw [m3 x fun r hr => by simp at hr; subst hr; simp only at h6 ⊢; omega, mu]
  generalize b147.res.toState v = w at *
  have hh := hash_step 152 A 1 _ (by decide) (by decide) p3 y5 y10 y11 y12 (by decide) (by omega) (by omega) (leaf_input hts (by omega) y10 y11 (by omega) w0 w1 hE) rfl
  refine (simPre pre hh (Q := fun t a c => t.pc = pcv 153 ∧ HoutAt t a ∧ t.getReg .x10 = BitVec.ofNat 64 (0x15d0 + 16 * htL l) ∧
      LR s0 l tree lf t ∧ RegsPreserved chClob s t ∧ MemEqOutside chRng s t ∧ Cost c 30 1) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro t a c ⟨h1, h2, h3, h4, h5⟩
  have rt : RegsPreserved chClob s t := fun r hr => (h3 r).trans (rw3 r hr)
  exact ⟨h1, h2, (h3 .x10).trans (y10.trans (by rw [eA])), hI.lr.keep rt (by decide), rt,
    fun x hx => (h4 x fun r hr => hx r (by simp at hr; simp [hr])).trans (mw x hx), costMono (costAdd (costSteps _ _) h5) (by decide) (by decide)⟩

/-- The sole leaf answer is reduced directly, with no second query. -/
theorem leaf_fin {s : MachineState} {l : Nat} {a : BitVec 256} (hpc : s.pc = pcv 153) (hA : HoutAt s a) :
    ∃ t, Steps verifyImage s 14 17 t ∧ t.pc = pcv 154 ∧ NodeRegs t .x10 .x11 .x12 (leafNodeOf l a) ∧
      RegsPreserved chClob s t ∧ MemEqOutside chRng s t := by
  have s1 := stp b153 (by decide) s hpc (by simp [Result.obligs, b153.res, Oblig.all])
  have m1 : ∀ a, (b153.res.toState s).getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have r1 : RegsPreserved chClob s (b153.res.toState s) := SymState.regsPreserved rfl s _
  have p1 : (b153.res.toState s).pc = VF_PC_hout_nodem := rfl
  have l1 : (b153.res.toState s).getReg .x1 = pcv 154 := rfl
  generalize b153.res.toState s = u at *
  obtain ⟨y, s3, yp, y10, y11, y12, yr, ym⟩ := houtNodeM_spec codeAt_VF_hout_nodem u p1 a ((m1 _).trans (by simpa using hA 0 (by decide)))
    ((m1 _).trans (hA 1 (by decide))) ((m1 _).trans (hA 2 (by decide)))
  exact ⟨y, s1.trans s3, by rw [yp, l1]; decide, ⟨y10,y11,y12⟩, r1.trans yr (fun _ h => h) (by decide), fun x _ => (ym x).trans (m1 x)⟩

/-! ### The leaf -/

/-- The leaf node, or nothing if the word is rejected. -/
def leafO (l tree lf n : Nat) (ds : List Nat) (x : Nat → Node) : OracleComp HashSpec (Option Node) := if FoldOK l ds then some <$> foldLeafM l tree lf n ds x else pure none

/-- `fold_ok`, chains and leaf hash. -/
theorem leaf_spec (V : Env s0 gd p authTop) (X : FoldV) {s : MachineState} {l tree lf : Nat} {ds : List Nat} (hl : l < 4) (hlf : lf < 1024) (hds : WotsOK l ds) (hF : Fr s0 s)
    (hR : LR s0 l tree lf s) (hD : WDigs s ds (htL l)) (hpc : s.pc = pcv 96) :
    SimRun verifyImage s (leafO l tree lf (p.non l) ds fun c => p.chainLike (1 + htChainOff l + c)) 12791 (fun t o c =>
      RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧ Cost c 12791 (htV l + 1) ∧
      match o with
      | none => t.pc = pcv 240
      | some nd => t.pc = pcv 154 ∧ InLeaf l nd ∧ NodeRegs t .x10 .x11 .x12 nd) := by
  have hid : ∀ r ∈ lfClob, r ∈ lfClob := fun _ h => h
  obtain ⟨hL, hL1, hW, hW1, hO, _, hV⟩ := htL_le l hl
  obtain ⟨hA, hA'⟩ := foldA_eq l hl
  obtain ⟨d1, d2, d3⟩ := hds
  have hd : ∀ c < htL l, ds.getD c 0 < htW l := fun c hc => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact d2 _ (List.getElem_mem _)
  obtain ⟨u, k, hk, s1, ur, um, hu⟩ := chains_init V X hl hF hR hD hd hpc
  unfold leafO
  by_cases hok : FoldOK l ds
  swap
  · rw [if_neg hok] at hu ⊢
    exact (simPure _ s1 ⟨ur, um, costMono (costSteps _ _) (by omega) (Nat.zero_le _), hu⟩).conseq (by omega) (fun _ _ _ h _ => h)
  rw [if_pos hok] at hu ⊢
  obtain ⟨up, hI⟩ := hu
  have fx := fixC_le l hl
  have st : stC ds (foldA l) 0 + stC ds 3 (foldA l) = htV l := by
    have a1 := stC_drop ds (foldA l) 0 (by omega)
    have a2 := stC_drop ds 3 (foldA l) (by omega)
    rw [hA, List.drop_eq_nil_of_le (by omega), List.sum_nil] at a2
    rw [Nat.zero_add, List.drop_zero, d3] at a1
    omega
  unfold foldLeafM lowM highM
  simp only [map_bind]
  have h1 := chain_loop V X hl hlf hd (fun c => htChainM l tree lf c (htW l - 1 - ds.getD c 0) (ds.getD c 0) (p.chainLike (1 + htChainOff l + c))) (foldA l) 0 [] u (by omega) rfl hI
    (by rw [if_pos (by omega)]; exact up) (fun c' r _ h2 _ => by rw [chI, if_pos (by omega)])
  refine (simPre s1 (SimRun.bind_flat h1 (m₂ := fixC l 3 (foldA l) + 25 * stC ds 3 (foldA l) + 70) (Q := fun t o c => RegsPreserved lfClob s t ∧ MemEqOutside chRng s t ∧
    Cost c (fixC l (foldA l) 0 + 25 * stC ds (foldA l) 0 + (fixC l 3 (foldA l) + 25 * stC ds 3 (foldA l) + 47)) (htV l + 1) ∧ match o with
      | none => t.pc = pcv 240
      | some nd => t.pc = pcv 154 ∧ InLeaf l nd ∧ NodeRegs t .x10 .x11 .x12 nd) (fun t es c ht _ => ?_)) (Q := _) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := ht
    rw [List.nil_append, Nat.zero_add] at q3
    rw [Nat.zero_add] at q1
    have h2 := chain_loop V X hl hlf hd (fun c => foldChainM l tree lf c es (htW l - 1 - ds.getD c 0) (ds.getD c 0) (p.chainLike (1 + htChainOff l + c))) 3 (foldA l) es t (by omega) q2 q3 q1
      (fun c' r h1 _ _ => by rw [chI, if_neg (by omega), List.take_left' q2])
    refine (SimRun.bind_flat h2 (m₂ := 70) (fun v ts c' hv _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨w1, w2, w3, w4, w5, w6⟩ := hv
    rw [hA] at w1 w3
    rw [if_neg (lt_irrefl _)] at w1
    refine (SimRun.bind_flat (leaf_hash V X hl hlf q2 w2 w3 w1) (m₂ := 39) (fun z a k' hz _ => ?_)).conseq (by omega) (fun _ _ _ h _ => h)
    obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := hz
    obtain ⟨y, sy, y1, y2, y4, y5⟩ := leaf_fin (l := l) z1 z2
    simp only [map_pure]
    refine (simPure (some (leafNodeOf l a)) sy ?_).conseq (by decide) (fun _ _ _ h _ => h)
    exact ⟨(((ur.trans q4 hid (by decide)).trans w4 hid (by decide)).trans z5 hid (by decide)).trans y4 hid (by decide), (((um.trans q5).trans w5).trans z6).trans y5,
      costMono (costAdd q6 (costAdd w6 (costAdd z7 (costSteps 14 17)))) (by omega) (by omega), y1, inLeaf_leafNodeOf l a, y2⟩
  · rintro t o c ⟨q1, q2, q3, q4⟩
    exact ⟨q1, q2, costMono (costAdd (costSteps _ _) q3) (by omega) (by omega), q4⟩

end ShrincsGolfCandidate.S2769.Machine.HtVer
