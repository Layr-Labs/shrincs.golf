import ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers
import ShrincsGolfCandidate.M167_2832.Machine.VfBgsLeafFoldSpec

/-!
# `M167_2832` BGS-CC Owner-Tree Climb Proof (`VfBgsVerifyClimb.lean`)

Proves lockstep `SimRun` refinement for `bv_climb_loop` (`[91..179]` of `CODE_bgs_verify`, with the
leaf-fold stub `pr_tweak_VF` entered from `[160]`) against `VfBgsLeafFoldSpec.lfClimbM`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyClimb

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open scoped BigOperators
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsLeafFoldSpec

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### `bv_climb_loop` Symbolic Blocks (`[91..179]`) -/

private def bvClimbPre0 : List (BitVec 32) := sliceCode CODE_bgs_verify 91 8
shrincs_block bvSymCPre0 := symRun {} bvClimbPre0 0x1000#64 16
private theorem bvIndepCPre0 : allPcIndep bvClimbPre0 = true := rfl
private theorem bvMemCPre0 : bvSymCPre0.res.st.mem = [] := rfl
private theorem bvPresCPre0 : regFilePreserved [.x5, .x6, .x26] bvSymCPre0.res.st.regs = true := rfl

private def bvClimbCur : List (BitVec 32) := sliceCode CODE_bgs_verify 100 14
shrincs_block bvSymCCur := symRun {} bvClimbCur 0x1000#64 20
private theorem bvIndepCCur : allPcIndep bvClimbCur = true := rfl
private theorem bvMemCCur : bvSymCCur.res.st.mem = [] := rfl
private theorem bvPresCCur :
    regFilePreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] bvSymCCur.res.st.regs = true := rfl

private def bvClimbSave : List (BitVec 32) := sliceCode CODE_bgs_verify 115 3
shrincs_block bvSymCSave := symRun {} bvClimbSave 0x1000#64 8
private theorem bvIndepCSave : allPcIndep bvClimbSave = true := rfl
private theorem bvPresCSave : regFilePreserved [] bvSymCSave.res.st.regs = true := rfl

private def bvClimbSib : List (BitVec 32) := sliceCode CODE_bgs_verify 118 25
shrincs_block bvSymCSib := symRun {} bvClimbSib 0x1000#64 32
private theorem bvIndepCSib : allPcIndep bvClimbSib = true := rfl
private theorem bvMemCSib : bvSymCSib.res.st.mem = [] := rfl
private theorem bvPresCSib :
    regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] bvSymCSib.res.st.regs = true := rfl

private def bvClimbOrdChk : List (BitVec 32) := sliceCode CODE_bgs_verify 144 2
shrincs_block bvSymCOrdChk := symRun {} bvClimbOrdChk 0x1000#64 6
private theorem bvIndepCOrdChk : allPcIndep bvClimbOrdChk = true := rfl
private theorem bvMemCOrdChk : bvSymCOrdChk.res.st.mem = [] := rfl
private theorem bvPresCOrdChk : regFilePreserved [.x5] bvSymCOrdChk.res.st.regs = true := rfl

private def bvClimbOrdEven : List (BitVec 32) := sliceCode CODE_bgs_verify 146 7
shrincs_block bvSymCOrdEven := symRun {} bvClimbOrdEven 0x1000#64 12
private theorem bvIndepCOrdEven : allPcIndep bvClimbOrdEven = true := rfl
private theorem bvMemCOrdEven : bvSymCOrdEven.res.st.mem = [] := rfl
private theorem bvPresCOrdEven :
    regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] bvSymCOrdEven.res.st.regs = true := rfl

private def bvClimbOrdOdd : List (BitVec 32) := sliceCode CODE_bgs_verify 153 6
shrincs_block bvSymCOrdOdd := symRun {} bvClimbOrdOdd 0x1000#64 12
private theorem bvIndepCOrdOdd : allPcIndep bvClimbOrdOdd = true := rfl
private theorem bvMemCOrdOdd : bvSymCOrdOdd.res.st.mem = [] := rfl
private theorem bvPresCOrdOdd :
    regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] bvSymCOrdOdd.res.st.regs = true := rfl

private def bvClimbMerge : List (BitVec 32) := sliceCode CODE_bgs_verify 159 2
shrincs_block bvSymCMerge := symRun {} bvClimbMerge 0x1000#64 6
private theorem bvIndepCMerge : allPcIndep bvClimbMerge = true := rfl
private theorem bvMemCMerge : bvSymCMerge.res.st.mem = [] := rfl
private theorem bvPresCMerge : regFilePreserved [.x23] bvSymCMerge.res.st.regs = true := rfl

/-! ### Leaf-fold stub `pr_tweak_VF` (24 words at `bgs_verify + 4 * 550`)

`[0..7]` node header into `a0`/`a1` (the old `[160..167]`); `[8]` `bne s10` and `[9]` `beq s1` skip to `[23]`
unless `d = 0 ∧ ri ≠ 0`; `[10..22]` the kind-4 leaf header of round `ri - 1` from the leaf/owner tables;
`[23]` `jal zero` back to `bgs_verify + 4 * 168`. -/

private def bvTwA : List (BitVec 32) := sliceCode CODE_pr_tweak_VF 0 9
shrincs_block bvSymTwA := symRun {} bvTwA 0x1000#64 16
private theorem bvIndepTwA : allPcIndep bvTwA = true := rfl
private theorem bvMemTwA : bvSymTwA.res.st.mem = [] := rfl
private theorem bvPresTwA : regFilePreserved [.x5, .x10, .x11] bvSymTwA.res.st.regs = true := rfl

private def bvTwB : List (BitVec 32) := sliceCode CODE_pr_tweak_VF 9 1
shrincs_block bvSymTwB := symRun {} bvTwB 0x1000#64 4
private theorem bvIndepTwB : allPcIndep bvTwB = true := rfl
private theorem bvMemTwB : bvSymTwB.res.st.mem = [] := rfl
private theorem bvPresTwB : regFilePreserved [] bvSymTwB.res.st.regs = true := rfl

private def bvTwC : List (BitVec 32) := sliceCode CODE_pr_tweak_VF 10 14
shrincs_block bvSymTwC := symRun {} bvTwC 0x1000#64 20
private theorem bvIndepTwC : allPcIndep bvTwC = true := rfl
private theorem bvMemTwC : bvSymTwC.res.st.mem = [] := rfl
private theorem bvPresTwC :
    regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x28, .x29] bvSymTwC.res.st.regs = true := rfl

private def bvTwJ : List (BitVec 32) := sliceCode CODE_pr_tweak_VF 23 1
shrincs_block bvSymTwJ := symRun {} bvTwJ 0x1000#64 4
private theorem bvIndepTwJ : allPcIndep bvTwJ = true := rfl
private theorem bvMemTwJ : bvSymTwJ.res.st.mem = [] := rfl
private theorem bvPresTwJ : regFilePreserved [] bvSymTwJ.res.st.regs = true := rfl

/-- `hash_merge_m` arguments of the depth step: the kind-4 leaf of round `ri - 1` when `ri ≠ 0 ∧ d = 0`,
    else the owner-tree node of round `ri`. -/
def lfK (ri d : Nat) : Nat := if ri ≠ 0 ∧ d = 0 then KIND_BGS_LEAF else KIND_BGS_NODE
def lfLy (ri d : Nat) : Nat := if ri ≠ 0 ∧ d = 0 then ri - 1 else ri
def lfI1 (gd : GoodDigest) (ri d idx : Nat) : Nat := if ri ≠ 0 ∧ d = 0 then gd.leaf (ri - 1) else idx / 2
def lfI2 (ri d : Nat) : Nat := if ri ≠ 0 ∧ d = 0 then 0 else d

private theorem bv_ofNat_beq0 (n : Nat) (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n == 0#64) = decide (n = 0) := by
  by_cases h : n = 0
  · subst h; rfl
  · have hne : BitVec.ofNat 64 n ≠ 0#64 := fun he => h (by
      have := congrArg BitVec.toNat he; rw [bv_ofNat_toNat_of_lt hn] at this; simpa using this)
    simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, hne, not_false_eq_true]

/-- The stub's depth step: node merge, or the folded leaf of the previous round. -/
private theorem lf_step_ideal (gd : GoodDigest) (ri d idx : Nat) (left right : Node) :
    (if ri ≠ 0 ∧ d = 0 then VfBgsLeafFoldSpec.lfLeafM gd (ri - 1) (left, right) else do
        let mh ← hQuery (wireBgsNode gd.posNat ri (gd.owner ri) d (idx / 2) left right)
        pure (if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh)) =
      (do
        let mh ← hQuery (wireCircuit 1 le_rfl (lfK ri d) (lfLy ri d) (bgsWord1 gd.posNat 0 (gd.owner (lfLy ri d)))
          (lfI1 gd ri d idx) (lfI2 ri d) 0 [left, right])
        pure (if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh)) := by
  by_cases hc : ri ≠ 0 ∧ d = 0
  · have h00 : ¬(ri = 0 ∧ d = 0) := fun h => hc.1 h.1
    rw [if_pos hc]
    simp only [lfK, lfLy, lfI1, lfI2, if_pos hc, if_neg h00, VfBgsLeafFoldSpec.lfLeafM, wireBgsLeafGL]
  · rw [if_neg hc]
    simp only [lfK, lfLy, lfI1, lfI2, if_neg hc, wireBgsNode]

private def bvClimbRedChk : List (BitVec 32) := sliceCode CODE_bgs_verify 169 2
shrincs_block bvSymCRedChk := symRun {} bvClimbRedChk 0x1000#64 6
private theorem bvIndepCRedChk : allPcIndep bvClimbRedChk = true := rfl
private theorem bvMemCRedChk : bvSymCRedChk.res.st.mem = [] := rfl
private theorem bvPresCRedChk : regFilePreserved [.x5] bvSymCRedChk.res.st.regs = true := rfl

private def bvClimbSkipC1 : List (BitVec 32) := sliceCode CODE_bgs_verify 172 1
shrincs_block bvSymCSkipC1 := symRun {} bvClimbSkipC1 0x1000#64 4
private theorem bvIndepCSkipC1 : allPcIndep bvClimbSkipC1 = true := rfl
private theorem bvMemCSkipC1 : bvSymCSkipC1.res.st.mem = [] := rfl
private theorem bvPresCSkipC1 : regFilePreserved [] bvSymCSkipC1.res.st.regs = true := rfl

private def bvClimbSet167 : List (BitVec 32) := sliceCode CODE_bgs_verify 173 1
shrincs_block bvSymCSet167 := symRun {} bvClimbSet167 0x1000#64 4
private theorem bvIndepCSet167 : allPcIndep bvClimbSet167 = true := rfl
private theorem bvMemCSet167 : bvSymCSet167.res.st.mem = [] := rfl
private theorem bvPresCSet167 : regFilePreserved [.x13] bvSymCSet167.res.st.regs = true := rfl

private def bvClimbEnd : List (BitVec 32) := sliceCode CODE_bgs_verify 175 5
shrincs_block bvSymCEnd := symRun {} bvClimbEnd 0x1000#64 10
private theorem bvIndepCEnd : allPcIndep bvClimbEnd = true := rfl
private theorem bvMemCEnd : bvSymCEnd.res.st.mem = [] := rfl
private theorem bvPresCEnd : regFilePreserved [.x18, .x19, .x20, .x25] bvSymCEnd.res.st.regs = true := rfl

def bvClimbClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x23, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

/-- The leaf/owner table entries of round `ri - 1` (read by the stub at depth `0` of round `ri ≠ 0`). -/
def LfRows (s : MachineState) (gd : GoodDigest) (ri : Nat) : Prop :=
  ri ≠ 0 →
    s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * (ri - 1))) = BitVec.ofNat 64 (gd.leaf (ri - 1)) ∧
    s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * (ri - 1))) = BitVec.ofNat 64 (gd.owner (ri - 1))

theorem LfRows.of_memEqOutside {s t : MachineState} {gd : GoodDigest} {ri : Nat} {ranges : List (Nat × Nat)}
    (hri : ri < 12) (hrow : LfRows s gd ri) (h : MemEqOutside ranges s t)
    (hr : ∀ rng ∈ ranges, 0x11e0 ≤ rng.1 ∨ rng.2 ≤ 0x1120) : LfRows t gd ri := by
  intro h0
  have hlf : (ADDR_LEAVES + BitVec.ofNat 64 (8 * (ri - 1))).toNat = 0x1120 + 8 * (ri - 1) := by
    rw [BitVec.toNat_add, show ADDR_LEAVES.toNat = 0x1120 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have how : (ADDR_OWNERS + BitVec.ofNat 64 (8 * (ri - 1))).toNat = 0x1180 + 8 * (ri - 1) := by
    rw [BitVec.toNat_add, show ADDR_OWNERS.toNat = 0x1180 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [h _ (fun rng hm => by rcases hr rng hm with h1 | h1 <;> rw [hlf] <;> omega),
    h _ (fun rng hm => by rcases hr rng hm with h1 | h1 <;> rw [how] <;> omega)]
  exact hrow h0

private def bvClimbStepM (gd : GoodDigest) (p : ParsedSig) (ri k idx : Nat) (cur : Node) :
    OracleComp HashSpec Node := do
  let L := bgsRoundL ri
  let d := L - 1 - k
  let cap := bgsRoundCap ri d
  let ed := (gd.roundDigits ri).getD d 0
  let sibIdx := idx ^^^ 1
  let eds := sliceChains p (bgsRoundEdgeOff ri) L
  let gCur ← bgsGuardChainM gd.posNat ri (gd.owner ri) d idx 0 cap cur
  let gSib ← bgsGuardChainM gd.posNat ri (gd.owner ri) d sibIdx (cap - ed) ed (eds.getD d 0)
  let left := if idx % 2 = 0 then gCur else gSib
  let right := if idx % 2 = 0 then gSib else gCur
  if ri ≠ 0 ∧ d = 0 then lfLeafM gd (ri - 1) (left, right) else do
    let mh ← hQuery (wireBgsNode gd.posNat ri (gd.owner ri) d (idx / 2) left right)
    pure (if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh)

private def bvClimbP1Clob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x26, .x27, .x28, .x29, .x30, .x31]

private def bvClimbP2Clob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

private def bvClimbP3Clob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x23, .x25, .x28, .x29]

/-- Part 1 of `bv_climb_loop` (`[91..114]`): load `cap`, compute `gCur = bgsGuardChainM ... cur`. -/
private theorem bv_climb_part1_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (hrc : CodeAt image (base - 0xe5c#64) CODE_run_chain)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 - 144 ≤ sp.toNat) (hspHi : sp.toNat + 144 ≤ RODATA_LO)
    (gd : GoodDigest) (ri k idx : Nat) (cur : Node)
    (hri : ri < 12) (hk : k < bgsRoundL ri) (hidx : idx < 16)
    (s : MachineState) (hro : RodataAt s)
    (hshMem : s.getMem (sp + 104#64) = BitVec.ofNat 64 (bgsSh ri))
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 91))
    (hx2 : s.getReg .x2 = sp)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 ri)
    (hx18 : s.getReg .x18 = nodeLo0 cur)
    (hx19 : s.getReg .x19 = nodeLo1 cur)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (nodeHiBit cur))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (bgsRoundL ri))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 k) :
    let L := bgsRoundL ri
    let d := L - 1 - k
    let cap := bgsRoundCap ri d
    SimRun image s (bgsGuardChainM gd.posNat ri (gd.owner ri) d idx 0 cap cur) (50 + 19 * cap)
      (fun u gCur c =>
        u.pc = base + BitVec.ofNat 64 (4 * 115) ∧
        u.getReg .x10 = nodeLo0 gCur ∧ u.getReg .x11 = nodeLo1 gCur ∧
        u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit gCur) ∧
        u.getReg .x26 = BitVec.ofNat 64 d ∧ u.getReg .x27 = BitVec.ofNat 64 cap ∧
        RegsPreserved bvClimbP1Clob s u ∧
        MemEqOutside [(0x1000, 0x1060)] s u ∧
        c.steps ≤ 50 + 19 * cap ∧ c.cycles ≤ 50 + 151 * cap ∧
        c.blocks = cap ∧ c.calls = cap) := by
  intro L d cap
  have hL4 : L ≤ 4 := by unfold L bgsRoundL; split_ifs <;> decide
  have hd_lt : d < L := by omega
  have hd_m : d < (bgsShapeOf (bgsSh ri)).m := lt_of_lt_of_le hd_lt (bgsRoundL_le_shape_m ri)
  have hcap_le : cap ≤ 16 := bgsRoundCap_le_16 ri d hd_lt
  have hne11_2 : ¬(ri = 11 ∧ d = 2) := by rintro ⟨rfl, hd2⟩; change d < 2 at hd_lt; omega
  have hsh3 : bgsSh ri < 3 := bgsSh_lt3 ri
  have hsp104_toNat : (sp + 104#64).toNat = sp.toNat + 104 := by
    rw [BitVec.toNat_add, show (104#64 : Word).toNat = 104 from rfl]
    exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp104_valid : accessValid (sp + 104#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hsp104_toNat]; unfold RODATA_LO MEMORY_BYTES at *; omega)
      (by rw [hsp104_toNat]; omega)
  have hsubP0 : CodeAt image (base + BitVec.ofNat 64 (4 * 91)) bvClimbPre0 := by
    simpa [bvClimbPre0, sliceCode] using CodeAt.sub hcode 91 8 (by decide)
  have hstP0 := symRun_reloc bvSymCPre0 bvIndepCPre0 hsubP0 s hpc
    (by simp only [Result.obligs, bvSymCPre0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx2, and_true]; exact hsp104_valid)
  set u1 := bvSymCPre0.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 99) := by
    simp only [hu1, SymState.toState_pc, bvSymCPre0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregP0 : RegsPreserved [.x5, .x6, .x26] s u1 := SymState.regsPreserved bvPresCPre0 s _
  have hmemP0 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil bvMemCPre0 s _
  have hd_eq : BitVec.ofNat 64 L - BitVec.ofNat 64 k + 18446744073709551615#64 = BitVec.ofNat 64 d := by
    rw [bv_sub_ofNat (by omega), show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
      bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hu1_26 : u1.getReg .x26 = BitVec.ofNat 64 d := by
    simp only [hu1, SymState.toState_getReg, bvSymCPre0.res, RegFile.get, E.eval, BinOp.eval, hx21, hx25]
    exact hd_eq
  have hu1_5 : u1.getReg .x5 = DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * bgsSh ri + d) := by
    simp only [hu1, SymState.toState_getReg, bvSymCPre0.res, RegFile.get, E.eval, BinOp.eval,
      hx2, hx21, hx25, hshMem, show (3#64 : Word).toNat % 64 = 3 from rfl]
    rw [BitVec.add_assoc _ (BitVec.ofNat 64 L - BitVec.ofNat 64 k), hd_eq,
      bv_shl_ofNat_eq (bgsSh ri) 3 (by decide) (by omega),
      BitVec.add_comm (BitVec.ofNat 64 (bgsSh ri * 2 ^ 3)) 16775488#64,
      BitVec.add_assoc 16775488#64, bv_ofNat_add,
      show (16775488#64 : Word) = DATA_BASE + RO_BGS_META by decide]
    exact congrArg (DATA_BASE + RO_BGS_META + BitVec.ofNat 64 ·) (by omega)
  have hf99 : fetch image u1 = some (.base (.LBU .x27 .x5 0#12)) := by
    rw [CodeAt.fetch_at hcode 99 0x0002cd83#32 bv_insn_99 u1 hu1pc]; rfl
  have hu1_5_ro : u1.getReg .x5 + signExtend12 0#12 = DATA_BASE + BitVec.ofNat 64 (0x240 + 8 * bgsSh ri + d) := by
    rw [hu1_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, BitVec.add_assoc,
      show RO_BGS_META = BitVec.ofNat 64 0x240 from rfl, bv_ofNat_add]
    exact congrArg (DATA_BASE + BitVec.ofNat 64 ·) (by omega)
  have hst99 := Steps.of_lbu hf99 (by rw [hu1_5_ro]; exact accessValid_rodata _ (by omega))
  set u2 := (u1.setReg .x27 ((u1.getByte (u1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u1.pc + 4#64) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 100) := by
    rw [hu2]; change u1.pc + 4#64 = _; rw [hu1pc, BitVec.add_assoc]; rfl
  have hreg99 : RegsPreserved [.x27] u1 u2 := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; simp))]
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by
    rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP0]
  have hu2_27 : u2.getReg .x27 = BitVec.ofNat 64 cap := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      show u1.getByte (u1.getReg .x5 + signExtend12 0#12) =
          s.getByte (DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * bgsSh ri + d)) by
        simp only [MachineState.getByte, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hu1_5, hmemP0],
      hro.bgsMeta_cap (bgsSh ri) hsh3 d hd_m, bgsRoundCap_eq_shape ri d hd_lt]
    exact bv_ofNat_zext8 _ (by omega)
  have hsubCur : CodeAt image (base + BitVec.ofNat 64 (4 * 100)) bvClimbCur := by
    simpa [bvClimbCur, sliceCode] using CodeAt.sub hcode 100 14 (by decide)
  have hstCur := symRun_reloc bvSymCCur bvIndepCCur hsubCur u2 hu2pc
    (by simp [Result.obligs, bvSymCCur.res, Oblig.all])
  set u3 := bvSymCCur.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 114) := by
    simp only [hu3, SymState.toState_pc, bvSymCCur.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregCur : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u2 u3 :=
    SymState.regsPreserved bvPresCCur u2 _
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil bvMemCCur, hmem2]
  have hreg_s2 : RegsPreserved [.x5, .x6, .x26, .x27] s u2 :=
    (hregP0.mono (by decide)).trans (hreg99.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hreg_s3 : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x26, .x27] s u3 :=
    (hreg_s2.mono (by decide)).trans (hregCur.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hf114 : fetch image u3 = some (.base (.JAL .x1 (-4132#21))) := by
    rw [CodeAt.fetch_at hcode 114 0xfddfe0ef#32 bv_insn_114 u3 hu3pc]; rfl
  have hj114 := Steps.of_jal_ra hf114
  set u3j := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 (-4132#21)) with hu3j
  have hu3jpc : u3j.pc = base - 0xe5c#64 := by
    rw [hu3j]; change u3.pc + signExtend21 (-4132#21) = _
    rw [hu3pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 114) + signExtend21 (-4132#21) = -0xe5c#64 by decide,
      BitVec.sub_eq_add_neg]
  have hu3j_ra : u3j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 115) := by
    rw [hu3j, jal_getReg_x1, hu3pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 114) + 4#64 = BitVec.ofNat 64 (4 * 115) from rfl]
    exact bv_ret_align hcode 115
  have hrc1 := runChain_spec hrc u3j hu3jpc KIND_BGS_GUARD ri idx d (bgsWord1 gd.posNat 0 (gd.owner ri))
    0 cap false cur (by omega)
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, bvSymCCur.res, RegFile.get, E.eval, hreg_s2 .x18 (by decide), hx18])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, bvSymCCur.res, RegFile.get, E.eval, hreg_s2 .x19 (by decide), hx19])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, bvSymCCur.res, RegFile.get, E.eval, hreg_s2 .x20 (by decide), hx20])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu3, SymState.toState_getReg, bvSymCCur.res, RegFile.get, E.eval, BinOp.eval,
          hreg_s2 .x9 (by decide), hreg_s2 .x23 (by decide), hreg99 .x26 (by decide), hx9, hx23, hu1_26,
          show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
          show (28#64 : Word).toNat % 64 = 28 from rfl]
        exact packHdr0_bgsGuard_rv64 ri idx d (by omega) (by omega) (by omega))
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, bvSymCCur.res, RegFile.get, E.eval, hreg_s2 .x24 (by decide), hx24])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, bvSymCCur.res, RegFile.get, E.eval])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, bvSymCCur.res, RegFile.get, E.eval, hu2_27])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, bvSymCCur.res, RegFile.get, E.eval])
  rw [chainIdeal_eq_bgsGuardChainM_noStep1 _ _ _ _ _ hne11_2] at hrc1
  have hstPre1 : Steps image s 24 24 u3j :=
    Steps.of_eq (hstP0.trans (hst99.trans (hstCur.trans hj114)))
      (by simp [bvSymCPre0.res, bvSymCCur.res]) (by simp [bvSymCPre0.res, bvSymCCur.res])
  refine (SimRun.steps_then hstPre1 hrc1).conseq (by omega) ?_
  rintro u4 gCur c1 ⟨c1', ⟨hu4pc, hu4_10, hu4_11, hu4_12, hregRC1, hmemRC1, hst1, hcyc1, hblk1, hcal1⟩, _, hc1_eq⟩ _
  rw [hu3j_ra] at hu4pc
  have hregJ : RegsPreserved [.x1] u3 u3j := fun r hr => by rw [hu3j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
  have hregAll : RegsPreserved bvClimbP1Clob s u4 :=
    ((hreg_s3.mono (by decide)).trans (hregJ.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregRC1.mono (by decide)) (fun _ h => h) (fun _ h => h)
  refine ⟨hu4pc, hu4_10, hu4_11, hu4_12,
    by rw [hregRC1 .x26 (by decide), hu3j, jal_getReg_ne _ _ _ (by decide), hregCur .x26 (by decide), hreg99 .x26 (by decide), hu1_26],
    by rw [hregRC1 .x27 (by decide), hu3j, jal_getReg_ne _ _ _ (by decide), hregCur .x27 (by decide), hu2_27],
    hregAll,
    fun a ha => by rw [hmemRC1 a (by simpa [hashBufRange] using ha), hu3j, jal_getMem, hmem3],
    by simp only [hc1_eq, ExecCost.add]; omega,
    by simp only [hc1_eq, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hcyc1 ⊢; omega,
    by simp only [hc1_eq, ExecCost.add, hblk1]; omega,
    by simp only [hc1_eq, ExecCost.add, hcal1]; omega⟩

/-- Part 2 of `bv_climb_loop` (`[115..143]`): save `gCur` to `112..128(sp)`, compute `gSib`. -/
private theorem bv_climb_part2_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (hrc : CodeAt image (base - 0xe5c#64) CODE_run_chain)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 - 144 ≤ sp.toNat) (hspHi : sp.toNat + 144 ≤ RODATA_LO)
    (gd : GoodDigest) (p : ParsedSig) (ri d idx : Nat) (gCur : Node)
    (hri : ri < 12) (hd_lt : d < bgsRoundL ri) (hidx : idx < 16)
    (s : MachineState) (hsig : SigInMem s p)
    (hdigs : ∀ i < (bgsShapeOf (bgsSh ri)).m,
      s.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0))
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 115))
    (hx2 : s.getReg .x2 = sp)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 ri)
    (hx10 : s.getReg .x10 = nodeLo0 gCur)
    (hx11 : s.getReg .x11 = nodeLo1 gCur)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit gCur))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 d)
    (hx27 : s.getReg .x27 = BitVec.ofNat 64 (bgsRoundCap ri d)) :
    let L := bgsRoundL ri
    let cap := bgsRoundCap ri d
    let ed := (gd.roundDigits ri).getD d 0
    SimRun image s
      (bgsGuardChainM gd.posNat ri (gd.owner ri) d (idx ^^^ 1) (cap - ed) ed
        ((sliceChains p (bgsRoundEdgeOff ri) L).getD d 0))
      (55 + 19 * ed)
      (fun u gSib c =>
        u.pc = base + BitVec.ofNat 64 (4 * 144) ∧
        u.getReg .x10 = nodeLo0 gSib ∧ u.getReg .x11 = nodeLo1 gSib ∧
        u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit gSib) ∧
        u.getMem (sp + 112#64) = nodeLo0 gCur ∧
        u.getMem (sp + 120#64) = nodeLo1 gCur ∧
        u.getMem (sp + 128#64) = BitVec.ofNat 64 (nodeHiBit gCur) ∧
        RegsPreserved bvClimbP2Clob s u ∧
        MemEqOutside [(0x1000, 0x1060), (sp.toNat + 112, sp.toNat + 136)] s u ∧
        c.steps ≤ 55 + 19 * ed ∧ c.cycles ≤ 55 + 151 * ed ∧
        c.blocks = ed ∧ c.calls = ed) := by
  intro L cap ed
  have hL4 : L ≤ 4 := by unfold L bgsRoundL; split_ifs <;> decide
  have hd_m : d < (bgsShapeOf (bgsSh ri)).m := lt_of_lt_of_le hd_lt (bgsRoundL_le_shape_m ri)
  have hcap_le : cap ≤ 16 := bgsRoundCap_le_16 ri d hd_lt
  have hed_le : ed ≤ cap := gd_roundDigits_le_cap gd ri d hri hd_lt
  have hne11_2 : ¬(ri = 11 ∧ d = 2) := by rintro ⟨rfl, hd2⟩; change d < 2 at hd_lt; omega
  have hspOff : ∀ off < 144, (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := fun off hoff => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp112_v : accessValid (sp + 112#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hspOff 112 (by decide)]; unfold RODATA_LO MEMORY_BYTES at *; omega) (by rw [hspOff 112 (by decide)]; omega)
  have hsp120_v : accessValid (sp + 120#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hspOff 120 (by decide)]; unfold RODATA_LO MEMORY_BYTES at *; omega) (by rw [hspOff 120 (by decide)]; omega)
  have hsp128_v : accessValid (sp + 128#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hspOff 128 (by decide)]; unfold RODATA_LO MEMORY_BYTES at *; omega) (by rw [hspOff 128 (by decide)]; omega)
  have hsubSave : CodeAt image (base + BitVec.ofNat 64 (4 * 115)) bvClimbSave := by
    simpa [bvClimbSave, sliceCode] using CodeAt.sub hcode 115 3 (by decide)
  have hsubSib : CodeAt image (base + BitVec.ofNat 64 (4 * 118)) bvClimbSib := by
    simpa [bvClimbSib, sliceCode] using CodeAt.sub hcode 118 25 (by decide)
  have hstSave := symRun_reloc bvSymCSave bvIndepCSave hsubSave s hpc
    (by simp only [Result.obligs, bvSymCSave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx2, hsp112_v, hsp120_v, hsp128_v, and_self])
  set u5 := bvSymCSave.res.st.toState s _ with hu5
  have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 118) := by
    simp only [hu5, SymState.toState_pc, bvSymCSave.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregSave : ∀ r, u5.getReg r = s.getReg r := fun r => SymState.regsPreserved bvPresCSave s _ r (by simp)
  have hmemSave : MemEqOutside [(sp.toNat + 112, sp.toNat + 136)] s u5 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
    simp only [bvSymCSave.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq
       simp only [Addr.eval, E.eval, BinOp.eval, hx2] at this
       rw [hspOff _ (by decide)] at this; omega)
  have hu5_gCur : u5.getMem (sp + 112#64) = nodeLo0 gCur ∧
      u5.getMem (sp + 120#64) = nodeLo1 gCur ∧
      u5.getMem (sp + 128#64) = BitVec.ofNat 64 (nodeHiBit gCur) := by
    have hne1 : sp + 112#64 ≠ sp + 128#64 := fun h => by have := congrArg BitVec.toNat h; rw [hspOff 112 (by decide), hspOff 128 (by decide)] at this; omega
    have hne2 : sp + 112#64 ≠ sp + 120#64 := fun h => by have := congrArg BitVec.toNat h; rw [hspOff 112 (by decide), hspOff 120 (by decide)] at this; omega
    have hne3 : sp + 120#64 ≠ sp + 128#64 := fun h => by have := congrArg BitVec.toNat h; rw [hspOff 120 (by decide), hspOff 128 (by decide)] at this; omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [hu5, SymState.toState_getMem, bvSymCSave.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx2, hx10, beq_iff_eq, hne1, hne2, hne1.symm, hne2.symm, ↓reduceIte]
    · simp only [hu5, SymState.toState_getMem, bvSymCSave.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx2, hx11, beq_iff_eq, hne3, hne3.symm, ↓reduceIte]
    · simp only [hu5, SymState.toState_getMem, bvSymCSave.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx2, hx12, beq_iff_eq, ↓reduceIte]
  have hchainIdx : 4 * ri + d < N_CHAINS := by
    unfold bgsRoundL at hd_lt; unfold N_CHAINS; split_ifs at hd_lt <;> omega
  have hnaAddr : (((BitVec.ofNat 64 ri <<< 2) + 5#64 + BitVec.ofNat 64 d) <<< 5) + (8192#64 : Word) =
      ADDR_NARR + BitVec.ofNat 64 (32 * (5 + (4 * ri + d))) := by
    rw [BitVec.add_comm, bv_shl_ofNat_eq ri 2 (by decide) (by omega), show (5#64 : Word) = BitVec.ofNat 64 5 from rfl,
      bv_ofNat_add, bv_ofNat_add, bv_shl_ofNat_eq _ 5 (by decide) (by omega)]
    exact congrArg (ADDR_NARR + BitVec.ofNat 64 ·) (by omega)
  have hnaAddr8 : (((BitVec.ofNat 64 ri <<< 2) + 5#64 + BitVec.ofNat 64 d) <<< 5) + (8200#64 : Word) =
      ADDR_NARR + BitVec.ofNat 64 (32 * (5 + (4 * ri + d))) + 8#64 := by
    rw [show (8200#64 : Word) = 8192#64 + 8#64 from rfl, ← BitVec.add_assoc, hnaAddr]
  have hnaAddr16 : (((BitVec.ofNat 64 ri <<< 2) + 5#64 + BitVec.ofNat 64 d) <<< 5) + (8208#64 : Word) =
      ADDR_NARR + BitVec.ofNat 64 (32 * (5 + (4 * ri + d))) + 16#64 := by
    rw [show (8208#64 : Word) = 8192#64 + 16#64 from rfl, ← BitVec.add_assoc, hnaAddr]
  have hna_toNat : (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + (4 * ri + d)))).toNat = 0x2000 + 32 * (5 + (4 * ri + d)) := by
    rw [BitVec.toNat_add, show ADDR_NARR.toNat = 0x2000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hdigAddr : (4672#64 : Word) + (BitVec.ofNat 64 d <<< 3) = ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d) := by
    rw [bv_shl_ofNat_eq d 3 (by decide) (by omega)]
    exact congrArg (ADDR_BGS_DIGS + BitVec.ofNat 64 ·) (by omega)
  have hdigAddr' : (BitVec.ofNat 64 d <<< 3) + (4672#64 : Word) = ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d) := by
    rw [BitVec.add_comm]; exact hdigAddr
  have hdig_toNat : (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)).toNat = 0x1240 + 8 * d := by
    rw [BitVec.toNat_add, show ADDR_BGS_DIGS.toNat = 0x1240 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hna_v0 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + (4 * ri + d)))) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hna_toNat]; unfold MEMORY_BYTES; omega) (by rw [hna_toNat]; omega)
  have hna_v8 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + (4 * ri + d))) + 8#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, hna_toNat, show (8#64 : Word).toNat = 8 from rfl]; unfold MEMORY_BYTES; omega)
      (by rw [BitVec.toNat_add, hna_toNat, show (8#64 : Word).toNat = 8 from rfl]; omega)
  have hna_v16 : accessValid (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + (4 * ri + d))) + 16#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [BitVec.toNat_add, hna_toNat, show (16#64 : Word).toNat = 16 from rfl]; unfold MEMORY_BYTES; omega)
      (by rw [BitVec.toNat_add, hna_toNat, show (16#64 : Word).toNat = 16 from rfl]; omega)
  have hdig_v : accessValid (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hdig_toNat]; unfold MEMORY_BYTES; omega) (by rw [hdig_toNat]; omega)
  have hstSib := symRun_reloc bvSymCSib bvIndepCSib hsubSib u5 hu5pc
    (by simp only [Result.obligs, bvSymCSib.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hregSave, hx9, hx26, show (2#64 : Word).toNat % 64 = 2 from rfl,
          show (5#64 : Word).toNat % 64 = 5 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl,
          hnaAddr, hnaAddr8, hnaAddr16, hdigAddr, hdigAddr', BitVec.add_zero, hna_v0, hna_v8, hna_v16, hdig_v, and_self])
  set u6 := bvSymCSib.res.st.toState u5 _ with hu6
  have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 143) := by
    simp only [hu6, SymState.toState_pc, bvSymCSib.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregSib : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u5 u6 :=
    SymState.regsPreserved bvPresCSib u5 _
  have hmem6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil bvMemCSib u5 _
  have hnaNode : NodeAt u5 (ADDR_NARR + BitVec.ofNat 64 (32 * (5 + (4 * ri + d))))
      ((sliceChains p (bgsRoundEdgeOff ri) L).getD d 0) := by
    rw [sliceChains_bgs_getD p ri d hri hd_lt]
    have hsn := hsig.chains ⟨4 * ri + d, hchainIdx⟩
    refine ⟨(hmemSave _ (by intro r hr; simp at hr; subst hr; rw [hna_toNat]; omega)).trans hsn.1,
            (hmemSave _ (by intro r hr; simp at hr; subst hr; rw [BitVec.toNat_add, hna_toNat, show (8#64 : Word).toNat = 8 from rfl]; omega)).trans hsn.2.1,
            (hmemSave _ (by intro r hr; simp at hr; subst hr; rw [BitVec.toNat_add, hna_toNat, show (16#64 : Word).toNat = 16 from rfl]; omega)).trans hsn.2.2⟩
  have hu5_ed : u5.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * d)) = BitVec.ofNat 64 ed := by
    rw [hmemSave _ (by intro r hr; simp at hr; subst hr; rw [hdig_toNat]; omega)]
    exact hdigs d hd_m
  have hf143 : fetch image u6 = some (.base (.JAL .x1 (-4248#21))) := by
    rw [CodeAt.fetch_at hcode 143 0xf69fe0ef#32 bv_insn_143 u6 hu6pc]; rfl
  have hj143 := Steps.of_jal_ra hf143
  set u6j := (u6.setReg .x1 (u6.pc + 4#64)).setPC (u6.pc + signExtend21 (-4248#21)) with hu6j
  have hu6jpc : u6j.pc = base - 0xe5c#64 := by
    rw [hu6j]; change u6.pc + signExtend21 (-4248#21) = _
    rw [hu6pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 143) + signExtend21 (-4248#21) = -0xe5c#64 by decide,
      BitVec.sub_eq_add_neg]
  have hu6j_ra : u6j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 144) := by
    rw [hu6j, jal_getReg_x1, hu6pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 143) + 4#64 = BitVec.ofNat 64 (4 * 144) from rfl]
    exact bv_ret_align hcode 144
  have hrc2 := runChain_spec hrc u6j hu6jpc KIND_BGS_GUARD ri (idx ^^^ 1) d (bgsWord1 gd.posNat 0 (gd.owner ri))
    (cap - ed) ed false ((sliceChains p (bgsRoundEdgeOff ri) L).getD d 0) (by omega)
    (by rw [hu6j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu6, SymState.toState_getReg, bvSymCSib.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hregSave, hx9, hx26, show (2#64 : Word).toNat % 64 = 2 from rfl,
          show (5#64 : Word).toNat % 64 = 5 from rfl, hnaAddr, BitVec.add_zero]; exact hnaNode.1)
    (by rw [hu6j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu6, SymState.toState_getReg, bvSymCSib.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hregSave, hx9, hx26, show (2#64 : Word).toNat % 64 = 2 from rfl,
          show (5#64 : Word).toNat % 64 = 5 from rfl, hnaAddr8]; exact hnaNode.2.1)
    (by rw [hu6j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu6, SymState.toState_getReg, bvSymCSib.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hregSave, hx9, hx26, show (2#64 : Word).toNat % 64 = 2 from rfl,
          show (5#64 : Word).toNat % 64 = 5 from rfl, hnaAddr16]; exact hnaNode.2.2)
    (by rw [hu6j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu6, SymState.toState_getReg, bvSymCSib.res, RegFile.get, E.eval, BinOp.eval,
          hregSave, hx9, hx23, hx26, show (12#64 : Word).toNat % 64 = 12 from rfl,
          show (16#64 : Word).toNat % 64 = 16 from rfl, show (28#64 : Word).toNat % 64 = 28 from rfl,
          bv_ofNat_xor1 idx (by omega)]
        exact packHdr0_bgsGuard_rv64 ri (idx ^^^ 1) d (by omega)
          (Nat.xor_lt_two_pow (n := 12) (by omega) (by decide)) (by omega))
    (by rw [hu6j, jal_getReg_ne _ _ _ (by decide)]
        simp [hu6, bvSymCSib.res, RegFile.get, E.eval, hregSave, hx24])
    (by rw [hu6j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu6, SymState.toState_getReg, bvSymCSib.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hregSave, hx26, hx27, show (3#64 : Word).toNat % 64 = 3 from rfl, hdigAddr, hdigAddr', BitVec.add_zero, hu5_ed]
        exact bv_sub_ofNat hed_le)
    (by rw [hu6j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu6, SymState.toState_getReg, bvSymCSib.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hregSave, hx26, show (3#64 : Word).toNat % 64 = 3 from rfl, hdigAddr, hdigAddr', BitVec.add_zero, hu5_ed])
    (by rw [hu6j, jal_getReg_ne _ _ _ (by decide)]; simp [hu6, bvSymCSib.res, RegFile.get, E.eval])
  rw [chainIdeal_eq_bgsGuardChainM_noStep1 _ _ _ _ _ hne11_2] at hrc2
  have hstPre2 : Steps image s 29 29 u6j :=
    Steps.of_eq (hstSave.trans (hstSib.trans hj143))
      (by simp [bvSymCSave.res, bvSymCSib.res]) (by simp [bvSymCSave.res, bvSymCSib.res])
  refine (SimRun.steps_then hstPre2 hrc2).conseq (by omega) ?_
  rintro u7 gSib c2 ⟨c2', ⟨hu7pc, hu7_10, hu7_11, hu7_12, hregRC2, hmemRC2, hst2, hcyc2, hblk2, hcal2⟩, _, hc2_eq⟩ _
  rw [hu6j_ra] at hu7pc
  have hmem7_5 : MemEqOutside [(0x1000, 0x1060)] u5 u7 := fun a ha => by
    rw [hmemRC2 a (by simpa [hashBufRange] using ha), hu6j, jal_getMem, hmem6]
  have hregJ : RegsPreserved [.x1] u6 u6j := fun r hr => by rw [hu6j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
  have hregSave' : RegsPreserved bvClimbP2Clob s u5 := fun r _ => hregSave r
  have hregAll : RegsPreserved bvClimbP2Clob s u7 :=
    (hregSave'.trans
      ((hregSib.mono (by decide)).trans (hregJ.mono (by decide)) (fun _ h => h) (fun _ h => h))
      (fun _ h => h) (fun _ h => h)).trans
      (hregRC2.mono (by decide)) (fun _ h => h) (fun _ h => h)
  refine ⟨hu7pc, hu7_10, hu7_11, hu7_12,
    (hmem7_5 _ (by intro r hr; simp at hr; subst hr; rw [hspOff 112 (by decide)]; omega)).trans hu5_gCur.1,
    (hmem7_5 _ (by intro r hr; simp at hr; subst hr; rw [hspOff 120 (by decide)]; omega)).trans hu5_gCur.2.1,
    (hmem7_5 _ (by intro r hr; simp at hr; subst hr; rw [hspOff 128 (by decide)]; omega)).trans hu5_gCur.2.2,
    hregAll,
    fun a ha => by
      rw [hmem7_5 a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp)),
          hmemSave a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp))],
    by simp only [hc2_eq, ExecCost.add]; omega,
    by simp only [hc2_eq, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hcyc2 ⊢; omega,
    by simp only [hc2_eq, ExecCost.add, hblk2]; omega,
    by simp only [hc2_eq, ExecCost.add, hcal2]; omega⟩

/-- Part 3 of `bv_climb_loop` (`[144..179]` + stub): order `(left, right)`, header (node, or at `d = 0` of a
    round `ri ≠ 0` the folded leaf of round `ri - 1`), `hash_merge_m`, reduce, advance loop. -/
private theorem bv_climb_part3_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (htw : CodeAt image (base + BitVec.ofNat 64 (4 * 550)) CODE_pr_tweak_VF)
    (hhmm : CodeAt image (base - 0xeac#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xf10#64) CODE_hout_node_c1)
    (hhnm : CodeAt image (base - 0xee0#64) CODE_hout_nodem)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 - 144 ≤ sp.toNat) (hspHi : sp.toNat + 144 ≤ RODATA_LO)
    (gd : GoodDigest) (ri k idx : Nat) (gCur gSib : Node)
    (hri : ri < 12) (hk : k < bgsRoundL ri) (hidx : idx < 16)
    (s : MachineState)
    (hrow : ri ≠ 0 →
      s.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * (ri - 1))) = BitVec.ofNat 64 (gd.leaf (ri - 1)) ∧
      s.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * (ri - 1))) = BitVec.ofNat 64 (gd.owner (ri - 1)))
    (hgCur0 : s.getMem (sp + 112#64) = nodeLo0 gCur)
    (hgCur1 : s.getMem (sp + 120#64) = nodeLo1 gCur)
    (hgCur2 : s.getMem (sp + 128#64) = BitVec.ofNat 64 (nodeHiBit gCur))
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 144))
    (hx2 : s.getReg .x2 = sp)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 gd.posNat)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 ri)
    (hx10 : s.getReg .x10 = nodeLo0 gSib)
    (hx11 : s.getReg .x11 = nodeLo1 gSib)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit gSib))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (bgsRoundL ri))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 k)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (bgsRoundL ri - 1 - k)) :
    let L := bgsRoundL ri
    let d := L - 1 - k
    let left := if idx % 2 = 0 then gCur else gSib
    let right := if idx % 2 = 0 then gSib else gCur
    SimRun image s
      (if ri ≠ 0 ∧ d = 0 then lfLeafM gd (ri - 1) (left, right) else do
          let mh ← hQuery (wireBgsNode gd.posNat ri (gd.owner ri) d (idx / 2) left right)
          pure (if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh)) 80
      (fun t nxt c =>
        t.pc = (if k + 1 < L then base + BitVec.ofNat 64 (4 * 91) else base + BitVec.ofNat 64 (4 * 180)) ∧
        t.getReg .x18 = nodeLo0 nxt ∧ t.getReg .x19 = nodeLo1 nxt ∧
        t.getReg .x20 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
        t.getReg .x23 = BitVec.ofNat 64 (idx / 2) ∧ t.getReg .x25 = BitVec.ofNat 64 (k + 1) ∧
        RegsPreserved bvClimbP3Clob s t ∧
        MemEqOutside [(0x1000, 0x1060)] s t ∧
        c.steps ≤ 80 ∧ c.cycles ≤ 212 ∧ c.blocks = 1 ∧ c.calls = 1) := by
  intro L d left right
  have hL4 : L ≤ 4 := by unfold L bgsRoundL; split_ifs <;> decide
  have hd_lt : d < L := by omega
  have hspOff : ∀ off < 144, (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := fun off hoff => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp112_v : accessValid (sp + 112#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hspOff 112 (by decide)]; unfold RODATA_LO MEMORY_BYTES at *; omega) (by rw [hspOff 112 (by decide)]; omega)
  have hsp120_v : accessValid (sp + 120#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hspOff 120 (by decide)]; unfold RODATA_LO MEMORY_BYTES at *; omega) (by rw [hspOff 120 (by decide)]; omega)
  have hsp128_v : accessValid (sp + 128#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hspOff 128 (by decide)]; unfold RODATA_LO MEMORY_BYTES at *; omega) (by rw [hspOff 128 (by decide)]; omega)
  have hsubOrdChk : CodeAt image (base + BitVec.ofNat 64 (4 * 144)) bvClimbOrdChk := by
    simpa [bvClimbOrdChk, sliceCode] using CodeAt.sub hcode 144 2 (by decide)
  have hsubOrdEven : CodeAt image (base + BitVec.ofNat 64 (4 * 146)) bvClimbOrdEven := by
    simpa [bvClimbOrdEven, sliceCode] using CodeAt.sub hcode 146 7 (by decide)
  have hsubOrdOdd : CodeAt image (base + BitVec.ofNat 64 (4 * 153)) bvClimbOrdOdd := by
    simpa [bvClimbOrdOdd, sliceCode] using CodeAt.sub hcode 153 6 (by decide)
  have hsubMerge : CodeAt image (base + BitVec.ofNat 64 (4 * 159)) bvClimbMerge := by
    simpa [bvClimbMerge, sliceCode] using CodeAt.sub hcode 159 2 (by decide)
  have hsubRedChk : CodeAt image (base + BitVec.ofNat 64 (4 * 169)) bvClimbRedChk := by
    simpa [bvClimbRedChk, sliceCode] using CodeAt.sub hcode 169 2 (by decide)
  have hsubSkipC1 : CodeAt image (base + BitVec.ofNat 64 (4 * 172)) bvClimbSkipC1 := by
    simpa [bvClimbSkipC1, sliceCode] using CodeAt.sub hcode 172 1 (by decide)
  have hsubSet167 : CodeAt image (base + BitVec.ofNat 64 (4 * 173)) bvClimbSet167 := by
    simpa [bvClimbSet167, sliceCode] using CodeAt.sub hcode 173 1 (by decide)
  have hsubEnd : CodeAt image (base + BitVec.ofNat 64 (4 * 175)) bvClimbEnd := by
    simpa [bvClimbEnd, sliceCode] using CodeAt.sub hcode 175 5 (by decide)
  have hstOrdChk := symRun_reloc bvSymCOrdChk bvIndepCOrdChk hsubOrdChk s hpc
    (by simp [Result.obligs, bvSymCOrdChk.res, Oblig.all])
  set u7c := bvSymCOrdChk.res.st.toState s _ with hu7c
  have hregOC : RegsPreserved [.x5] s u7c := SymState.regsPreserved bvPresCOrdChk s _
  have hmemOC : ∀ a, u7c.getMem a = s.getMem a := SymState.memEq_of_nil bvMemCOrdChk s _
  have hord : ∃ u8 : MachineState, ∃ stO : Nat, stO ≤ 9 ∧
      Steps image s stO stO u8 ∧ u8.pc = base + BitVec.ofNat 64 (4 * 159) ∧
      u8.getReg .x12 = nodeLo0 left ∧ u8.getReg .x13 = nodeLo1 left ∧ u8.getReg .x14 = BitVec.ofNat 64 (nodeHiBit left) ∧
      u8.getReg .x15 = nodeLo0 right ∧ u8.getReg .x16 = nodeLo1 right ∧ u8.getReg .x17 = BitVec.ofNat 64 (nodeHiBit right) ∧
      RegsPreserved [.x5, .x12, .x13, .x14, .x15, .x16, .x17] s u8 ∧ (∀ a, u8.getMem a = s.getMem a) := by
    by_cases hev : idx % 2 = 0
    · have hu7cpc : u7c.pc = base + BitVec.ofNat 64 (4 * 146) := by
        simp only [hu7c, SymState.toState_pc, bvSymCOrdChk.res, E.eval, BinOp.eval, CmpOp.eval, bne,
          hx23, bv_ofNat_and1_eq0 idx (by omega), hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstEv := symRun_reloc bvSymCOrdEven bvIndepCOrdEven hsubOrdEven u7c hu7cpc
        (by simp only [Result.obligs, bvSymCOrdEven.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hregOC .x2 (by decide), hx2, hsp112_v, hsp120_v, hsp128_v, and_self])
      set u8 := bvSymCOrdEven.res.st.toState u7c _ with hu8
      refine ⟨u8, 9, le_rfl, Steps.of_eq (hstOrdChk.trans hstEv)
          (by simp [bvSymCOrdChk.res, bvSymCOrdEven.res]) (by simp [bvSymCOrdChk.res, bvSymCOrdEven.res]),
        by simp only [hu8, SymState.toState_pc, bvSymCOrdEven.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp [hu8, bvSymCOrdEven.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmemOC, hregOC .x2 (by decide), hx2, hgCur0, left, hev],
        by simp [hu8, bvSymCOrdEven.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmemOC, hregOC .x2 (by decide), hx2, hgCur1, left, hev],
        by simp [hu8, bvSymCOrdEven.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmemOC, hregOC .x2 (by decide), hx2, hgCur2, left, hev],
        by simp [hu8, bvSymCOrdEven.res, RegFile.get, E.eval, hregOC .x10 (by decide), hx10, right, hev],
        by simp [hu8, bvSymCOrdEven.res, RegFile.get, E.eval, hregOC .x11 (by decide), hx11, right, hev],
        by simp [hu8, bvSymCOrdEven.res, RegFile.get, E.eval, hregOC .x12 (by decide), hx12, right, hev],
        (hregOC.mono (by decide)).trans ((SymState.regsPreserved bvPresCOrdEven u7c _).mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil bvMemCOrdEven, hmemOC]⟩
    · have hu7cpc : u7c.pc = base + BitVec.ofNat 64 (4 * 153) := by
        simp only [hu7c, SymState.toState_pc, bvSymCOrdChk.res, E.eval, BinOp.eval, CmpOp.eval, bne,
          hx23, bv_ofNat_and1_eq0 idx (by omega), hev, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstOd := symRun_reloc bvSymCOrdOdd bvIndepCOrdOdd hsubOrdOdd u7c hu7cpc
        (by simp only [Result.obligs, bvSymCOrdOdd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hregOC .x2 (by decide), hx2, hsp112_v, hsp120_v, hsp128_v, and_self])
      set u8 := bvSymCOrdOdd.res.st.toState u7c _ with hu8
      refine ⟨u8, 8, by decide, Steps.of_eq (hstOrdChk.trans hstOd)
          (by simp [bvSymCOrdChk.res, bvSymCOrdOdd.res]) (by simp [bvSymCOrdChk.res, bvSymCOrdOdd.res]),
        by simp only [hu8, SymState.toState_pc, bvSymCOrdOdd.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp [hu8, bvSymCOrdOdd.res, RegFile.get, E.eval, hregOC .x10 (by decide), hx10, left, hev],
        by simp [hu8, bvSymCOrdOdd.res, RegFile.get, E.eval, hregOC .x11 (by decide), hx11, left, hev],
        by simp [hu8, bvSymCOrdOdd.res, RegFile.get, E.eval, hregOC .x12 (by decide), hx12, left, hev],
        by simp [hu8, bvSymCOrdOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmemOC, hregOC .x2 (by decide), hx2, hgCur0, right, hev],
        by simp [hu8, bvSymCOrdOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmemOC, hregOC .x2 (by decide), hx2, hgCur1, right, hev],
        by simp [hu8, bvSymCOrdOdd.res, RegFile.get, E.eval, BinOp.eval, Addr.eval, hmemOC, hregOC .x2 (by decide), hx2, hgCur2, right, hev],
        (hregOC.mono (by decide)).trans ((SymState.regsPreserved bvPresCOrdOdd u7c _).mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil bvMemCOrdOdd, hmemOC]⟩
  obtain ⟨u8, stO, hstO_le, hstO, hu8pc, hu8_12, hu8_13, hu8_14, hu8_15, hu8_16, hu8_17, hregO, hmemO⟩ := hord
  -- `[159]` `srli s7` + `[160]` `jal zero` into the stub, stub `[0..8]` (node header, `bne s10`)
  have hsubTw : ∀ i n, i + n ≤ 24 →
      CodeAt image (base + BitVec.ofNat 64 (4 * (550 + i))) (sliceCode CODE_pr_tweak_VF i n) := by
    intro i n hin
    have hlen : CODE_pr_tweak_VF.length = 24 := rfl
    have h := CodeAt.sub htw i n (by omega)
    rwa [BitVec.add_assoc, bv_ofNat_add, show 4 * 550 + 4 * i = 4 * (550 + i) by omega] at h
  have hsubTwA : CodeAt image (base + BitVec.ofNat 64 (4 * 550)) bvTwA := hsubTw 0 9 (by decide)
  have hsubTwB : CodeAt image (base + BitVec.ofNat 64 (4 * 559)) bvTwB := hsubTw 9 1 (by decide)
  have hsubTwC : CodeAt image (base + BitVec.ofNat 64 (4 * 560)) bvTwC := hsubTw 10 14 (by decide)
  have hsubTwJ : CodeAt image (base + BitVec.ofNat 64 (4 * 573)) bvTwJ := hsubTw 23 1 (by decide)
  have hstMg := symRun_reloc bvSymCMerge bvIndepCMerge hsubMerge u8 hu8pc
    (by simp [Result.obligs, bvSymCMerge.res, Oblig.all])
  set u9a := bvSymCMerge.res.st.toState u8 _ with hu9a
  have hu9apc : u9a.pc = base + BitVec.ofNat 64 (4 * 550) := by
    simp only [hu9a, SymState.toState_pc, bvSymCMerge.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregMg : RegsPreserved [.x23] u8 u9a := SymState.regsPreserved bvPresCMerge u8 _
  have hmem9a : ∀ a, u9a.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil bvMemCMerge, hmemO]
  have hu9a_23 : u9a.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hu9a, SymState.toState_getReg, bvSymCMerge.res, RegFile.get, E.eval, BinOp.eval,
      hregO .x23 (by decide), hx23, show (1#64 : Word).toNat % 64 = 1 from rfl]
    exact bv_shr_ofNat_eq idx 1 (by omega)
  have hx9a : u9a.getReg .x9 = BitVec.ofNat 64 ri := by rw [hregMg .x9 (by decide), hregO .x9 (by decide), hx9]
  have hx26a : u9a.getReg .x26 = BitVec.ofNat 64 d := by rw [hregMg .x26 (by decide), hregO .x26 (by decide), hx26]
  have hx24a : u9a.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)) := by
    rw [hregMg .x24 (by decide), hregO .x24 (by decide), hx24]
  have hx8a : u9a.getReg .x8 = BitVec.ofNat 64 gd.posNat := by rw [hregMg .x8 (by decide), hregO .x8 (by decide), hx8]
  have hstTA := symRun_reloc bvSymTwA bvIndepTwA hsubTwA u9a hu9apc
    (by simp [Result.obligs, bvSymTwA.res, Oblig.all])
  set u9b := bvSymTwA.res.st.toState u9a _ with hu9b
  have hregTA : RegsPreserved [.x5, .x10, .x11] u9a u9b := SymState.regsPreserved bvPresTwA u9a _
  have hmem9b : ∀ a, u9b.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil bvMemTwA, hmem9a]
  have hb10 : u9b.getReg .x10 = packHdr0 0 KIND_BGS_NODE ri (idx / 2) d 0 0 := by
    simp only [hu9b, SymState.toState_getReg, bvSymTwA.res, RegFile.get, E.eval, BinOp.eval,
      hx9a, hu9a_23, hx26a,
      show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
      show (28#64 : Word).toNat % 64 = 28 from rfl]
    exact packHdr0_bgsNode_rv64 ri (idx / 2) d (by omega) (by omega) (by omega)
  have hb11 : u9b.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)) := by
    simp [hu9b, bvSymTwA.res, RegFile.get, E.eval, hx24a]
  have hreg8b : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x23, .x28, .x29] u8 u9b :=
    (hregMg.mono (by decide)).trans (hregTA.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hsetup : ∃ u9 : MachineState, ∃ stS : Nat, stS ≤ 26 ∧ Steps image u8 stS stS u9 ∧
      u9.pc = base + BitVec.ofNat 64 (4 * 168) ∧
      u9.getReg .x10 = packHdr0 0 (lfK ri d) (lfLy ri d) (lfI1 gd ri d idx) (lfI2 ri d) 0 0 ∧
      u9.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner (lfLy ri d))) ∧
      u9.getReg .x23 = BitVec.ofNat 64 (idx / 2) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x23, .x28, .x29] u8 u9 ∧
      (∀ a, u9.getMem a = s.getMem a) := by
    -- the `jal zero` at stub `[23]`, from any state there
    have hjump : ∀ v : MachineState, v.pc = base + BitVec.ofNat 64 (4 * 573) →
        ∃ w : MachineState, Steps image v 1 1 w ∧ w.pc = base + BitVec.ofNat 64 (4 * 168) ∧
          (∀ r, w.getReg r = v.getReg r) ∧ (∀ a, w.getMem a = v.getMem a) := fun v hvpc => by
      have hstJ := symRun_reloc bvSymTwJ bvIndepTwJ hsubTwJ v hvpc
        (by simp [Result.obligs, bvSymTwJ.res, Oblig.all])
      refine ⟨_, Steps.of_eq hstJ (by simp [bvSymTwJ.res]) (by simp [bvSymTwJ.res]),
        by simp only [SymState.toState_pc, bvSymTwJ.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        fun r => SymState.regsPreserved bvPresTwJ v _ r (by simp),
        SymState.memEq_of_nil bvMemTwJ v _⟩
    by_cases hd0 : d = 0
    · have hbd : (BitVec.ofNat 64 d == 0#64) = true := by rw [bv_ofNat_beq0 d (by omega)]; simp [hd0]
      by_cases hr0 : ri = 0
      · -- `d = 0 ∧ ri = 0`: round-0 root merge, `beq s1` skips the leaf code
        have hc : ¬(ri ≠ 0 ∧ d = 0) := fun h => h.1 hr0
        have hbr : (BitVec.ofNat 64 ri == 0#64) = true := by rw [bv_ofNat_beq0 ri (by omega)]; simp [hr0]
        have hu9bpc : u9b.pc = base + BitVec.ofNat 64 (4 * 559) := by
          simp only [hu9b, SymState.toState_pc, bvSymTwA.res, E.eval, CmpOp.eval, bne, hx26a,
            hbd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hstTB := symRun_reloc bvSymTwB bvIndepTwB hsubTwB u9b hu9bpc
          (by simp [Result.obligs, bvSymTwB.res, Oblig.all])
        set u9c := bvSymTwB.res.st.toState u9b _ with hu9c
        have hregTB : ∀ r, u9c.getReg r = u9b.getReg r := fun r => SymState.regsPreserved bvPresTwB u9b _ r (by simp)
        have hu9cpc : u9c.pc = base + BitVec.ofNat 64 (4 * 573) := by
          simp only [hu9c, SymState.toState_pc, bvSymTwB.res, E.eval, CmpOp.eval,
            hregTA .x9 (by decide), hx9a, hbr, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨u9, hstJ, hu9pc, hregJ, hmemJ⟩ := hjump u9c hu9cpc
        refine ⟨u9, 13, by decide,
          Steps.of_eq (hstMg.trans (hstTA.trans (hstTB.trans hstJ)))
            (by simp [bvSymCMerge.res, bvSymTwA.res, bvSymTwB.res]) (by simp [bvSymCMerge.res, bvSymTwA.res, bvSymTwB.res]),
          hu9pc, ?_, ?_, ?_, ?_, fun a => by rw [hmemJ, hu9c, SymState.memEq_of_nil bvMemTwB, hmem9b]⟩
        · rw [hregJ, hregTB, hb10]; simp only [lfK, lfLy, lfI1, lfI2, if_neg hc]
        · rw [hregJ, hregTB, hb11]; simp only [lfLy, if_neg hc]
        · rw [hregJ, hregTB, hregTA .x23 (by decide), hu9a_23]
        · exact fun r hr => by rw [hregJ, hregTB]; exact hreg8b r hr
      · -- `d = 0 ∧ ri ≠ 0`: the folded kind-4 leaf of round `ri - 1`
        have hc : ri ≠ 0 ∧ d = 0 := ⟨hr0, hd0⟩
        have hbr : (BitVec.ofNat 64 ri == 0#64) = false := by rw [bv_ofNat_beq0 ri (by omega)]; simp [hr0]
        have hu9bpc : u9b.pc = base + BitVec.ofNat 64 (4 * 559) := by
          simp only [hu9b, SymState.toState_pc, bvSymTwA.res, E.eval, CmpOp.eval, bne, hx26a,
            hbd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hstTB := symRun_reloc bvSymTwB bvIndepTwB hsubTwB u9b hu9bpc
          (by simp [Result.obligs, bvSymTwB.res, Oblig.all])
        set u9c := bvSymTwB.res.st.toState u9b _ with hu9c
        have hregTB : ∀ r, u9c.getReg r = u9b.getReg r := fun r => SymState.regsPreserved bvPresTwB u9b _ r (by simp)
        have hmem9c : ∀ a, u9c.getMem a = s.getMem a := fun a => by rw [hu9c, SymState.memEq_of_nil bvMemTwB, hmem9b]
        have hu9cpc : u9c.pc = base + BitVec.ofNat 64 (4 * 560) := by
          simp only [hu9c, SymState.toState_pc, bvSymTwB.res, E.eval, CmpOp.eval,
            hregTA .x9 (by decide), hx9a, hbr, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hx9c : u9c.getReg .x9 = BitVec.ofNat 64 ri := by rw [hregTB, hregTA .x9 (by decide), hx9a]
        have hx8c : u9c.getReg .x8 = BitVec.ofNat 64 gd.posNat := by rw [hregTB, hregTA .x8 (by decide), hx8a]
        have hsubri : BitVec.ofNat 64 ri + 18446744073709551615#64 = BitVec.ofNat 64 (ri - 1) := by
          rw [show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
            bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
        have hshl3 : BitVec.ofNat 64 (ri - 1) <<< 3 = BitVec.ofNat 64 (8 * (ri - 1)) := by
          rw [bv_shl_ofNat_eq _ 3 (by decide) (by omega), show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
        have hlfA : BitVec.ofNat 64 (8 * (ri - 1)) + 4384#64 = ADDR_LEAVES + BitVec.ofNat 64 (8 * (ri - 1)) :=
          BitVec.add_comm _ _
        have howA : BitVec.ofNat 64 (8 * (ri - 1)) + 4480#64 = ADDR_OWNERS + BitVec.ofNat 64 (8 * (ri - 1)) :=
          BitVec.add_comm _ _
        have hlfA' : (4384#64 : Word) + BitVec.ofNat 64 (8 * (ri - 1)) = ADDR_LEAVES + BitVec.ofNat 64 (8 * (ri - 1)) := rfl
        have howA' : (4480#64 : Word) + BitVec.ofNat 64 (8 * (ri - 1)) = ADDR_OWNERS + BitVec.ofNat 64 (8 * (ri - 1)) := rfl
        have hlf_toNat : (ADDR_LEAVES + BitVec.ofNat 64 (8 * (ri - 1))).toNat = 0x1120 + 8 * (ri - 1) := by
          rw [BitVec.toNat_add, show ADDR_LEAVES.toNat = 0x1120 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        have how_toNat : (ADDR_OWNERS + BitVec.ofNat 64 (8 * (ri - 1))).toNat = 0x1180 + 8 * (ri - 1) := by
          rw [BitVec.toNat_add, show ADDR_OWNERS.toNat = 0x1180 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        have hlf_v : accessValid (ADDR_LEAVES + BitVec.ofNat 64 (8 * (ri - 1))) 8 = true :=
          accessValid_of_nat _ 8 (by rw [hlf_toNat]; unfold MEMORY_BYTES; omega) (by rw [hlf_toNat]; omega)
        have how_v : accessValid (ADDR_OWNERS + BitVec.ofNat 64 (8 * (ri - 1))) 8 = true :=
          accessValid_of_nat _ 8 (by rw [how_toNat]; unfold MEMORY_BYTES; omega) (by rw [how_toNat]; omega)
        have hlfM : u9c.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * (ri - 1))) = BitVec.ofNat 64 (gd.leaf (ri - 1)) := by
          rw [hmem9c]; exact (hrow hr0).1
        have howM : u9c.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * (ri - 1))) = BitVec.ofNat 64 (gd.owner (ri - 1)) := by
          rw [hmem9c]; exact (hrow hr0).2
        have hstTC := symRun_reloc bvSymTwC bvIndepTwC hsubTwC u9c hu9cpc
          (by simp only [Result.obligs, bvSymTwC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
                hx9c, hsubri, show (3#64 : Word).toNat % 64 = 3 from rfl, hshl3, hlfA, howA, hlfA', howA',
                BitVec.add_zero, hlf_v, how_v, and_self, and_true])
        set u9 := bvSymTwC.res.st.toState u9c _ with hu9
        have hregTC : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28, .x29] u9c u9 :=
          SymState.regsPreserved bvPresTwC u9c _
        refine ⟨u9, 26, by decide,
          Steps.of_eq (hstMg.trans (hstTA.trans (hstTB.trans hstTC)))
            (by simp [bvSymCMerge.res, bvSymTwA.res, bvSymTwB.res, bvSymTwC.res])
            (by simp [bvSymCMerge.res, bvSymTwA.res, bvSymTwB.res, bvSymTwC.res]),
          by simp only [hu9, SymState.toState_pc, bvSymTwC.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          ?_, ?_, ?_, ?_, fun a => by rw [hu9, SymState.memEq_of_nil bvMemTwC, hmem9c]⟩
        · simp only [lfK, lfLy, lfI1, lfI2, if_pos hc]
          simp only [hu9, SymState.toState_getReg, bvSymTwC.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
            hx9c, hsubri, show (3#64 : Word).toNat % 64 = 3 from rfl, hshl3, hlfA, howA, hlfA', howA',
            BitVec.add_zero, hlfM, show (12#64 : Word).toNat % 64 = 12 from rfl,
            show (16#64 : Word).toNat % 64 = 16 from rfl]
          exact packHdr0_bgsLeafGL_rv64 (ri - 1) (gd.leaf (ri - 1)) (by omega)
            (lt_trans (gd_leaf_lt gd (ri - 1)) (by decide))
        · simp only [lfLy, if_pos hc]
          simp only [hu9, SymState.toState_getReg, bvSymTwC.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
            hx9c, hx8c, hsubri, show (3#64 : Word).toNat % 64 = 3 from rfl, hshl3, hlfA, howA, hlfA', howA',
            BitVec.add_zero, howM, show (48#64 : Word).toNat % 64 = 48 from rfl]
          exact bgsWord1_rv64 gd.posNat (gd.owner (ri - 1)) (gd_pos_lt gd)
            (lt_trans (gd_owner_lt gd (ri - 1)) (by decide))
        · rw [hregTC .x23 (by decide), hregTB, hregTA .x23 (by decide), hu9a_23]
        · exact fun r hr => by
            rw [hregTC r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
              hregTB]
            exact hreg8b r hr
    · -- `d ≠ 0`: owner-tree node, `bne s10` skips the leaf code
      have hc : ¬(ri ≠ 0 ∧ d = 0) := fun h => hd0 h.2
      have hbd : (BitVec.ofNat 64 d == 0#64) = false := by rw [bv_ofNat_beq0 d (by omega)]; simp [hd0]
      have hu9bpc : u9b.pc = base + BitVec.ofNat 64 (4 * 573) := by
        simp only [hu9b, SymState.toState_pc, bvSymTwA.res, E.eval, CmpOp.eval, bne, hx26a,
          hbd, Bool.not_false, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨u9, hstJ, hu9pc, hregJ, hmemJ⟩ := hjump u9b hu9bpc
      refine ⟨u9, 12, by decide,
        Steps.of_eq (hstMg.trans (hstTA.trans hstJ))
          (by simp [bvSymCMerge.res, bvSymTwA.res]) (by simp [bvSymCMerge.res, bvSymTwA.res]),
        hu9pc, ?_, ?_, ?_, ?_, fun a => by rw [hmemJ, hmem9b]⟩
      · rw [hregJ, hb10]; simp only [lfK, lfLy, lfI1, lfI2, if_neg hc]
      · rw [hregJ, hb11]; simp only [lfLy, if_neg hc]
      · rw [hregJ, hregTA .x23 (by decide), hu9a_23]
      · exact fun r hr => by rw [hregJ]; exact hreg8b r hr
  obtain ⟨u9, stS, hstS_le, hstS, hu9pc, hu9_10, hu9_11, hu9_23, hregS, hmem9⟩ := hsetup
  have hf168 : fetch image u9 = some (.base (.JAL .x1 (-4428#21))) := by
    rw [CodeAt.fetch_at hcode 168 0xeb5fe0ef#32 bv_insn_168 u9 hu9pc]; rfl
  have hj168 := Steps.of_jal_ra hf168
  set u9j := (u9.setReg .x1 (u9.pc + 4#64)).setPC (u9.pc + signExtend21 (-4428#21)) with hu9j
  have hu9jpc : u9j.pc = base - 0xeac#64 := by
    rw [hu9j]; change u9.pc + signExtend21 (-4428#21) = _
    rw [hu9pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 168) + signExtend21 (-4428#21) = -0xeac#64 by decide,
      BitVec.sub_eq_add_neg]
  have hu9j_ra : u9j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 169) := by
    rw [hu9j, jal_getReg_x1, hu9pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 168) + 4#64 = BitVec.ofNat 64 (4 * 169) from rfl]
    exact bv_ret_align hcode 169
  have hhmm_sim := hashMergeM_spec hhmm u9j hu9jpc (lfK ri d) (lfLy ri d)
    (bgsWord1 gd.posNat 0 (gd.owner (lfLy ri d))) (lfI1 gd ri d idx) (lfI2 ri d) left right
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide), hu9_10])
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide), hu9_11])
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide), hregS .x12 (by decide), hu8_12])
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide), hregS .x13 (by decide), hu8_13])
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide), hregS .x14 (by decide), hu8_14])
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide), hregS .x15 (by decide), hu8_15])
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide), hregS .x16 (by decide), hu8_16])
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide), hregS .x17 (by decide), hu8_17])
  have hstPre3 : Steps image s (stO + stS + 1) (stO + stS + 1) u9j :=
    Steps.of_eq (hstO.trans (hstS.trans hj168)) (by omega) (by omega)
  have hregJ : RegsPreserved [.x1] u9 u9j := fun r hr => by rw [hu9j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
  rw [lf_step_ideal gd ri d idx left right]
  refine SimRun.bind_to (SimRun.steps_then hstPre3 hhmm_sim) (k2 := 23) (fun u10 mh c3 hP3 _ => by
    obtain ⟨c3', ⟨hu10pc, hm0, hm8, hm16, _, hregHM, hmemHM, hc3'_eq⟩, _, hc3_eq⟩ := hP3
    rw [hu9j_ra] at hu10pc
    have hreg_s10 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23,
        .x28, .x29] s u10 :=
      (((hregO.mono (by decide)).trans (hregS.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregJ.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregHM.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu10_23 : u10.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
      rw [hregHM .x23 (by decide), hu9j, jal_getReg_ne _ _ _ (by decide), hu9_23]
    set nxt : Node := if ri = 0 ∧ d = 0 then merkleNodeOf mh else chainNodeOf mh
    have hstRedChk := symRun_reloc bvSymCRedChk bvIndepCRedChk hsubRedChk u10 hu10pc
      (by simp [Result.obligs, bvSymCRedChk.res, Oblig.all])
    set u10c := bvSymCRedChk.res.st.toState u10 _ with hu10c
    have hregRC : RegsPreserved [.x5] u10 u10c := SymState.regsPreserved bvPresCRedChk u10 _
    have hmemRC : ∀ a, u10c.getMem a = u10.getMem a := SymState.memEq_of_nil bvMemCRedChk u10 _
    have hred : ∃ u11 : MachineState, ∃ stR cycR : Nat, stR ≤ 17 ∧ cycR ≤ 20 ∧
        Steps image u10 stR cycR u11 ∧ u11.pc = base + BitVec.ofNat 64 (4 * 175) ∧
        u11.getReg .x10 = nodeLo0 nxt ∧ u11.getReg .x11 = nodeLo1 nxt ∧
        u11.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13] u10 u11 ∧ (∀ a, u11.getMem a = u10.getMem a) := by
      by_cases h00 : ri = 0 ∧ d = 0
      · have hu10cpc : u10c.pc = base + BitVec.ofNat 64 (4 * 171) := by
          simp only [hu10c, SymState.toState_pc, bvSymCRedChk.res, E.eval, BinOp.eval, CmpOp.eval, bne,
            hreg_s10 .x9 (by decide), hreg_s10 .x26 (by decide), hx9, hx26]
          rw [show bgsRoundL ri - 1 - k = d from rfl, bv_or_eq_zero_iff ri d (by omega) (by omega)]
          simp only [h00, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hf171 : fetch image u10c = some (.base (.JAL .x1 (-4492#21))) := by
          rw [CodeAt.fetch_at hcode 171 0xe75fe0ef#32 bv_insn_171 u10c hu10cpc]; rfl
        have hj171 := Steps.of_jal_ra hf171
        set u10j := (u10c.setReg .x1 (u10c.pc + 4#64)).setPC (u10c.pc + signExtend21 (-4492#21)) with hu10j
        have hu10jpc : u10j.pc = base - 0xee0#64 := by
          rw [hu10j]; change u10c.pc + signExtend21 (-4492#21) = _
          rw [hu10cpc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 171) + signExtend21 (-4492#21) = -0xee0#64 by decide,
            BitVec.sub_eq_add_neg]
        have hu10j_ra : u10j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 172) := by
          rw [hu10j, jal_getReg_x1, hu10cpc, BitVec.add_assoc,
            show BitVec.ofNat 64 (4 * 171) + 4#64 = BitVec.ofNat 64 (4 * 172) from rfl]
          exact bv_ret_align hcode 172
        obtain ⟨u10m, hstM, hu10mpc, hu10m_10, hu10m_11, hu10m_12, hregM, hmemM⟩ :=
          houtNodeM_spec hhnm u10j hu10jpc mh
            (by rw [hu10j, jal_getMem, hmemRC, hm0]) (by rw [hu10j, jal_getMem, hmemRC, hm8]) (by rw [hu10j, jal_getMem, hmemRC, hm16])
        rw [hu10j_ra] at hu10mpc
        have hstSk := symRun_reloc bvSymCSkipC1 bvIndepCSkipC1 hsubSkipC1 u10m hu10mpc
          (by simp [Result.obligs, bvSymCSkipC1.res, Oblig.all])
        set u11 := bvSymCSkipC1.res.st.toState u10m _ with hu11
        have hregSk : ∀ r, u11.getReg r = u10m.getReg r := fun r => SymState.regsPreserved bvPresCSkipC1 u10m _ r (by simp)
        refine ⟨u11, 17, 20, le_rfl, le_rfl, Steps.of_eq (hstRedChk.trans (hj171.trans (hstM.trans hstSk)))
            (by simp [bvSymCRedChk.res, bvSymCSkipC1.res]) (by simp [bvSymCRedChk.res, bvSymCSkipC1.res]),
          by simp only [hu11, SymState.toState_pc, bvSymCSkipC1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by rw [hregSk, hu10m_10]; simp [nxt, h00],
          by rw [hregSk, hu10m_11]; simp [nxt, h00],
          by rw [hregSk, hu10m_12]; simp [nxt, h00],
          fun r hr => by
            rw [hregSk, hregM r (by intro h; apply hr; simp [houtNodeC1Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
                hu10j, jal_getReg_ne _ _ _ (by intro h; apply hr; subst h; decide),
                hregRC r (by intro h; apply hr; simp at h; subst h; decide)],
          fun a => by rw [SymState.memEq_of_nil bvMemCSkipC1, hmemM, hu10j, jal_getMem, hmemRC]⟩
      · have hu10cpc : u10c.pc = base + BitVec.ofNat 64 (4 * 173) := by
          simp only [hu10c, SymState.toState_pc, bvSymCRedChk.res, E.eval, BinOp.eval, CmpOp.eval, bne,
            hreg_s10 .x9 (by decide), hreg_s10 .x26 (by decide), hx9, hx26]
          rw [show bgsRoundL ri - 1 - k = d from rfl, bv_or_eq_zero_iff ri d (by omega) (by omega)]
          simp only [h00, decide_false, Bool.not_false, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hst167 := symRun_reloc bvSymCSet167 bvIndepCSet167 hsubSet167 u10c hu10cpc
          (by simp [Result.obligs, bvSymCSet167.res, Oblig.all])
        set u10s := bvSymCSet167.res.st.toState u10c _ with hu10s
        have hu10spc : u10s.pc = base + BitVec.ofNat 64 (4 * 174) := by
          simp only [hu10s, SymState.toState_pc, bvSymCSet167.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hregS167 : RegsPreserved [.x13] u10c u10s := SymState.regsPreserved bvPresCSet167 u10c _
        have hmemS167 : ∀ a, u10s.getMem a = u10.getMem a := fun a => by rw [SymState.memEq_of_nil bvMemCSet167, hmemRC]
        have hf174 : fetch image u10s = some (.base (.JAL .x1 (-4552#21))) := by
          rw [CodeAt.fetch_at hcode 174 0xe39fe0ef#32 bv_insn_174 u10s hu10spc]; rfl
        have hj174 := Steps.of_jal_ra hf174
        set u10j := (u10s.setReg .x1 (u10s.pc + 4#64)).setPC (u10s.pc + signExtend21 (-4552#21)) with hu10j
        have hu10jpc : u10j.pc = base - 0xf10#64 := by
          rw [hu10j]; change u10s.pc + signExtend21 (-4552#21) = _
          rw [hu10spc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 174) + signExtend21 (-4552#21) = -0xf10#64 by decide,
            BitVec.sub_eq_add_neg]
        have hu10j_ra : u10j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 175) := by
          rw [hu10j, jal_getReg_x1, hu10spc, BitVec.add_assoc,
            show BitVec.ofNat 64 (4 * 174) + 4#64 = BitVec.ofNat 64 (4 * 175) from rfl]
          exact bv_ret_align hcode 175
        obtain ⟨u11, hstC1, hu11pc, hu11_10, hu11_11, hu11_12, hregC1, hmemC1⟩ :=
          houtNodeChain_spec hhnc1 u10j hu10jpc mh
            (by rw [hu10j, jal_getReg_ne _ _ _ (by decide)]; simp [hu10s, bvSymCSet167.res, RegFile.get, E.eval])
            (by rw [hu10j, jal_getMem, hmemS167, hm0]) (by rw [hu10j, jal_getMem, hmemS167, hm8]) (by rw [hu10j, jal_getMem, hmemS167, hm16])
        rw [hu10j_ra] at hu11pc
        refine ⟨u11, 16, 19, by decide, by decide, Steps.of_eq (hstRedChk.trans (hst167.trans (hj174.trans hstC1)))
            (by simp [bvSymCRedChk.res, bvSymCSet167.res]) (by simp [bvSymCRedChk.res, bvSymCSet167.res]),
          hu11pc, by rw [hu11_10]; simp [nxt, h00], by rw [hu11_11]; simp [nxt, h00], by rw [hu11_12]; simp [nxt, h00],
          fun r hr => by
            rw [hregC1 r (by intro h; apply hr; simp [houtNodeC1Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
                hu10j, jal_getReg_ne _ _ _ (by intro h; apply hr; subst h; decide),
                hregS167 r (by intro h; apply hr; simp at h; subst h; decide),
                hregRC r (by intro h; apply hr; simp at h; subst h; decide)],
          fun a => by rw [hmemC1, hu10j, jal_getMem, hmemS167]⟩
    obtain ⟨u11, stR, cycR, hstR_le, hcycR_le, hstR, hu11pc, hu11_10, hu11_11, hu11_12, hregR, hmemR⟩ := hred
    have hstEnd := symRun_reloc bvSymCEnd bvIndepCEnd hsubEnd u11 hu11pc
      (by simp [Result.obligs, bvSymCEnd.res, Oblig.all])
    set t := bvSymCEnd.res.st.toState u11 _ with ht
    have hregEnd : RegsPreserved [.x18, .x19, .x20, .x25] u11 t := SymState.regsPreserved bvPresCEnd u11 _
    have hadd1 : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := bv_ofNat_add k 1
    have hult : (BitVec.ofNat 64 (k + 1)).ult (BitVec.ofNat 64 L) = decide (k + 1 < L) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    have hstFin : Steps image u10 (stR + 5) (cycR + 5) t :=
      Steps.of_eq (hstR.trans hstEnd) (by simp [bvSymCEnd.res]) (by simp [bvSymCEnd.res])
    refine (SimRun.of_steps_val nxt hstFin).conseq (by clear * - hstR_le; omega) ?_
    rintro t' nxt' c4 ⟨rfl, rfl, rfl⟩ _
    have hregAll : RegsPreserved bvClimbP3Clob s t :=
      ((hreg_s10.mono (by decide)).trans (hregR.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregEnd.mono (by decide)) (fun _ h => h) (fun _ h => h)
    refine ⟨?_,
      by simp [ht, bvSymCEnd.res, RegFile.get, E.eval, hu11_10],
      by simp [ht, bvSymCEnd.res, RegFile.get, E.eval, hu11_11],
      by simp [ht, bvSymCEnd.res, RegFile.get, E.eval, hu11_12],
      by rw [hregEnd .x23 (by decide), hregR .x23 (by decide), hu10_23],
      by simp only [ht, SymState.toState_getReg, bvSymCEnd.res, RegFile.get, E.eval, BinOp.eval,
           hregR .x25 (by decide), hreg_s10 .x25 (by decide), hx25, hadd1],
      hregAll,
      fun a ha => by rw [SymState.memEq_of_nil bvMemCEnd, hmemR, hmemHM a (by simpa [hashBufRange] using ha), hu9j, jal_getMem, hmem9],
      by simp only [hc3_eq, hc3'_eq, ExecCost.add, ExecCost.zero]; clear * - hstO_le hstS_le hstR_le; omega,
      by simp only [hc3_eq, hc3'_eq, ExecCost.add, ExecCost.zero, ORACLE_QUERY_RISCV_CYCLES]; clear * - hstO_le hstS_le hcycR_le; omega,
      by simp only [hc3_eq, hc3'_eq, ExecCost.add, ExecCost.zero],
      by simp only [hc3_eq, hc3'_eq, ExecCost.add, ExecCost.zero]⟩
    · simp only [ht, SymState.toState_pc, bvSymCEnd.res, E.eval, BinOp.eval, CmpOp.eval,
        hregR .x25 (by decide), hregR .x21 (by decide), hreg_s10 .x25 (by decide), hreg_s10 .x21 (by decide),
        hx25, hx21, hadd1]
      rw [show BitVec.ofNat 64 (bgsRoundL ri) = BitVec.ofNat 64 L from rfl, hult]
      by_cases hn : k + 1 < L
      · simp only [hn, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl)
    (by clear * - hstO_le hstS_le; omega)

/-- Single iteration of `bv_climb_loop` (`[91..179]`), composing Parts 1–3. -/
theorem bv_climb_iter_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (htw : CodeAt image (base + BitVec.ofNat 64 (4 * 550)) CODE_pr_tweak_VF)
    (hrc : CodeAt image (base - 0xe5c#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0xeac#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xf10#64) CODE_hout_node_c1)
    (hhnm : CodeAt image (base - 0xee0#64) CODE_hout_nodem)
    (_hbase4 : base.toNat % 4 = 0)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 - 144 ≤ sp.toNat) (hspHi : sp.toNat + 144 ≤ RODATA_LO)
    (gd : GoodDigest) (p : ParsedSig) (ri k idx : Nat) (cur : Node)
    (hri : ri < 12) (hk : k < bgsRoundL ri) (hidx : idx < 16)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p) (hrow : LfRows s gd ri)
    (hdigs : ∀ i < (bgsShapeOf (bgsSh ri)).m,
      s.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0))
    (hshMem : s.getMem (sp + 104#64) = BitVec.ofNat 64 (bgsSh ri))
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 91))
    (hx2 : s.getReg .x2 = sp)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 gd.posNat)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 ri)
    (hx18 : s.getReg .x18 = nodeLo0 cur)
    (hx19 : s.getReg .x19 = nodeLo1 cur)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (nodeHiBit cur))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (bgsRoundL ri))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 k) :
    let L := bgsRoundL ri
    let d := L - 1 - k
    let cap := bgsRoundCap ri d
    let ed := (gd.roundDigits ri).getD d 0
    SimRun image s (bvClimbStepM gd p ri k idx cur) (185 + 19 * (cap + ed))
      (fun t nxt c =>
        t.pc = (if k + 1 < L then base + BitVec.ofNat 64 (4 * 91) else base + BitVec.ofNat 64 (4 * 180)) ∧
        t.getReg .x18 = nodeLo0 nxt ∧
        t.getReg .x19 = nodeLo1 nxt ∧
        t.getReg .x20 = BitVec.ofNat 64 (nodeHiBit nxt) ∧
        t.getReg .x23 = BitVec.ofNat 64 (idx / 2) ∧
        t.getReg .x25 = BitVec.ofNat 64 (k + 1) ∧
        RegsPreserved bvClimbClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (sp.toNat + 112, sp.toNat + 136)] s t ∧
        c.steps ≤ 185 + 19 * (cap + ed) ∧
        c.cycles ≤ 166 + 151 * (cap + ed + 1) ∧
        c.blocks = cap + ed + 1 ∧
        c.calls = cap + ed + 1) := by
  intro L d cap ed
  have hp1 := bv_climb_part1_spec hcode hrc hsp8 hspLo hspHi gd ri k idx cur hri hk hidx s hro hshMem
    hpc hx2 hx9 hx18 hx19 hx20 hx21 hx23 hx24 hx25
  refine SimRun.bind_to hp1 (k2 := 135 + 19 * ed) (fun u4 gCur c1 hP1 _ => by
    obtain ⟨hu4pc, hu4_10, hu4_11, hu4_12, hu4_26, hu4_27, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩ := hP1
    have hsig4 : SigInMem u4 p := hsig.of_memEqOutside hmem1
      (by intro r hr; simp at hr; subst hr; decide) (by intro r hr; simp at hr; subst hr; decide)
    have hdigs4 : ∀ i < (bgsShapeOf (bgsSh ri)).m,
        u4.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0) := by
      intro i hi
      have hm4 : (bgsShapeOf (bgsSh ri)).m ≤ 4 := (bgsShape_bounds (bgsSh ri) (bgsSh_lt3 ri)).1
      have ha : (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1240 + 8 * i := by
        rw [BitVec.toNat_add, show ADDR_BGS_DIGS.toNat = 0x1240 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
      rw [hmem1 _ (by intro r hr; simp at hr; subst hr; rw [ha]; omega)]; exact hdigs i hi
    have hp2 := bv_climb_part2_spec hcode hrc hsp8 hspLo hspHi gd p ri d idx gCur hri (by omega) hidx
      u4 hsig4 hdigs4 hu4pc (by rw [hreg1 .x2 (by decide), hx2]) (by rw [hreg1 .x9 (by decide), hx9])
      hu4_10 hu4_11 hu4_12 (by rw [hreg1 .x23 (by decide), hx23]) (by rw [hreg1 .x24 (by decide), hx24])
      hu4_26 hu4_27
    refine SimRun.bind_to hp2 (k2 := 80) (fun u7 gSib c2 hP2 _ => by
      obtain ⟨hu7pc, hu7_10, hu7_11, hu7_12, hg0, hg1, hg2, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩ := hP2
      have hrow7 : LfRows u7 gd ri :=
        (hrow.of_memEqOutside hri hmem1 (by
          intro rng hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm; right; decide)).of_memEqOutside
          hri hmem2 (by
          intro rng hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · right; decide
          · left; show 0x11e0 ≤ sp.toNat + 112; omega)
      have hp3 := bv_climb_part3_spec hcode htw hhmm hhnc1 hhnm hsp8 hspLo hspHi gd ri k idx gCur gSib hri hk hidx
        u7 hrow7 hg0 hg1 hg2 hu7pc
        (by rw [hreg2 .x2 (by decide), hreg1 .x2 (by decide), hx2])
        (by rw [hreg2 .x8 (by decide), hreg1 .x8 (by decide), hx8])
        (by rw [hreg2 .x9 (by decide), hreg1 .x9 (by decide), hx9])
        hu7_10 hu7_11 hu7_12
        (by rw [hreg2 .x21 (by decide), hreg1 .x21 (by decide), hx21])
        (by rw [hreg2 .x23 (by decide), hreg1 .x23 (by decide), hx23])
        (by rw [hreg2 .x24 (by decide), hreg1 .x24 (by decide), hx24])
        (by rw [hreg2 .x25 (by decide), hreg1 .x25 (by decide), hx25])
        (by rw [hreg2 .x26 (by decide), hu4_26])
      refine hp3.conseq le_rfl ?_
      rintro t nxt c3 ⟨htpc, ht18, ht19, ht20, ht23, ht25, hreg3, hmem3, hst3, hcyc3, hblk3, hcal3⟩ _
      have hregAll : RegsPreserved bvClimbClob s t :=
        ((hreg1.mono (by decide)).trans (hreg2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hreg3.mono (by decide)) (fun _ h => h) (fun _ h => h)
      refine ⟨htpc, ht18, ht19, ht20, ht23, ht25, hregAll,
        fun a ha => by
          rw [hmem3 a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp)),
              hmem2 a ha, hmem1 a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp))],
        by simp only [ExecCost.add]; dsimp only [L, d, cap, ed] at hst1 hst2 hst3 ⊢; omega,
        by simp only [ExecCost.add]; dsimp only [L, d, cap, ed] at hcyc1 hcyc2 hcyc3 ⊢; omega,
        by simp only [ExecCost.add, hblk1, hblk2, hblk3]; dsimp only [L, d, cap, ed]; omega,
        by simp only [ExecCost.add, hcal1, hcal2, hcal3]; dsimp only [L, d, cap, ed]; omega⟩)
      (by dsimp only [L, d, cap, ed]; omega))
    (by dsimp only [L, d, cap, ed]; omega)

set_option maxRecDepth 8192 in
/-- Full `bv_climb_loop` (`[91..179]`) by induction on `rem` (`k + rem = bgsRoundL ri`). -/
theorem bv_climb_loop_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (htw : CodeAt image (base + BitVec.ofNat 64 (4 * 550)) CODE_pr_tweak_VF)
    (hrc : CodeAt image (base - 0xe5c#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0xeac#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xf10#64) CODE_hout_node_c1)
    (hhnm : CodeAt image (base - 0xee0#64) CODE_hout_nodem)
    (hbase4 : base.toNat % 4 = 0)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 - 144 ≤ sp.toNat) (hspHi : sp.toNat + 144 ≤ RODATA_LO)
    (gd : GoodDigest) (p : ParsedSig) (ri : Nat) (hri : ri < 12) :
    ∀ rem k idx (cur : Node),
      k + (rem + 1) = bgsRoundL ri → idx < 16 →
      ∀ s : MachineState, RodataAt s → SigInMem s p → LfRows s gd ri →
        (∀ i < (bgsShapeOf (bgsSh ri)).m,
          s.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0)) →
        s.getMem (sp + 104#64) = BitVec.ofNat 64 (bgsSh ri) →
        s.pc = base + BitVec.ofNat 64 (4 * 91) →
        s.getReg .x2 = sp → s.getReg .x8 = BitVec.ofNat 64 gd.posNat → s.getReg .x9 = BitVec.ofNat 64 ri →
        s.getReg .x18 = nodeLo0 cur → s.getReg .x19 = nodeLo1 cur →
        s.getReg .x20 = BitVec.ofNat 64 (nodeHiBit cur) →
        s.getReg .x21 = BitVec.ofNat 64 (bgsRoundL ri) →
        s.getReg .x23 = BitVec.ofNat 64 idx →
        s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)) →
        s.getReg .x25 = BitVec.ofNat 64 k →
        let blkSum := ∑ j ∈ Finset.range (rem + 1),
          (bgsRoundCap ri (bgsRoundL ri - 1 - (k + j)) + (gd.roundDigits ri).getD (bgsRoundL ri - 1 - (k + j)) 0 + 1)
        SimRun image s
          (lfClimbM gd ri (bgsRoundL ri)
            (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri) (rem + 1) k idx cur)
          (166 * (rem + 1) + 19 * blkSum)
          (fun t res c =>
            t.pc = base + BitVec.ofNat 64 (4 * 180) ∧
            t.getReg .x18 = nodeLo0 res ∧ t.getReg .x19 = nodeLo1 res ∧
            t.getReg .x20 = BitVec.ofNat 64 (nodeHiBit res) ∧
            RegsPreserved bvClimbClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (sp.toNat + 112, sp.toNat + 136)] s t ∧
            c.steps ≤ 166 * (rem + 1) + 19 * blkSum ∧
            c.cycles ≤ 166 * (rem + 1) + 151 * blkSum ∧
            c.blocks = blkSum ∧ c.calls = blkSum) := by
  intro rem; induction rem with
  | zero =>
    intro k idx cur hk hidx s hro hsig hrow hdigs hshM hpc hx2 hx8 hx9 hx18 hx19 hx20 hx21 hx23 hx24 hx25
    have hstep := bv_climb_iter_spec hcode htw hrc hhmm hhnc1 hhnm hbase4 hsp8 hspLo hspHi
      gd p ri k idx cur hri (by omega) hidx s hro hsig hrow hdigs hshM hpc hx2 hx8 hx9 hx18 hx19 hx20 hx21 hx23 hx24 hx25
    have hcomp : bvClimbStepM gd p ri k idx cur =
        lfClimbM gd ri (bgsRoundL ri)
          (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri) 1 k idx cur := by
      simp [bvClimbStepM, lfClimbM]
    rw [hcomp] at hstep
    refine hstep.conseq (by simp; omega) ?_
    rintro t res c ⟨htpc, h18, h19, h20, _, _, hreg, hmem, hst, hcyc, hblk, hcal⟩ _
    rw [if_neg (by omega : ¬(k + 1 < bgsRoundL ri))] at htpc
    refine ⟨htpc, h18, h19, h20, hreg, hmem, ?_, ?_, ?_, ?_⟩
    all_goals (simp only [Nat.zero_add, Finset.sum_range_one, Nat.add_zero]; omega)
  | succ rem ih =>
    intro k idx cur hk hidx s hro hsig hrow hdigs hshM hpc hx2 hx8 hx9 hx18 hx19 hx20 hx21 hx23 hx24 hx25
    have hstep := bv_climb_iter_spec hcode htw hrc hhmm hhnc1 hhnm hbase4 hsp8 hspLo hspHi
      gd p ri k idx cur hri (by omega) hidx s hro hsig hrow hdigs hshM hpc hx2 hx8 hx9 hx18 hx19 hx20 hx21 hx23 hx24 hx25
    have hcomp : lfClimbM gd ri (bgsRoundL ri)
        (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri) (rem + 2) k idx cur =
        bvClimbStepM gd p ri k idx cur >>= fun nxt =>
          lfClimbM gd ri (bgsRoundL ri)
            (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri) (rem + 1) (k + 1) (idx / 2) nxt := by
      rw [lfClimbM]
      simp only [bvClimbStepM, bind_assoc]
      refine congrArg (fun f => _ >>= f) (funext fun gCur => ?_)
      refine congrArg (fun f => _ >>= f) (funext fun gSib => ?_)
      by_cases hc : ri ≠ 0 ∧ bgsRoundL ri - 1 - k = 0
      · simp only [if_pos hc]
      · simp only [if_neg hc, bind_assoc, pure_bind]
    rw [hcomp]
    set blk1 := bgsRoundCap ri (bgsRoundL ri - 1 - k) + (gd.roundDigits ri).getD (bgsRoundL ri - 1 - k) 0 + 1
    set blkTail := ∑ j ∈ Finset.range (rem + 1),
      (bgsRoundCap ri (bgsRoundL ri - 1 - (k + 1 + j)) + (gd.roundDigits ri).getD (bgsRoundL ri - 1 - (k + 1 + j)) 0 + 1)
    have hblkSum := bgs_climb_blocks_sum ri (gd.roundDigits ri) (bgsRoundL ri) (rem + 1) k
    have hsp104_toNat : (sp + 104#64).toNat = sp.toNat + 104 := by
      rw [BitVec.toNat_add, show (104#64 : Word).toNat = 104 from rfl]
      exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
    refine SimRun.bind_to hstep (k2 := 166 * (rem + 1) + 19 * blkTail) (fun u nxt c1 hP1 _ => by
      obtain ⟨hupc, hu18, hu19, hu20, hu23, hu25, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩ := hP1
      rw [if_pos (by omega : k + 1 < bgsRoundL ri)] at hupc
      have hroU : RodataAt u := hro.of_memEqOutside hmem1 (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> unfold RODATA_LO at hspHi ⊢ <;> omega)
      have hsigU : SigInMem u p := hsig.of_memEqOutside hmem1
        (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
        (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega)
      have hdigsU : ∀ i < (bgsShapeOf (bgsSh ri)).m,
          u.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0) := by
        intro i hi
        have hm4 : (bgsShapeOf (bgsSh ri)).m ≤ 4 := (bgsShape_bounds (bgsSh ri) (bgsSh_lt3 ri)).1
        have ha : (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1240 + 8 * i := by
          rw [BitVec.toNat_add, show ADDR_BGS_DIGS.toNat = 0x1240 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
        rw [hmem1 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (rw [ha]; omega))]
        exact hdigs i hi
      have hshU : u.getMem (sp + 104#64) = BitVec.ofNat 64 (bgsSh ri) := by
        rw [hmem1 _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (rw [hsp104_toNat]; omega)), hshM]
      have hrowU : LfRows u gd ri := hrow.of_memEqOutside hri hmem1 (by
        intro rng hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · right; decide
        · left; show 0x11e0 ≤ sp.toNat + 112; omega)
      have htail := ih (k + 1) (idx / 2) nxt (by omega) (by omega) u hroU hsigU hrowU hdigsU hshU hupc
        (by rw [hreg1 .x2 (by decide), hx2]) (by rw [hreg1 .x8 (by decide), hx8]) (by rw [hreg1 .x9 (by decide), hx9])
        hu18 hu19 hu20 (by rw [hreg1 .x21 (by decide), hx21]) hu23
        (by rw [hreg1 .x24 (by decide), hx24]) hu25
      refine htail.conseq le_rfl ?_
      rintro t res c2 ⟨htpc, h18, h19, h20, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩ _
      refine ⟨htpc, h18, h19, h20, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
        hmem1.trans hmem2, ?_, ?_, ?_, ?_⟩
      all_goals (simp only [ExecCost.add]; clear * - hst1 hst2 hcyc1 hcyc2 hblk1 hblk2 hcal1 hcal2 hblkSum; omega))
      (by clear * - hblkSum; omega)


end ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyClimb
