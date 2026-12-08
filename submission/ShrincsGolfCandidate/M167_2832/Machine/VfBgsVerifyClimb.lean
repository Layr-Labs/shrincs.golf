import ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers

/-!
# `M167_2832` BGS-CC Owner-Tree Climb Proof (`VfBgsVerifyClimb.lean`)

Proves lockstep `SimRun` refinement for `bv_climb_loop` (`[91..179]` of `CODE_bgs_verify`)
against `Scheme.bgsVerifyOwnerClimbM`.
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

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### `bv_climb_loop` Symbolic Blocks (`[91..179]`) -/

private def bvClimbPre0 : List (BitVec 32) := sliceCode CODE_bgs_verify 69 1
shrincs_block bvSymCPre0 := symRun {} bvClimbPre0 0x1000#64 4
private theorem bvIndepCPre0 : allPcIndep bvClimbPre0 = true := rfl
private theorem bvMemCPre0 : bvSymCPre0.res.st.mem = [] := rfl
private theorem bvPresCPre0 : regFilePreserved [.x5] bvSymCPre0.res.st.regs = true := rfl

private def bvClimbCur : List (BitVec 32) := sliceCode CODE_bgs_verify 71 13
shrincs_block bvSymCCur := symRun {} bvClimbCur 0x1000#64 20
private theorem bvIndepCCur : allPcIndep bvClimbCur = true := rfl
private theorem bvMemCCur : bvSymCCur.res.st.mem = [] := rfl
private theorem bvPresCCur :
    regFilePreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x25] bvSymCCur.res.st.regs = true := rfl

private def bvClimbSave : List (BitVec 32) := sliceCode CODE_bgs_verify 85 3
shrincs_block bvSymCSave := symRun {} bvClimbSave 0x1000#64 8
private theorem bvIndepCSave : allPcIndep bvClimbSave = true := rfl
private theorem bvPresCSave : regFilePreserved [] bvSymCSave.res.st.regs = true := rfl

private def bvClimbSib : List (BitVec 32) := sliceCode CODE_bgs_verify 88 14
shrincs_block bvSymCSib := symRun {} bvClimbSib 0x1000#64 32
private theorem bvIndepCSib : allPcIndep bvClimbSib = true := rfl
private theorem bvMemCSib : bvSymCSib.res.st.mem = [] := rfl
private theorem bvPresCSib :
    regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21] bvSymCSib.res.st.regs = true := rfl

private def bvClimbOrdChk : List (BitVec 32) := sliceCode CODE_bgs_verify 103 2
shrincs_block bvSymCOrdChk := symRun {} bvClimbOrdChk 0x1000#64 6
private theorem bvIndepCOrdChk : allPcIndep bvClimbOrdChk = true := rfl
private theorem bvMemCOrdChk : bvSymCOrdChk.res.st.mem = [] := rfl
private theorem bvPresCOrdChk : regFilePreserved [.x5] bvSymCOrdChk.res.st.regs = true := rfl

private def bvClimbOrdEven : List (BitVec 32) := sliceCode CODE_bgs_verify 105 7
shrincs_block bvSymCOrdEven := symRun {} bvClimbOrdEven 0x1000#64 12
private theorem bvIndepCOrdEven : allPcIndep bvClimbOrdEven = true := rfl
private theorem bvMemCOrdEven : bvSymCOrdEven.res.st.mem = [] := rfl
private theorem bvPresCOrdEven :
    regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] bvSymCOrdEven.res.st.regs = true := rfl

private def bvClimbOrdOdd : List (BitVec 32) := sliceCode CODE_bgs_verify 112 6
shrincs_block bvSymCOrdOdd := symRun {} bvClimbOrdOdd 0x1000#64 12
private theorem bvIndepCOrdOdd : allPcIndep bvClimbOrdOdd = true := rfl
private theorem bvMemCOrdOdd : bvSymCOrdOdd.res.st.mem = [] := rfl
private theorem bvPresCOrdOdd :
    regFilePreserved [.x12, .x13, .x14, .x15, .x16, .x17] bvSymCOrdOdd.res.st.regs = true := rfl

private def bvClimbTopJ : List (BitVec 32) := sliceCode CODE_bgs_verify 118 1
shrincs_block bvSymCTopJ := symRun {} bvClimbTopJ 0x1000#64 4
private theorem bvIndepCTopJ : allPcIndep bvClimbTopJ = true := rfl
private theorem bvMemCTopJ : bvSymCTopJ.res.st.mem = [] := rfl
private theorem bvPresCTopJ : regFilePreserved [] bvSymCTopJ.res.st.regs = true := rfl

private def bvClimbTopD : List (BitVec 32) := sliceCode CODE_bv_top2 0 2
shrincs_block bvSymCTopD := symRun {} bvClimbTopD 0x1000#64 6
private theorem bvIndepCTopD : allPcIndep bvClimbTopD = true := rfl
private theorem bvMemCTopD : bvSymCTopD.res.st.mem = [] := rfl
private theorem bvPresCTopD : regFilePreserved [.x23] bvSymCTopD.res.st.regs = true := rfl

private def bvClimbTopR : List (BitVec 32) := sliceCode CODE_bv_top2 2 1
shrincs_block bvSymCTopR := symRun {} bvClimbTopR 0x1000#64 4
private theorem bvIndepCTopR : allPcIndep bvClimbTopR = true := rfl
private theorem bvMemCTopR : bvSymCTopR.res.st.mem = [] := rfl
private theorem bvPresCTopR : regFilePreserved [] bvSymCTopR.res.st.regs = true := rfl

private def bvClimbTopEnd : List (BitVec 32) := sliceCode CODE_bv_top2 3 7
shrincs_block bvSymCTopEnd := symRun {} bvClimbTopEnd 0x1000#64 12
private theorem bvIndepCTopEnd : allPcIndep bvClimbTopEnd = true := rfl
private theorem bvPresCTopEnd :
    regFilePreserved [.x18, .x19, .x20] bvSymCTopEnd.res.st.regs = true := rfl

private def bvClimbMerge : List (BitVec 32) := sliceCode CODE_bgs_verify 119 4
shrincs_block bvSymCMerge := symRun {} bvClimbMerge 0x1000#64 16
private theorem bvIndepCMerge : allPcIndep bvClimbMerge = true := rfl
private theorem bvMemCMerge : bvSymCMerge.res.st.mem = [] := rfl
private theorem bvPresCMerge : regFilePreserved [.x5, .x10, .x11] bvSymCMerge.res.st.regs = true := rfl

private def bvClimbRedChk : List (BitVec 32) := sliceCode CODE_bgs_verify 124 2
shrincs_block bvSymCRedChk := symRun {} bvClimbRedChk 0x1000#64 6
private theorem bvIndepCRedChk : allPcIndep bvClimbRedChk = true := rfl
private theorem bvMemCRedChk : bvSymCRedChk.res.st.mem = [] := rfl
private theorem bvPresCRedChk : regFilePreserved [.x5] bvSymCRedChk.res.st.regs = true := rfl

private def bvClimbSkipC1 : List (BitVec 32) := sliceCode CODE_bgs_verify 127 1
shrincs_block bvSymCSkipC1 := symRun {} bvClimbSkipC1 0x1000#64 4
private theorem bvIndepCSkipC1 : allPcIndep bvClimbSkipC1 = true := rfl
private theorem bvMemCSkipC1 : bvSymCSkipC1.res.st.mem = [] := rfl
private theorem bvPresCSkipC1 : regFilePreserved [] bvSymCSkipC1.res.st.regs = true := rfl

private def bvClimbSet167 : List (BitVec 32) := sliceCode CODE_bgs_verify 128 1
shrincs_block bvSymCSet167 := symRun {} bvClimbSet167 0x1000#64 4
private theorem bvIndepCSet167 : allPcIndep bvClimbSet167 = true := rfl
private theorem bvMemCSet167 : bvSymCSet167.res.st.mem = [] := rfl
private theorem bvPresCSet167 : regFilePreserved [.x13] bvSymCSet167.res.st.regs = true := rfl

private def bvClimbEnd : List (BitVec 32) := sliceCode CODE_bgs_verify 130 5
shrincs_block bvSymCEnd := symRun {} bvClimbEnd 0x1000#64 10
private theorem bvIndepCEnd : allPcIndep bvClimbEnd = true := rfl
private theorem bvMemCEnd : bvSymCEnd.res.st.mem = [] := rfl
private theorem bvPresCEnd : regFilePreserved [.x18, .x19, .x20, .x26] bvSymCEnd.res.st.regs = true := rfl

/-- `bv_do_merge` up to the branches of `bv_top2`: `s7 = idx / 2`, then `[3]` of `bv_top2` at depth 0 of
    rounds `1..11` and `[119]` of `CODE_bgs_verify` otherwise. -/
private theorem bv_climb_top2_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (htop2 : CodeAt image (base + 0x6b8#64) CODE_bv_top2)
    (ri d idx : Nat) (hri : ri < 12) (hd : d < 4) (hidx : idx < 16)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 118))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 ri)
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 d) :
    ∃ t : MachineState, ∃ k : Nat, k ≤ 4 ∧ Steps image s k k t ∧
      t.pc = (if ri ≠ 0 ∧ d = 0 then base + 0x6c4#64 else base + BitVec.ofNat 64 (4 * 119)) ∧
      t.getReg .x23 = BitVec.ofNat 64 (idx / 2) ∧
      RegsPreserved [.x23] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hne : ∀ n : Nat, n < 12 → n ≠ 0 → BitVec.ofNat 64 n ≠ 0#64 := fun n hn h0 h => by
    have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; exact h0 this
  have hsubJ : CodeAt image (base + BitVec.ofNat 64 (4 * 118)) bvClimbTopJ := by
    simpa [bvClimbTopJ, sliceCode] using CodeAt.sub hcode 118 1 (by decide)
  have hsubD : CodeAt image (base + 0x6b8#64) bvClimbTopD := by
    simpa [bvClimbTopD, sliceCode] using CodeAt.sub htop2 0 2 (by decide)
  have hsubR : CodeAt image (base + 0x6c0#64) bvClimbTopR := by
    have h := CodeAt.sub htop2 2 1 (by decide)
    rw [BitVec.add_assoc] at h; exact h
  have hstJ := symRun_reloc bvSymCTopJ bvIndepCTopJ hsubJ s hpc (by simp [Result.obligs, bvSymCTopJ.res, Oblig.all])
  set v0 := bvSymCTopJ.res.st.toState s _ with hv0
  have hv0pc : v0.pc = base + 0x6b8#64 := by
    simp only [hv0, SymState.toState_pc, bvSymCTopJ.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg0 : ∀ r, v0.getReg r = s.getReg r := fun r => SymState.regsPreserved bvPresCTopJ s _ r (by simp)
  have hstD := symRun_reloc bvSymCTopD bvIndepCTopD hsubD v0 hv0pc (by simp [Result.obligs, bvSymCTopD.res, Oblig.all])
  set v1 := bvSymCTopD.res.st.toState v0 _ with hv1
  have hreg1 : RegsPreserved [.x23] s v1 := fun r hr => by
    rw [SymState.regsPreserved bvPresCTopD v0 _ r hr, hreg0]
  have hmem1 : ∀ a, v1.getMem a = s.getMem a := fun a => by
    rw [SymState.memEq_of_nil bvMemCTopD, SymState.memEq_of_nil bvMemCTopJ]
  have hv1_23 : v1.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    simp only [hv1, SymState.toState_getReg, bvSymCTopD.res, RegFile.get, E.eval, BinOp.eval, hreg0, hx23,
      show (1#64 : Word).toNat % 64 = 1 from rfl]
    exact bv_shr_ofNat_eq idx 1 (by omega)
  by_cases hd0 : d = 0
  · subst hd0
    have hv1pc : v1.pc = base + 0x6c0#64 := by
      simp only [hv1, SymState.toState_pc, bvSymCTopD.res, E.eval, CmpOp.eval, bne, hreg0, hx26,
        beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hstR := symRun_reloc bvSymCTopR bvIndepCTopR hsubR v1 hv1pc (by simp [Result.obligs, bvSymCTopR.res, Oblig.all])
    refine ⟨_, 4, le_rfl, Steps.of_eq (hstJ.trans (hstD.trans hstR))
        (by simp [bvSymCTopJ.res, bvSymCTopD.res, bvSymCTopR.res])
        (by simp [bvSymCTopJ.res, bvSymCTopD.res, bvSymCTopR.res]), ?_,
      by rw [SymState.regsPreserved bvPresCTopR v1 _ .x23 (by simp), hv1_23],
      fun r hr => by rw [SymState.regsPreserved bvPresCTopR v1 _ r (by simp), hreg1 r hr],
      fun a => by rw [SymState.memEq_of_nil bvMemCTopR, hmem1]⟩
    by_cases hr0 : ri = 0
    · subst hr0
      simp only [SymState.toState_pc, bvSymCTopR.res, E.eval, CmpOp.eval, hreg1 .x9 (by decide), hx9,
        beq_self_eq_true, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    · simp only [SymState.toState_pc, bvSymCTopR.res, E.eval, CmpOp.eval, hreg1 .x9 (by decide), hx9,
        beq_iff_eq, hne ri hri hr0, hr0, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
  · refine ⟨v1, 3, by decide, Steps.of_eq (hstJ.trans hstD)
        (by simp [bvSymCTopJ.res, bvSymCTopD.res]) (by simp [bvSymCTopJ.res, bvSymCTopD.res]), ?_, hv1_23, hreg1, hmem1⟩
    rw [if_neg (fun h => hd0 h.2)]
    simp only [hv1, SymState.toState_pc, bvSymCTopD.res, E.eval, CmpOp.eval, hreg0, hx26,
      bne_iff_ne, if_pos (hne d (by omega) hd0)]
    exact bv_reloc_off base _ _ _ rfl

def bvClimbClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x21, .x23, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

private def bvClimbStepM (gd : GoodDigest) (p : ParsedSig) (ri k idx : Nat) (cur : Node) :
    OracleComp HashSpec (Node × Node) := do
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
  if ri ≠ 0 ∧ d = 0 then pure (left, right) else do
    let mh ← bgsNodeHashM gd.posNat ri (gd.owner ri) d (idx / 2) left right
    pure (if ri = 0 ∧ d = 0 then merkleNodeOf 1 mh else chainNodeOf mh, 0)

private def bvClimbP1Clob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x25, .x27, .x28, .x29, .x30, .x31]

private def bvClimbP2Clob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x28, .x29, .x30, .x31]

private def bvClimbP3Clob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x23, .x26]

/-- Part 1 of `bv_climb_loop` (`[69..84]`): load `cap`, form the common tag in `s9`,
compute `gCur = bgsGuardChainM ... cur`. -/
private theorem bv_climb_part1_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (hrc : CodeAt image (base - 0xd2c#64) CODE_run_chain)
    (gd : GoodDigest) (ri k idx : Nat) (cur : Node)
    (hri : ri < 12) (hk : k < bgsRoundL ri) (hidx : idx < 16)
    (s : MachineState) (hro : RodataAt s)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 69))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 ri)
    (hx18 : s.getReg .x18 = nodeLo0 cur)
    (hx19 : s.getReg .x19 = nodeLo1 cur)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (nodeHiBit cur))
    (hx22 : s.getReg .x22 = 16777216#64 + BitVec.ofNat 64 (8 * bgsSh ri))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (bgsRoundL ri - 1 - k)) :
    let L := bgsRoundL ri
    let d := L - 1 - k
    let cap := bgsRoundCap ri d
    SimRun image s (bgsGuardChainM gd.posNat ri (gd.owner ri) d idx 0 cap cur) (50 + 19 * cap)
      (fun u gCur c =>
        u.pc = base + BitVec.ofNat 64 (4 * 85) ∧
        u.getReg .x10 = nodeLo0 gCur ∧ u.getReg .x11 = nodeLo1 gCur ∧
        u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit gCur) ∧
        u.getReg .x25 = bgsTagBase ri d ∧ u.getReg .x27 = BitVec.ofNat 64 cap ∧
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
  have hx26' : s.getReg .x26 = BitVec.ofNat 64 d := hx26
  have hsubP0 : CodeAt image (base + BitVec.ofNat 64 (4 * 69)) bvClimbPre0 := by
    simpa [bvClimbPre0, sliceCode] using CodeAt.sub hcode 69 1 (by decide)
  have hstP0 := symRun_reloc bvSymCPre0 bvIndepCPre0 hsubP0 s hpc
    (by simp [Result.obligs, bvSymCPre0.res, Oblig.all])
  set u1 := bvSymCPre0.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 70) := by
    simp only [hu1, SymState.toState_pc, bvSymCPre0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregP0 : RegsPreserved [.x5] s u1 := SymState.regsPreserved bvPresCPre0 s _
  have hmemP0 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil bvMemCPre0 s _
  have hu1_5 : u1.getReg .x5 = 16777216#64 + BitVec.ofNat 64 (8 * bgsSh ri + d) := by
    simp only [hu1, SymState.toState_getReg, bvSymCPre0.res, RegFile.get, E.eval, BinOp.eval, hx22, hx26']
    rw [BitVec.add_assoc, bv_ofNat_add]
  have hf99 : fetch image u1 = some (.base (.LBU .x27 .x5 0x940#12)) := by
    rw [CodeAt.fetch_at hcode 70 0x9402cd83#32 bv_insn_99 u1 hu1pc]; rfl
  have hu1_5_ro : u1.getReg .x5 + signExtend12 0x940#12 = DATA_BASE + BitVec.ofNat 64 (0x240 + 8 * bgsSh ri + d) := by
    rw [hu1_5, BitVec.add_comm 16777216#64, BitVec.add_assoc,
      show (16777216#64 : Word) + signExtend12 0x940#12 = BitVec.ofNat 64 16775488 by decide, bv_ofNat_add,
      show DATA_BASE = BitVec.ofNat 64 0xfff700 from rfl, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hmeta : DATA_BASE + BitVec.ofNat 64 (0x240 + 8 * bgsSh ri + d) =
      DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * bgsSh ri + d) := by
    rw [BitVec.add_assoc DATA_BASE RO_BGS_META, show RO_BGS_META + BitVec.ofNat 64 (8 * bgsSh ri + d) =
        BitVec.ofNat 64 (0x240 + 8 * bgsSh ri + d) by
      rw [show RO_BGS_META = BitVec.ofNat 64 0x240 from rfl, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)]
  have hst99 := Steps.of_lbu hf99 (by rw [hu1_5_ro]; exact accessValid_rodata _ (by omega))
  set u2 := (u1.setReg .x27 ((u1.getByte (u1.getReg .x5 + signExtend12 0x940#12)).zeroExtend 64)).setPC (u1.pc + 4#64) with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 71) := by
    rw [hu2]; change u1.pc + 4#64 = _; rw [hu1pc, BitVec.add_assoc]; rfl
  have hreg99 : RegsPreserved [.x27] u1 u2 := fun r hr => by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by subst h; simp))]
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by
    rw [hu2, MachineState.getMem_setPC, MachineState.getMem_setReg, hmemP0]
  have hu2_27 : u2.getReg .x27 = BitVec.ofNat 64 cap := by
    rw [hu2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      show u1.getByte (u1.getReg .x5 + signExtend12 0x940#12) =
          s.getByte (DATA_BASE + RO_BGS_META + BitVec.ofNat 64 (8 * bgsSh ri + d)) by
        simp only [MachineState.getByte, hu1_5_ro, hmeta, hmemP0],
      hro.bgsMeta_cap (bgsSh ri) hsh3 d hd_m, bgsRoundCap_eq_shape ri d hd_lt]
    exact bv_ofNat_zext8 _ (by omega)
  have hsubCur : CodeAt image (base + BitVec.ofNat 64 (4 * 71)) bvClimbCur := by
    simpa [bvClimbCur, sliceCode] using CodeAt.sub hcode 71 13 (by decide)
  have hstCur := symRun_reloc bvSymCCur bvIndepCCur hsubCur u2 hu2pc
    (by simp [Result.obligs, bvSymCCur.res, Oblig.all])
  set u3 := bvSymCCur.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 84) := by
    simp only [hu3, SymState.toState_pc, bvSymCCur.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregCur : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x25] u2 u3 :=
    SymState.regsPreserved bvPresCCur u2 _
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil bvMemCCur, hmem2]
  have hreg_s2 : RegsPreserved [.x5, .x27] s u2 :=
    (hregP0.mono (by decide)).trans (hreg99.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hreg_s3 : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x25, .x27] s u3 :=
    (hreg_s2.mono (by decide)).trans (hregCur.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hu3_25 : u3.getReg .x25 = bgsTagBase ri d := by
    simp only [hu3, SymState.toState_getReg, bvSymCCur.res, RegFile.get, E.eval, BinOp.eval,
      hreg_s2 .x9 (by decide), hreg_s2 .x26 (by decide), hx9, hx26',
      show (12#64 : Word).toNat % 64 = 12 from rfl, show (28#64 : Word).toNat % 64 = 28 from rfl]
    rfl
  have hf114 : fetch image u3 = some (.base (.JAL .x1 (-3708#21))) := by
    rw [CodeAt.fetch_at hcode 84 0x984ff0ef#32 bv_insn_114 u3 hu3pc]; rfl
  have hj114 := Steps.of_jal_ra hf114
  set u3j := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 (-3708#21)) with hu3j
  have hu3jpc : u3j.pc = base - 0xd2c#64 := by
    rw [hu3j]; change u3.pc + signExtend21 (-3708#21) = _
    rw [hu3pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 84) + signExtend21 (-3708#21) = -0xd2c#64 by decide,
      BitVec.sub_eq_add_neg]
  have hu3j_ra : u3j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 85) := by
    rw [hu3j, jal_getReg_x1, hu3pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 84) + 4#64 = BitVec.ofNat 64 (4 * 85) from rfl]
    exact bv_ret_align hcode 85
  have hrc1 := runChain_spec hrc u3j hu3jpc KIND_BGS_GUARD ri idx d (bgsWord1 gd.posNat 0 (gd.owner ri))
    0 cap false cur (by omega)
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, bvSymCCur.res, RegFile.get, E.eval, hreg_s2 .x18 (by decide), hx18])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, bvSymCCur.res, RegFile.get, E.eval, hreg_s2 .x19 (by decide), hx19])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, bvSymCCur.res, RegFile.get, E.eval, hreg_s2 .x20 (by decide), hx20])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu3, SymState.toState_getReg, bvSymCCur.res, RegFile.get, E.eval, BinOp.eval,
          hreg_s2 .x9 (by decide), hreg_s2 .x23 (by decide), hreg_s2 .x26 (by decide), hx9, hx23, hx26',
          show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl,
          show (28#64 : Word).toNat % 64 = 28 from rfl]
        exact packHdr0_bgsGuard_rv64_c ri idx d (by omega) (by omega) (by omega))
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, bvSymCCur.res, RegFile.get, E.eval, hreg_s2 .x24 (by decide), hx24])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, bvSymCCur.res, RegFile.get, E.eval])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, bvSymCCur.res, RegFile.get, E.eval, hu2_27])
    (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, bvSymCCur.res, RegFile.get, E.eval])
  rw [chainIdeal_eq_bgsGuardChainM_noStep1 _ _ _ _ _ hne11_2] at hrc1
  have hstPre1 : Steps image s 16 16 u3j :=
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
    by rw [hregRC1 .x25 (by decide), hu3j, jal_getReg_ne _ _ _ (by decide), hu3_25],
    by rw [hregRC1 .x27 (by decide), hu3j, jal_getReg_ne _ _ _ (by decide), hregCur .x27 (by decide), hu2_27],
    hregAll,
    fun a ha => by rw [hmemRC1 a (by simpa [hashBufRange] using ha), hu3j, jal_getMem, hmem3],
    by simp only [hc1_eq, ExecCost.add]; omega,
    by simp only [hc1_eq, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hcyc1 ⊢; omega,
    by simp only [hc1_eq, ExecCost.add, hblk1]; omega,
    by simp only [hc1_eq, ExecCost.add, hcal1]; omega⟩

/-- Part 2 of `bv_climb_loop` (`[85..102]`): save `gCur` to `112..128(sp)`, compute `gSib`. -/
private theorem bv_climb_part2_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (hrc : CodeAt image (base - 0xd2c#64) CODE_run_chain)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 - 144 ≤ sp.toNat) (hspHi : sp.toNat + 144 ≤ RODATA_LO)
    (gd : GoodDigest) (p : ParsedSig) (ri d idx : Nat) (gCur : Node)
    (hri : ri < 12) (hd_lt : d < bgsRoundL ri) (hidx : idx < 16)
    (s : MachineState) (hsig : SigInMem s p)
    (hdigs : ∀ i < (bgsShapeOf (bgsSh ri)).m,
      s.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0))
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 85))
    (hx2 : s.getReg .x2 = sp)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 ri)
    (hx10 : s.getReg .x10 = nodeLo0 gCur)
    (hx11 : s.getReg .x11 = nodeLo1 gCur)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit gCur))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (6720 + 32 * (4 * ri + d + 1)))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)))
    (hx25 : s.getReg .x25 = bgsTagBase ri d)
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
        u.pc = base + BitVec.ofNat 64 (4 * 103) ∧
        u.getReg .x10 = nodeLo0 gSib ∧ u.getReg .x11 = nodeLo1 gSib ∧
        u.getReg .x12 = BitVec.ofNat 64 (nodeHiBit gSib) ∧
        u.getReg .x21 = BitVec.ofNat 64 (6720 + 32 * (4 * ri + d)) ∧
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
  have hsubSave : CodeAt image (base + BitVec.ofNat 64 (4 * 85)) bvClimbSave := by
    simpa [bvClimbSave, sliceCode] using CodeAt.sub hcode 85 3 (by decide)
  have hsubSib : CodeAt image (base + BitVec.ofNat 64 (4 * 88)) bvClimbSib := by
    simpa [bvClimbSib, sliceCode] using CodeAt.sub hcode 88 14 (by decide)
  have hstSave := symRun_reloc bvSymCSave bvIndepCSave hsubSave s hpc
    (by simp only [Result.obligs, bvSymCSave.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx2, hsp112_v, hsp120_v, hsp128_v, and_self])
  set u5 := bvSymCSave.res.st.toState s _ with hu5
  have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 88) := by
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
  have hnaAddr : BitVec.ofNat 64 (6720 + 32 * (4 * ri + d + 1)) + (1600#64 : Word) =
      ADDR_NARR + BitVec.ofNat 64 (32 * (5 + (4 * ri + d))) := by
    rw [show (1600#64 : Word) = BitVec.ofNat 64 1600 from rfl, bv_ofNat_add,
      show ADDR_NARR = BitVec.ofNat 64 0x2000 from rfl, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hnaAddr8 : BitVec.ofNat 64 (6720 + 32 * (4 * ri + d + 1)) + (1608#64 : Word) =
      ADDR_NARR + BitVec.ofNat 64 (32 * (5 + (4 * ri + d))) + 8#64 := by
    rw [show (1608#64 : Word) = 1600#64 + 8#64 from rfl, ← BitVec.add_assoc, hnaAddr]
  have hnaAddr16 : BitVec.ofNat 64 (6720 + 32 * (4 * ri + d + 1)) + (1616#64 : Word) =
      ADDR_NARR + BitVec.ofNat 64 (32 * (5 + (4 * ri + d))) + 16#64 := by
    rw [show (1616#64 : Word) = 1600#64 + 16#64 from rfl, ← BitVec.add_assoc, hnaAddr]
  have hx21_next : BitVec.ofNat 64 (6720 + 32 * (4 * ri + d + 1)) + 18446744073709551584#64 =
      BitVec.ofNat 64 (6720 + 32 * (4 * ri + d)) := by
    rw [show (18446744073709551584#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 32) from rfl, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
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
          hregSave, hx9, hx21, hx26, show (3#64 : Word).toNat % 64 = 3 from rfl,
          hnaAddr, hnaAddr8, hnaAddr16, hdigAddr, hdigAddr', BitVec.add_zero, hna_v0, hna_v8, hna_v16, hdig_v, and_self])
  set u6 := bvSymCSib.res.st.toState u5 _ with hu6
  have hu6pc : u6.pc = base + BitVec.ofNat 64 (4 * 102) := by
    simp only [hu6, SymState.toState_pc, bvSymCSib.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregSib : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21] u5 u6 :=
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
  have hf143 : fetch image u6 = some (.base (.JAL .x1 (-3780#21))) := by
    rw [CodeAt.fetch_at hcode 102 0x93cff0ef#32 bv_insn_143 u6 hu6pc]; rfl
  have hj143 := Steps.of_jal_ra hf143
  set u6j := (u6.setReg .x1 (u6.pc + 4#64)).setPC (u6.pc + signExtend21 (-3780#21)) with hu6j
  have hu6jpc : u6j.pc = base - 0xd2c#64 := by
    rw [hu6j]; change u6.pc + signExtend21 (-3780#21) = _
    rw [hu6pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 102) + signExtend21 (-3780#21) = -0xd2c#64 by decide,
      BitVec.sub_eq_add_neg]
  have hu6j_ra : u6j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 103) := by
    rw [hu6j, jal_getReg_x1, hu6pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 102) + 4#64 = BitVec.ofNat 64 (4 * 103) from rfl]
    exact bv_ret_align hcode 103
  have hrc2 := runChain_spec hrc u6j hu6jpc KIND_BGS_GUARD ri (idx ^^^ 1) d (bgsWord1 gd.posNat 0 (gd.owner ri))
    (cap - ed) ed false ((sliceChains p (bgsRoundEdgeOff ri) L).getD d 0) (by omega)
    (by rw [hu6j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu6, SymState.toState_getReg, bvSymCSib.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hregSave, hx21, hnaAddr, BitVec.add_zero]; exact hnaNode.1)
    (by rw [hu6j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu6, SymState.toState_getReg, bvSymCSib.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hregSave, hx21, hnaAddr8]; exact hnaNode.2.1)
    (by rw [hu6j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu6, SymState.toState_getReg, bvSymCSib.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
          hregSave, hx21, hnaAddr16]; exact hnaNode.2.2)
    (by rw [hu6j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu6, SymState.toState_getReg, bvSymCSib.res, RegFile.get, E.eval, BinOp.eval,
          hregSave, hx23, hx25, show (16#64 : Word).toNat % 64 = 16 from rfl,
          bv_ofNat_xor1 idx (by omega)]
        exact packHdr0_bgsGuard_rv64_c ri (idx ^^^ 1) d (by omega)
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
  have hstPre2 : Steps image s 18 18 u6j :=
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
    by rw [hregRC2 .x21 (by decide), hu6j, jal_getReg_ne _ _ _ (by decide)]
       simp only [hu6, SymState.toState_getReg, bvSymCSib.res, RegFile.get, E.eval, BinOp.eval, hregSave, hx21]
       exact hx21_next,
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

/-- Part 3 of `bv_climb_loop` (`[103..134]`): order `(left, right)`, `hash_merge_m`, reduce, advance loop;
    at depth 0 of rounds `1..11` keep `(left, right)` (`bv_top2`). -/
private theorem bv_climb_part3_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (htop2 : CodeAt image (base + 0x6b8#64) CODE_bv_top2)
    (hhmm : CodeAt image (base - 0xd7c#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xde0#64) CODE_hout_node_c1)
    (hhnm : RepAt image (base + 0x664#64))
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 - 144 ≤ sp.toNat) (hspHi : sp.toNat + 144 ≤ RODATA_LO)
    (gd : GoodDigest) (ri k idx : Nat) (gCur gSib : Node)
    (hri : ri < 12) (hk : k < bgsRoundL ri) (hidx : idx < 16)
    (s : MachineState)
    (hgCur0 : s.getMem (sp + 112#64) = nodeLo0 gCur)
    (hgCur1 : s.getMem (sp + 120#64) = nodeLo1 gCur)
    (hgCur2 : s.getMem (sp + 128#64) = BitVec.ofNat 64 (nodeHiBit gCur))
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 103))
    (hx2 : s.getReg .x2 = sp)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 ri)
    (hx10 : s.getReg .x10 = nodeLo0 gSib)
    (hx11 : s.getReg .x11 = nodeLo1 gSib)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit gSib))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)))
    (hx25 : s.getReg .x25 = bgsTagBase ri (bgsRoundL ri - 1 - k))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (bgsRoundL ri - 1 - k)) :
    let L := bgsRoundL ri
    let d := L - 1 - k
    let left := if idx % 2 = 0 then gCur else gSib
    let right := if idx % 2 = 0 then gSib else gCur
    SimRun image s
      (if ri ≠ 0 ∧ d = 0 then pure (left, right) else do
          let mh ← bgsNodeHashM gd.posNat ri (gd.owner ri) d (idx / 2) left right
          pure (if ri = 0 ∧ d = 0 then merkleNodeOf 1 mh else chainNodeOf mh, 0)) (47 + 19 * bgsNodeCost ri d)
      (fun t nxt c =>
        t.pc = (if k + 1 < L then base + BitVec.ofNat 64 (4 * 69) else base + BitVec.ofNat 64 (4 * 135)) ∧
        t.getReg .x18 = nodeLo0 nxt.1 ∧ t.getReg .x19 = nodeLo1 nxt.1 ∧
        t.getReg .x20 = BitVec.ofNat 64 (nodeHiBit nxt.1) ∧
        (ri ≠ 0 ∧ d = 0 → t.getMem (sp + 112#64) = nodeLo0 nxt.2 ∧ t.getMem (sp + 120#64) = nodeLo1 nxt.2 ∧
          t.getMem (sp + 128#64) = BitVec.ofNat 64 (nodeHiBit nxt.2)) ∧
        t.getReg .x23 = BitVec.ofNat 64 (idx / 2) ∧
        (k + 1 < L → t.getReg .x26 = BitVec.ofNat 64 (L - 1 - (k + 1))) ∧
        RegsPreserved bvClimbP3Clob s t ∧
        MemEqOutside [(0x1000, 0x1060), (sp.toNat + 112, sp.toNat + 136)] s t ∧
        c.steps ≤ 47 + 19 * bgsNodeCost ri d ∧ c.cycles ≤ 46 + 151 * bgsNodeCost ri d ∧
        c.blocks = bgsNodeCost ri d ∧ c.calls = bgsNodeCost ri d) := by
  intro L d left right
  have hL4 : L ≤ 4 := by unfold L bgsRoundL; split_ifs <;> decide
  have hd_lt : d < L := by omega
  have hd_def : d = L - 1 - k := rfl
  have hx26' : s.getReg .x26 = BitVec.ofNat 64 d := hx26
  have hspOff : ∀ off < 144, (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := fun off hoff => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp112_v : accessValid (sp + 112#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hspOff 112 (by decide)]; unfold RODATA_LO MEMORY_BYTES at *; omega) (by rw [hspOff 112 (by decide)]; omega)
  have hsp120_v : accessValid (sp + 120#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hspOff 120 (by decide)]; unfold RODATA_LO MEMORY_BYTES at *; omega) (by rw [hspOff 120 (by decide)]; omega)
  have hsp128_v : accessValid (sp + 128#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hspOff 128 (by decide)]; unfold RODATA_LO MEMORY_BYTES at *; omega) (by rw [hspOff 128 (by decide)]; omega)
  have hsubOrdChk : CodeAt image (base + BitVec.ofNat 64 (4 * 103)) bvClimbOrdChk := by
    simpa [bvClimbOrdChk, sliceCode] using CodeAt.sub hcode 103 2 (by decide)
  have hsubOrdEven : CodeAt image (base + BitVec.ofNat 64 (4 * 105)) bvClimbOrdEven := by
    simpa [bvClimbOrdEven, sliceCode] using CodeAt.sub hcode 105 7 (by decide)
  have hsubOrdOdd : CodeAt image (base + BitVec.ofNat 64 (4 * 112)) bvClimbOrdOdd := by
    simpa [bvClimbOrdOdd, sliceCode] using CodeAt.sub hcode 112 6 (by decide)
  have hsubMerge : CodeAt image (base + BitVec.ofNat 64 (4 * 119)) bvClimbMerge := by
    simpa [bvClimbMerge, sliceCode] using CodeAt.sub hcode 119 4 (by decide)
  have hsubRedChk : CodeAt image (base + BitVec.ofNat 64 (4 * 124)) bvClimbRedChk := by
    simpa [bvClimbRedChk, sliceCode] using CodeAt.sub hcode 124 2 (by decide)
  have hsubSkipC1 : CodeAt image (base + BitVec.ofNat 64 (4 * 127)) bvClimbSkipC1 := by
    simpa [bvClimbSkipC1, sliceCode] using CodeAt.sub hcode 127 1 (by decide)
  have hsubSet167 : CodeAt image (base + BitVec.ofNat 64 (4 * 128)) bvClimbSet167 := by
    simpa [bvClimbSet167, sliceCode] using CodeAt.sub hcode 128 1 (by decide)
  have hsubEnd : CodeAt image (base + BitVec.ofNat 64 (4 * 130)) bvClimbEnd := by
    simpa [bvClimbEnd, sliceCode] using CodeAt.sub hcode 130 5 (by decide)
  have hstOrdChk := symRun_reloc bvSymCOrdChk bvIndepCOrdChk hsubOrdChk s hpc
    (by simp [Result.obligs, bvSymCOrdChk.res, Oblig.all])
  set u7c := bvSymCOrdChk.res.st.toState s _ with hu7c
  have hregOC : RegsPreserved [.x5] s u7c := SymState.regsPreserved bvPresCOrdChk s _
  have hmemOC : ∀ a, u7c.getMem a = s.getMem a := SymState.memEq_of_nil bvMemCOrdChk s _
  have hord : ∃ u8 : MachineState, ∃ stO : Nat, stO ≤ 9 ∧
      Steps image s stO stO u8 ∧ u8.pc = base + BitVec.ofNat 64 (4 * 118) ∧
      u8.getReg .x12 = nodeLo0 left ∧ u8.getReg .x13 = nodeLo1 left ∧ u8.getReg .x14 = BitVec.ofNat 64 (nodeHiBit left) ∧
      u8.getReg .x15 = nodeLo0 right ∧ u8.getReg .x16 = nodeLo1 right ∧ u8.getReg .x17 = BitVec.ofNat 64 (nodeHiBit right) ∧
      RegsPreserved [.x5, .x12, .x13, .x14, .x15, .x16, .x17] s u8 ∧ (∀ a, u8.getMem a = s.getMem a) := by
    by_cases hev : idx % 2 = 0
    · have hu7cpc : u7c.pc = base + BitVec.ofNat 64 (4 * 105) := by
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
    · have hu7cpc : u7c.pc = base + BitVec.ofNat 64 (4 * 112) := by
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
  obtain ⟨u7o, stA, hstA_le, hstA, hu7opc, h12, h13, h14, h15, h16, h17, hregA, hmemA⟩ := hord
  obtain ⟨u8, stB, hstB_le, hstB, hu8pc, hu8_23, hregB, hmemB⟩ := bv_climb_top2_spec hcode htop2 ri d idx hri
    (by omega) hidx u7o hu7opc (by rw [hregA .x9 (by decide), hx9]) (by rw [hregA .x23 (by decide), hx23])
    (by rw [hregA .x26 (by decide), hx26])
  have hu8_12 := (hregB .x12 (by decide)).trans h12
  have hu8_13 := (hregB .x13 (by decide)).trans h13
  have hu8_14 := (hregB .x14 (by decide)).trans h14
  have hu8_15 := (hregB .x15 (by decide)).trans h15
  have hu8_16 := (hregB .x16 (by decide)).trans h16
  have hu8_17 := (hregB .x17 (by decide)).trans h17
  have hregO : RegsPreserved [.x5, .x12, .x13, .x14, .x15, .x16, .x17, .x23] s u8 :=
    (hregA.mono (by decide)).trans (hregB.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have hmemO : ∀ a, u8.getMem a = s.getMem a := fun a => by rw [hmemB, hmemA]
  have hstO := hstA.trans hstB
  have hstO_le : stA + stB ≤ 13 := by omega
  generalize stA + stB = stO at hstO hstO_le
  by_cases htop : ri ≠ 0 ∧ d = 0
  · rw [if_pos htop] at hu8pc ⊢
    have hsubT : CodeAt image (base + 0x6c4#64) bvClimbTopEnd := by
      have h := CodeAt.sub htop2 3 7 (by decide)
      rw [BitVec.add_assoc] at h; exact h
    have hu8_2 : u8.getReg .x2 = sp := by rw [hregO .x2 (by decide), hx2]
    have hstT := symRun_reloc bvSymCTopEnd bvIndepCTopEnd hsubT u8 hu8pc
      (by simp only [Result.obligs, bvSymCTopEnd.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hu8_2, hsp112_v, hsp120_v, hsp128_v, and_self])
    set t := bvSymCTopEnd.res.st.toState u8 _ with ht
    have hregT : RegsPreserved [.x18, .x19, .x20] u8 t := SymState.regsPreserved bvPresCTopEnd u8 _
    have hmemT : MemEqOutside [(sp.toNat + 112, sp.toNat + 136)] u8 t := by
      apply SymState.memEqOutside u8 _
      intro kv hkv a ha; have h0 := ha _ List.mem_cons_self
      simp only [bvSymCTopEnd.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl <;>
        (intro heq; have := congrArg BitVec.toNat heq
         simp only [Addr.eval, E.eval, BinOp.eval, hu8_2] at this
         rw [hspOff _ (by decide)] at this; omega)
    have ht_top : t.getMem (sp + 112#64) = nodeLo0 right ∧
        t.getMem (sp + 120#64) = nodeLo1 right ∧
        t.getMem (sp + 128#64) = BitVec.ofNat 64 (nodeHiBit right) := by
      have hne1 : sp + 112#64 ≠ sp + 128#64 := fun h => by have := congrArg BitVec.toNat h; rw [hspOff 112 (by decide), hspOff 128 (by decide)] at this; omega
      have hne2 : sp + 112#64 ≠ sp + 120#64 := fun h => by have := congrArg BitVec.toNat h; rw [hspOff 112 (by decide), hspOff 120 (by decide)] at this; omega
      have hne3 : sp + 120#64 ≠ sp + 128#64 := fun h => by have := congrArg BitVec.toNat h; rw [hspOff 120 (by decide), hspOff 128 (by decide)] at this; omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [ht, SymState.toState_getMem, bvSymCTopEnd.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu8_2, hu8_15, beq_iff_eq, hne1, hne2, hne1.symm, hne2.symm, ↓reduceIte]
      · simp only [ht, SymState.toState_getMem, bvSymCTopEnd.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu8_2, hu8_16, beq_iff_eq, hne3, hne3.symm, ↓reduceIte]
      · simp only [ht, SymState.toState_getMem, bvSymCTopEnd.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hu8_2, hu8_17, beq_iff_eq, ↓reduceIte]
    have hcost : bgsNodeCost ri d = 0 := if_pos htop
    have hkL : ¬ k + 1 < L := by omega
    rw [hcost, if_neg hkL]
    refine (SimRun.of_steps_val (left, right) (Steps.of_eq (k' := stO + 7) (c' := stO + 7) (hstO.trans hstT)
      (by simp [bvSymCTopEnd.res]) (by simp [bvSymCTopEnd.res]))).conseq (by omega) ?_
    rintro t' nxt c ⟨rfl, rfl, rfl⟩ _
    refine ⟨by simp only [ht, SymState.toState_pc, bvSymCTopEnd.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
      by simp [ht, bvSymCTopEnd.res, RegFile.get, E.eval, hu8_12],
      by simp [ht, bvSymCTopEnd.res, RegFile.get, E.eval, hu8_13],
      by simp [ht, bvSymCTopEnd.res, RegFile.get, E.eval, hu8_14],
      fun _ => ht_top,
      by rw [hregT .x23 (by decide), hu8_23], fun h => absurd h hkL,
      (hregO.mono (by decide)).trans (hregT.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a ha => by rw [hmemT a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp)), hmemO],
      by dsimp only; omega, by dsimp only; omega, rfl, rfl⟩
  rw [if_neg htop] at hu8pc ⊢
  have hcost : bgsNodeCost ri d = 1 + bgsNodeExtra ri d := if_neg htop
  rw [hcost]
  have hstMg := symRun_reloc bvSymCMerge bvIndepCMerge hsubMerge u8 hu8pc
    (by simp [Result.obligs, bvSymCMerge.res, Oblig.all])
  set u9 := bvSymCMerge.res.st.toState u8 _ with hu9
  have hu9pc : u9.pc = base + BitVec.ofNat 64 (4 * 123) := by
    simp only [hu9, SymState.toState_pc, bvSymCMerge.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregMg : RegsPreserved [.x5, .x10, .x11] u8 u9 := SymState.regsPreserved bvPresCMerge u8 _
  have hmem9 : ∀ a, u9.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil bvMemCMerge, hmemO]
  have hu9_23 : u9.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
    rw [hregMg .x23 (by decide), hu8_23]
  have hf168 : fetch image u9 = some (.base (.JAL .x1 (-3944#21))) := by
    rw [CodeAt.fetch_at hcode 123 0x898ff0ef#32 bv_insn_168 u9 hu9pc]; rfl
  have hj168 := Steps.of_jal_ra hf168
  set u9j := (u9.setReg .x1 (u9.pc + 4#64)).setPC (u9.pc + signExtend21 (-3944#21)) with hu9j
  have hu9jpc : u9j.pc = base - 0xd7c#64 := by
    rw [hu9j]; change u9.pc + signExtend21 (-3944#21) = _
    rw [hu9pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 123) + signExtend21 (-3944#21) = -0xd7c#64 by decide,
      BitVec.sub_eq_add_neg]
  have hu9j_ra : u9j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 124) := by
    rw [hu9j, jal_getReg_x1, hu9pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 123) + 4#64 = BitVec.ofNat 64 (4 * 124) from rfl]
    exact bv_ret_align hcode 124
  have hhmm_sim := hashMergeM_spec_buf hhmm u9j hu9jpc KIND_BGS_NODE ri
    (bgsWord1 gd.posNat 0 (gd.owner ri)) (idx / 2) d left right
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide)]
        simp only [hu9, SymState.toState_getReg, bvSymCMerge.res, RegFile.get, E.eval, BinOp.eval,
          hregO .x25 (by decide), hu8_23, hx25,
          show (16#64 : Word).toNat % 64 = 16 from rfl]
        exact packHdr0_bgsNode_rv64_c ri (idx / 2) d hri (by omega) (by omega))
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide)]
        simp [hu9, bvSymCMerge.res, RegFile.get, E.eval, hregO .x24 (by decide), hx24])
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide), hregMg .x12 (by decide), hu8_12])
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide), hregMg .x13 (by decide), hu8_13])
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide), hregMg .x14 (by decide), hu8_14])
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide), hregMg .x15 (by decide), hu8_15])
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide), hregMg .x16 (by decide), hu8_16])
    (by rw [hu9j, jal_getReg_ne _ _ _ (by decide), hregMg .x17 (by decide), hu8_17])
  have hstPre3 : Steps image s (stO + 5) (stO + 5) u9j :=
    Steps.of_eq (hstO.trans (hstMg.trans hj168)) (by simp [bvSymCMerge.res]) (by simp [bvSymCMerge.res])
  have hregJ : RegsPreserved [.x1] u9 u9j := fun r hr => by rw [hu9j]; exact jal_getReg_ne _ _ _ (by intro h; apply hr; simp [h])
  have hsplitM : (do
        let mh ← bgsNodeHashM gd.posNat ri (gd.owner ri) d (idx / 2) left right
        pure (if ri = 0 ∧ d = 0 then merkleNodeOf 1 mh else chainNodeOf mh, 0) : OracleComp HashSpec (Node × Node)) =
      hQuery (wireBgsNode gd.posNat ri (gd.owner ri) d (idx / 2) left right) >>= fun x =>
        if ri = 0 ∧ d = 0 then
          hQuery (wireBgsNodeRep gd.posNat ri (gd.owner ri) d (idx / 2) 0 x) >>= fun mh => pure (merkleNodeOf 1 mh, 0)
        else pure (chainNodeOf x, 0) := by
    by_cases h00 : ri = 0 ∧ d = 0
    · simp only [if_pos h00]
      rw [h00.1, h00.2, RepSpecs.bgsNodeHashM_eq, bind_assoc]
    · simp only [if_neg h00]
      rw [RepSpecs.bgsNodeHashM_single _ _ _ _ _ _ _ h00]
  rw [hsplitM]
  have hexle : bgsNodeExtra ri d ≤ 1 := by unfold bgsNodeExtra bgsRootExtra; split_ifs <;> decide
  refine SimRun.bind_to (SimRun.steps_then hstPre3 hhmm_sim) (k2 := 21 + 21 * bgsNodeExtra ri d) (fun u10 mh c3 hP3 _ => by
    obtain ⟨c3', ⟨hu10pc, hm0, hm8, hm16, hm24, hregHM, hmemHM, hu10_10, hu10_12, hb0, hb8, hc3'_eq⟩, _, hc3_eq⟩ := hP3
    rw [hu9j_ra] at hu10pc
    have hreg_s10 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23] s u10 :=
      (((hregO.mono (by decide)).trans (hregMg.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregJ.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregHM.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu10_23 : u10.getReg .x23 = BitVec.ofNat 64 (idx / 2) := by
      rw [hregHM .x23 (by decide), hu9j, jal_getReg_ne _ _ _ (by decide), hu9_23]
    have hstRedChk := symRun_reloc bvSymCRedChk bvIndepCRedChk hsubRedChk u10 hu10pc
      (by simp [Result.obligs, bvSymCRedChk.res, Oblig.all])
    set u10c := bvSymCRedChk.res.st.toState u10 _ with hu10c
    have hregRC : RegsPreserved [.x5] u10 u10c := SymState.regsPreserved bvPresCRedChk u10 _
    have hmemRC : ∀ a, u10c.getMem a = u10.getMem a := SymState.memEq_of_nil bvMemCRedChk u10 _
    have hred : SimRun image u10
        (if ri = 0 ∧ d = 0 then
          hQuery (wireBgsNodeRep gd.posNat ri (gd.owner ri) d (idx / 2) 0 mh) >>= fun y => pure (merkleNodeOf 1 y, (0 : Node))
         else pure (chainNodeOf mh, 0)) (16 + 21 * bgsNodeExtra ri d)
        (fun u11 nxt c => u11.pc = base + BitVec.ofNat 64 (4 * 130) ∧
          u11.getReg .x10 = nodeLo0 nxt.1 ∧ u11.getReg .x11 = nodeLo1 nxt.1 ∧
          u11.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nxt.1) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13] u10 u11 ∧
          MemEqOutside [(0x1000, 0x1060)] u10 u11 ∧
          c.steps ≤ 16 + 21 * bgsNodeExtra ri d ∧ c.cycles ≤ 19 + 151 * bgsNodeExtra ri d ∧
          c.blocks = bgsNodeExtra ri d ∧ c.calls = bgsNodeExtra ri d) := by
      by_cases h00 : ri = 0 ∧ d = 0
      · have hu10cpc : u10c.pc = base + BitVec.ofNat 64 (4 * 126) := by
          simp only [hu10c, SymState.toState_pc, bvSymCRedChk.res, E.eval, BinOp.eval, CmpOp.eval, bne,
            hreg_s10 .x9 (by decide), hreg_s10 .x26 (by decide), hx9, hx26]
          rw [show bgsRoundL ri - 1 - k = d from rfl, bv_or_eq_zero_iff ri d (by omega) (by omega)]
          simp only [h00, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hf171 : fetch image u10c = some (.base (.JAL .x1 1132#21)) := by
          rw [CodeAt.fetch_at hcode 126 0x46c000ef#32 bv_insn_171 u10c hu10cpc]; rfl
        have hex : bgsNodeExtra ri d = 1 := if_pos h00
        have hrep := repCall_spec hhnm u10c hf171
          (by rw [hu10cpc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 126) + signExtend21 1132#21 = 0x664#64 by decide])
          (ret := base + BitVec.ofNat 64 (4 * 127))
          (by rw [hu10cpc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 126) + 4#64 = BitVec.ofNat 64 (4 * 127) from rfl]
              exact bv_ret_align hcode 127)
          ADDR_HBUF (.inl rfl) KIND_BGS_NODE ri (bgsWord1 gd.posNat 0 (gd.owner ri)) (idx / 2) d _ (by decide) mh
          (by rw [hregRC .x10 (by decide), hu10_10]) (by rw [hregRC .x12 (by decide), hu10_12])
          (by rw [hmemRC, hb0]) (by rw [hmemRC, hb8]) (by rw [hmemRC, hm0]) (by rw [hmemRC, hm8])
          (by rw [hmemRC, hm16]) (by rw [hmemRC, hm24])
        rw [if_pos h00, hex]
        refine SimRun.bind_to (SimRun.steps_then hstRedChk hrep) (k2 := 1) (fun u10m y cM hPM _ => by
          obtain ⟨cM', ⟨hu10mpc, hu10m_10, hu10m_11, hu10m_12, hregM, hmemM, hcM'⟩, _, hcM⟩ := hPM
          have hstSk := symRun_reloc bvSymCSkipC1 bvIndepCSkipC1 hsubSkipC1 u10m hu10mpc
            (by simp [Result.obligs, bvSymCSkipC1.res, Oblig.all])
          set u11 := bvSymCSkipC1.res.st.toState u10m _ with hu11
          have hregSk : ∀ r, u11.getReg r = u10m.getReg r := fun r => SymState.regsPreserved bvPresCSkipC1 u10m _ r (by simp)
          refine (SimRun.of_steps_val (merkleNodeOf 1 y, (0 : Node)) hstSk).conseq (by simp [bvSymCSkipC1.res]) ?_
          rintro t' nxt' c4 ⟨rfl, rfl, rfl⟩ _
          refine ⟨by simp only [hu11, SymState.toState_pc, bvSymCSkipC1.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
            by rw [hregSk, hu10m_10], by rw [hregSk, hu10m_11], by rw [hregSk, hu10m_12],
            fun r hr => by
              rw [hregSk, hregM r (fun h => hr ((show (.x1 :: houtNodeC1Clob) ⊆ [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13] by decide) h)),
                  hregRC r (by intro h; apply hr; simp at h; subst h; decide)],
            fun a ha => by
              have h0 := ha _ List.mem_cons_self
              rw [SymState.memEq_of_nil bvMemCSkipC1, hmemM a (by
                intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · rw [show ADDR_HBUF.toNat = 0x1000 from rfl]; omega
                · omega), hmemRC],
            ?_, ?_, ?_, ?_⟩
          all_goals (rw [hcM, hcM']; simp [ExecCost.add, bvSymCRedChk.res, bvSymCSkipC1.res]))
          (by simp [bvSymCRedChk.res])
      · have hu10cpc : u10c.pc = base + BitVec.ofNat 64 (4 * 128) := by
          simp only [hu10c, SymState.toState_pc, bvSymCRedChk.res, E.eval, BinOp.eval, CmpOp.eval, bne,
            hreg_s10 .x9 (by decide), hreg_s10 .x26 (by decide), hx9, hx26]
          rw [show bgsRoundL ri - 1 - k = d from rfl, bv_or_eq_zero_iff ri d (by omega) (by omega)]
          simp only [h00, decide_false, Bool.not_false, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hst167 := symRun_reloc bvSymCSet167 bvIndepCSet167 hsubSet167 u10c hu10cpc
          (by simp [Result.obligs, bvSymCSet167.res, Oblig.all])
        set u10s := bvSymCSet167.res.st.toState u10c _ with hu10s
        have hu10spc : u10s.pc = base + BitVec.ofNat 64 (4 * 129) := by
          simp only [hu10s, SymState.toState_pc, bvSymCSet167.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hregS167 : RegsPreserved [.x13] u10c u10s := SymState.regsPreserved bvPresCSet167 u10c _
        have hmemS167 : ∀ a, u10s.getMem a = u10.getMem a := fun a => by rw [SymState.memEq_of_nil bvMemCSet167, hmemRC]
        have hf174 : fetch image u10s = some (.base (.JAL .x1 (-4068#21))) := by
          rw [CodeAt.fetch_at hcode 129 0x81cff0ef#32 bv_insn_174 u10s hu10spc]; rfl
        have hj174 := Steps.of_jal_ra hf174
        set u10j := (u10s.setReg .x1 (u10s.pc + 4#64)).setPC (u10s.pc + signExtend21 (-4068#21)) with hu10j
        have hu10jpc : u10j.pc = base - 0xde0#64 := by
          rw [hu10j]; change u10s.pc + signExtend21 (-4068#21) = _
          rw [hu10spc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 129) + signExtend21 (-4068#21) = -0xde0#64 by decide,
            BitVec.sub_eq_add_neg]
        have hu10j_ra : u10j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 130) := by
          rw [hu10j, jal_getReg_x1, hu10spc, BitVec.add_assoc,
            show BitVec.ofNat 64 (4 * 129) + 4#64 = BitVec.ofNat 64 (4 * 130) from rfl]
          exact bv_ret_align hcode 130
        obtain ⟨u11, hstC1, hu11pc, hu11_10, hu11_11, hu11_12, hregC1, hmemC1⟩ :=
          houtNodeChain_spec hhnc1 u10j hu10jpc mh
            (by rw [hu10j, jal_getReg_ne _ _ _ (by decide)]; simp [hu10s, bvSymCSet167.res, RegFile.get, E.eval])
            (by rw [hu10j, jal_getMem, hmemS167, hm0]) (by rw [hu10j, jal_getMem, hmemS167, hm8]) (by rw [hu10j, jal_getMem, hmemS167, hm16])
        rw [hu10j_ra] at hu11pc
        have hex : bgsNodeExtra ri d = 0 := if_neg h00
        rw [if_neg h00, hex]
        refine (SimRun.of_steps_val (chainNodeOf mh, (0 : Node)) (Steps.of_eq (k' := 16) (c' := 19)
            (hstRedChk.trans (hst167.trans (hj174.trans hstC1)))
            (by simp [bvSymCRedChk.res, bvSymCSet167.res]) (by simp [bvSymCRedChk.res, bvSymCSet167.res]))).conseq le_rfl ?_
        rintro t' nxt' c4 ⟨rfl, rfl, rfl⟩ _
        exact ⟨hu11pc, hu11_10, hu11_11, hu11_12,
          fun r hr => by
            rw [hregC1 r (by intro h; apply hr; simp [houtNodeC1Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
                hu10j, jal_getReg_ne _ _ _ (by intro h; apply hr; subst h; decide),
                hregS167 r (by intro h; apply hr; simp at h; subst h; decide),
                hregRC r (by intro h; apply hr; simp at h; subst h; decide)],
          fun a _ => by rw [hmemC1, hu10j, jal_getMem, hmemS167], by simp, by simp, rfl, rfl⟩
    refine (hred.then_steps_var (M := 5) (Q := fun t nxt c =>
        t.pc = (if k + 1 < L then base + BitVec.ofNat 64 (4 * 69) else base + BitVec.ofNat 64 (4 * 135)) ∧
        t.getReg .x18 = nodeLo0 nxt.1 ∧ t.getReg .x19 = nodeLo1 nxt.1 ∧
        t.getReg .x20 = BitVec.ofNat 64 (nodeHiBit nxt.1) ∧
        (ri ≠ 0 ∧ d = 0 → t.getMem (sp + 112#64) = nodeLo0 nxt.2 ∧ t.getMem (sp + 120#64) = nodeLo1 nxt.2 ∧
          t.getMem (sp + 128#64) = BitVec.ofNat 64 (nodeHiBit nxt.2)) ∧
        t.getReg .x23 = BitVec.ofNat 64 (idx / 2) ∧
        (k + 1 < L → t.getReg .x26 = BitVec.ofNat 64 (L - 1 - (k + 1))) ∧
        RegsPreserved bvClimbP3Clob s t ∧
        MemEqOutside [(0x1000, 0x1060), (sp.toNat + 112, sp.toNat + 136)] s t ∧
        (c3.add c).steps ≤ 47 + 19 * (1 + bgsNodeExtra ri d) ∧ (c3.add c).cycles ≤ 46 + 151 * (1 + bgsNodeExtra ri d) ∧
        (c3.add c).blocks = 1 + bgsNodeExtra ri d ∧ (c3.add c).calls = 1 + bgsNodeExtra ri d) ?_).conseq
        (by omega) (fun _ _ _ h _ => h)
    rintro u11 nxt c4 ⟨hu11pc, hu11_10, hu11_11, hu11_12, hregR, hmemR, hstR_le, hcycR_le, hblkR, hcalR⟩ _
    have hstEnd := symRun_reloc bvSymCEnd bvIndepCEnd hsubEnd u11 hu11pc
      (by simp [Result.obligs, bvSymCEnd.res, Oblig.all])
    set t := bvSymCEnd.res.st.toState u11 _ with ht
    have hregEnd : RegsPreserved [.x18, .x19, .x20, .x26] u11 t := SymState.regsPreserved bvPresCEnd u11 _
    have hsub1 : BitVec.ofNat 64 d + 18446744073709551615#64 =
        if k + 1 < L then BitVec.ofNat 64 (L - 1 - (k + 1)) else 0xffffffffffffffff#64 := by
      by_cases h0 : k + 1 < L
      · rw [if_pos h0, show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
            bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      · have hd0 : d = 0 := by omega
        rw [if_neg h0, hd0]; rfl
    have hslt : (!(BitVec.ofNat 64 d + 18446744073709551615#64).slt 0#64) = decide (k + 1 < L) := by
      rw [hsub1]; by_cases h0 : k + 1 < L
      · rw [if_pos h0, decide_eq_true h0]
        have hf : (BitVec.ofNat 64 (L - 1 - (k + 1))).slt 0#64 = false := by
          rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond,
            bv_ofNat_toNat_of_lt (by omega), if_pos (by omega), show (0#64 : Word).toInt = 0 from rfl]; omega
        rw [hf]; rfl
      · rw [if_neg h0, decide_eq_false h0]; rfl
    have hregAll : RegsPreserved bvClimbP3Clob s t :=
      ((hreg_s10.mono (by decide)).trans (hregR.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregEnd.mono (by decide)) (fun _ h => h) (fun _ h => h)
    refine ⟨5, 5, t, le_rfl, Steps.of_eq hstEnd rfl rfl, ?_,
      by simp [ht, bvSymCEnd.res, RegFile.get, E.eval, hu11_10],
      by simp [ht, bvSymCEnd.res, RegFile.get, E.eval, hu11_11],
      by simp [ht, bvSymCEnd.res, RegFile.get, E.eval, hu11_12],
      fun h => absurd h htop,
      by rw [hregEnd .x23 (by decide), hregR .x23 (by decide), hu10_23],
      fun h => by simp only [ht, SymState.toState_getReg, bvSymCEnd.res, RegFile.get, E.eval, BinOp.eval,
           hregR .x26 (by decide), hreg_s10 .x26 (by decide), hx26', hsub1, if_pos h],
      hregAll,
      fun a ha => by
        have ha' : ∀ rng ∈ ([(0x1000, 0x1060)] : List (Nat × Nat)), a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
          intro r hr; simp at hr; subst hr; exact ha _ (by simp)
        rw [SymState.memEq_of_nil bvMemCEnd, hmemR a ha', hmemHM a (by simpa [hashBufRange] using ha'), hu9j, jal_getMem, hmem9],
      by simp only [hc3_eq, hc3'_eq, ExecCost.add]; clear * - hstO_le hstR_le hexle; omega,
      by simp only [hc3_eq, hc3'_eq, ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]; clear * - hstO_le hcycR_le; omega,
      by simp only [hc3_eq, hc3'_eq, ExecCost.add]; clear * - hblkR; omega,
      by simp only [hc3_eq, hc3'_eq, ExecCost.add]; clear * - hcalR; omega⟩
    · simp only [ht, SymState.toState_pc, bvSymCEnd.res, E.eval, BinOp.eval, CmpOp.eval,
        hregR .x26 (by decide), hreg_s10 .x26 (by decide), hx26', hslt]
      by_cases hn : k + 1 < L
      · simp only [hn, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl)
    (by clear * - hstO_le hexle; omega)

/-- Single iteration of `bv_climb_loop` (`[69..134]`), composing Parts 1–3. -/
theorem bv_climb_iter_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (htop2 : CodeAt image (base + 0x6b8#64) CODE_bv_top2)
    (hrc : CodeAt image (base - 0xd2c#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0xd7c#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xde0#64) CODE_hout_node_c1)
    (hhnm : RepAt image (base + 0x664#64))
    (_hbase4 : base.toNat % 4 = 0)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 - 144 ≤ sp.toNat) (hspHi : sp.toNat + 144 ≤ RODATA_LO)
    (gd : GoodDigest) (p : ParsedSig) (ri k idx : Nat) (cur : Node)
    (hri : ri < 12) (hk : k < bgsRoundL ri) (hidx : idx < 16)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p)
    (hdigs : ∀ i < (bgsShapeOf (bgsSh ri)).m,
      s.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0))
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 69))
    (hx2 : s.getReg .x2 = sp)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 ri)
    (hx18 : s.getReg .x18 = nodeLo0 cur)
    (hx19 : s.getReg .x19 = nodeLo1 cur)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (nodeHiBit cur))
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 (6720 + 32 * (4 * ri + (bgsRoundL ri - 1 - k) + 1)))
    (hx22 : s.getReg .x22 = 16777216#64 + BitVec.ofNat 64 (8 * bgsSh ri))
    (hx23 : s.getReg .x23 = BitVec.ofNat 64 idx)
    (hx24 : s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)))
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 (bgsRoundL ri - 1 - k)) :
    let L := bgsRoundL ri
    let d := L - 1 - k
    let cap := bgsRoundCap ri d
    let ed := (gd.roundDigits ri).getD d 0
    SimRun image s (bvClimbStepM gd p ri k idx cur) (152 + 19 * (cap + ed + bgsNodeCost ri d))
      (fun t nxt c =>
        t.pc = (if k + 1 < L then base + BitVec.ofNat 64 (4 * 69) else base + BitVec.ofNat 64 (4 * 135)) ∧
        t.getReg .x18 = nodeLo0 nxt.1 ∧
        t.getReg .x19 = nodeLo1 nxt.1 ∧
        t.getReg .x20 = BitVec.ofNat 64 (nodeHiBit nxt.1) ∧
        (ri ≠ 0 ∧ d = 0 → t.getMem (sp + 112#64) = nodeLo0 nxt.2 ∧ t.getMem (sp + 120#64) = nodeLo1 nxt.2 ∧
          t.getMem (sp + 128#64) = BitVec.ofNat 64 (nodeHiBit nxt.2)) ∧
        t.getReg .x23 = BitVec.ofNat 64 (idx / 2) ∧
        (k + 1 < L → t.getReg .x26 = BitVec.ofNat 64 (L - 1 - (k + 1))) ∧
        t.getReg .x21 = BitVec.ofNat 64 (6720 + 32 * (4 * ri + d)) ∧
        RegsPreserved bvClimbClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (sp.toNat + 112, sp.toNat + 136)] s t ∧
        c.steps ≤ 152 + 19 * (cap + ed + bgsNodeCost ri d) ∧
        c.cycles ≤ 151 + 151 * (cap + ed + bgsNodeCost ri d) ∧
        c.blocks = cap + ed + bgsNodeCost ri d ∧
        c.calls = cap + ed + bgsNodeCost ri d) := by
  intro L d cap ed
  have hp1 := bv_climb_part1_spec hcode hrc gd ri k idx cur hri hk hidx s hro
    hpc hx9 hx18 hx19 hx20 hx22 hx23 hx24 hx26
  refine SimRun.bind_to hp1 (k2 := 102 + 19 * ed + 19 * bgsNodeCost ri d) (fun u4 gCur c1 hP1 _ => by
    obtain ⟨hu4pc, hu4_10, hu4_11, hu4_12, hu4_25, hu4_27, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩ := hP1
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
      hu4_10 hu4_11 hu4_12 (by rw [hreg1 .x21 (by decide), hx21])
      (by rw [hreg1 .x23 (by decide), hx23]) (by rw [hreg1 .x24 (by decide), hx24])
      hu4_25 (by rw [hreg1 .x26 (by decide), hx26]) hu4_27
    refine SimRun.bind_to hp2 (k2 := 47 + 19 * bgsNodeCost ri d) (fun u7 gSib c2 hP2 _ => by
      obtain ⟨hu7pc, hu7_10, hu7_11, hu7_12, hu7_21, hg0, hg1, hg2, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩ := hP2
      have hp3 := bv_climb_part3_spec hcode htop2 hhmm hhnc1 hhnm hsp8 hspLo hspHi gd ri k idx gCur gSib hri hk hidx
        u7 hg0 hg1 hg2 hu7pc
        (by rw [hreg2 .x2 (by decide), hreg1 .x2 (by decide), hx2])
        (by rw [hreg2 .x9 (by decide), hreg1 .x9 (by decide), hx9])
        hu7_10 hu7_11 hu7_12
        (by rw [hreg2 .x23 (by decide), hreg1 .x23 (by decide), hx23])
        (by rw [hreg2 .x24 (by decide), hreg1 .x24 (by decide), hx24])
        (by rw [hreg2 .x25 (by decide), hu4_25])
        (by rw [hreg2 .x26 (by decide), hreg1 .x26 (by decide), hx26])
      refine hp3.conseq le_rfl ?_
      rintro t nxt c3 ⟨htpc, ht18, ht19, ht20, htT, ht23, ht26, hreg3, hmem3, hst3, hcyc3, hblk3, hcal3⟩ _
      have hregAll : RegsPreserved bvClimbClob s t :=
        ((hreg1.mono (by decide)).trans (hreg2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hreg3.mono (by decide)) (fun _ h => h) (fun _ h => h)
      refine ⟨htpc, ht18, ht19, ht20, htT, ht23, ht26, by rw [hreg3 .x21 (by decide), hu7_21], hregAll,
        fun a ha => by
          rw [hmem3 a ha,
              hmem2 a ha, hmem1 a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp))],
        by simp only [ExecCost.add]; dsimp only [L, d, cap, ed] at hst1 hst2 hst3 ⊢; omega,
        by simp only [ExecCost.add]; dsimp only [L, d, cap, ed] at hcyc1 hcyc2 hcyc3 ⊢; omega,
        by simp only [ExecCost.add, hblk1, hblk2, hblk3]; dsimp only [L, d, cap, ed]; omega,
        by simp only [ExecCost.add, hcal1, hcal2, hcal3]; dsimp only [L, d, cap, ed]; omega⟩)
      (by dsimp only [L, d, cap, ed]; omega))
    (by dsimp only [L, d, cap, ed]; omega)

/-- Full `bv_climb_loop` (`[69..134]`) by induction on `rem` (`k + rem = bgsRoundL ri`). -/
theorem bv_climb_loop_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (htop2 : CodeAt image (base + 0x6b8#64) CODE_bv_top2)
    (hrc : CodeAt image (base - 0xd2c#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0xd7c#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xde0#64) CODE_hout_node_c1)
    (hhnm : RepAt image (base + 0x664#64))
    (hbase4 : base.toNat % 4 = 0)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 - 144 ≤ sp.toNat) (hspHi : sp.toNat + 144 ≤ RODATA_LO)
    (gd : GoodDigest) (p : ParsedSig) (ri : Nat) (hri : ri < 12) :
    ∀ rem k idx (cur : Node),
      k + (rem + 1) = bgsRoundL ri → idx < 16 →
      ∀ s : MachineState, RodataAt s → SigInMem s p →
        (∀ i < (bgsShapeOf (bgsSh ri)).m,
          s.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0)) →
        s.pc = base + BitVec.ofNat 64 (4 * 69) →
        s.getReg .x2 = sp → s.getReg .x9 = BitVec.ofNat 64 ri →
        s.getReg .x18 = nodeLo0 cur → s.getReg .x19 = nodeLo1 cur →
        s.getReg .x20 = BitVec.ofNat 64 (nodeHiBit cur) →
        s.getReg .x21 = BitVec.ofNat 64 (6720 + 32 * (4 * ri + (bgsRoundL ri - 1 - k) + 1)) →
        s.getReg .x22 = 16777216#64 + BitVec.ofNat 64 (8 * bgsSh ri) →
        s.getReg .x23 = BitVec.ofNat 64 idx →
        s.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)) →
        s.getReg .x26 = BitVec.ofNat 64 (bgsRoundL ri - 1 - k) →
        let blkSum := ∑ j ∈ Finset.range (rem + 1),
          (bgsRoundCap ri (bgsRoundL ri - 1 - (k + j)) + (gd.roundDigits ri).getD (bgsRoundL ri - 1 - (k + j)) 0 +
            bgsNodeCost ri (bgsRoundL ri - 1 - (k + j)))
        SimRun image s
          (bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) (bgsRoundL ri)
            (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri) (rem + 1) k idx cur)
          (152 * (rem + 1) + 19 * blkSum)
          (fun t res c =>
            t.pc = base + BitVec.ofNat 64 (4 * 135) ∧
            t.getReg .x18 = nodeLo0 res.1 ∧ t.getReg .x19 = nodeLo1 res.1 ∧
            t.getReg .x20 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
            (ri ≠ 0 → t.getMem (sp + 112#64) = nodeLo0 res.2 ∧ t.getMem (sp + 120#64) = nodeLo1 res.2 ∧
              t.getMem (sp + 128#64) = BitVec.ofNat 64 (nodeHiBit res.2)) ∧
            t.getReg .x21 = BitVec.ofNat 64 (6720 + 32 * (4 * ri)) ∧
            RegsPreserved bvClimbClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (sp.toNat + 112, sp.toNat + 136)] s t ∧
            c.steps ≤ 152 * (rem + 1) + 19 * blkSum ∧
            c.cycles ≤ 151 * (rem + 1) + 151 * blkSum ∧
            c.blocks = blkSum ∧ c.calls = blkSum) := by
  intro rem; induction rem with
  | zero =>
    intro k idx cur hk hidx s hro hsig hdigs hpc hx2 hx9 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx26
    have hstep := bv_climb_iter_spec hcode htop2 hrc hhmm hhnc1 hhnm hbase4 hsp8 hspLo hspHi
      gd p ri k idx cur hri (by omega) hidx s hro hsig hdigs hpc hx2 hx9 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx26
    have hcomp : bvClimbStepM gd p ri k idx cur =
        bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) (bgsRoundL ri)
          (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri) 1 k idx cur := by
      simp only [bvClimbStepM, bgsVerifyOwnerClimbM]
    rw [hcomp] at hstep
    refine hstep.conseq (by simp) ?_
    rintro t res c ⟨htpc, h18, h19, h20, hT, _, _, h21, hreg, hmem, hst, hcyc, hblk, hcal⟩ _
    rw [if_neg (by omega : ¬(k + 1 < bgsRoundL ri))] at htpc
    refine ⟨htpc, h18, h19, h20, fun h => hT ⟨h, by omega⟩, by rw [h21]; exact congrArg (BitVec.ofNat 64) (by omega), hreg, hmem, ?_, ?_, ?_, ?_⟩
    all_goals (simp only [Nat.zero_add, Finset.sum_range_one, Nat.add_zero]; omega)
  | succ rem ih =>
    intro k idx cur hk hidx s hro hsig hdigs hpc hx2 hx9 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx26
    have hstep := bv_climb_iter_spec hcode htop2 hrc hhmm hhnc1 hhnm hbase4 hsp8 hspLo hspHi
      gd p ri k idx cur hri (by omega) hidx s hro hsig hdigs hpc hx2 hx9 hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx26
    have hcomp : bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) (bgsRoundL ri)
        (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri) (rem + 2) k idx cur =
        bvClimbStepM gd p ri k idx cur >>= fun nxt =>
          bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) (bgsRoundL ri)
            (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri) (rem + 1) (k + 1) (idx / 2) nxt.1 := by
      have hlast : ¬(ri ≠ 0 ∧ bgsRoundL ri - 1 - k = 0) := by omega
      rw [bgsVerifyOwnerClimbM]; simp only [bvClimbStepM, if_neg hlast, bind_assoc, pure_bind]
    rw [hcomp]
    set blk1 := bgsRoundCap ri (bgsRoundL ri - 1 - k) + (gd.roundDigits ri).getD (bgsRoundL ri - 1 - k) 0 +
      bgsNodeCost ri (bgsRoundL ri - 1 - k)
    set blkTail := ∑ j ∈ Finset.range (rem + 1),
      (bgsRoundCap ri (bgsRoundL ri - 1 - (k + 1 + j)) + (gd.roundDigits ri).getD (bgsRoundL ri - 1 - (k + 1 + j)) 0 +
        bgsNodeCost ri (bgsRoundL ri - 1 - (k + 1 + j)))
    have hblkSum := bgs_climb_blocks_sum ri (gd.roundDigits ri) (bgsRoundL ri) (rem + 1) k
    refine SimRun.bind_to hstep (k2 := 152 * (rem + 1) + 19 * blkTail) (fun u nxt c1 hP1 _ => by
      obtain ⟨hupc, hu18, hu19, hu20, _, hu23, hu26, hu21, hreg1, hmem1, hst1, hcyc1, hblk1, hcal1⟩ := hP1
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
      have htail := ih (k + 1) (idx / 2) nxt.1 (by omega) (by omega) u hroU hsigU hdigsU hupc
        (by rw [hreg1 .x2 (by decide), hx2]) (by rw [hreg1 .x9 (by decide), hx9])
        hu18 hu19 hu20 (by rw [hu21]; exact congrArg (BitVec.ofNat 64) (by omega))
        (by rw [hreg1 .x22 (by decide), hx22]) hu23
        (by rw [hreg1 .x24 (by decide), hx24]) (hu26 (by omega))
      refine htail.conseq le_rfl ?_
      rintro t res c2 ⟨htpc, h18, h19, h20, hT, h21, hreg2, hmem2, hst2, hcyc2, hblk2, hcal2⟩ _
      refine ⟨htpc, h18, h19, h20, hT, h21, hreg1.trans hreg2 (fun _ h => h) (fun _ h => h),
        hmem1.trans hmem2, ?_, ?_, ?_, ?_⟩
      all_goals (simp only [ExecCost.add]; clear * - hst1 hst2 hcyc1 hcyc2 hblk1 hblk2 hcal1 hcal2 hblkSum; omega))
      (by clear * - hblkSum; omega)


end ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyClimb
