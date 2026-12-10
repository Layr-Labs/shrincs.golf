import ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyClimb
import ShrincsGolfCandidate.M167_2832.Machine.W2826Images

/-!
# `M167_2832` BGS-CC Single-Round Verification Proof (`VfBgsVerifyRounds.lean`)

Proves lockstep `SimRun` refinement for one round (`[21..181]` of `CODE_bgs_verify`)
against `Scheme.bgsVerifyRoundM`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyRounds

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
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyClimb
open ShrincsGolfCandidate.M167_2832.Machine.W2826Search
open ShrincsGolfCandidate.M167_2832.Machine.W2826Unrank
open ShrincsGolfCandidate.M167_2832.Machine.W2826Images

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### `bv_round_loop` Single Round (`[21..181]`) -/

private def bvRPre0 : List (BitVec 32) := sliceCode CODE_bgs_verify 9 3
shrincs_block bvSymRPre0 := symRun {} bvRPre0 0x1000#64 8
private theorem bvIndepRPre0 : allPcIndep bvRPre0 = true := rfl
private theorem bvMemRPre0 : bvSymRPre0.res.st.mem = [] := rfl
private theorem bvPresRPre0 : regFilePreserved [.x10, .x21] bvSymRPre0.res.st.regs = true := rfl

private def bvRSh0 : List (BitVec 32) := sliceCode CODE_bgs_verify 12 2
shrincs_block bvSymRSh0 := symRun {} bvRSh0 0x1000#64 6
private theorem bvIndepRSh0 : allPcIndep bvRSh0 = true := rfl
private theorem bvMemRSh0 : bvSymRSh0.res.st.mem = [] := rfl
private theorem bvPresRSh0 : regFilePreserved [.x10] bvSymRSh0.res.st.regs = true := rfl

private def bvRChk11 : List (BitVec 32) := sliceCode CODE_bgs_verify 14 2
shrincs_block bvSymRChk11 := symRun {} bvRChk11 0x1000#64 6
private theorem bvIndepRChk11 : allPcIndep bvRChk11 = true := rfl
private theorem bvMemRChk11 : bvSymRChk11.res.st.mem = [] := rfl
private theorem bvPresRChk11 : regFilePreserved [.x5] bvSymRChk11.res.st.regs = true := rfl

private def bvRSh11 : List (BitVec 32) := sliceCode CODE_bgs_verify 16 2
shrincs_block bvSymRSh11 := symRun {} bvRSh11 0x1000#64 6
private theorem bvIndepRSh11 : allPcIndep bvRSh11 = true := rfl
private theorem bvMemRSh11 : bvSymRSh11.res.st.mem = [] := rfl
private theorem bvPresRSh11 : regFilePreserved [.x10, .x21] bvSymRSh11.res.st.regs = true := rfl

private def bvRStoreSh : List (BitVec 32) := sliceCode CODE_bgs_verify 18 1
shrincs_block bvSymRStoreSh := symRun {} bvRStoreSh 0x1000#64 4
private theorem bvIndepRStoreSh : allPcIndep bvRStoreSh = true := rfl
private theorem bvPresRStoreSh : regFilePreserved [] bvSymRStoreSh.res.st.regs = true := rfl

private def bvRUnrankPre : List (BitVec 32) := sliceCode CODE_bgs_verify 19 7
shrincs_block bvSymRUnrankPre := symRun {} bvRUnrankPre 0x1000#64 12
private theorem bvIndepRUnrankPre : allPcIndep bvRUnrankPre = true := rfl
private theorem bvMemRUnrankPre : bvSymRUnrankPre.res.st.mem = [] := rfl
private theorem bvPresRUnrankPre : regFilePreserved [.x5, .x6, .x11, .x12] bvSymRUnrankPre.res.st.regs = true := rfl

private def bvRPostUnrank : List (BitVec 32) := sliceCode CODE_bgs_verify 27 13
shrincs_block bvSymRPostUnrank := symRun {} bvRPostUnrank 0x1000#64 20
private theorem bvIndepRPostUnrank : allPcIndep bvRPostUnrank = true := rfl
private theorem bvMemRPostUnrank : bvSymRPostUnrank.res.st.mem = [] := rfl
private theorem bvPresRPostUnrank : regFilePreserved [.x5, .x6, .x7, .x22, .x23, .x24] bvSymRPostUnrank.res.st.regs = true := rfl

private def bvRLeaf11Pre : List (BitVec 32) := sliceCode CODE_bgs_verify 40 15
shrincs_block bvSymRLeaf11Pre := symRun {} bvRLeaf11Pre 0x1000#64 20
private theorem bvIndepRLeaf11Pre : allPcIndep bvRLeaf11Pre = true := rfl
private theorem bvMemRLeaf11Pre : bvSymRLeaf11Pre.res.st.mem = [] := rfl
private theorem bvPresRLeaf11Pre :
    regFilePreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] bvSymRLeaf11Pre.res.st.regs = true := rfl

private def bvRLeaf11Post : List (BitVec 32) := sliceCode CODE_bgs_verify 56 4
shrincs_block bvSymRLeaf11Post := symRun {} bvRLeaf11Post 0x1000#64 8
private theorem bvIndepRLeaf11Post : allPcIndep bvRLeaf11Post = true := rfl
private theorem bvMemRLeaf11Post : bvSymRLeaf11Post.res.st.mem = [] := rfl
private theorem bvPresRLeaf11Post : regFilePreserved [.x18, .x19, .x20] bvSymRLeaf11Post.res.st.regs = true := rfl

private def bvRLeafGLPre : List (BitVec 32) := sliceCode CODE_bgs_verify 60 12
shrincs_block bvSymRLeafGLPre := symRun {} bvRLeafGLPre 0x1000#64 16
private theorem bvIndepRLeafGLPre : allPcIndep bvRLeafGLPre = true := rfl
private theorem bvMemRLeafGLPre : bvSymRLeafGLPre.res.st.mem = [] := rfl
private theorem bvPresRLeafGLPre :
    regFilePreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] bvSymRLeafGLPre.res.st.regs = true := rfl

private def bvRLeafGLMid : List (BitVec 32) := sliceCode CODE_bgs_verify 73 1
shrincs_block bvSymRLeafGLMid := symRun {} bvRLeafGLMid 0x1000#64 4
private theorem bvIndepRLeafGLMid : allPcIndep bvRLeafGLMid = true := rfl
private theorem bvMemRLeafGLMid : bvSymRLeafGLMid.res.st.mem = [] := rfl
private theorem bvPresRLeafGLMid : regFilePreserved [.x13] bvSymRLeafGLMid.res.st.regs = true := rfl

private def bvRLeafGLPost : List (BitVec 32) := sliceCode CODE_bgs_verify 75 3
shrincs_block bvSymRLeafGLPost := symRun {} bvRLeafGLPost 0x1000#64 6
private theorem bvIndepRLeafGLPost : allPcIndep bvRLeafGLPost = true := rfl
private theorem bvMemRLeafGLPost : bvSymRLeafGLPost.res.st.mem = [] := rfl
private theorem bvPresRLeafGLPost : regFilePreserved [.x18, .x19, .x20] bvSymRLeafGLPost.res.st.regs = true := rfl

private def bvRClimbInit : List (BitVec 32) := sliceCode CODE_bgs_verify 78 1
shrincs_block bvSymRClimbInit := symRun {} bvRClimbInit 0x1000#64 4
private theorem bvIndepRClimbInit : allPcIndep bvRClimbInit = true := rfl
private theorem bvMemRClimbInit : bvSymRClimbInit.res.st.mem = [] := rfl
private theorem bvPresRClimbInit : regFilePreserved [.x25] bvSymRClimbInit.res.st.regs = true := rfl

private def bvRDec : List (BitVec 32) := sliceCode CODE_bgs_verify 168 2
shrincs_block bvSymRDec := symRun {} bvRDec 0x1000#64 6
private theorem bvIndepRDec : allPcIndep bvRDec = true := rfl
private theorem bvMemRDec : bvSymRDec.res.st.mem = [] := rfl
private theorem bvPresRDec : regFilePreserved [.x9] bvSymRDec.res.st.regs = true := rfl

def bvRoundClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28, .x29, .x30, .x31]

/-- Single round of `bv_round_loop` (`[21..181]`) matching `Scheme.bgsVerifyRoundM gd p ri childTop`. -/
theorem bv_round_iter_spec {image : Image} {base sp : Word}
    (hcode : CodeAt image base CODE_bgs_verify)
    (htop2 : CodeAt image (base + 0x7d4#64) CODE_bv_top2)
    (hucw : CodeAt image (base - 0xc1c#64) CODE_unrank_cw)
    (hws : CodeAt image (base + 0xfffffffffffffbe8#64) CODE_cw_wsearch_body)
    (hwj : ∀ u : MachineState, u.pc = (base + 0xfffffffffffffbe8#64) + BitVec.ofNat 64 (4 * 25) → Steps image u 1 1 (u.setPC (base - 0xc1c#64)))
    (hrc : CodeAt image (base - 0xd78#64) CODE_run_chain)
    (hhmm : CodeAt image (base - 0xdc8#64) CODE_hash_merge_m)
    (hhnc1 : CodeAt image (base - 0xe2c#64) CODE_hout_node_c1)
    (hhnm : RepAt image (base + 0x780#64))
    (hbase4 : base.toNat % 4 = 0)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 - 144 ≤ sp.toNat) (hspHi : sp.toNat + 144 ≤ RODATA_LO)
    (gd : GoodDigest) (carryMsg : Nat) (p : ParsedSig) (ri : Nat) (childTop : Node × Node)
    (hri : ri < 12)
    (s : MachineState) (hro : RodataAt s) (hsig : SigInMem s p) (hd : DigestInMem s gd carryMsg)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 9))
    (hx2 : s.getReg .x2 = sp)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 gd.posNat)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 ri)
    (hct : ri < 11 → s.getReg .x18 = nodeLo0 childTop.1 ∧ s.getReg .x19 = nodeLo1 childTop.1 ∧
      s.getReg .x20 = BitVec.ofNat 64 (nodeHiBit childTop.1) ∧
      s.getReg .x25 = nodeLo0 childTop.2 ∧ s.getReg .x26 = nodeLo1 childTop.2 ∧
      s.getReg .x27 = BitVec.ofNat 64 (nodeHiBit childTop.2)) :
    let overhead := if ri = 11 then 806 else if ri = 0 then 943 else 929
    let blks := bgsRoundBlocks ri
    SimRun image s (bgsVerifyRoundM gd p ri childTop) (overhead + 19 * blks)
      (fun t res c =>
        t.pc = (if 0 < ri then base + BitVec.ofNat 64 (4 * 9) else base + BitVec.ofNat 64 (4 * 170)) ∧
        t.getReg .x9 = (if 0 < ri then BitVec.ofNat 64 (ri - 1) else 0xffffffffffffffff#64) ∧
        t.getReg .x18 = nodeLo0 res.1 ∧ t.getReg .x19 = nodeLo1 res.1 ∧
        t.getReg .x20 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        (ri ≠ 0 → t.getReg .x25 = nodeLo0 res.2 ∧ t.getReg .x26 = nodeLo1 res.2 ∧
          t.getReg .x27 = BitVec.ofNat 64 (nodeHiBit res.2)) ∧
        RegsPreserved bvRoundClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (sp.toNat + 104, sp.toNat + 136)] s t ∧
        c.steps ≤ overhead + 19 * blks ∧
        c.cycles ≤ overhead + 151 * blks ∧
        c.blocks = blks ∧ c.calls = blks) := by
  intro overhead blks
  have hsh3 : bgsSh ri < 3 := bgsSh_lt3 ri
  have hsp104 : (sp + 104#64).toNat = sp.toNat + 104 := by
    rw [BitVec.toNat_add, show (104#64 : Word).toNat = 104 from rfl]
    exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hsp104_v : accessValid (sp + 104#64) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hsp104]; unfold RODATA_LO MEMORY_BYTES at *; omega) (by rw [hsp104]; omega)
  -- `[21..29]` select `(a0 = bgsSh ri, s5 = bgsRoundL ri)`
  have hshSel : ∃ u1 : MachineState, ∃ kS : Nat, kS ≤ (if ri = 11 then 7 else 5) ∧
      Steps image s kS kS u1 ∧ u1.pc = base + BitVec.ofNat 64 (4 * 18) ∧
      u1.getReg .x10 = BitVec.ofNat 64 (bgsSh ri) ∧
      u1.getReg .x21 = BitVec.ofNat 64 (bgsRoundL ri) ∧
      RegsPreserved [.x5, .x10, .x21] s u1 ∧ (∀ a, u1.getMem a = s.getMem a) := by
    have hsubP0 : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) bvRPre0 := by
      simpa [bvRPre0, sliceCode] using CodeAt.sub hcode 9 3 (by decide)
    have hstP0 := symRun_reloc bvSymRPre0 bvIndepRPre0 hsubP0 s hpc
      (by simp [Result.obligs, bvSymRPre0.res, Oblig.all])
    set v0 := bvSymRPre0.res.st.toState s _ with hv0
    have hreg0 : RegsPreserved [.x10, .x21] s v0 := SymState.regsPreserved bvPresRPre0 s _
    have hmem0 : ∀ a, v0.getMem a = s.getMem a := SymState.memEq_of_nil bvMemRPre0 s _
    by_cases hr0 : ri = 0
    · subst hr0
      have hv0pc : v0.pc = base + BitVec.ofNat 64 (4 * 12) := by
        simp only [hv0, SymState.toState_pc, bvSymRPre0.res, E.eval, CmpOp.eval, bne, hx9,
          beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) bvRSh0 := by
        simpa [bvRSh0, sliceCode] using CodeAt.sub hcode 12 2 (by decide)
      have hst0 := symRun_reloc bvSymRSh0 bvIndepRSh0 hsub0 v0 hv0pc
        (by simp [Result.obligs, bvSymRSh0.res, Oblig.all])
      set v1 := bvSymRSh0.res.st.toState v0 _ with hv1
      refine ⟨v1, 5, by decide, Steps.of_eq (hstP0.trans hst0)
          (by simp [bvSymRPre0.res, bvSymRSh0.res]) (by simp [bvSymRPre0.res, bvSymRSh0.res]),
        by simp only [hv1, SymState.toState_pc, bvSymRSh0.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
        by simp [hv1, bvSymRSh0.res, RegFile.get, E.eval, bgsSh],
        by rw [SymState.regsPreserved bvPresRSh0 v0 _ .x21 (by decide)]
           simp [hv0, bvSymRPre0.res, RegFile.get, E.eval, bgsRoundL],
        (hreg0.mono (by decide)).trans ((SymState.regsPreserved bvPresRSh0 v0 _).mono (by decide))
          (fun _ h => h) (fun _ h => h),
        fun a => by rw [SymState.memEq_of_nil bvMemRSh0, hmem0]⟩
    · have hne0 : BitVec.ofNat 64 ri ≠ 0#64 := fun h => by
        have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact hr0 this
      have hv0pc : v0.pc = base + BitVec.ofNat 64 (4 * 14) := by
        simp only [hv0, SymState.toState_pc, bvSymRPre0.res, E.eval, CmpOp.eval, hx9,
          bne_iff_ne, if_pos hne0]
        exact bv_reloc_off base _ _ _ rfl
      have hsub11 : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) bvRChk11 := by
        simpa [bvRChk11, sliceCode] using CodeAt.sub hcode 14 2 (by decide)
      have hst11 := symRun_reloc bvSymRChk11 bvIndepRChk11 hsub11 v0 hv0pc
        (by simp [Result.obligs, bvSymRChk11.res, Oblig.all])
      set v1 := bvSymRChk11.res.st.toState v0 _ with hv1
      have hreg1 : RegsPreserved [.x5] v0 v1 := SymState.regsPreserved bvPresRChk11 v0 _
      have hmem1 : ∀ a, v1.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil bvMemRChk11, hmem0]
      by_cases hr11 : ri = 11
      · subst hr11
        have hv1pc : v1.pc = base + BitVec.ofNat 64 (4 * 16) := by
          simp only [hv1, SymState.toState_pc, bvSymRChk11.res, E.eval, CmpOp.eval, bne,
            hreg0 .x9 (by decide), hx9, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsubS11 : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) bvRSh11 := by
          simpa [bvRSh11, sliceCode] using CodeAt.sub hcode 16 2 (by decide)
        have hstS11 := symRun_reloc bvSymRSh11 bvIndepRSh11 hsubS11 v1 hv1pc
          (by simp [Result.obligs, bvSymRSh11.res, Oblig.all])
        set v2 := bvSymRSh11.res.st.toState v1 _ with hv2
        refine ⟨v2, 7, by decide, Steps.of_eq (hstP0.trans (hst11.trans hstS11))
            (by simp [bvSymRPre0.res, bvSymRChk11.res, bvSymRSh11.res])
            (by simp [bvSymRPre0.res, bvSymRChk11.res, bvSymRSh11.res]),
          by simp only [hv2, SymState.toState_pc, bvSymRSh11.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by simp [hv2, bvSymRSh11.res, RegFile.get, E.eval, bgsSh],
          by simp [hv2, bvSymRSh11.res, RegFile.get, E.eval, bgsRoundL],
          (hreg0.mono (by decide)).trans
            ((hreg1.mono (by decide)).trans ((SymState.regsPreserved bvPresRSh11 v1 _).mono (by decide))
              (fun _ h => h) (fun _ h => h)) (fun _ h => h) (fun _ h => h),
          fun a => by rw [SymState.memEq_of_nil bvMemRSh11, hmem1]⟩
      · have hne11 : BitVec.ofNat 64 ri ≠ 11#64 := fun h => by
          have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact hr11 this
        refine ⟨v1, 5, by simp [hr11], Steps.of_eq (hstP0.trans hst11)
            (by simp [bvSymRPre0.res, bvSymRChk11.res]) (by simp [bvSymRPre0.res, bvSymRChk11.res]),
          by simp only [hv1, SymState.toState_pc, bvSymRChk11.res, E.eval, CmpOp.eval,
               hreg0 .x9 (by decide), hx9, bne_iff_ne, if_pos hne11]
             exact bv_reloc_off base _ _ _ rfl,
          by rw [hreg1 .x10 (by decide)]; simp [hv0, bvSymRPre0.res, RegFile.get, E.eval, bgsSh, hr0, hr11],
          by rw [hreg1 .x21 (by decide)]; simp [hv0, bvSymRPre0.res, RegFile.get, E.eval, bgsRoundL, hr11],
          (hreg0.mono (by decide)).trans (hreg1.mono (by decide)) (fun _ h => h) (fun _ h => h), hmem1⟩
  obtain ⟨u1, kS, hkS, hstS, hu1pc, hu1_10, hu1_21, hreg1, hmem1⟩ := hshSel
  -- `[30]` store `sh` at `104(sp)`
  have hsubStSh : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) bvRStoreSh := by
    simpa [bvRStoreSh, sliceCode] using CodeAt.sub hcode 18 1 (by decide)
  have hstStSh := symRun_reloc bvSymRStoreSh bvIndepRStoreSh hsubStSh u1 hu1pc
    (by simp only [Result.obligs, bvSymRStoreSh.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hreg1 .x2 (by decide), hx2, and_true]; exact hsp104_v)
  set u2 := bvSymRStoreSh.res.st.toState u1 _ with hu2
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 19) := by
    simp only [hu2, SymState.toState_pc, bvSymRStoreSh.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hreg2 : ∀ r, u2.getReg r = u1.getReg r := fun r => SymState.regsPreserved bvPresRStoreSh u1 _ r (by simp)
  have hmem2 : MemEqOutside [(sp.toNat + 104, sp.toNat + 112)] s u2 := fun a ha => by
    have h0 := ha _ List.mem_cons_self
    rw [show u2.getMem a = u1.getMem a by
      apply SymState.memEqOutside u1 _ _ a ha
      intro kv hkv b hb; have hb0 := hb _ List.mem_cons_self
      simp only [bvSymRStoreSh.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; intro heq; have := congrArg BitVec.toNat heq
      simp only [Addr.eval, E.eval, BinOp.eval, hreg1 .x2 (by decide), hx2, hsp104] at this; omega]
    exact hmem1 a
  have hu2_sh : u2.getMem (sp + 104#64) = BitVec.ofNat 64 (bgsSh ri) := by
    simp only [hu2, SymState.toState_getMem, bvSymRStoreSh.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hreg1 .x2 (by decide), hx2, hu1_10, ↓reduceIte]
  -- `[31..37]` setup + `[38]` jal unrank_cw
  have hrkAddr : (4576#64 : Word) + (BitVec.ofNat 64 ri <<< 3) = ADDR_BGS_RK + BitVec.ofNat 64 (8 * ri) := by
    rw [bv_shl_ofNat_eq ri 3 (by decide) (by omega)]; exact congrArg (ADDR_BGS_RK + BitVec.ofNat 64 ·) (by omega)
  have hrkAddr' : (BitVec.ofNat 64 ri <<< 3) + (4576#64 : Word) = ADDR_BGS_RK + BitVec.ofNat 64 (8 * ri) := by
    rw [BitVec.add_comm]; exact hrkAddr
  have hrk_toNat : (ADDR_BGS_RK + BitVec.ofNat 64 (8 * ri)).toNat = 0x11e0 + 8 * ri := by
    rw [BitVec.toNat_add, show ADDR_BGS_RK.toNat = 0x11e0 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hsubUP : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) bvRUnrankPre := by
    simpa [bvRUnrankPre, sliceCode] using CodeAt.sub hcode 19 7 (by decide)
  have hstUP := symRun_reloc bvSymRUnrankPre bvIndepRUnrankPre hsubUP u2 hu2pc
    (by simp only [Result.obligs, bvSymRUnrankPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hreg2, hreg1 .x9 (by decide), hx9, show (3#64 : Word).toNat % 64 = 3 from rfl, hrkAddr, hrkAddr',
          BitVec.add_zero, and_true]
        exact accessValid_of_nat _ 8 (by rw [hrk_toNat]; unfold MEMORY_BYTES; omega) (by rw [hrk_toNat]; omega))
  set u3 := bvSymRUnrankPre.res.st.toState u2 _ with hu3
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 26) := by
    simp only [hu3, SymState.toState_pc, bvSymRUnrankPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hregUP : RegsPreserved [.x5, .x6, .x11, .x12] u2 u3 := SymState.regsPreserved bvPresRUnrankPre u2 _
  have hmem3 : ∀ a, u3.getMem a = u2.getMem a := SymState.memEq_of_nil bvMemRUnrankPre u2 _
  have hf38 : fetch image u3 = some (.base (.JAL .x1 (0x1ffb80#21))) := by
    rw [CodeAt.fetch_at hcode 26 0xb81ff0ef#32 bv_insn_38 u3 hu3pc]; rfl
  have hj38 := Steps.of_jal_ra hf38
  set u3j := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 (0x1ffb80#21)) with hu3j
  have hu3jpc : u3j.pc = base + 0xfffffffffffffbe8#64 := by
    rw [hu3j]; change u3.pc + signExtend21 (0x1ffb80#21) = _
    rw [hu3pc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 26) + signExtend21 (0x1ffb80#21) = 0xfffffffffffffbe8#64 by decide]
  have hu3j_ra : u3j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 27) := by
    rw [hu3j, jal_getReg_x1, hu3pc, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 26) + 4#64 = BitVec.ofNat 64 (4 * 27) from rfl]
    exact bv_ret_align hcode 27
  have hro3j : RodataAt u3j := hro.of_memEqOutside
    (fun a ha => by rw [hu3j, jal_getMem, hmem3, hmem2 a ha]) (by intro r hr; simp at hr; subst hr; omega)
  have hrW : gd.rank ri < wsCum (bgsSh ri) (wsN (bgsSh ri)) := by
    rw [wsCum_top _ hsh3]
    have hl := gd_rank_lt gd ri hri
    by_cases h0 : ri = 0
    · subst h0; simpa [bgsRankRadix, bgsSh] using hl
    · by_cases h11 : ri = 11
      · subst h11; simpa [bgsRankRadix, bgsSh] using hl
      · simpa [bgsRankRadix, bgsSh, h0, h11] using hl
  obtain ⟨u4, kUcw, ix, hkUcw, hstUcw, hu4pc, ⟨_, hc1, hc2⟩, hu4Digs, hregUcw, hmemUcw⟩ :=
    wUnrankCw_spec hws hwj hucw wsCum u3j hro3j hu3jpc (bgsSh ri) (gd.rank ri) hsh3
      ADDR_BGS_DIGS (by decide) (by have := bgsShape_bounds (bgsSh ri) hsh3; unfold RODATA_LO; simp [ADDR_BGS_DIGS]; omega)
      (by rw [hu3j, jal_getReg_ne _ _ _ (by decide), hregUP .x10 (by decide), hreg2, hu1_10])
      (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]
          simp only [hu3, SymState.toState_getReg, bvSymRUnrankPre.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
            hreg2, hreg1 .x9 (by decide), hx9, show (3#64 : Word).toNat % 64 = 3 from rfl, hrkAddr, hrkAddr', BitVec.add_zero]
          rw [hmem2 _ (by intro r hr; simp at hr; subst hr; rw [hrk_toNat]; omega)]
          exact hd.ranks ri hri)
      (by rw [hu3j, jal_getReg_ne _ _ _ (by decide)]; simp [hu3, bvSymRUnrankPre.res, RegFile.get, E.eval, ADDR_BGS_DIGS])
      (rodata_wsTab hro3j _ hsh3) (wsCum_lt _ hsh3) (wsCum_zero _) hrW
  rw [hu3j_ra] at hu4pc
  have hidx : bgsRankIdx gd ri = ix := by
    apply bgsRankIdx_of_cum gd ri hri ix
    · by_cases h0 : ri = 0
      · subst h0; simpa [wsCum, bgsSh] using hc1
      · by_cases h11 : ri = 11
        · subst h11; simpa [wsCum, bgsSh] using hc1
        · simpa [wsCum, bgsSh, h0, h11] using hc1
    · by_cases h0 : ri = 0
      · subst h0; simpa [wsCum, bgsSh] using hc2
      · by_cases h11 : ri = 11
        · subst h11; simpa [wsCum, bgsSh] using hc2
        · simpa [wsCum, bgsSh, h0, h11] using hc2
  have hucw_bd : kUcw ≤ if ri = 11 then 423 else if ri = 0 then 273 else 259 := by
    by_cases h0 : ri = 0
    · subst h0; simp [bgsSh, bgsShapeOf, shape0, BGS_E0] at hkUcw ⊢; omega
    · by_cases h11 : ri = 11
      · subst h11; simp [bgsSh, bgsShapeOf, shapeL, BGS_EL] at hkUcw ⊢; omega
      · simp [h0, h11, bgsSh, bgsShapeOf, shapeM, BGS_EM] at hkUcw ⊢; omega
  have hmem4_s : MemEqOutside [(0x1240, 0x1260), (sp.toNat + 104, sp.toNat + 112)] s u4 := fun a ha => by
    have h0 := ha _ List.mem_cons_self
    have h1 := ha _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [hmemUcw a (by intro r hr; simp at hr; subst hr; have := bgsShape_bounds (bgsSh ri) hsh3; simp [ADDR_BGS_DIGS] at *; omega),
        hu3j, jal_getMem, hmem3, hmem2 a (by intro r hr; simp at hr; subst hr; exact h1)]
  have hdigs4 : ∀ i < (bgsShapeOf (bgsSh ri)).m,
      u4.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0) := fun i hi => by
    rw [hu4Digs i hi, bgsRoundDigits_eq_unrank gd ri hri, hidx]
  have hreg_s4 : ∀ r ∉ ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21,
      .x28, .x29, .x30, .x31] : List Reg), u4.getReg r = s.getReg r := fun r hr => by
    rw [hregUcw r (by intro h; apply hr; simp [unrankCwClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        hu3j, jal_getReg_ne _ _ _ (by intro h; apply hr; subst h; decide),
        hregUP r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl <;> decide),
        hreg2, hreg1 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide)]
  have hu4_21 : u4.getReg .x21 = BitVec.ofNat 64 (bgsRoundL ri) := by
    rw [hregUcw .x21 (by decide), hu3j, jal_getReg_ne _ _ _ (by decide), hregUP .x21 (by decide), hreg2, hu1_21]
  -- `[39..51]` load `owner`, `leaf`, form `s8 = bgsWord1 pos 0 owner`, branch `ri = 11` vs `ri < 11`
  have howAddr : (4480#64 : Word) + (BitVec.ofNat 64 ri <<< 3) = ADDR_OWNERS + BitVec.ofNat 64 (8 * ri) := by
    rw [bv_shl_ofNat_eq ri 3 (by decide) (by omega)]; exact congrArg (ADDR_OWNERS + BitVec.ofNat 64 ·) (by omega)
  have howAddr' : (BitVec.ofNat 64 ri <<< 3) + (4480#64 : Word) = ADDR_OWNERS + BitVec.ofNat 64 (8 * ri) := by
    rw [BitVec.add_comm]; exact howAddr
  have hlfAddr : (4384#64 : Word) + (BitVec.ofNat 64 ri <<< 3) = ADDR_LEAVES + BitVec.ofNat 64 (8 * ri) := by
    rw [bv_shl_ofNat_eq ri 3 (by decide) (by omega)]; exact congrArg (ADDR_LEAVES + BitVec.ofNat 64 ·) (by omega)
  have hlfAddr' : (BitVec.ofNat 64 ri <<< 3) + (4384#64 : Word) = ADDR_LEAVES + BitVec.ofNat 64 (8 * ri) := by
    rw [BitVec.add_comm]; exact hlfAddr
  have how_toNat : (ADDR_OWNERS + BitVec.ofNat 64 (8 * ri)).toNat = 0x1180 + 8 * ri := by
    rw [BitVec.toNat_add, show ADDR_OWNERS.toNat = 0x1180 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have hlf_toNat : (ADDR_LEAVES + BitVec.ofNat 64 (8 * ri)).toNat = 0x1120 + 8 * ri := by
    rw [BitVec.toNat_add, show ADDR_LEAVES.toNat = 0x1120 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega
  have how_v : accessValid (ADDR_OWNERS + BitVec.ofNat 64 (8 * ri)) 8 = true :=
    accessValid_of_nat _ 8 (by rw [how_toNat]; unfold MEMORY_BYTES; omega) (by rw [how_toNat]; omega)
  have hlf_v : accessValid (ADDR_LEAVES + BitVec.ofNat 64 (8 * ri)) 8 = true :=
    accessValid_of_nat _ 8 (by rw [hlf_toNat]; unfold MEMORY_BYTES; omega) (by rw [hlf_toNat]; omega)
  have hsubPU : CodeAt image (base + BitVec.ofNat 64 (4 * 27)) bvRPostUnrank := by
    simpa [bvRPostUnrank, sliceCode] using CodeAt.sub hcode 27 13 (by decide)
  have hstPU := symRun_reloc bvSymRPostUnrank bvIndepRPostUnrank hsubPU u4 hu4pc
    (by simp only [Result.obligs, bvSymRPostUnrank.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hreg_s4 .x9 (by decide), hx9, show (3#64 : Word).toNat % 64 = 3 from rfl,
          howAddr, howAddr', hlfAddr, hlfAddr', BitVec.add_zero, how_v, hlf_v, and_self])
  set u5 := bvSymRPostUnrank.res.st.toState u4 _ with hu5
  have hregPU : RegsPreserved [.x5, .x6, .x7, .x22, .x23, .x24] u4 u5 := SymState.regsPreserved bvPresRPostUnrank u4 _
  have hmem5 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil bvMemRPostUnrank u4 _
  have hu4_ow : u4.getMem (ADDR_OWNERS + BitVec.ofNat 64 (8 * ri)) = BitVec.ofNat 64 (gd.owner ri) := by
    rw [hmem4_s _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (rw [how_toNat]; omega))]; exact hd.owners ri hri
  have hu4_lf : u4.getMem (ADDR_LEAVES + BitVec.ofNat 64 (8 * ri)) = BitVec.ofNat 64 (gd.leaf ri) := by
    rw [hmem4_s _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (rw [hlf_toNat]; omega))]; exact hd.leaves ri hri
  have hu5_23 : u5.getReg .x23 = BitVec.ofNat 64 (gd.leaf ri) := by
    simp only [hu5, SymState.toState_getReg, bvSymRPostUnrank.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hreg_s4 .x9 (by decide), hx9, show (3#64 : Word).toNat % 64 = 3 from rfl, hlfAddr, hlfAddr', BitVec.add_zero, hu4_lf]
  have hu5_24 : u5.getReg .x24 = BitVec.ofNat 64 (bgsWord1 gd.posNat 0 (gd.owner ri)) := by
    simp only [hu5, SymState.toState_getReg, bvSymRPostUnrank.res, RegFile.get, E.eval, BinOp.eval, Addr.eval,
      hreg_s4 .x8 (by decide), hreg_s4 .x9 (by decide), hx8, hx9,
      show (3#64 : Word).toNat % 64 = 3 from rfl, show (48#64 : Word).toNat % 64 = 48 from rfl,
      howAddr, howAddr', BitVec.add_zero, hu4_ow]
    exact bgsWord1_rv64 gd.posNat (gd.owner ri) (gd_pos_lt gd) (lt_trans (gd_owner_lt gd ri) (by decide))
  have hstPre5 : Steps image s (kS + kUcw + 22) (kS + kUcw + 22) u5 :=
    Steps.of_eq (hstS.trans (hstStSh.trans (hstUP.trans (hj38.trans (hstUcw.trans hstPU)))))
      (by simp [bvSymRStoreSh.res, bvSymRUnrankPre.res, bvSymRPostUnrank.res]; omega)
      (by simp [bvSymRStoreSh.res, bvSymRUnrankPre.res, bvSymRPostUnrank.res]; omega)
  have hreg_s5 : ∀ r ∉ ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21,
      .x22, .x23, .x24, .x28, .x29, .x30, .x31] : List Reg), u5.getReg r = s.getReg r := fun r hr => by
    rw [hregPU r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        hreg_s4 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
  -- Leaf computation: `[52..71]` (`ri = 11`) or `[72..89]` (`ri < 11`), landing at `[90]` (`bv_climb_init`)
  set leafM : OracleComp HashSpec Node :=
    if ri = 11 then
      bgsGuardChainM gd.posNat 11 (gd.owner 11) 2 (gd.leaf 11)
        (capL 2 - (gd.roundDigits 11).getD 2 0) ((gd.roundDigits 11).getD 2 0) (p.step1 ⟨0, by decide⟩)
    else do
      let ans ← hQuery (wireBgsMerge gd.posNat ri (gd.owner ri) (gd.leaf ri) childTop.1 childTop.2)
      pure (chainNodeOf ans)
  set leafBlks : Nat := if ri = 11 then (gd.roundDigits 11).getD 2 0 else 1
  have hleaf_sim : SimRun image u5 leafM (if ri = 11 then 46 + 19 * leafBlks else 51)
      (fun u6 leafNd cL =>
        u6.pc = base + BitVec.ofNat 64 (4 * 78) ∧
        u6.getReg .x18 = nodeLo0 leafNd ∧ u6.getReg .x19 = nodeLo1 leafNd ∧
        u6.getReg .x20 = BitVec.ofNat 64 (nodeHiBit leafNd) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
          .x18, .x19, .x20, .x28, .x29, .x30, .x31] u5 u6 ∧
        MemEqOutside [(0x1000, 0x1060)] u5 u6 ∧
        cL.steps ≤ (if ri = 11 then 46 + 19 * leafBlks else 51) ∧
        cL.cycles ≤ (if ri = 11 then 46 + 151 * leafBlks else 35 + 151 * leafBlks) ∧
        cL.blocks = leafBlks ∧ cL.calls = leafBlks) := by
    by_cases hr11 : ri = 11
    · subst hr11
      have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 40) := by
        simp only [hu5, SymState.toState_pc, bvSymRPostUnrank.res, E.eval, CmpOp.eval, bne,
          hreg_s4 .x9 (by decide), hx9, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsubL11 : CodeAt image (base + BitVec.ofNat 64 (4 * 40)) bvRLeaf11Pre := by
        simpa [bvRLeaf11Pre, sliceCode] using CodeAt.sub hcode 40 15 (by decide)
      have hstL11 := symRun_reloc bvSymRLeaf11Pre bvIndepRLeaf11Pre hsubL11 u5 hu5pc
        (by simp only [Result.obligs, bvSymRLeaf11Pre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, and_true])
      set u5a := bvSymRLeaf11Pre.res.st.toState u5 _ with hu5a
      have hu5apc : u5a.pc = base + BitVec.ofNat 64 (4 * 55) := by
        simp only [hu5a, SymState.toState_pc, bvSymRLeaf11Pre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hregL11 : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u5 u5a :=
        SymState.regsPreserved bvPresRLeaf11Pre u5 _
      have hmem5a : ∀ a, u5a.getMem a = u5.getMem a := SymState.memEq_of_nil bvMemRLeaf11Pre u5 _
      have hf67 : fetch image u5a = some (.base (.JAL .x1 (-3668#21))) := by
        rw [CodeAt.fetch_at hcode 55 0x9acff0ef#32 bv_insn_67 u5a hu5apc]; rfl
      have hj67 := Steps.of_jal_ra hf67
      set u5j := (u5a.setReg .x1 (u5a.pc + 4#64)).setPC (u5a.pc + signExtend21 (-3668#21)) with hu5j
      have hu5jpc : u5j.pc = base - 0xd78#64 := by
        rw [hu5j]; change u5a.pc + signExtend21 (-3668#21) = _
        rw [hu5apc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 55) + signExtend21 (-3668#21) = -0xd78#64 by decide,
          BitVec.sub_eq_add_neg]
      have hu5j_ra : u5j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 56) := by
        rw [hu5j, jal_getReg_x1, hu5apc, BitVec.add_assoc,
          show BitVec.ofNat 64 (4 * 55) + 4#64 = BitVec.ofNat 64 (4 * 56) from rfl]
        exact bv_ret_align hcode 56
      have hst1 := hsig.step1 ⟨0, by decide⟩
      have hd2_le : (gd.roundDigits 11).getD 2 0 ≤ 19 := gd_round11_d2_le gd
      have hu5_d2 : u5.getMem 4688#64 = BitVec.ofNat 64 ((gd.roundDigits 11).getD 2 0) := by
        rw [show (4688#64 : Word) = ADDR_BGS_DIGS + 16#64 from rfl, hmem5]; exact hdigs4 2 (by decide)
      have hrc11 := runChain_spec hrc u5j hu5jpc KIND_BGS_GUARD 11 (gd.leaf 11) 2
        (bgsWord1 gd.posNat 0 (gd.owner 11)) (19 - (gd.roundDigits 11).getD 2 0)
        ((gd.roundDigits 11).getD 2 0) true (p.step1 ⟨0, by decide⟩) (by omega)
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]
            simp only [hu5a, SymState.toState_getReg, bvSymRLeaf11Pre.res, RegFile.get, E.eval, Addr.eval, hmem5]
            rw [hmem4_s _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (simp only [show (8192#64 : Word).toNat = 8192 from rfl]; omega))]
            simpa [ADDR_NARR] using hst1.1)
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]
            simp only [hu5a, SymState.toState_getReg, bvSymRLeaf11Pre.res, RegFile.get, E.eval, Addr.eval, hmem5]
            rw [hmem4_s _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (simp only [show (8200#64 : Word).toNat = 8200 from rfl]; omega))]
            simpa [ADDR_NARR] using hst1.2.1)
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]
            simp only [hu5a, SymState.toState_getReg, bvSymRLeaf11Pre.res, RegFile.get, E.eval, Addr.eval, hmem5]
            rw [hmem4_s _ (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> (simp only [show (8208#64 : Word).toNat = 8208 from rfl]; omega))]
            simpa [ADDR_NARR] using hst1.2.2)
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]
            simp only [hu5a, SymState.toState_getReg, bvSymRLeaf11Pre.res, RegFile.get, E.eval, BinOp.eval,
              hu5_23, show (16#64 : Word).toNat % 64 = 16 from rfl]
            exact packHdr0_bgsGuard11_rv64 (gd.leaf 11) (lt_trans (gd_leaf_lt gd 11) (by decide)))
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]
            simp [hu5a, bvSymRLeaf11Pre.res, RegFile.get, E.eval, hu5_24])
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]
            simp only [hu5a, SymState.toState_getReg, bvSymRLeaf11Pre.res, RegFile.get, E.eval, BinOp.eval,
              Addr.eval, hu5_d2]
            exact bv_sub_ofNat hd2_le)
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]
            simp only [hu5a, SymState.toState_getReg, bvSymRLeaf11Pre.res, RegFile.get, E.eval, Addr.eval, hu5_d2])
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]; simp [hu5a, bvSymRLeaf11Pre.res, RegFile.get, E.eval])
      rw [chainIdeal_eq_bgsGuardChainM_11] at hrc11
      have hstP : Steps image u5 16 16 u5j :=
        Steps.of_eq (hstL11.trans hj67) (by simp [bvSymRLeaf11Pre.res]) (by simp [bvSymRLeaf11Pre.res])
      have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 56)) bvRLeaf11Post := by
        simpa [bvRLeaf11Post, sliceCode] using CodeAt.sub hcode 56 4 (by decide)
      have hsim := (SimRun.steps_then hstP hrc11).then_steps
        (f := fun v => bvSymRLeaf11Post.res.st.toState v
          (bvSymRLeaf11Post.res.pc.eval v + ((base + BitVec.ofNat 64 (4 * 56)) - 0x1000#64)))
        (k := 4) (cyc := 4) (fun v res c hP _ => by
          obtain ⟨c', ⟨hvpc, _⟩, _, _⟩ := hP; rw [hu5j_ra] at hvpc
          exact Steps.of_eq (symRun_reloc bvSymRLeaf11Post bvIndepRLeaf11Post hsubPost v hvpc
            (by simp [Result.obligs, bvSymRLeaf11Post.res, Oblig.all]))
            (by simp [bvSymRLeaf11Post.res]) (by simp [bvSymRLeaf11Post.res]))
      simpa only [leafM, leafBlks, ↓reduceIte, capL] using hsim.conseq (by omega) (by
        rintro u6 leafNd cL ⟨v, c1, ⟨c2, ⟨hvpc, hv10, hv11, hv12, hregRC, hmemRC, hstC, hcycC, hblkC, hcalC⟩, _, rfl⟩, _, rfl, rfl⟩ _
        refine ⟨by simp only [SymState.toState_pc, bvSymRLeaf11Post.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by simp [bvSymRLeaf11Post.res, RegFile.get, E.eval, hv10],
          by simp [bvSymRLeaf11Post.res, RegFile.get, E.eval, hv11],
          by simp [bvSymRLeaf11Post.res, RegFile.get, E.eval, hv12],
          fun r hr => by
            rw [SymState.regsPreserved bvPresRLeaf11Post v _ r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide),
                hregRC r (by intro h; apply hr; simp [runChainClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
                hu5j, jal_getReg_ne _ _ _ (by intro h; apply hr; subst h; decide),
                hregL11 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)],
          fun a ha => by
            rw [SymState.memEq_of_nil bvMemRLeaf11Post, hmemRC a (by simpa [hashBufRange] using ha),
                hu5j, jal_getMem, hmem5a],
          by simp only [ExecCost.add]; omega,
          by simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hcycC ⊢; omega,
          by simp [ExecCost.add, hblkC], by simp [ExecCost.add, hcalC]⟩)
    · obtain ⟨hx18, hx19, hx20, hx25, hx26, hx27⟩ := hct (by omega)
      have hne11 : BitVec.ofNat 64 ri ≠ 11#64 := fun h => by
        have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; exact hr11 this
      have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 60) := by
        simp only [hu5, SymState.toState_pc, bvSymRPostUnrank.res, E.eval, CmpOp.eval,
          hreg_s4 .x9 (by decide), hx9, bne_iff_ne, if_pos hne11]
        exact bv_reloc_off base _ _ _ rfl
      have hsubGL : CodeAt image (base + BitVec.ofNat 64 (4 * 60)) bvRLeafGLPre := by
        simpa [bvRLeafGLPre, sliceCode] using CodeAt.sub hcode 60 12 (by decide)
      have hstGL := symRun_reloc bvSymRLeafGLPre bvIndepRLeafGLPre hsubGL u5 hu5pc
        (by simp [Result.obligs, bvSymRLeafGLPre.res, Oblig.all])
      set u5a := bvSymRLeafGLPre.res.st.toState u5 _ with hu5a
      have hu5apc : u5a.pc = base + BitVec.ofNat 64 (4 * 72) := by
        simp only [hu5a, SymState.toState_pc, bvSymRLeafGLPre.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hregGL : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] u5 u5a :=
        SymState.regsPreserved bvPresRLeafGLPre u5 _
      have hmem5a : ∀ a, u5a.getMem a = u5.getMem a := SymState.memEq_of_nil bvMemRLeafGLPre u5 _
      have hf84 : fetch image u5a = some (.base (.JAL .x1 (-3816#21))) := by
        rw [CodeAt.fetch_at hcode 72 0x918ff0ef#32 bv_insn_84 u5a hu5apc]; rfl
      have hj84 := Steps.of_jal_ra hf84
      set u5j := (u5a.setReg .x1 (u5a.pc + 4#64)).setPC (u5a.pc + signExtend21 (-3816#21)) with hu5j
      have hu5jpc : u5j.pc = base - 0xdc8#64 := by
        rw [hu5j]; change u5a.pc + signExtend21 (-3816#21) = _
        rw [hu5apc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 72) + signExtend21 (-3816#21) = -0xdc8#64 by decide,
          BitVec.sub_eq_add_neg]
      have hu5j_ra : u5j.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 73) := by
        rw [hu5j, jal_getReg_x1, hu5apc, BitVec.add_assoc,
          show BitVec.ofNat 64 (4 * 72) + 4#64 = BitVec.ofNat 64 (4 * 73) from rfl]
        exact bv_ret_align hcode 73
      have hhmmGL := hashMergeM_spec hhmm u5j hu5jpc KIND_BGS_LEAF ri
        (bgsWord1 gd.posNat 0 (gd.owner ri)) (gd.leaf ri) 0 childTop.1 childTop.2
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]
            simp only [hu5a, SymState.toState_getReg, bvSymRLeafGLPre.res, RegFile.get, E.eval, BinOp.eval,
              hreg_s5 .x9 (by decide), hx9, hu5_23,
              show (12#64 : Word).toNat % 64 = 12 from rfl, show (16#64 : Word).toNat % 64 = 16 from rfl]
            exact packHdr0_bgsLeafGL_rv64 ri (gd.leaf ri) (by omega) (lt_trans (gd_leaf_lt gd ri) (by decide)))
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]
            simp [hu5a, bvSymRLeafGLPre.res, RegFile.get, E.eval, hu5_24])
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]
            simp [hu5a, bvSymRLeafGLPre.res, RegFile.get, E.eval, hreg_s5 .x18 (by decide), hx18])
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]
            simp [hu5a, bvSymRLeafGLPre.res, RegFile.get, E.eval, hreg_s5 .x19 (by decide), hx19])
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]
            simp [hu5a, bvSymRLeafGLPre.res, RegFile.get, E.eval, hreg_s5 .x20 (by decide), hx20])
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]
            simp [hu5a, bvSymRLeafGLPre.res, RegFile.get, E.eval, hreg_s5 .x25 (by decide), hx25])
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]
            simp [hu5a, bvSymRLeafGLPre.res, RegFile.get, E.eval, hreg_s5 .x26 (by decide), hx26])
        (by rw [hu5j, jal_getReg_ne _ _ _ (by decide)]
            simp [hu5a, bvSymRLeafGLPre.res, RegFile.get, E.eval, hreg_s5 .x27 (by decide), hx27])
      have hstP : Steps image u5 13 13 u5j :=
        Steps.of_eq (hstGL.trans hj84) (by simp [bvSymRLeafGLPre.res]) (by simp [bvSymRLeafGLPre.res])
      have hsubMid : CodeAt image (base + BitVec.ofNat 64 (4 * 73)) bvRLeafGLMid := by
        simpa [bvRLeafGLMid, sliceCode] using CodeAt.sub hcode 73 1 (by decide)
      have hsubPost : CodeAt image (base + BitVec.ofNat 64 (4 * 75)) bvRLeafGLPost := by
        simpa [bvRLeafGLPost, sliceCode] using CodeAt.sub hcode 75 3 (by decide)
      have hsimGL := SimRun.steps_then hstP hhmmGL
      simp only [leafM, leafBlks, hr11, ↓reduceIte]
      refine SimRun.bind_to hsimGL (k2 := 18) (fun u5b ans c1 hP1 _ => by
        obtain ⟨c1', ⟨hu5bpc, hm0, hm8, hm16, _, hregHM, hmemHM, hc1'_eq⟩, _, hc1_eq⟩ := hP1
        rw [hu5j_ra] at hu5bpc
        have hstMid := symRun_reloc bvSymRLeafGLMid bvIndepRLeafGLMid hsubMid u5b hu5bpc
          (by simp [Result.obligs, bvSymRLeafGLMid.res, Oblig.all])
        set u5c := bvSymRLeafGLMid.res.st.toState u5b _ with hu5c
        have hu5cpc : u5c.pc = base + BitVec.ofNat 64 (4 * 74) := by
          simp only [hu5c, SymState.toState_pc, bvSymRLeafGLMid.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
        have hregMid : RegsPreserved [.x13] u5b u5c := SymState.regsPreserved bvPresRLeafGLMid u5b _
        have hmem5c : ∀ a, u5c.getMem a = u5b.getMem a := SymState.memEq_of_nil bvMemRLeafGLMid u5b _
        have hf86 : fetch image u5c = some (.base (.JAL .x1 (-3924#21))) := by
          rw [CodeAt.fetch_at hcode 74 0x8acff0ef#32 bv_insn_86 u5c hu5cpc]; rfl
        have hj86 := Steps.of_jal_ra hf86
        set u5cj := (u5c.setReg .x1 (u5c.pc + 4#64)).setPC (u5c.pc + signExtend21 (-3924#21)) with hu5cj
        have hu5cjpc : u5cj.pc = base - 0xe2c#64 := by
          rw [hu5cj]; change u5c.pc + signExtend21 (-3924#21) = _
          rw [hu5cpc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 74) + signExtend21 (-3924#21) = -0xe2c#64 by decide,
            BitVec.sub_eq_add_neg]
        have hu5cj_ra : u5cj.getReg .x1 &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * 75) := by
          rw [hu5cj, jal_getReg_x1, hu5cpc, BitVec.add_assoc,
            show BitVec.ofNat 64 (4 * 74) + 4#64 = BitVec.ofNat 64 (4 * 75) from rfl]
          exact bv_ret_align hcode 75
        obtain ⟨u5d, hstC1, hu5dpc, hu5d_10, hu5d_11, hu5d_12, hregC1, hmemC1⟩ :=
          houtNodeChain_spec hhnc1 u5cj hu5cjpc ans
            (by rw [hu5cj, jal_getReg_ne _ _ _ (by decide)]; simp [hu5c, bvSymRLeafGLMid.res, RegFile.get, E.eval])
            (by rw [hu5cj, jal_getMem, hmem5c, hm0])
            (by rw [hu5cj, jal_getMem, hmem5c, hm8])
            (by rw [hu5cj, jal_getMem, hmem5c, hm16])
        rw [hu5cj_ra] at hu5dpc
        have hstPost := symRun_reloc bvSymRLeafGLPost bvIndepRLeafGLPost hsubPost u5d hu5dpc
          (by simp [Result.obligs, bvSymRLeafGLPost.res, Oblig.all])
        set u6 := bvSymRLeafGLPost.res.st.toState u5d _ with hu6
        have hstAll : Steps image u5b 17 20 u6 :=
          Steps.of_eq (hstMid.trans (hj86.trans (hstC1.trans hstPost)))
            (by simp [bvSymRLeafGLMid.res, bvSymRLeafGLPost.res])
            (by simp [bvSymRLeafGLMid.res, bvSymRLeafGLPost.res])
        refine (SimRun.of_steps_val (chainNodeOf ans) hstAll).conseq (by decide) ?_
        rintro u6' nd' c2 ⟨rfl, rfl, rfl⟩ _
        refine ⟨by simp only [hu6, SymState.toState_pc, bvSymRLeafGLPost.res, E.eval]; exact bv_reloc_off base _ _ _ rfl,
          by simp [hu6, bvSymRLeafGLPost.res, RegFile.get, E.eval, hu5d_10],
          by simp [hu6, bvSymRLeafGLPost.res, RegFile.get, E.eval, hu5d_11],
          by simp [hu6, bvSymRLeafGLPost.res, RegFile.get, E.eval, hu5d_12],
          fun r hr => by
            rw [SymState.regsPreserved bvPresRLeafGLPost u5d _ r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl <;> decide),
                hregC1 r (by intro h; apply hr; simp [houtNodeC1Clob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
                hu5cj, jal_getReg_ne _ _ _ (by intro h; apply hr; subst h; decide),
                hregMid r (by intro h; apply hr; simp at h; subst h; decide),
                hregHM r (by intro h; apply hr; simp [hashMergeMClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
                hu5j, jal_getReg_ne _ _ _ (by intro h; apply hr; subst h; decide),
                hregGL r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)],
          fun a ha => by
            rw [SymState.memEq_of_nil bvMemRLeafGLPost, hmemC1, hu5cj, jal_getMem, hmem5c,
                hmemHM a (by simpa [hashBufRange] using ha), hu5j, jal_getMem, hmem5a],
          by simp [hc1_eq, hc1'_eq, ExecCost.add, ExecCost.zero],
          by simp [hc1_eq, hc1'_eq, ExecCost.add, ExecCost.zero, ORACLE_QUERY_RISCV_CYCLES],
          by simp [hc1_eq, hc1'_eq, ExecCost.add, ExecCost.zero],
          by simp [hc1_eq, hc1'_eq, ExecCost.add, ExecCost.zero]⟩)
        (by decide)
  -- Compose pre + leaf + `[90]` (`bvClimbInit`) + `bv_climb_loop` + `[180..181]` (`bvRDec`)
  have hsimLeaf := SimRun.steps_then hstPre5 hleaf_sim
  have hcompRound : bgsVerifyRoundM gd p ri childTop =
      leafM >>= fun leafNd =>
        bgsVerifyOwnerClimbM gd.posNat ri (gd.owner ri) (bgsRoundL ri)
          (sliceChains p (bgsRoundEdgeOff ri) (bgsRoundL ri)) (gd.roundDigits ri)
          (bgsRoundL ri) 0 (gd.leaf ri) leafNd := by
    unfold bgsVerifyRoundM leafM; dsimp only; split_ifs with h11
    · subst h11; rfl
    · rfl
  rw [hcompRound]
  have hLpos : 0 < bgsRoundL ri := by unfold bgsRoundL; split_ifs <;> decide
  set blkClimb := ∑ j ∈ Finset.range (bgsRoundL ri),
    (bgsRoundCap ri (bgsRoundL ri - 1 - (0 + j)) + (gd.roundDigits ri).getD (bgsRoundL ri - 1 - (0 + j)) 0 +
      bgsNodeCost ri (bgsRoundL ri - 1 - (0 + j)))
  have hblkTot : leafBlks + blkClimb = blks := by
    by_cases h0 : ri = 0
    · subst h0; exact bgs_round_blocks_0 gd
    · by_cases h11 : ri = 11
      · subst h11; exact bgs_round_blocks_11 gd
      · simpa only [leafBlks, blks, bgsRoundBlocks, h0, h11, ↓reduceIte] using
          bgs_round_blocks_mid gd (by omega) (by omega)
  have hsubCI : CodeAt image (base + BitVec.ofNat 64 (4 * 78)) bvRClimbInit := by
    simpa [bvRClimbInit, sliceCode] using CodeAt.sub hcode 78 1 (by decide)
  have hsubDec : CodeAt image (base + BitVec.ofNat 64 (4 * 168)) bvRDec := by
    simpa [bvRDec, sliceCode] using CodeAt.sub hcode 168 2 (by decide)
  refine SimRun.bind_to hsimLeaf (k2 := 3 + 152 * bgsRoundL ri + 19 * blkClimb) (fun u6 leafNd c1 hP1 _ => by
    obtain ⟨c1', ⟨hu6pc, hu6_18, hu6_19, hu6_20, hregL, hmemL, hstL, hcycL, hblkL, hcalL⟩, _, hc1_eq⟩ := hP1
    have hstCI := symRun_reloc bvSymRClimbInit bvIndepRClimbInit hsubCI u6 hu6pc
      (by simp [Result.obligs, bvSymRClimbInit.res, Oblig.all])
    set u7 := bvSymRClimbInit.res.st.toState u6 _ with hu7
    have hu7pc : u7.pc = base + BitVec.ofNat 64 (4 * 79) := by
      simp only [hu7, SymState.toState_pc, bvSymRClimbInit.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
    have hregCI : RegsPreserved [.x25] u6 u7 := SymState.regsPreserved bvPresRClimbInit u6 _
    have hmem7 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil bvMemRClimbInit u6 _
    have hmem7_s : MemEqOutside [(0x1000, 0x1060), (0x1240, 0x1260), (sp.toNat + 104, sp.toNat + 112)] s u7 := fun a ha => by
      rw [hmem7, hmemL a (by intro r hr; simp at hr; subst hr; exact ha _ (by simp)), hmem5,
          hmem4_s a (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp))]
    have hro7 : RodataAt u7 := hro.of_memEqOutside hmem7_s
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> unfold RODATA_LO at hspHi ⊢ <;> omega)
    have hsig7 : SigInMem u7 p := hsig.of_memEqOutside hmem7_s
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
      (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> omega)
    have hdigs7 : ∀ i < (bgsShapeOf (bgsSh ri)).m,
        u7.getMem (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((gd.roundDigits ri).getD i 0) := fun i hi => by
      have ha : (ADDR_BGS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1240 + 8 * i := by
        rw [BitVec.toNat_add, show ADDR_BGS_DIGS.toNat = 0x1240 from rfl, bv_ofNat_toNat_of_lt (by have := bgsShape_bounds (bgsSh ri) hsh3; omega)]
        have := bgsShape_bounds (bgsSh ri) hsh3; omega
      rw [hmem7, hmemL _ (by intro r hr; simp at hr; subst hr; rw [ha]; omega), hmem5]
      exact hdigs4 i hi
    have hsh7 : u7.getMem (sp + 104#64) = BitVec.ofNat 64 (bgsSh ri) := by
      rw [hmem7, hmemL _ (by intro r hr; simp at hr; subst hr; rw [hsp104]; omega), hmem5,
          hmemUcw _ (by intro r hr; simp at hr; subst hr; have := bgsShape_bounds (bgsSh ri) hsh3; simp [ADDR_BGS_DIGS, hsp104] at *; omega),
          hu3j, jal_getMem, hmem3, hu2_sh]
    have hreg_u7 : ∀ r ∉ ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
        .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x28, .x29, .x30, .x31] : List Reg),
        u7.getReg r = s.getReg r := fun r hr => by
      rw [hregCI r (by intro h; apply hr; simp at h; subst h; decide),
          hregL r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
          hreg_s5 r (by intro h; apply hr; simp at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    have hclimb := bv_climb_loop_spec hcode htop2 hrc hhmm hhnc1 hhnm hbase4 hsp8 hspLo hspHi gd p ri hri
      (bgsRoundL ri - 1) 0 (gd.leaf ri) leafNd (by omega) (gd_leaf_lt gd ri) u7 hro7 hsig7 hdigs7 hsh7 hu7pc
      (by rw [hreg_u7 .x2 (by decide), hx2]) (by rw [hreg_u7 .x9 (by decide), hx9])
      (by rw [hregCI .x18 (by decide), hu6_18]) (by rw [hregCI .x19 (by decide), hu6_19])
      (by rw [hregCI .x20 (by decide), hu6_20])
      (by rw [hregCI .x21 (by decide), hregL .x21 (by decide), hregPU .x21 (by decide), hu4_21])
      (by rw [hregCI .x23 (by decide), hregL .x23 (by decide), hu5_23])
      (by rw [hregCI .x24 (by decide), hregL .x24 (by decide), hu5_24])
      (by simp [hu7, bvSymRClimbInit.res, RegFile.get, E.eval])
    rw [show bgsRoundL ri - 1 + 1 = bgsRoundL ri by omega] at hclimb
    dsimp only at hclimb
    have hstCI1 : Steps image u6 1 1 u7 := Steps.of_eq hstCI rfl rfl
    have hsimC := (SimRun.steps_then hstCI1 hclimb).then_steps
      (f := fun v => bvSymRDec.res.st.toState v
        (bvSymRDec.res.pc.eval v + ((base + BitVec.ofNat 64 (4 * 168)) - 0x1000#64)))
      (k := 2) (cyc := 2) (fun v res c hP _ => by
        obtain ⟨c', ⟨hvpc, _⟩, _, _⟩ := hP
        exact Steps.of_eq (symRun_reloc bvSymRDec bvIndepRDec hsubDec v hvpc
          (by simp [Result.obligs, bvSymRDec.res, Oblig.all]))
          (by simp [bvSymRDec.res]) (by simp [bvSymRDec.res]))
    refine hsimC.conseq (by omega) ?_
    rintro t res c2 ⟨v, c2a, ⟨c2b, ⟨hvpc, hv18, hv19, hv20, hvT, hregCl, hmemCl, hstCl, hcycCl, hblkCl, hcalCl⟩, _, rfl⟩, _, rfl, rfl⟩ _
    have hv9 : v.getReg .x9 = BitVec.ofNat 64 ri := by
      rw [hregCl .x9 (by decide), hreg_u7 .x9 (by decide), hx9]
    have hsub1 : BitVec.ofNat 64 ri + 18446744073709551615#64 =
        if 0 < ri then BitVec.ofNat 64 (ri - 1) else 0xffffffffffffffff#64 := by
      by_cases h0 : 0 < ri
      · rw [if_pos h0, show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
            bv_add_neg_imm (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega), bv_ofNat_toNat_of_lt (by omega)]
      · have hr0 : ri = 0 := by omega
        subst hr0; rfl
    have hslt : (!(BitVec.ofNat 64 ri + 18446744073709551615#64).slt 0#64) = decide (0 < ri) := by
      rw [hsub1]; by_cases h0 : 0 < ri
      · rw [if_pos h0, decide_eq_true h0]
        have hf : (BitVec.ofNat 64 (ri - 1)).slt 0#64 = false := by
          rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond,
            bv_ofNat_toNat_of_lt (by omega), if_pos (by omega), show (0#64 : Word).toInt = 0 from rfl]; omega
        rw [hf]; rfl
      · rw [if_neg h0, decide_eq_false h0]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [SymState.toState_pc, bvSymRDec.res, E.eval, BinOp.eval, CmpOp.eval, hv9, hslt]
      by_cases h0 : 0 < ri
      · simp only [h0, decide_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]; exact bv_reloc_off base _ _ _ rfl
    · simp only [SymState.toState_getReg, bvSymRDec.res, RegFile.get, E.eval, BinOp.eval, hv9, hsub1]
    · rw [SymState.regsPreserved bvPresRDec v _ .x18 (by decide), hv18]
    · rw [SymState.regsPreserved bvPresRDec v _ .x19 (by decide), hv19]
    · rw [SymState.regsPreserved bvPresRDec v _ .x20 (by decide), hv20]
    · intro h0
      rw [SymState.regsPreserved bvPresRDec v _ .x25 (by decide), SymState.regsPreserved bvPresRDec v _ .x26 (by decide),
        SymState.regsPreserved bvPresRDec v _ .x27 (by decide)]
      exact hvT h0
    · intro r hr
      rw [SymState.regsPreserved bvPresRDec v _ r (by intro h; apply hr; simp [bvRoundClob] at h ⊢; subst h; decide),
          hregCl r (by intro h; apply hr; simp [bvRoundClob, bvClimbClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
          hreg_u7 r (by intro h; apply hr; simp [bvRoundClob] at h ⊢; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    · intro a ha
      rw [SymState.memEq_of_nil bvMemRDec,
          hmemCl a (by intro r hr; simp at hr; rcases hr with rfl | rfl
                       · exact ha (0x1000, 0x1060) (by simp)
                       · rcases ha (sp.toNat + 104, sp.toNat + 136) (by simp) with h | h <;> omega),
          hmem7_s a (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl
                        · exact ha (0x1000, 0x1060) (by simp)
                        · exact ha (0x1240, 0x1260) (by simp)
                        · rcases ha (sp.toNat + 104, sp.toNat + 136) (by simp) with h | h <;> omega)]
    · simp only [hc1_eq, ExecCost.add]
      by_cases hr11 : ri = 11
      · subst hr11; simp only [overhead, leafBlks, blks, blkClimb, ↓reduceIte, bgsRoundL] at hkS hucw_bd hstL hstCl hblkTot ⊢
        clear * - hkS hucw_bd hstL hstCl hblkTot; omega
      · by_cases hr0 : ri = 0
        · subst hr0; simp only [overhead, leafBlks, blks, blkClimb, show (0 : Nat) ≠ 11 by decide, ↓reduceIte, bgsRoundL] at hkS hucw_bd hstL hstCl hblkTot ⊢
          clear * - hkS hucw_bd hstL hstCl hblkTot; omega
        · simp only [overhead, leafBlks, blks, blkClimb, hr11, hr0, ↓reduceIte, bgsRoundL] at hkS hucw_bd hstL hstCl hblkTot ⊢
          clear * - hkS hucw_bd hstL hstCl hblkTot; omega
    · simp only [hc1_eq, ExecCost.add]
      by_cases hr11 : ri = 11
      · subst hr11; simp only [overhead, leafBlks, blks, blkClimb, ↓reduceIte, bgsRoundL] at hkS hucw_bd hcycL hcycCl hblkTot ⊢
        clear * - hkS hucw_bd hcycL hcycCl hblkTot; omega
      · by_cases hr0 : ri = 0
        · subst hr0; simp only [overhead, leafBlks, blks, blkClimb, show (0 : Nat) ≠ 11 by decide, ↓reduceIte, bgsRoundL] at hkS hucw_bd hcycL hcycCl hblkTot ⊢
          clear * - hkS hucw_bd hcycL hcycCl hblkTot; omega
        · simp only [overhead, leafBlks, blks, blkClimb, hr11, hr0, ↓reduceIte, bgsRoundL] at hkS hucw_bd hcycL hcycCl hblkTot ⊢
          clear * - hkS hucw_bd hcycL hcycCl hblkTot; omega
    · simp only [hc1_eq, ExecCost.add, hblkL, hblkCl]; clear * - hblkTot; omega
    · simp only [hc1_eq, ExecCost.add, hcalL, hcalCl]; clear * - hblkTot; omega)
    (by by_cases hr11 : ri = 11
        · subst hr11; simp only [overhead, leafBlks, blks, blkClimb, ↓reduceIte, bgsRoundL] at hkS hucw_bd hblkTot ⊢
          clear * - hkS hucw_bd hblkTot; omega
        · by_cases hr0 : ri = 0
          · subst hr0; simp only [overhead, leafBlks, blks, blkClimb, show (0 : Nat) ≠ 11 by decide, ↓reduceIte, bgsRoundL] at hkS hucw_bd hblkTot ⊢
            clear * - hkS hucw_bd hblkTot; omega
          · simp only [overhead, leafBlks, blks, blkClimb, hr11, hr0, ↓reduceIte, bgsRoundL] at hkS hucw_bd hblkTot ⊢
            clear * - hkS hucw_bd hblkTot; omega)
   

end ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyRounds
