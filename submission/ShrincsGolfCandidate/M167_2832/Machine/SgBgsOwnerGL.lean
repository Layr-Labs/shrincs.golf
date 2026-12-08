import ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon

/-!
# `M167_2832` BGS Owner Guardless Leaf Generation (`SgBgsOwnerGL.lean`)

Proves `bbo_gl_leaves_spec` (`122..153` of `bgs_build_owner`, `ri ∈ 0..10`, `L = 4`)
matching `Scheme.bgsRoundGLLeavesM`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerGL

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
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
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def bboGlInitBlk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 91).take 4
private def bboGlBody0aBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 95).take 3
private def bboGlBody0bBlk : List (BitVec 32) := (CODE_bgs_build_owner.drop 99).take 6
private def bboGlC1Blk    : List (BitVec 32) := (CODE_bgs_build_owner.drop 106).take 1
private def bboGlStABlk   : List (BitVec 32) := (CODE_bgs_build_owner.drop 108).take 4
private def bboGlStBBlk   : List (BitVec 32) := (CODE_bgs_build_owner.drop 113).take 2
private def bboGlDoneBlk  : List (BitVec 32) := (CODE_bgs_build_owner.drop 115).take 1

shrincs_block bboGlInitSym  := symRun {} bboGlInitBlk  0x1000#64 6
shrincs_block bboGlBody0aSym := symRun {} bboGlBody0aBlk 0x1000#64 6
shrincs_block bboGlBody0bSym := symRun {} bboGlBody0bBlk 0x1000#64 10
shrincs_block bboGlC1Sym    := symRun {} bboGlC1Blk    0x1000#64 4
shrincs_block bboGlStASym   := symRun {} bboGlStABlk   0x1000#64 8
shrincs_block bboGlStBSym   := symRun {} bboGlStBBlk   0x1000#64 4
shrincs_block bboGlDoneSym  := symRun {} bboGlDoneBlk  0x1000#64 4

private theorem bboIndepGlInit  : allPcIndep bboGlInitBlk  = true := rfl
private theorem bboIndepGlBody0a : allPcIndep bboGlBody0aBlk = true := rfl
private theorem bboIndepGlBody0b : allPcIndep bboGlBody0bBlk = true := rfl
private theorem bboIndepGlC1    : allPcIndep bboGlC1Blk    = true := rfl
private theorem bboIndepGlStA   : allPcIndep bboGlStABlk   = true := rfl
private theorem bboIndepGlStB   : allPcIndep bboGlStBBlk   = true := rfl
private theorem bboIndepGlDone  : allPcIndep bboGlDoneBlk  = true := rfl

private theorem bboPresGlInit  : regFilePreserved [.x23, .x24, .x25] bboGlInitSym.res.st.regs = true := rfl
private theorem bboPresGlBody0a : regFilePreserved [.x5] bboGlBody0aSym.res.st.regs = true := rfl
private theorem bboPresGlBody0b : regFilePreserved [.x5, .x10, .x11] bboGlBody0bSym.res.st.regs = true := rfl
private theorem bboPresGlC1    : regFilePreserved [.x13] bboGlC1Sym.res.st.regs = true := rfl
private theorem bboPresGlStA   : regFilePreserved [.x5, .x6] bboGlStASym.res.st.regs = true := rfl
private theorem bboPresGlStB   : regFilePreserved [.x24] bboGlStBSym.res.st.regs = true := rfl
private theorem bboPresGlDone  : regFilePreserved [.x22] bboGlDoneSym.res.st.regs = true := rfl

private theorem bboMemGlInit  : bboGlInitSym.res.st.mem  = [] := rfl
private theorem bboMemGlBody0a : bboGlBody0aSym.res.st.mem = [] := rfl
private theorem bboMemGlBody0b : bboGlBody0bSym.res.st.mem = [] := rfl
private theorem bboMemGlStA    : bboGlStASym.res.st.mem    = [] := rfl
private theorem bboMemGlStB    : bboGlStBSym.res.st.mem    = [] := rfl
private theorem bboMemGlC1    : bboGlC1Sym.res.st.mem    = [] := rfl
private theorem bboMemGlDone  : bboGlDoneSym.res.st.mem  = [] := rfl

private theorem bbo_gl_loop {image : Image} (hc : BgsOwnerCode image)
    (pos ri owner : Nat) (nextTops : List (Node × Node)) (nrBase : Word)
    (hpos : pos < 2 ^ 40) (hri : ri < 11) (how : owner < 256)
    (hnr8 : nrBase.toNat % 8 = 0) (hnrLo : 0x5c400 ≤ nrBase.toNat) (hnrHi : nrBase.toNat + 64 * 256 ≤ 0xf0000) :
    ∀ (rem : Nat) (acc : List Node),
      acc.length + rem = 16 →
      0 < rem →
      ∀ (s : MachineState),
        s.pc = SG_PC_bgs_build_owner + 0x17c#64 →
        PairArrayAt s nrBase 256 nextTops →
        NodeArrayAt s ADDR_BGS_CUR acc.length acc.reverse →
        s.getReg .x8  = BitVec.ofNat 64 ri →
        s.getReg .x18 = nrBase →
        s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) →
        s.getReg .x23 = BitVec.ofNat 64 ((owner % 16) * 16) →
        s.getReg .x24 = BitVec.ofNat 64 acc.length →
        s.getReg .x25 = 16#64 →
        SimRun image s (bgsRoundGLLeavesM pos ri owner nextTops rem acc)
          (63 * rem)
          (fun t res c =>
            t.pc = SG_PC_bgs_build_owner + 0x1cc#64 ∧
            RegsPreserved bboLeafClob s t ∧
            MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * acc.length, 0x5c400)] s t ∧
            NodeArrayAt t ADDR_BGS_CUR 16 res ∧
            c.steps ≤ 63 * rem ∧
            c.cycles ≤ (65 + ORACLE_QUERY_RISCV_CYCLES) * rem) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set base := SG_PC_bgs_build_owner
  intro rem; induction rem with
  | zero => intro _ _ h; omega
  | succ rem' ih =>
    intro acc hlen _ s hpc hnr hcur h8 h18 h20 h23 h24 h25
    set lf := acc.length
    have hlf_eq : 16 - (rem' + 1) = lf := by omega
    have hlf16 : lf < 16 := by omega
    set bc := (owner % 16) * 16
    have hidx256 : bc + lf < 256 := by have := Nat.mod_lt owner (by decide : 0 < 16); omega
    have hidx64 : (BitVec.ofNat 64 bc + BitVec.ofNat 64 lf) <<< 6 = BitVec.ofNat 64 (64 * (bc + lf)) := by
      rw [bv_ofNat_add]; exact bv_shift6_eq (bc + lf) (by omega)
    have hnr_nat : (nrBase + BitVec.ofNat 64 (64 * (bc + lf))).toNat = nrBase.toNat + 64 * (bc + lf) := by
      rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hnr_val : ∀ off : Nat, off ≤ 48 → off % 8 = 0 →
        accessValid (nrBase + BitVec.ofNat 64 (64 * (bc + lf)) + BitVec.ofNat 64 off) 8 = true := fun off hoff h8 => by
      have h : (nrBase + BitVec.ofNat 64 (64 * (bc + lf)) + BitVec.ofNat 64 off).toNat = nrBase.toNat + 64 * (bc + lf) + off := by
        rw [BitVec.toNat_add, hnr_nat, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      exact bgsAccessValid8 (by rw [h]; omega) (by rw [h]; omega)
    -- 1a. bboGlBody0a (`95..97`): `t0 = nrBase + 64 * (bc + lf)`
    have hblk0a := symRun_reloc bboGlBody0aSym bboIndepGlBody0a (CodeAt.sub hc.bbo 95 3 (by decide)) s hpc (by trivial)
    set s0a := bboGlBody0aSym.res.st.toState s (bboGlBody0aSym.res.pc.eval s + ((base + 0x17c#64) - 0x1000#64))
    have hs0apc : s0a.pc = base + 0x188#64 := by
      rw [SymState.toState_pc]; dsimp only [bboGlBody0aSym.res, E.eval]
      exact bv_reloc_off base 0x17c#64 0x100c#64 0x188#64 (by decide)
    have hs0apr : RegsPreserved [.x5] s s0a := regsPreserved_of_sym bboPresGlBody0a s _
    have hs0am : ∀ a, s0a.getMem a = s.getMem a := fun a =>
      memEqOutside_of_sym_empty bboMemGlBody0a s _ a (by simp)
    have hs0a_5 : s0a.getReg .x5 = nrBase + BitVec.ofNat 64 (64 * (bc + lf)) := by
      rw [SymState.toState_getReg]; dsimp only [bboGlBody0aSym.res, RegFile.get, E.eval, BinOp.eval]
      rw [sh_6, h23, h24, h18, hidx64]
    -- 1b. `jal t4, ld6` (`98`)
    obtain ⟨u1, hstU1, hu1pc, hu1pr, hu1m, hu1_12, hu1_13, hu1_14, hu1_15, hu1_16, hu1_17⟩ :=
      bbo_ld6_call hc (P := base + 0x188#64) (Q := base + 0x18c#64) 98 0x55100eef#32 0xd50#21 rfl rfl rfl
        (by decide) (by decide) s0a hs0apc (by rw [hs0a_5, hnr_nat]; omega) (by rw [hs0a_5, hnr_nat]; omega)
    rw [hs0a_5, hs0am] at hu1_12 hu1_13 hu1_14 hu1_15 hu1_16 hu1_17
    have hu1sp : RegsPreserved [.x5, .x12, .x13, .x14, .x15, .x16, .x17, .x29] s u1 :=
      RegsPreserved.trans (c := [.x5, .x12, .x13, .x14, .x15, .x16, .x17, .x29]) hs0apr hu1pr (by decide) (by decide)
    -- 1c. bboGlBody0b (`99..104`)
    have hblk0b := symRun_reloc bboGlBody0bSym bboIndepGlBody0b (CodeAt.sub hc.bbo 99 6 (by decide)) u1 hu1pc (by trivial)
    set s1 := bboGlBody0bSym.res.st.toState u1 (bboGlBody0bSym.res.pc.eval u1 + ((base + 0x18c#64) - 0x1000#64))
    have hs1pc : s1.pc = base + 0x1a4#64 := by
      rw [SymState.toState_pc]; dsimp only [bboGlBody0bSym.res, E.eval]
      exact bv_reloc_off base 0x18c#64 0x1018#64 0x1a4#64 (by decide)
    have hs1bpr : RegsPreserved [.x5, .x10, .x11] u1 s1 := regsPreserved_of_sym bboPresGlBody0b u1 _
    have hs1m : MemEqOutside [] s s1 := fun a _ =>
      (memEqOutside_of_sym_empty bboMemGlBody0b u1 _ a (by simp)).trans ((hu1m a).trans (hs0am a))
    have hs1pr : RegsPreserved [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x29] s s1 :=
      RegsPreserved.trans (c := [.x5, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x29]) hu1sp hs1bpr
        (by decide) (by decide)
    have hblk0 := (hblk0a.trans hstU1).trans hblk0b
    set tp := nextTops.getD (bc + lf) 0
    obtain ⟨hnr_l, hnr_r⟩ := hnr.2 (bc + lf) hidx256
    have hnr_r := nodeAt_32 hnr_r
    -- 2. jal ra, hash_merge_m (`141`)
    have hcall1 := Steps.of_jal_ra (by rw [CodeAt.fetch_at hc.bbo 105 0x9fcff0ef#32 rfl s1 hs1pc]; rfl :
      fetch image s1 = some (.base (.JAL .x1 0x1ff1fc#21)))
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x1ff1fc#21)
    have hs2pc : s2.pc = SG_PC_hash_merge_m := by change s1.pc + signExtend21 0x1ff1fc#21 = _; rw [hs1pc]; decide
    have hs2_ra : s2.getReg .x1 = base + 0x1a8#64 := by change s1.pc + 4#64 = _; rw [hs1pc]; decide
    have hs2_r : ∀ r : Reg, r ≠ .x1 → s2.getReg r = s1.getReg r := fun r hr => by
      change ((s1.setReg .x1 _).setPC _).getReg r = _; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
    have hhmm := hashMergeM_spec hc.hmm s2 hs2pc KIND_BGS_LEAF ri (bgsWord1 pos 0 owner) lf 0 tp.1 tp.2
      ((hs2_r .x10 (by decide)).trans (by
        rw [SymState.toState_getReg]; dsimp only [bboGlBody0bSym.res, RegFile.get, E.eval, BinOp.eval]
        rw [sh_12, sh_16, hu1sp .x8 (by decide), hu1sp .x24 (by decide), h8, h24]
        exact packHdr0_bgsLeafGL ri lf (by omega) hlf16))
      ((hs2_r .x11 (by decide)).trans (by
        rw [SymState.toState_getReg]; dsimp only [bboGlBody0bSym.res, RegFile.get, E.eval]
        exact (hu1sp .x20 (by decide)).trans h20))
      ((hs2_r .x12 (by decide)).trans ((hs1bpr .x12 (by decide)).trans (hu1_12.trans hnr_l.1)))
      ((hs2_r .x13 (by decide)).trans ((hs1bpr .x13 (by decide)).trans (hu1_13.trans hnr_l.2.1)))
      ((hs2_r .x14 (by decide)).trans ((hs1bpr .x14 (by decide)).trans (hu1_14.trans hnr_l.2.2)))
      ((hs2_r .x15 (by decide)).trans ((hs1bpr .x15 (by decide)).trans (hu1_15.trans hnr_r.1)))
      ((hs2_r .x16 (by decide)).trans ((hs1bpr .x16 (by decide)).trans (hu1_16.trans hnr_r.2.1)))
      ((hs2_r .x17 (by decide)).trans ((hs1bpr .x17 (by decide)).trans (hu1_17.trans hnr_r.2.2)))
    have hrun1 := SimRun.steps_then (hblk0.trans hcall1) hhmm
    -- 3. Post-hash helper: C1 (`142`), jal hout_node_c1 (`143`), store & branch (`144..152`)
    have hpost : ∀ (s3 : MachineState) (ans : BitVec 256),
        s3.pc = base + 0x1a8#64 →
        s3.getMem ADDR_HOUT = ans.extractLsb' 0 64 →
        s3.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 →
        s3.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 →
        RegsPreserved bboLeafClob s s3 →
        MemEqOutside hashBufRange s s3 →
        s3.getReg .x23 = BitVec.ofNat 64 bc →
        s3.getReg .x24 = BitVec.ofNat 64 lf →
        s3.getReg .x25 = 16#64 →
        ∃ s6 : MachineState,
          Steps image s3 25 28 s6 ∧
          s6.pc = base + (if rem' = 0 then 0x1cc#64 else 0x17c#64) ∧
          RegsPreserved bboLeafClob s s6 ∧
          MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s s6 ∧
          NodeArrayAt s6 ADDR_BGS_CUR (lf + 1) (chainNodeOf ans :: acc).reverse ∧
          s6.getReg .x23 = BitVec.ofNat 64 bc ∧
          s6.getReg .x24 = BitVec.ofNat 64 (lf + 1) ∧
          s6.getReg .x25 = 16#64 := by
      intro s3 ans hs3pc ho0 ho8 ho16 hs3pr hs3m hs3_23 hs3_24 hs3_25
      have hblkC1 := symRun_reloc bboGlC1Sym bboIndepGlC1 (CodeAt.sub hc.bbo 106 1 (by decide)) s3 hs3pc (by trivial)
      set s4 := bboGlC1Sym.res.st.toState s3 (bboGlC1Sym.res.pc.eval s3 + ((base + 0x1a8#64) - 0x1000#64))
      have hs4pc : s4.pc = base + 0x1ac#64 := by
        rw [SymState.toState_pc]; dsimp only [bboGlC1Sym.res, E.eval]
        exact bv_reloc_off base 0x1a8#64 0x1004#64 0x1ac#64 (by decide)
      have hs4pr3 : RegsPreserved [.x13] s3 s4 := regsPreserved_of_sym bboPresGlC1 s3 _
      have hs4m3 : MemEqOutside [] s3 s4 := memEqOutside_of_sym_empty bboMemGlC1 s3 _
      have hcall2 := Steps.of_jal_ra (by rw [CodeAt.fetch_at hc.bbo 107 0x990ff0ef#32 rfl s4 hs4pc]; rfl :
        fetch image s4 = some (.base (.JAL .x1 0x1ff190#21)))
      set s4a := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 0x1ff190#21)
      have hs4apc : s4a.pc = SG_PC_hout_node_c1 := by change s4.pc + signExtend21 0x1ff190#21 = _; rw [hs4pc]; decide
      have hs4a_ra : s4a.getReg .x1 = base + 0x1b0#64 := by change s4.pc + 4#64 = _; rw [hs4pc]; decide
      have hs4a_r : ∀ r : Reg, r ≠ .x1 → s4a.getReg r = s4.getReg r := fun r hr => by
        change ((s4.setReg .x1 _).setPC _).getReg r = _; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
      obtain ⟨s5, hstC1, hs5pc', hs5_10, hs5_11, hs5_12, hs5pr4a, hs5m4a⟩ :=
        houtNodeChain_spec hc.hnc1 s4a hs4apc ans
          ((hs4a_r .x13 (by decide)).trans (by rw [SymState.toState_getReg]; rfl))
          ((hs4m3 _ (by simp)).trans ho0) ((hs4m3 _ (by simp)).trans ho8) ((hs4m3 _ (by simp)).trans ho16)
      have hs5pc : s5.pc = base + 0x1b0#64 := by rw [hs5pc', hs4a_ra]; decide
      have hs5_23 : s5.getReg .x23 = BitVec.ofNat 64 bc := (hs5pr4a .x23 (by decide)).trans ((hs4a_r .x23 (by decide)).trans ((hs4pr3 .x23 (by simp)).trans hs3_23))
      have hs5_24 : s5.getReg .x24 = BitVec.ofNat 64 lf := (hs5pr4a .x24 (by decide)).trans ((hs4a_r .x24 (by decide)).trans ((hs4pr3 .x24 (by simp)).trans hs3_24))
      have hs5_25 : s5.getReg .x25 = 16#64 := (hs5pr4a .x25 (by decide)).trans ((hs4a_r .x25 (by decide)).trans ((hs4pr3 .x25 (by simp)).trans hs3_25))
      have hlf32 : BitVec.ofNat 64 lf <<< 5 = BitVec.ofNat 64 (32 * lf) := bv_shift5_eq lf (by omega)
      have hcur_n : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf)).toNat = 0x5c200 + 32 * lf := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_CUR]; omega
      have hcur_n8 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf) + 8#64).toNat = 0x5c200 + 32 * lf + 8 := by
        rw [BitVec.toNat_add, hcur_n]; simp; omega
      have hcur_n16 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf) + 16#64).toNat = 0x5c200 + 32 * lf + 16 := by
        rw [BitVec.toNat_add, hcur_n]; simp; omega
      -- store (`108..111`), `jal t4, st3` (`112`), `113..114`
      have hblkStA := symRun_reloc bboGlStASym bboIndepGlStA (CodeAt.sub hc.bbo 108 4 (by decide)) s5 hs5pc (by trivial)
      set s5a := bboGlStASym.res.st.toState s5 (bboGlStASym.res.pc.eval s5 + ((base + 0x1b0#64) - 0x1000#64))
      have hs5apc : s5a.pc = base + 0x1c0#64 := by
        rw [SymState.toState_pc]; dsimp only [bboGlStASym.res, E.eval]
        exact bv_reloc_off base 0x1b0#64 0x1010#64 0x1c0#64 (by decide)
      have hs5apr : RegsPreserved [.x5, .x6] s5 s5a := regsPreserved_of_sym bboPresGlStA s5 _
      have hs5am : MemEqOutside [] s5 s5a := memEqOutside_of_sym_empty bboMemGlStA s5 _
      have hs5a_5 : s5a.getReg .x5 = ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf) := by
        rw [SymState.toState_getReg]; dsimp only [bboGlStASym.res, RegFile.get, E.eval, BinOp.eval]
        rw [sh_5, hs5_24, hlf32, bv_cur_add0]
      obtain ⟨u6, hstU6, hu6pc, hu6pr, hu6m, hu6nd⟩ := bbo_st3_call hc (P := base + 0x1c0#64) (Q := base + 0x1c4#64)
        112 0x50900eef#32 0xd08#21 rfl rfl rfl (by decide) (by decide) s5a hs5apc
        (by rw [hs5a_5, hcur_n]; omega) (by rw [hs5a_5, hcur_n]; omega) (chainNodeOf ans)
        ((hs5apr .x10 (by decide)).trans hs5_10) ((hs5apr .x11 (by decide)).trans hs5_11)
        ((hs5apr .x12 (by decide)).trans hs5_12)
      rw [hs5a_5] at hu6m hu6nd
      rw [hcur_n] at hu6m
      have hu6_24 : u6.getReg .x24 = s5.getReg .x24 := (hu6pr .x24 (by decide)).trans (hs5apr .x24 (by decide))
      have hu6_25 : u6.getReg .x25 = s5.getReg .x25 := (hu6pr .x25 (by decide)).trans (hs5apr .x25 (by decide))
      have hblkStB := symRun_reloc bboGlStBSym bboIndepGlStB (CodeAt.sub hc.bbo 113 2 (by decide)) u6 hu6pc (by trivial)
      set s6 := bboGlStBSym.res.st.toState u6 (bboGlStBSym.res.pc.eval u6 + ((base + 0x1c4#64) - 0x1000#64))
      have hs6pr5 : RegsPreserved [.x5, .x6, .x24, .x29] s5 s6 :=
        RegsPreserved.trans (c := [.x5, .x6, .x24, .x29])
          (RegsPreserved.trans (c := [.x5, .x6, .x24, .x29]) hs5apr hu6pr (by decide) (by decide))
          (regsPreserved_of_sym bboPresGlStB u6 _) (by decide) (by decide)
      have hlf1 : s5.getReg .x24 + 1#64 = BitVec.ofNat 64 (lf + 1) := by
        rw [hs5_24, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      have hult : BitVec.ult (s5.getReg .x24 + 1#64) (s5.getReg .x25) = true ↔ rem' ≠ 0 := by
        rw [bv_ult_iff, hlf1, hs5_25, bv_ofNat_toNat_of_lt (by omega)]; simp; omega
      have hs6pc : s6.pc = base + (if rem' = 0 then 0x1cc#64 else 0x17c#64) := by
        rw [SymState.toState_pc]; dsimp only [bboGlStBSym.res]
        by_cases h0 : rem' = 0
        · rw [if_pos h0, sgEval_ite_false (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hu6_24, hu6_25]
            exact Bool.eq_false_iff.mpr (mt hult.mp (by omega)))]
          dsimp only [E.eval]; exact bv_reloc_off base 0x1c4#64 0x1008#64 0x1cc#64 (by decide)
        · rw [if_neg h0, sgEval_ite_true (by
            dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hu6_24, hu6_25]; exact hult.mpr h0)]
          dsimp only [E.eval]; exact bv_reloc_off base 0x1c4#64 0xfb8#64 0x17c#64 (by decide)
      have hs6mem : ∀ a, s6.getMem a = u6.getMem a := fun a =>
        memEqOutside_of_sym_empty bboMemGlStB u6 _ a (by simp)
      have hs6m5 : MemEqOutside [(0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s5 s6 :=
        ((sgMemEq_nil_weaken hs5am).trans hu6m).trans (fun a _ => hs6mem a)
      have hs5m3 : MemEqOutside [] s3 s5 := fun a _ => (hs5m4a a).trans (hs4m3 a (by simp))
      have hs6m : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * lf, 0x5c200 + 32 * lf + 24)] s s6 :=
        ((hs3m.sgWeaken (by intro r hr; simp only [hashBufRange, List.mem_singleton] at hr; subst hr
                            exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩)).trans (sgMemEq_nil_weaken hs5m3)).trans
          (hs6m5.sgWeaken (by intro r hr; simp only [List.mem_singleton] at hr; subst hr
                              exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, le_rfl⟩))
      have hnd_lf : NodeAt s6 (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * lf)) (chainNodeOf ans) :=
        ⟨(hs6mem _).trans hu6nd.1, (hs6mem _).trans hu6nd.2.1, (hs6mem _).trans hu6nd.2.2⟩
      have hcur_next : NodeArrayAt s6 ADDR_BGS_CUR (lf + 1) (chainNodeOf ans :: acc).reverse := by
        refine ⟨by simp [lf], fun i hi => ?_⟩
        rw [List.reverse_cons]
        by_cases hilt : i < lf
        · have hget : (acc.reverse ++ [chainNodeOf ans]).getD i 0 = acc.reverse.getD i 0 := by
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [lf]; exact hilt)]
          rw [hget]
          have ha : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * i)).toNat = 0x5c200 + 32 * i := by
            rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_BGS_CUR]; omega
          have ha8 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * i) + 8#64).toNat = 0x5c200 + 32 * i + 8 := by
            rw [BitVec.toNat_add, ha]; simp; omega
          have ha16 : (ADDR_BGS_CUR + BitVec.ofNat 64 (32 * i) + 16#64).toNat = 0x5c200 + 32 * i + 16 := by
            rw [BitVec.toNat_add, ha]; simp; omega
          exact (hcur.2 i hilt).of_memEqOutside hs6m
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> [right; left] <;> (rw [ha]; omega))
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> [right; left] <;> (rw [ha8]; omega))
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> [right; left] <;> (rw [ha16]; omega))
        · have hieq : i = lf := by omega
          subst hieq
          have hget : (acc.reverse ++ [chainNodeOf ans]).getD lf 0 = chainNodeOf ans := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [lf])]; simp [lf]
          rw [hget]; exact hnd_lf
      have hs6pr : RegsPreserved bboLeafClob s s6 :=
        (hs3pr.sgComp ((hs4pr3.sgWeaken (by decide)).sgComp (fun r hr =>
          (hs5pr4a r (by intro hm; exact hr (by simp [houtNodeC1Clob] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide))).trans
            (hs4a_r r (fun h => hr (by subst h; decide)))))).sgComp (hs6pr5.sgWeaken (by decide))
      refine ⟨s6, Steps.of_eq (((((hblkC1.trans hcall2).trans hstC1).trans hblkStA).trans hstU6).trans hblkStB)
        (by dsimp only [bboGlC1Sym.res, bboGlStASym.res, bboGlStBSym.res])
        (by dsimp only [bboGlC1Sym.res, bboGlStASym.res, bboGlStBSym.res]), hs6pc, hs6pr, hs6m, hcur_next,
        (hs6pr5 .x23 (by simp)).trans hs5_23,
        by rw [SymState.toState_getReg]; dsimp only [bboGlStBSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hu6_24]; exact hlf1,
        (hs6pr5 .x25 (by simp)).trans hs5_25⟩
    -- 4. Unfold bgsRoundGLLeavesM and bind hrun1 -> hpost -> (zero: pure | succ: ih)
    unfold bgsRoundGLLeavesM; dsimp only; rw [hlf_eq]
    have hq_eq : wireCircuit 1 le_rfl KIND_BGS_LEAF ri (bgsWord1 pos 0 owner) lf 0 0 [tp.1, tp.2] =
        wireBgsMerge pos ri owner lf tp.1 tp.2 := rfl
    rw [hq_eq] at hrun1
    cases rem' with
    | zero =>
      have hfin := hrun1.bind
        (m₂ := 25)
        (P₂ := fun _ ans _ t res c2 =>
          t.pc = base + 0x1cc#64 ∧
          RegsPreserved bboLeafClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * lf, 0x5c400)] s t ∧
          NodeArrayAt t ADDR_BGS_CUR 16 res ∧
          c2.steps ≤ 25 ∧ c2.cycles ≤ 28)
        (fun s3 ans _ hP3 _ => by
          obtain ⟨c3', ⟨hs3pc', ho0, ho8, ho16, _, hs3pr2, hs3m2, rfl⟩, _, rfl⟩ := hP3
          have hs3pc : s3.pc = base + 0x1a8#64 := by rw [hs3pc', hs2_ra]; decide
          have hs3pr : RegsPreserved bboLeafClob s s3 :=
            (hs1pr.sgWeaken (by decide)).sgComp (fun r hr =>
              (hs3pr2 r (by intro hm; exact hr (by simp [hashMergeMClob] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide))).trans
                (hs2_r r (fun h => hr (by subst h; decide))))
          have hs3_23 : s3.getReg .x23 = BitVec.ofNat 64 bc := (hs3pr2 .x23 (by decide)).trans ((hs2_r .x23 (by decide)).trans ((hs1pr .x23 (by simp)).trans h23))
          have hs3_24 : s3.getReg .x24 = BitVec.ofNat 64 lf := (hs3pr2 .x24 (by decide)).trans ((hs2_r .x24 (by decide)).trans ((hs1pr .x24 (by simp)).trans h24))
          have hs3_25 : s3.getReg .x25 = 16#64 := (hs3pr2 .x25 (by decide)).trans ((hs2_r .x25 (by decide)).trans ((hs1pr .x25 (by simp)).trans h25))
          obtain ⟨s6, hst6, hs6pc, hs6pr, hs6m, hs6cur, _, _, _⟩ :=
            hpost s3 ans hs3pc ho0 ho8 ho16 hs3pr ((sgMemEq_nil_weaken hs1m).trans hs3m2) hs3_23 hs3_24 hs3_25
          simp only [↓reduceIte] at hs6pc
          have hlf16' : lf + 1 = 16 := by omega
          rw [hlf16'] at hs6cur
          refine (SimRun.of_steps_val (chainNodeOf ans :: acc).reverse hst6).conseq le_rfl ?_
          rintro t res c2 ⟨rfl, rfl, rfl⟩ _
          refine ⟨hs6pc, hs6pr, hs6m.sgWeaken (by
            intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl
            · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
            · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by omega⟩),
            hs6cur, le_rfl, le_rfl⟩)
      refine hfin.conseq (by dsimp only [bboGlBody0aSym.res, bboGlBody0bSym.res]; decide) ?_
      rintro t res c ⟨_, ans, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, rfl⟩, _, rfl⟩, _,
        ⟨htpc, htpr, htm, htcur, hst2, hcyc2⟩, _, rfl⟩ _
      refine ⟨htpc, htpr, htm, htcur, ?_, ?_⟩
      · dsimp only [ExecCost.add, bboGlBody0aSym.res, bboGlBody0bSym.res] at *; omega
      · dsimp only [ExecCost.add, bboGlBody0aSym.res, bboGlBody0bSym.res] at *; omega
    | succ rem'' =>
      have hfin := hrun1.bind
        (m₂ := 25 + 63 * (rem'' + 1))
        (P₂ := fun _ ans _ t res c2 =>
          t.pc = base + 0x1cc#64 ∧
          RegsPreserved bboLeafClob s t ∧
          MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * lf, 0x5c400)] s t ∧
          NodeArrayAt t ADDR_BGS_CUR 16 res ∧
          c2.steps ≤ 25 + 63 * (rem'' + 1) ∧
          c2.cycles ≤ 28 + (65 + ORACLE_QUERY_RISCV_CYCLES) * (rem'' + 1))
        (fun s3 ans _ hP3 _ => by
          obtain ⟨c3', ⟨hs3pc', ho0, ho8, ho16, _, hs3pr2, hs3m2, rfl⟩, _, rfl⟩ := hP3
          have hs3pc : s3.pc = base + 0x1a8#64 := by rw [hs3pc', hs2_ra]; decide
          have hs3pr : RegsPreserved bboLeafClob s s3 :=
            (hs1pr.sgWeaken (by decide)).sgComp (fun r hr =>
              (hs3pr2 r (by intro hm; exact hr (by simp [hashMergeMClob] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> decide))).trans
                (hs2_r r (fun h => hr (by subst h; decide))))
          have hs3_23 : s3.getReg .x23 = BitVec.ofNat 64 bc := (hs3pr2 .x23 (by decide)).trans ((hs2_r .x23 (by decide)).trans ((hs1pr .x23 (by simp)).trans h23))
          have hs3_24 : s3.getReg .x24 = BitVec.ofNat 64 lf := (hs3pr2 .x24 (by decide)).trans ((hs2_r .x24 (by decide)).trans ((hs1pr .x24 (by simp)).trans h24))
          have hs3_25 : s3.getReg .x25 = 16#64 := (hs3pr2 .x25 (by decide)).trans ((hs2_r .x25 (by decide)).trans ((hs1pr .x25 (by simp)).trans h25))
          obtain ⟨s6, hst6, hs6pc, hs6pr, hs6m, hs6cur, hs6_23, hs6_24, hs6_25⟩ :=
            hpost s3 ans hs3pc ho0 ho8 ho16 hs3pr ((sgMemEq_nil_weaken hs1m).trans hs3m2) hs3_23 hs3_24 hs3_25
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hs6pc
          have hs6_nr : PairArrayAt s6 nrBase 256 nextTops := hnr.of_memEqOutside hs6m (by omega)
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> left <;> omega)
          have hrec := SimRun.steps_then hst6
            (ih (chainNodeOf ans :: acc) (by simp [lf]; omega) (by omega) s6 hs6pc hs6_nr hs6cur
              ((hs6pr .x8 (by decide)).trans h8) ((hs6pr .x18 (by decide)).trans h18)
              ((hs6pr .x20 (by decide)).trans h20) hs6_23 hs6_24 hs6_25)
          refine hrec.conseq le_rfl ?_
          rintro t res c2 ⟨c2', ⟨htpc, htpr6, htm6, htcur, hstR, hcycR⟩, _, rfl⟩ _
          have htm_all : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * lf, 0x5c400)] s t := by
            have h1 : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * lf, 0x5c400)] s s6 :=
              hs6m.sgWeaken (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl
                                · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                                · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), le_rfl, by omega⟩)
            have h2 : MemEqOutside [(0x1000, 0x1060), (0x5c200 + 32 * lf, 0x5c400)] s6 t :=
              htm6.sgWeaken (by intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                                rcases hr with rfl | rfl
                                · exact ⟨_, List.mem_cons_self .., le_rfl, le_rfl⟩
                                · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by simp [lf], le_rfl⟩)
            exact h1.trans h2
          refine ⟨htpc, hs6pr.sgComp htpr6, htm_all, htcur, ?_, ?_⟩
          · dsimp only [ExecCost.add] at *; omega
          · dsimp only [ExecCost.add] at *; omega)
      refine hfin.conseq (by dsimp only [bboGlBody0aSym.res, bboGlBody0bSym.res]; omega) ?_
      rintro t res c ⟨_, ans, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, rfl⟩, _, rfl⟩, _,
        ⟨htpc, htpr, htm, htcur, hst2, hcyc2⟩, _, rfl⟩ _
      have hmul : (65 + ORACLE_QUERY_RISCV_CYCLES) * (rem'' + 1 + 1) =
          (65 + ORACLE_QUERY_RISCV_CYCLES) + (65 + ORACLE_QUERY_RISCV_CYCLES) * (rem'' + 1) := by ring
      refine ⟨htpc, htpr, htm, htcur, ?_, ?_⟩
      · dsimp only [ExecCost.add, bboGlBody0aSym.res, bboGlBody0bSym.res] at *; omega
      · dsimp only [ExecCost.add, bboGlBody0aSym.res, bboGlBody0bSym.res] at *; omega

/-- Full guardless leaf generation (`122..153`, `base + 0x1e8` → `base + 0x268`):
    matches `Scheme.bgsRoundGLLeavesM pos ri owner nextTops 16 []`,
    populates `NodeArrayAt t ADDR_BGS_CUR 16 leaves`, and sets `s6 = 16`. -/
theorem bbo_gl_leaves_spec {image : Image} (hc : BgsOwnerCode image)
    (pos ri owner : Nat) (nextTops : List (Node × Node)) (nrBase : Word)
    (hpos : pos < 2 ^ 40) (hri : ri < 11) (how : owner < 256)
    (hnr8 : nrBase.toNat % 8 = 0) (hnrLo : 0x5c400 ≤ nrBase.toNat) (hnrHi : nrBase.toNat + 64 * 256 ≤ 0xf0000)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + 0x16c#64)
    (hnr : PairArrayAt s nrBase 256 nextTops)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 ri)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 owner)
    (h18 : s.getReg .x18 = nrBase)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 owner)) :
    SimRun image s (bgsRoundGLLeavesM pos ri owner nextTops 16 [])
      1013
      (fun t res c =>
        t.pc = SG_PC_bgs_build_owner + 0x1d0#64 ∧
        t.getReg .x22 = 16#64 ∧
        RegsPreserved bboLeafClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x5c200, 0x5c400)] s t ∧
        NodeArrayAt t ADDR_BGS_CUR 16 res ∧
        c.steps ≤ 1013 ∧
        c.cycles ≤ 1045 + 16 * ORACLE_QUERY_RISCV_CYCLES) := by
  set base := SG_PC_bgs_build_owner
  have hblk0 := symRun_reloc bboGlInitSym bboIndepGlInit (CodeAt.sub hc.bbo 91 4 (by decide)) s hpc (by trivial)
  set s0 := bboGlInitSym.res.st.toState s (bboGlInitSym.res.pc.eval s + ((base + 0x16c#64) - 0x1000#64))
  have hs0pc : s0.pc = base + 0x17c#64 := by
    rw [SymState.toState_pc]; dsimp only [bboGlInitSym.res, E.eval]
    exact bv_reloc_off base 0x16c#64 0x1010#64 0x17c#64 (by decide)
  have hs0pr : RegsPreserved [.x23, .x24, .x25] s s0 := regsPreserved_of_sym bboPresGlInit s _
  have hs0m : MemEqOutside [] s s0 := memEqOutside_of_sym_empty bboMemGlInit s _
  have hs0_23 : s0.getReg .x23 = BitVec.ofNat 64 ((owner % 16) * 16) := by
    rw [SymState.toState_getReg]; dsimp only [bboGlInitSym.res, RegFile.get, E.eval, BinOp.eval]
    rw [sh_4, h9]
    have hmod : BitVec.ofNat 64 owner &&& 15#64 = BitVec.ofNat 64 (owner % 16) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (by omega), show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_of_lt (by have := Nat.mod_lt owner (by decide : 0 < 16); omega)]
    rw [hmod]; apply BitVec.eq_of_toNat_eq
    have hlt := Nat.mod_lt owner (by decide : 0 < 16)
    rw [BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hloop := SimRun.steps_then hblk0
    (bbo_gl_loop hc pos ri owner nextTops nrBase hpos hri how hnr8 hnrLo hnrHi 16 [] rfl (by decide) s0 hs0pc
      (hnr.of_memEqOutside hs0m (by unfold MEMORY_BYTES; omega) (by simp))
      ⟨rfl, fun _ h => by simp at h⟩
      ((hs0pr .x8 (by simp)).trans h8) ((hs0pr .x18 (by simp)).trans h18)
      ((hs0pr .x20 (by simp)).trans h20) hs0_23 (by rw [SymState.toState_getReg]; rfl) (by rw [SymState.toState_getReg]; rfl))
  have hfin := hloop.then_steps_var (M := 1)
    (Q := fun t res c =>
      t.pc = base + 0x1d0#64 ∧
      t.getReg .x22 = 16#64 ∧
      RegsPreserved bboLeafClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x5c200, 0x5c400)] s t ∧
      NodeArrayAt t ADDR_BGS_CUR 16 res ∧
      c.steps ≤ 1013 ∧
      c.cycles ≤ 1045 + 16 * ORACLE_QUERY_RISCV_CYCLES)
    (fun s1 res c1 hP1 _ => by
      obtain ⟨c1', ⟨hs1pc, hs1pr0, hs1m0, hs1cur, hst1, hcyc1⟩, _, rfl⟩ := hP1
      have hblkD := symRun_reloc bboGlDoneSym bboIndepGlDone (CodeAt.sub hc.bbo 115 1 (by decide)) s1 hs1pc (by trivial)
      set t := bboGlDoneSym.res.st.toState s1 (bboGlDoneSym.res.pc.eval s1 + ((base + 0x1cc#64) - 0x1000#64))
      have htpc : t.pc = base + 0x1d0#64 := by
        rw [SymState.toState_pc]; dsimp only [bboGlDoneSym.res, E.eval]
        exact bv_reloc_off base 0x1cc#64 0x1004#64 0x1d0#64 (by decide)
      have htm1 : MemEqOutside [] s1 t := memEqOutside_of_sym_empty bboMemGlDone s1 _
      have hms1 : MemEqOutside [(0x1000, 0x1060), (0x5c200, 0x5c400)] s s1 := by
        simpa using (sgMemEq_nil_weaken hs0m).trans hs1m0
      refine ⟨1, 1, t, le_rfl, hblkD, htpc, by rw [SymState.toState_getReg]; rfl,
        ((hs0pr.sgWeaken (by decide)).sgComp hs1pr0).sgComp ((regsPreserved_of_sym bboPresGlDone s1 _).sgWeaken (by decide)),
        hms1.trans (sgMemEq_nil_weaken htm1),
        hs1cur.of_memEqOutside htm1 (by decide) (by simp), ?_, ?_⟩
      · dsimp only [ExecCost.add, bboGlInitSym.res] at *; omega
      · dsimp only [ExecCost.add, bboGlInitSym.res] at *; omega)
  exact hfin.conseq (by dsimp only [bboGlInitSym.res]; decide) (fun _ _ _ h _ => h)

end ShrincsGolfCandidate.M167_2832.Machine.SgBgsOwnerGL
