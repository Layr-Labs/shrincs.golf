import ShrincsGolfCandidate.M167_2832.Machine.SgTrialCommon

/-!
# `M167_2832` Sign Fast-Filter Probe Proof (`SgFastCheck.lean`)

Proves `sg_fast_check_spec` (`CODE_sg_start[77..114]`): hashes `wireHMsg (rAt r0 trial) msg`,
calls `check_hmsg`, checks the top target carry and `badL3` / `badL2` bitmaps.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.SgFastCheck

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgCheckHMsgProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgTrialCommon

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

private def sgTrialHBlk  : List (BitVec 32) := (CODE_sg_start.drop 73).take 11
private def sgChkZeroBlk : List (BitVec 32) := (CODE_sg_start.drop 86).take 1
private def sgChkTgtBlk  : List (BitVec 32) := (CODE_sg_start.drop 87).take 2
private def sgChkT0Blk   : List (BitVec 32) := (CODE_sg_start.drop 89).take 1
private def sgChkT0JBlk  : List (BitVec 32) := (CODE_sg_start.drop 90).take 1
private def sgChkT1Blk   : List (BitVec 32) := (CODE_sg_start.drop 91).take 1
private def sgChkBL3Blk  : List (BitVec 32) := (CODE_sg_start.drop 92).take 8
private def sgChkBL2Blk  : List (BitVec 32) := (CODE_sg_start.drop 100).take 10

shrincs_block sgTrialHSym  := symRun {} sgTrialHBlk  0x1000#64 16
shrincs_block sgChkZeroSym := symRun {} sgChkZeroBlk 0x1000#64 4
shrincs_block sgChkTgtSym  := symRun {} sgChkTgtBlk  0x1000#64 4
shrincs_block sgChkT0Sym   := symRun {} sgChkT0Blk   0x1000#64 4
shrincs_block sgChkT0JSym  := symRun {} sgChkT0JBlk  0x1000#64 4
shrincs_block sgChkT1Sym   := symRun {} sgChkT1Blk   0x1000#64 4
shrincs_block sgChkBL3Sym  := symRun {} sgChkBL3Blk  0x1000#64 12
shrincs_block sgChkBL2Sym  := symRun {} sgChkBL2Blk  0x1000#64 14

private theorem sgIndepTrialH  : allPcIndep sgTrialHBlk  = true := rfl
private theorem sgIndepChkZero : allPcIndep sgChkZeroBlk = true := rfl
private theorem sgIndepChkTgt  : allPcIndep sgChkTgtBlk  = true := rfl
private theorem sgIndepChkT0   : allPcIndep sgChkT0Blk   = true := rfl
private theorem sgIndepChkT0J  : allPcIndep sgChkT0JBlk  = true := rfl
private theorem sgIndepChkT1   : allPcIndep sgChkT1Blk   = true := rfl
private theorem sgIndepChkBL3  : allPcIndep sgChkBL3Blk  = true := rfl
private theorem sgIndepChkBL2  : allPcIndep sgChkBL2Blk  = true := rfl

private theorem sgPresTrialH  : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12] sgTrialHSym.res.st.regs = true := rfl
private theorem sgPresChkZero : regFilePreserved [] sgChkZeroSym.res.st.regs = true := rfl
private theorem sgPresChkTgt  : regFilePreserved [.x5] sgChkTgtSym.res.st.regs = true := rfl
private theorem sgPresChkT0   : regFilePreserved [] sgChkT0Sym.res.st.regs = true := rfl
private theorem sgPresChkT0J  : regFilePreserved [] sgChkT0JSym.res.st.regs = true := rfl
private theorem sgPresChkT1   : regFilePreserved [] sgChkT1Sym.res.st.regs = true := rfl
private theorem sgPresChkBL3  : regFilePreserved [.x6, .x7, .x28] sgChkBL3Sym.res.st.regs = true := rfl
private theorem sgPresChkBL2  : regFilePreserved [.x6, .x7, .x28, .x29] sgChkBL2Sym.res.st.regs = true := rfl

private theorem sgMemChkZero : sgChkZeroSym.res.st.mem = [] := rfl
private theorem sgMemChkTgt  : sgChkTgtSym.res.st.mem  = [] := rfl
private theorem sgMemChkT0   : sgChkT0Sym.res.st.mem   = [] := rfl
private theorem sgMemChkT0J  : sgChkT0JSym.res.st.mem  = [] := rfl
private theorem sgMemChkT1   : sgChkT1Sym.res.st.mem   = [] := rfl
private theorem sgMemChkBL3  : sgChkBL3Sym.res.st.mem  = [] := rfl
private theorem sgMemChkBL2  : sgChkBL2Sym.res.st.mem  = [] := rfl

theorem sg_idx2_or_eq (lf3 lf2 : Nat) (hlf2_lt : lf2 < 512) :
    (BitVec.ofNat 64 lf3 <<< ((9#64 : Word).toNat % 64)) ||| BitVec.ofNat 64 lf2 =
      BitVec.ofNat 64 (512 * lf3 + lf2) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, show (9#64 : Word).toNat % 64 = 9 from rfl]
  simp only [hk, decide_true, Bool.true_and, BitVec.getLsbD_ofNat]
  by_cases hk9 : k < 9
  · have hdt : decide (k < 9) = true := decide_eq_true hk9
    simp only [hdt, Bool.not_true, Bool.false_and, Bool.false_or]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : (2 : Nat) ^ 9 = 2 ^ (9 - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hd : (512 * lf3 + lf2) / 2 ^ k = lf3 * 2 ^ (9 - k) + lf2 / 2 ^ k := by
      have h512 : 512 * lf3 = 2 ^ k * (lf3 * 2 ^ (9 - k)) := by
        rw [show (512 : Nat) = 2 ^ 9 by decide, hpow]; ring
      rw [h512, Nat.mul_add_div hpos]
    have hev : (lf3 * 2 ^ (9 - k)) % 2 = 0 := by
      have h2 : 2 ∣ 2 ^ (9 - k) := by
        rw [show (9 - k : Nat) = (8 - k) + 1 by omega, pow_succ]; exact dvd_mul_left 2 _
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h2 _)
    rw [hd, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
    have hm : (lf3 * 2 ^ (9 - k) + lf2 / 2 ^ k) % 2 = (lf2 / 2 ^ k) % 2 := by omega
    rw [hm]
  · have hdf : decide (k < 9) = false := decide_eq_false hk9
    have hk64 : decide (k - 9 < 64) = true := decide_eq_true (by omega)
    simp only [hdf, Bool.not_false, Bool.true_and, hk64]
    have hlf2_0 : lf2.testBit k = false := by
      have hpow_le : (2 : Nat) ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hlt : lf2 < 2 ^ k := lt_of_lt_of_le (show lf2 < 2 ^ 9 by rw [show (2 : Nat) ^ 9 = 512 by decide]; exact hlf2_lt) hpow_le
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
    rw [hlf2_0, Bool.or_false, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : (2 : Nat) ^ k = 2 ^ 9 * 2 ^ (k - 9) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hdiv512 : (512 * lf3 + lf2) / 2 ^ 9 = lf3 := by
      rw [show (2 : Nat) ^ 9 = 512 by decide]; omega
    rw [hdiv512]

theorem sg_fast_check_spec {image : Image} (hc : SignCode image)
    (skSeed : BitVec 128) (msg : Message) (l3Heap : L3Heap) (r0 : RVal)
    (trial rejCnt : Nat) (ht : trial < M_FTS)
    (badL3 : List Nat) (badL2 : List (Nat × Nat))
    (s : MachineState) (hpc : s.pc = 0x1124#64)
    (env : SgLoopEnv s skSeed msg l3Heap r0 trial rejCnt badL3 badL2)
    (hbuf : HMsgBufReady s msg) :
    let targetFn : Nat → Nat := fun lf3 => (authTopStrip (l3Heap.topSib lf3)).2
    SimRun image s (hQuery (wireHMsg (rAt r0 trial) msg)) 106
      (fun t ans c =>
        SgLoopEnv t skSeed msg l3Heap r0 trial rejCnt badL3 badL2 ∧
        HMsgBufReady t msg ∧
        c.steps ≤ 106 ∧ c.cycles ≤ 240 ∧ c.blocks = 1 ∧ c.calls = 1 ∧
        match decodeHMsgTarget targetFn ans with
        | none => t.pc = 0x1298#64
        | some gd =>
          if badL3.contains gd.lf3.val || badL2.contains (gd.lf3.val, gd.lf2.val) then
            t.pc = 0x1298#64
          else
            t.pc = 0x11b8#64 ∧
            HOutAt t ans ∧
            t.getReg .x11 = BitVec.ofNat 64 (hMsgGateVal ans % HMSG_T_MSG) ∧
            t.getReg .x12 = BitVec.ofNat 64 gd.lf3.val ∧
            t.getReg .x13 = BitVec.ofNat 64 gd.lf2.val) := by
  intro targetFn
  -- 1. Prep rAt + ecall arguments (`77..88`, 12 steps)
  have hstH := symRun_reloc sgTrialHSym sgIndepTrialH (CodeAt.sub hc.sg 73 11 (by decide)) s
    (by rw [hpc]; decide) (by trivial)
  set s1 := sgTrialHSym.res.st.toState s (sgTrialHSym.res.pc.eval s + ((0x1000#64 + BitVec.ofNat 64 (4 * 73)) - 0x1000#64))
  have hs1pc : s1.pc = 0x1150#64 := by rw [SymState.toState_pc]; dsimp only [sgTrialHSym.res, E.eval]; decide
  have hs1pr : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s s1 := regsPreserved_of_sym sgPresTrialH s _
  have hs1m : MemEqOutside [(0x1008, 0x1018)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha; dsimp only [sgTrialHSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (
      dsimp only [Addr.eval, E.eval]; intro heq; subst heq
      rcases ha _ (List.mem_cons_self ..) with h | h <;> (dsimp only at h; simp at h))
  have hrW := rAt_add_words r0 trial (by unfold M_FTS at *; omega)
  have hs1_r0 : s1.getMem 0x1008#64 = (rAt r0 trial).extractLsb' 0 64 := by
    rw [SymState.toState_getMem]; dsimp only [sgTrialHSym.res, memEval, Addr.eval]
    simp only [BitVec.reduceEq, ↓reduceIte, E.eval, BinOp.eval, env.s0, env.s2]; exact hrW.1
  have hs1_r1 : s1.getMem 0x1010#64 = ((rAt r0 trial).extractLsb' 64 32).setWidth 64 := by
    rw [SymState.toState_getMem]; dsimp only [sgTrialHSym.res, memEval, Addr.eval]
    simp only [BitVec.reduceEq, ↓reduceIte, E.eval, BinOp.eval, CmpOp.eval, env.s0, env.s1, env.s2]; exact hrW.2.2.1
  have hs1_buf : HMsgBufReady s1 msg :=
    ⟨(hs1m 0x1000#64 (fun r hr => by simp at hr; subst hr; left; decide)).trans hbuf.1,
     (hs1m 0x1018#64 (fun r hr => by simp at hr; subst hr; right; decide)).trans hbuf.2.1,
     (hs1m 0x1020#64 (fun r hr => by simp at hr; subst hr; right; decide)).trans hbuf.2.2.1,
     (hs1m 0x1028#64 (fun r hr => by simp at hr; subst hr; right; decide)).trans hbuf.2.2.2.1,
     (hs1m 0x1030#64 (fun r hr => by simp at hr; subst hr; right; decide)).trans hbuf.2.2.2.2.1,
     (hs1m 0x1038#64 (fun r hr => by simp at hr; subst hr; right; decide)).trans hbuf.2.2.2.2.2⟩
  have hf_ecall : fetch image s1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hc.sg 84 0x00000073#32 rfl s1 (by rw [hs1pc]; decide), decode_ecall]
  have hs1_5 : s1.getReg .x5 = 0#64 := by rw [SymState.toState_getReg]; rfl
  have hs1_10 : s1.getReg .x10 = 0x1000#64 := by rw [SymState.toState_getReg]; rfl
  have hs1_11 : s1.getReg .x11 = 64#64 := by rw [SymState.toState_getReg]; rfl
  have hs1_12 : s1.getReg .x12 = 0x1040#64 := by rw [SymState.toState_getReg]; rfl
  have hval : hashArgumentsValid s1 = true :=
    hashArgumentsValid_of s1 0x1000#64 0x1040#64 1 hs1_10 hs1_11 hs1_12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput s1 = wireHMsg (rAt r0 trial) msg := by
    unfold wireHMsg
    refine hashInput_eq_mkQuery s1 0x1000#64 1 le_rfl _ hs1_10 hs1_11 (by decide) (by decide) (fun j hj => ?_)
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j'
    · exact hs1_buf.1
    · exact hs1_r0
    · exact hs1_r1
    · exact hs1_buf.2.1
    · exact hs1_buf.2.2.1
    · exact hs1_buf.2.2.2.1
    · exact hs1_buf.2.2.2.2.1
    · exact hs1_buf.2.2.2.2.2
    · omega
  -- 2. Execute `ecall` (`89`) + deterministic tail (`90..114`)
  have hrun := SimRun.steps_then (Steps.of_eq hstH (by dsimp only [sgTrialHSym.res]) (by dsimp only [sgTrialHSym.res]))
    (SimRun.of_hash hf_ecall hs1_5 hval hq)
  refine SimRun.then_exists_steps hrun (k := 94) ?_
  intro s2 ans c1 hP1 _
  obtain ⟨c1', ⟨rfl, rfl⟩, _, rfl⟩ := hP1
  have hs2pc : (writeHash s1 ans).pc = 0x1154#64 := by rw [writeHash_pc, hs1pc]; decide
  have hwh_ne : ∀ a : Word, (a.toNat < 0x1040 ∨ 0x1060 ≤ a.toNat) → (writeHash s1 ans).getMem a = s1.getMem a := fun a hne =>
    writeHash_getMem_ne s1 ans a
      (by rw [hs1_12]; intro h; subst h; simp at hne)
      (by rw [hs1_12]; intro h; subst h; simp at hne)
      (by rw [hs1_12]; intro h; subst h; simp at hne)
      (by rw [hs1_12]; intro h; subst h; simp at hne)
  have hs2m : MemEqOutside [(0x1008, 0x1018), (0x1040, 0x1060)] s (writeHash s1 ans) := fun a ha => by
    rw [hwh_ne a (ha (0x1040, 0x1060) (by simp)),
      hs1m a (fun r hr => by simp at hr; subst hr; exact ha (0x1008, 0x1018) (by simp))]
  have hs2_env : SgLoopEnv (writeHash s1 ans) skSeed msg l3Heap r0 trial rejCnt badL3 badL2 :=
    env.preserve (fun r hr => (writeHash_getReg s1 ans r).trans (hs1pr r hr)) (by decide) hs2m
      (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> decide)
      (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> decide)
      (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; decide))
      (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; decide))
      (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> (right; decide))
  have hs2_buf : HMsgBufReady (writeHash s1 ans) msg :=
    ⟨(hwh_ne 0x1000#64 (by left; decide)).trans hs1_buf.1,
     (hwh_ne 0x1018#64 (by left; decide)).trans hs1_buf.2.1,
     (hwh_ne 0x1020#64 (by left; decide)).trans hs1_buf.2.2.1,
     (hwh_ne 0x1028#64 (by left; decide)).trans hs1_buf.2.2.2.1,
     (hwh_ne 0x1030#64 (by left; decide)).trans hs1_buf.2.2.2.2.1,
     (hwh_ne 0x1038#64 (by left; decide)).trans hs1_buf.2.2.2.2.2⟩
  have hs2_out : HOutAt (writeHash s1 ans) ans := by
    have hw := writeHash_getMem_words s1 ans
    rw [hs1_12] at hw
    exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2⟩
  -- 3. `jal ra, check_hmsg` (`90`)
  have hjal := sg_jal hc.sg 85 0x035000ef#32 0x834#21 rfl rfl (writeHash s1 ans) (by rw [hs2pc]; decide)
  set s3 := ((writeHash s1 ans).setReg .x1 ((writeHash s1 ans).pc + 4#64)).setPC ((writeHash s1 ans).pc + signExtend21 0x834#21)
  have hs3pc : s3.pc = SG_PC_check_hmsg := by dsimp only [s3, MachineState.setPC]; rw [hs2pc]; decide
  have hs3m : ∀ a, s3.getMem a = (writeHash s1 ans).getMem a := fun a => by dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs3r : RegsPreserved [.x1] (writeHash s1 ans) s3 := fun r hr => by
    dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [h]))]
  obtain ⟨stC, cycC, s4, hstC, hcycC, hs4pc, hs4pr3, hs4m3, hs4res⟩ :=
    checkHMsg_spec hc.chm ans s3 hs3pc
      (hs2_env.ro.of_memEqOutside (ranges := []) (fun a _ => hs3m a) (by simp))
      ⟨(hs3m _).trans hs2_out.1, (hs3m _).trans hs2_out.2.1, (hs3m _).trans hs2_out.2.2.1, (hs3m _).trans hs2_out.2.2.2⟩
  have hblks : (wireHMsg (rAt r0 trial) msg).blocks = 1 := blocks_wireHMsg _ _
  have hstC_le : stC ≤ cycC := steps_le_cycles hstC
  have hs4pc' : s4.pc = 0x1158#64 := by
    rw [hs4pc]; dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs2pc]; decide
  have hs4m : ∀ a, s4.getMem a = (writeHash s1 ans).getMem a := fun a => (hs4m3 a (by simp)).trans (hs3m a)
  have hs4pr : RegsPreserved callerClob (writeHash s1 ans) s4 :=
    (hs3r.sgWeaken (by decide)).sgComp (hs4pr3.sgWeaken (fun r hr => checkHMsgClob_sub_callerClob r hr))
  have hs4_env : SgLoopEnv s4 skSeed msg l3Heap r0 trial rejCnt badL3 badL2 :=
    hs2_env.preserve hs4pr (by decide) (rs := []) (fun a _ => hs4m a) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hs4_buf : HMsgBufReady s4 msg :=
    ⟨(hs4m _).trans hs2_buf.1, (hs4m _).trans hs2_buf.2.1, (hs4m _).trans hs2_buf.2.2.1,
     (hs4m _).trans hs2_buf.2.2.2.1, (hs4m _).trans hs2_buf.2.2.2.2.1, (hs4m _).trans hs2_buf.2.2.2.2.2⟩
  have hs4_out : HOutAt s4 ans :=
    ⟨(hs4m _).trans hs2_out.1, (hs4m _).trans hs2_out.2.1, (hs4m _).trans hs2_out.2.2.1, (hs4m _).trans hs2_out.2.2.2⟩
  -- 4. `beq a0, x0, 173` (`91`)
  have hstZ := symRun_reloc sgChkZeroSym sgIndepChkZero (CodeAt.sub hc.sg 86 1 (by decide)) s4 (by rw [hs4pc']; decide) (by trivial)
  set s5 := sgChkZeroSym.res.st.toState s4 (sgChkZeroSym.res.pc.eval s4 + ((0x1000#64 + BitVec.ofNat 64 (4 * 86)) - 0x1000#64))
  have hs5m : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil sgMemChkZero s4 _
  have hs5pr : RegsPreserved [] s4 s5 := regsPreserved_of_sym sgPresChkZero s4 _
  have hs5_env : SgLoopEnv s5 skSeed msg l3Heap r0 trial rejCnt badL3 badL2 :=
    hs4_env.preserve hs5pr (by simp) (rs := []) (fun a _ => hs5m a) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hs5_buf : HMsgBufReady s5 msg :=
    ⟨(hs5m _).trans hs4_buf.1, (hs5m _).trans hs4_buf.2.1, (hs5m _).trans hs4_buf.2.2.1,
     (hs5m _).trans hs4_buf.2.2.2.1, (hs5m _).trans hs4_buf.2.2.2.2.1, (hs5m _).trans hs4_buf.2.2.2.2.2⟩
  by_cases hcond : hMsgCond ans
  · rw [if_pos hcond] at hs4res
    obtain ⟨ha10, ha11, ha12, ha13⟩ := hs4res
    set gd := mkGoodDigestOfAns ans
    have hlf3_lt : gd.lf3.val < 416 := gd.lf3.isLt
    have hlf2_lt : gd.lf2.val < 512 := gd.lf2.isLt
    have hs5pc : s5.pc = 0x115c#64 := by
      rw [SymState.toState_pc]; dsimp only [sgChkZeroSym.res]
      rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [ha10]; decide)]
      dsimp only [E.eval]; decide
    -- 5. Target carry check (`92..96`)
    have hstT := symRun_reloc sgChkTgtSym sgIndepChkTgt (CodeAt.sub hc.sg 87 2 (by decide)) s5 (by rw [hs5pc]; decide) (by trivial)
    set s6 := sgChkTgtSym.res.st.toState s5 (sgChkTgtSym.res.pc.eval s5 + ((0x1000#64 + BitVec.ofNat 64 (4 * 87)) - 0x1000#64))
    have hs6m : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil sgMemChkTgt s5 _
    have hs6pr : RegsPreserved [.x5] s5 s6 := regsPreserved_of_sym sgPresChkTgt s5 _
    have hs6_env : SgLoopEnv s6 skSeed msg l3Heap r0 trial rejCnt badL3 badL2 :=
      hs5_env.preserve hs6pr (by decide) (rs := []) (fun a _ => hs6m a) (by simp) (by simp) (by simp) (by simp) (by simp)
    have hs6_buf : HMsgBufReady s6 msg :=
      ⟨(hs6m _).trans hs5_buf.1, (hs6m _).trans hs5_buf.2.1, (hs6m _).trans hs5_buf.2.2.1,
       (hs6m _).trans hs5_buf.2.2.2.1, (hs6m _).trans hs5_buf.2.2.2.2.1, (hs6m _).trans hs5_buf.2.2.2.2.2⟩
    have hs6_11 : s6.getReg .x11 = BitVec.ofNat 64 (hMsgGateVal ans % HMSG_T_MSG) := (hs6pr .x11 (by simp)).trans ((hs5pr .x11 (by simp)).trans ha11)
    have hs6_12 : s6.getReg .x12 = BitVec.ofNat 64 gd.lf3.val := (hs6pr .x12 (by simp)).trans ((hs5pr .x12 (by simp)).trans ha12)
    have hs6_13 : s6.getReg .x13 = BitVec.ofNat 64 gd.lf2.val := (hs6pr .x13 (by simp)).trans ((hs5pr .x13 (by simp)).trans ha13)
    have hshr8 : BitVec.ofNat 64 gd.lf3.val >>> ((8#64 : Word).toNat % 64) = BitVec.ofNat 64 (gd.lf3.val / 256) := by
      apply BitVec.eq_of_toNat_eq
      rw [show (8#64 : Word).toNat % 64 = 8 from rfl, BitVec.toNat_ushiftRight,
        bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]
    have htgtLt : ∀ nd : Node, (authTopStrip nd).2 < HMSG_T_MSG := fun nd => Nat.mod_lt nd.toNat (by decide)
    have hcLt : hMsgGateVal ans % HMSG_T_MSG < HMSG_T_MSG := Nat.mod_lt _ (by decide)
    have hTmLt64 : HMSG_T_MSG < 2 ^ 64 := by decide
    have hdec_eq : decodeHMsgTarget targetFn ans = if hMsgGateVal ans % HMSG_T_MSG = targetFn gd.lf3.val then some gd else none := by
      unfold decodeHMsgTarget decodeHMsgCarry; rw [if_pos hcond]
    have hTgtBranch : ∃ stT s7, Steps image s6 stT stT s7 ∧ stT ≤ 2 ∧
        s7.pc = (if hMsgGateVal ans % HMSG_T_MSG = targetFn gd.lf3.val then 0x1170#64 else 0x1298#64) ∧
        RegsPreserved [] s6 s7 ∧ ∀ a, s7.getMem a = s6.getMem a := by
      by_cases hhi : gd.lf3.val / 256 = 0
      · have hs6pc : s6.pc = 0x1164#64 := by
          rw [SymState.toState_pc]; dsimp only [sgChkTgtSym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs5pr .x12 (by simp), ha12, hshr8, hhi]; decide)]
          dsimp only [E.eval]; decide
        have htf : targetFn gd.lf3.val = (authTopStrip l3Heap.topRight).2 := by dsimp only [targetFn]; unfold L3Heap.topSib; rw [if_pos hhi]
        have hst0 := symRun_reloc sgChkT0Sym sgIndepChkT0 (CodeAt.sub hc.sg 89 1 (by decide)) s6 (by rw [hs6pc]; decide) (by trivial)
        set u0 := sgChkT0Sym.res.st.toState s6 (sgChkT0Sym.res.pc.eval s6 + ((0x1000#64 + BitVec.ofNat 64 (4 * 89)) - 0x1000#64))
        have hu0m : ∀ a, u0.getMem a = s6.getMem a := SymState.memEq_of_nil sgMemChkT0 s6 _
        have hu0pr : RegsPreserved [] s6 u0 := regsPreserved_of_sym sgPresChkT0 s6 _
        by_cases hcm : hMsgGateVal ans % HMSG_T_MSG = targetFn gd.lf3.val
        · rw [if_pos hcm]
          have hu0pc : u0.pc = 0x1168#64 := by
            rw [SymState.toState_pc]; dsimp only [sgChkT0Sym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs6_11, hs6_env.s7, hcm, htf]; simp)]
            dsimp only [E.eval]; decide
          have hstJ := symRun_reloc sgChkT0JSym sgIndepChkT0J (CodeAt.sub hc.sg 90 1 (by decide)) u0 (by rw [hu0pc]; decide) (by trivial)
          set u1 := sgChkT0JSym.res.st.toState u0 (sgChkT0JSym.res.pc.eval u0 + ((0x1000#64 + BitVec.ofNat 64 (4 * 90)) - 0x1000#64))
          exact ⟨_, u1, hst0.trans hstJ, by dsimp only [sgChkT0Sym.res, sgChkT0JSym.res]; decide,
            by rw [SymState.toState_pc]; dsimp only [sgChkT0JSym.res, E.eval]; decide,
            hu0pr.sgComp (regsPreserved_of_sym sgPresChkT0J u0 _),
            fun a => (SymState.memEq_of_nil sgMemChkT0J u0 _ a).trans (hu0m a)⟩
        · rw [if_neg hcm]
          have hne : (BitVec.ofNat 64 (hMsgGateVal ans % HMSG_T_MSG) != BitVec.ofNat 64 (authTopStrip l3Heap.topRight).2) = true := by
            rw [bne_iff_ne]; intro heq
            have htn := congrArg BitVec.toNat heq
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by have := htgtLt l3Heap.topRight; omega)] at htn
            exact hcm (htn.trans htf.symm)
          have hu0pc : u0.pc = 0x1298#64 := by
            rw [SymState.toState_pc]; dsimp only [sgChkT0Sym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs6_11, hs6_env.s7, hne])]
            dsimp only [E.eval]; decide
          exact ⟨_, u0, hst0, by dsimp only [sgChkT0Sym.res]; decide, hu0pc, hu0pr, hu0m⟩
      · have hs6pc : s6.pc = 0x116c#64 := by
          rw [SymState.toState_pc]; dsimp only [sgChkTgtSym.res]
          have hne0 : (BitVec.ofNat 64 (gd.lf3.val / 256) != 0#64) = true := by
            rw [bne_iff_ne]; intro heq; have htn := congrArg BitVec.toNat heq
            rw [bv_ofNat_toNat_of_lt (by omega)] at htn; exact hhi htn
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs5pr .x12 (by simp), ha12, hshr8, hne0])]
          dsimp only [E.eval]; decide
        have htf : targetFn gd.lf3.val = (authTopStrip l3Heap.topLeft).2 := by dsimp only [targetFn]; unfold L3Heap.topSib; rw [if_neg hhi]
        have hst1 := symRun_reloc sgChkT1Sym sgIndepChkT1 (CodeAt.sub hc.sg 91 1 (by decide)) s6 (by rw [hs6pc]; decide) (by trivial)
        set u0 := sgChkT1Sym.res.st.toState s6 (sgChkT1Sym.res.pc.eval s6 + ((0x1000#64 + BitVec.ofNat 64 (4 * 91)) - 0x1000#64))
        have hu0m : ∀ a, u0.getMem a = s6.getMem a := SymState.memEq_of_nil sgMemChkT1 s6 _
        have hu0pr : RegsPreserved [] s6 u0 := regsPreserved_of_sym sgPresChkT1 s6 _
        by_cases hcm : hMsgGateVal ans % HMSG_T_MSG = targetFn gd.lf3.val
        · rw [if_pos hcm]
          have hu0pc : u0.pc = 0x1170#64 := by
            rw [SymState.toState_pc]; dsimp only [sgChkT1Sym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval]; rw [hs6_11, hs6_env.s6, hcm, htf]; simp)]
            dsimp only [E.eval]; decide
          exact ⟨_, u0, hst1, by dsimp only [sgChkT1Sym.res]; decide, hu0pc, hu0pr, hu0m⟩
        · rw [if_neg hcm]
          have hne : (BitVec.ofNat 64 (hMsgGateVal ans % HMSG_T_MSG) != BitVec.ofNat 64 (authTopStrip l3Heap.topLeft).2) = true := by
            rw [bne_iff_ne]; intro heq
            have htn := congrArg BitVec.toNat heq
            rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by have := htgtLt l3Heap.topLeft; omega)] at htn
            exact hcm (htn.trans htf.symm)
          have hu0pc : u0.pc = 0x1298#64 := by
            rw [SymState.toState_pc]; dsimp only [sgChkT1Sym.res]
            rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs6_11, hs6_env.s6, hne])]
            dsimp only [E.eval]; decide
          exact ⟨_, u0, hst1, by dsimp only [sgChkT1Sym.res]; decide, hu0pc, hu0pr, hu0m⟩
    obtain ⟨stT, s7, hstT2, hstT2Le, hs7pc, hs7pr, hs7m⟩ := hTgtBranch
    have hs7_env : SgLoopEnv s7 skSeed msg l3Heap r0 trial rejCnt badL3 badL2 :=
      hs6_env.preserve hs7pr (by simp) (rs := []) (fun a _ => hs7m a) (by simp) (by simp) (by simp) (by simp) (by simp)
    have hs7_buf : HMsgBufReady s7 msg :=
      ⟨(hs7m _).trans hs6_buf.1, (hs7m _).trans hs6_buf.2.1, (hs7m _).trans hs6_buf.2.2.1,
       (hs7m _).trans hs6_buf.2.2.2.1, (hs7m _).trans hs6_buf.2.2.2.2.1, (hs7m _).trans hs6_buf.2.2.2.2.2⟩
    have hs7_11 : s7.getReg .x11 = BitVec.ofNat 64 (hMsgGateVal ans % HMSG_T_MSG) := (hs7pr .x11 (by simp)).trans hs6_11
    have hs7_12 : s7.getReg .x12 = BitVec.ofNat 64 gd.lf3.val := (hs7pr .x12 (by simp)).trans hs6_12
    have hs7_13 : s7.getReg .x13 = BitVec.ofNat 64 gd.lf2.val := (hs7pr .x13 (by simp)).trans hs6_13
    by_cases hcm : hMsgGateVal ans % HMSG_T_MSG = targetFn gd.lf3.val
    · rw [if_pos hcm] at hs7pc hdec_eq
      -- 6. Check `badL3` (`97..104`)
      have hbl3Addr : ((BitVec.ofNat 64 gd.lf3.val >>> ((6#64 : Word).toNat % 64)) <<< ((3#64 : Word).toNat % 64)) + 0x60000#64 =
          0x60000#64 + BitVec.ofNat 64 (8 * (gd.lf3.val / 64)) := by
        rw [BitVec.add_comm]; apply congrArg (0x60000#64 + ·); apply BitVec.eq_of_toNat_eq
        rw [show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
      have hbl3N : (0x60000#64 + BitVec.ofNat 64 (8 * (gd.lf3.val / 64))).toNat = 0x60000 + 8 * (gd.lf3.val / 64) := by
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      have hstL3 := symRun_reloc sgChkBL3Sym sgIndepChkBL3 (CodeAt.sub hc.sg 92 8 (by decide)) s7 (by rw [hs7pc]; decide)
        (by dsimp only [Result.obligs, Oblig.all, sgChkBL3Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
            rw [hs7_12, hbl3Addr]; exact bgsAccessValid8 (by rw [hbl3N]; unfold MEMORY_BYTES; omega) (by rw [hbl3N]; omega))
      set s8 := sgChkBL3Sym.res.st.toState s7 (sgChkBL3Sym.res.pc.eval s7 + ((0x1000#64 + BitVec.ofNat 64 (4 * 92)) - 0x1000#64))
      have hs8m : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil sgMemChkBL3 s7 _
      have hs8pr : RegsPreserved [.x6, .x7, .x28] s7 s8 := regsPreserved_of_sym sgPresChkBL3 s7 _
      have hs8_env : SgLoopEnv s8 skSeed msg l3Heap r0 trial rejCnt badL3 badL2 :=
        hs7_env.preserve hs8pr (by decide) (rs := []) (fun a _ => hs8m a) (by simp) (by simp) (by simp) (by simp) (by simp)
      have hs8_buf : HMsgBufReady s8 msg :=
        ⟨(hs8m _).trans hs7_buf.1, (hs8m _).trans hs7_buf.2.1, (hs8m _).trans hs7_buf.2.2.1,
         (hs8m _).trans hs7_buf.2.2.2.1, (hs8m _).trans hs7_buf.2.2.2.2.1, (hs8m _).trans hs7_buf.2.2.2.2.2⟩
      have hbit3 : ((s7.getMem (0x60000#64 + BitVec.ofNat 64 (8 * (gd.lf3.val / 64))) >>> ((BitVec.ofNat 64 gd.lf3.val).toNat % 64)) &&& 1#64 != 0#64) =
          badL3.contains gd.lf3.val :=
        (bitmap_test_bit _ gd.lf3.val).trans (hs7_env.bL3 gd.lf3.val (by omega))
      by_cases hb3 : badL3.contains gd.lf3.val = true
      · have hs8pc : s8.pc = 0x1298#64 := by
          rw [SymState.toState_pc]; dsimp only [sgChkBL3Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]; rw [hs7_12, hbl3Addr, hbit3, hb3])]
          dsimp only [E.eval]; decide
        refine ⟨s8, _, _, by dsimp only [sgChkZeroSym.res, sgChkTgtSym.res, sgChkBL3Sym.res]; omega,
          ((((hjal.trans hstC).trans hstZ).trans hstT).trans hstT2).trans hstL3, hs8_env, hs8_buf,
          by dsimp only [ExecCost.add, sgChkZeroSym.res, sgChkTgtSym.res, sgChkBL3Sym.res]; omega,
          by dsimp only [ExecCost.add, sgChkZeroSym.res, sgChkTgtSym.res, sgChkBL3Sym.res, ORACLE_QUERY_RISCV_CYCLES]; rw [hblks]; omega,
          by dsimp only [ExecCost.add]; rw [hblks], rfl, ?_⟩
        rw [hdec_eq]; dsimp only; rw [hb3]; exact hs8pc
      · have hb3f : badL3.contains gd.lf3.val = false := Bool.eq_false_iff.mpr hb3
        have hs8pc : s8.pc = 0x1190#64 := by
          rw [SymState.toState_pc]; dsimp only [sgChkBL3Sym.res]
          rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]; rw [hs7_12, hbl3Addr, hbit3, hb3f])]
          dsimp only [E.eval]; decide
        -- 7. Check `badL2` (`105..114`)
        set idx2 := 512 * gd.lf3.val + gd.lf2.val
        have hidx2_eq : (BitVec.ofNat 64 gd.lf3.val <<< ((9#64 : Word).toNat % 64)) ||| BitVec.ofNat 64 gd.lf2.val = BitVec.ofNat 64 idx2 :=
          sg_idx2_or_eq gd.lf3.val gd.lf2.val hlf2_lt
        have hbl2Addr : ((BitVec.ofNat 64 idx2 >>> ((6#64 : Word).toNat % 64)) <<< ((3#64 : Word).toNat % 64)) + 0x61000#64 =
            0x61000#64 + BitVec.ofNat 64 (8 * (idx2 / 64)) := by
          rw [BitVec.add_comm]; apply congrArg (0x61000#64 + ·); apply BitVec.eq_of_toNat_eq
          rw [show (6#64 : Word).toNat % 64 = 6 from rfl, show (3#64 : Word).toNat % 64 = 3 from rfl]
          simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
        have hbl2N : (0x61000#64 + BitVec.ofNat 64 (8 * (idx2 / 64))).toNat = 0x61000 + 8 * (idx2 / 64) := by
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hs8_12 : s8.getReg .x12 = BitVec.ofNat 64 gd.lf3.val := (hs8pr .x12 (by simp)).trans hs7_12
        have hs8_13 : s8.getReg .x13 = BitVec.ofNat 64 gd.lf2.val := (hs8pr .x13 (by simp)).trans hs7_13
        have hstL2 := symRun_reloc sgChkBL2Sym sgIndepChkBL2 (CodeAt.sub hc.sg 100 10 (by decide)) s8 (by rw [hs8pc]; decide)
          (by dsimp only [Result.obligs, Oblig.all, sgChkBL2Sym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
              rw [hs8_12, hs8_13, hidx2_eq, hbl2Addr]
              exact bgsAccessValid8 (by rw [hbl2N]; unfold MEMORY_BYTES; omega) (by rw [hbl2N]; omega))
        set s9 := sgChkBL2Sym.res.st.toState s8 (sgChkBL2Sym.res.pc.eval s8 + ((0x1000#64 + BitVec.ofNat 64 (4 * 100)) - 0x1000#64))
        have hs9m : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil sgMemChkBL2 s8 _
        have hs9pr : RegsPreserved [.x6, .x7, .x28, .x29] s8 s9 := regsPreserved_of_sym sgPresChkBL2 s8 _
        have hs9_env : SgLoopEnv s9 skSeed msg l3Heap r0 trial rejCnt badL3 badL2 :=
          hs8_env.preserve hs9pr (by decide) (rs := []) (fun a _ => hs9m a) (by simp) (by simp) (by simp) (by simp) (by simp)
        have hs9_buf : HMsgBufReady s9 msg :=
          ⟨(hs9m _).trans hs8_buf.1, (hs9m _).trans hs8_buf.2.1, (hs9m _).trans hs8_buf.2.2.1,
           (hs9m _).trans hs8_buf.2.2.2.1, (hs9m _).trans hs8_buf.2.2.2.2.1, (hs9m _).trans hs8_buf.2.2.2.2.2⟩
        have hbit2 : ((s8.getMem (0x61000#64 + BitVec.ofNat 64 (8 * (idx2 / 64))) >>> ((BitVec.ofNat 64 idx2).toNat % 64)) &&& 1#64 != 0#64) =
            badL2.contains (gd.lf3.val, gd.lf2.val) :=
          (bitmap_test_bit _ idx2).trans (hs8_env.bL2 gd.lf3.val (by omega) gd.lf2.val hlf2_lt)
        refine ⟨s9, _, _, by dsimp only [sgChkZeroSym.res, sgChkTgtSym.res, sgChkBL3Sym.res, sgChkBL2Sym.res]; omega,
          (((((hjal.trans hstC).trans hstZ).trans hstT).trans hstT2).trans hstL3).trans hstL2, hs9_env, hs9_buf,
          by dsimp only [ExecCost.add, sgChkZeroSym.res, sgChkTgtSym.res, sgChkBL3Sym.res, sgChkBL2Sym.res]; omega,
          by dsimp only [ExecCost.add, sgChkZeroSym.res, sgChkTgtSym.res, sgChkBL3Sym.res, sgChkBL2Sym.res, ORACLE_QUERY_RISCV_CYCLES]; rw [hblks]; omega,
          by dsimp only [ExecCost.add]; rw [hblks], rfl, ?_⟩
        rw [hdec_eq]; dsimp only; rw [hb3f, Bool.false_or]
        by_cases hb2 : badL2.contains (gd.lf3.val, gd.lf2.val) = true
        · rw [if_pos hb2]
          rw [SymState.toState_pc]; dsimp only [sgChkBL2Sym.res]
          rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]; rw [hs8_12, hs8_13, hidx2_eq, hbl2Addr, hbit2, hb2])]
          dsimp only [E.eval]; decide
        · have hb2f : badL2.contains (gd.lf3.val, gd.lf2.val) = false := Bool.eq_false_iff.mpr hb2
          rw [if_neg hb2]
          refine ⟨?_, ?_, (hs9pr .x11 (by simp)).trans ((hs8pr .x11 (by simp)).trans hs7_11),
            (hs9pr .x12 (by simp)).trans hs8_12, (hs9pr .x13 (by simp)).trans hs8_13⟩
          · rw [SymState.toState_pc]; dsimp only [sgChkBL2Sym.res]
            rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval, Addr.eval]; rw [hs8_12, hs8_13, hidx2_eq, hbl2Addr, hbit2, hb2f])]
            dsimp only [E.eval]; decide
          · have hms : ∀ a, s9.getMem a = s4.getMem a := fun a => (hs9m a).trans ((hs8m a).trans ((hs7m a).trans ((hs6m a).trans (hs5m a))))
            exact ⟨(hms _).trans hs4_out.1, (hms _).trans hs4_out.2.1, (hms _).trans hs4_out.2.2.1, (hms _).trans hs4_out.2.2.2⟩
    · rw [if_neg hcm] at hs7pc hdec_eq
      refine ⟨s7, _, _, by dsimp only [sgChkZeroSym.res, sgChkTgtSym.res]; omega,
        (((hjal.trans hstC).trans hstZ).trans hstT).trans hstT2, hs7_env, hs7_buf,
        by dsimp only [ExecCost.add, sgChkZeroSym.res, sgChkTgtSym.res]; omega,
        by dsimp only [ExecCost.add, sgChkZeroSym.res, sgChkTgtSym.res, ORACLE_QUERY_RISCV_CYCLES]; rw [hblks]; omega,
        by dsimp only [ExecCost.add]; rw [hblks], rfl, by rw [hdec_eq]; exact hs7pc⟩
  · rw [if_neg hcond] at hs4res
    have hs5pc : s5.pc = 0x1298#64 := by
      rw [SymState.toState_pc]; dsimp only [sgChkZeroSym.res]
      rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval]; rw [hs4res]; rfl)]
      dsimp only [E.eval]; decide
    have hdec_none : decodeHMsgTarget targetFn ans = none := by unfold decodeHMsgTarget decodeHMsgCarry; rw [if_neg hcond]
    refine ⟨s5, _, _, by dsimp only [sgChkZeroSym.res]; omega, (hjal.trans hstC).trans hstZ, hs5_env, hs5_buf,
      by dsimp only [ExecCost.add, sgChkZeroSym.res]; omega,
      by dsimp only [ExecCost.add, sgChkZeroSym.res, ORACLE_QUERY_RISCV_CYCLES]; rw [hblks]; omega,
      by dsimp only [ExecCost.add]; rw [hblks], rfl, by rw [hdec_none]; exact hs5pc⟩

end ShrincsGolfCandidate.M167_2832.Machine.SgFastCheck
