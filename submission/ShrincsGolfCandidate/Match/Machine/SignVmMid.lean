import ShrincsGolfCandidate.Match.Machine.SignerDecoder
import ShrincsGolfCandidate.Match.Machine.SignVmSafe
namespace ShrincsGolfCandidate.S2769.Machine.SignVmMid
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.SignVmSafe
open ShrincsGolfCandidate.S2769.Machine.Dig (bv_ult_nat)
open ShrincsGolfCandidate.CodeW (roundL)
open ShrincsGolfCandidate.CodeW.Dig (pick shallow Pos.uLog Pos.sh Pos.U Good.owner)
open ShrincsGolfCandidate.CodeW.Dig.M (dw dw_lt hout_dw shr_nat shl_nat and_nat dg_fields dgF1 dgF3 dgV1 dgV1_lt dgV3 dgV3_lt dgRaw dgChoice leafRaw leafBit leaf_val digestRange ranksCode)
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000
section GateSafe
open ShrincsGolfCandidate.S2769.Machine.Mid.Gate
open ShrincsGolfCandidate.S2769.Machine.Mid (good joint allowed_iff item saved_position carry)
open ShrincsGolfCandidate.CodeW.Paired (allowed out readAll)
private def vckA := Mid.Gate.CODE_check_hmsg.take 8
private def vckD := (Mid.Gate.CODE_check_hmsg.drop 8).take 8
private def vckE := (Mid.Gate.CODE_check_hmsg.drop 16).take 17
private def vckF := (Mid.Gate.CODE_check_hmsg.drop 33).take 3
private def vckG := (Mid.Gate.CODE_check_hmsg.drop 36).take 3
private def vckH := (Mid.Gate.CODE_check_hmsg.drop 40).take 1
shrincs_block vckSymA := symRun {} vckA 0x1000#64 30
shrincs_block vckSymD := symRun {} vckD 0x1000#64 30
shrincs_block vckSymE := symRun {} vckE 0x1000#64 30
shrincs_block vckSymF := symRun {} vckF 0x1000#64 30
shrincs_block vckSymG := symRun {} vckG 0x1000#64 30
shrincs_block vckSymH := symRun {} vckH 0x1000#64 30
theorem ck_fail_safe {image : Image} {p : Word} (hc : CodeAt image p Mid.Gate.CODE_check_hmsg) (s t : MachineState)
    (hpc : t.pc = p + BitVec.ofNat 64 (4 * 40)) (hr : RegsPreserved leafClob s t)
    (hm : ∀ m, t.getMem m = s.getMem m) :
    ∃ u, SafeSteps image t 2 2 u ∧ Ret s u leafClob [] ∧ u.getReg .x10 = 0#64 := by
  obtain ⟨t1, s1, _, p1, _, _⟩ := safe_plain_block hc 40 1 rfl (by decide) vckSymH rfl rfl rfl t hpc
  replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 41) := p1.trans (bv_reloc_off p _ _ _ (by simp [vckSymH.res, E.eval]))
  have hsf := s1.trans (SafeSteps.of_ret hc 41 (by decide) t1 p1)
  obtain ⟨u, hst, hpost⟩ := ck_fail hc s t hpc hr hm
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem ck_good_safe {image : Image} {p : Word} (hc : CodeAt image p Mid.Gate.CODE_check_hmsg) (s t : MachineState)
    (hpc : t.pc = p + BitVec.ofNat 64 (4 * 16)) (hr : RegsPreserved leafClob s t)
    (hm : ∀ m, t.getMem m = s.getMem m) (a : BitVec 256) (G : Nat) (hG : G < 2 ^ 64)
    (hro : ConstAt s) (hout : HoutAt s a) (h5 : t.getReg .x5 = 0x1040#64) (h6 : t.getReg .x6 = 0xff2568#64)
    (h14 : t.getReg .x14 = BitVec.ofNat 64 (dgF1 a)) (h28 : t.getReg .x28 = BitVec.ofNat 64 G) :
    ∃ u k cyc, k ≤ 24 ∧ cyc ≤ 36 ∧ SafeSteps image t k cyc u ∧ Ret s u leafClob [] ∧
      u.getReg .x10 = 1#64 ∧ u.getReg .x11 = BitVec.ofNat 64 (G % Mid.Gate.HMSG_T) ∧
      u.getReg .x12 = BitVec.ofNat 64 (pick 312 (dgV3 a)) ∧
      u.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
  obtain ⟨c0, c2, c5, c6⟩ := id hro
  obtain ⟨f1, f2, f3, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := (hm _).trans (hout_dw hout 0 (by decide))
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := safe_read_block hc 16 17 rfl (by decide) vckSymE rfl rfl t hpc (by
    simp only [obligsSafe, vckSymE.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, h5, h6]; decide)
  replace r1 : RegsPreserved leafClob t t1 := r1 _ rfl
  have e11 : t1.getReg .x11 = BitVec.ofNat 64 (G % Mid.Gate.HMSG_T) := by
    rw [v1]; simp only [vckSymE.res, RegFile.get, E.eval, BinOp.eval, h6, h28, BitVec.reduceAdd]
    rw [hm, c6, rv64_remu_ofNat _ _ hG (by decide) (by decide)]
  have e13 : t1.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
    rw [v1]; simp only [vckSymE.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [w0, show (9#64 : Word).toNat % 64 = 9 from rfl, shr_nat 9 l0]
    refine (and_nat 9 (by decide) (by omega)).trans (congrArg _ ?_); omega
  have hV : dgV3 a = dgF1 a / 39 % 135 * 2 ^ 4 + dw a 0 / 2 ^ 25 % 2 ^ 4 := by unfold dgV3; omega
  have hV3 := dgV3_lt a
  have e28 : rv64_remu (rv64_divu (t.getReg .x14) 39#64) 135#64 <<< 4 + (t.getMem (t.getReg .x5) >>> 25 &&& 15#64) = BitVec.ofNat 64 (dgV3 a) := by
    rw [h14, h5, w0, shr_nat 25 l0, rv64_divu_ofNat _ 39 (by omega) (by decide) (by decide),
      rv64_remu_ofNat _ 135 (by omega) (by decide) (by decide), shl_nat 4 (by decide) (by omega)]
    rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, and_nat 4 (by decide) (by omega), bv_ofNat_add, hV]
  have f28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV3 a) := (v1 _).trans e28
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV3 a < 1560 then 36 else 33) := by
    have e : (rv64_remu (rv64_divu (t.getReg .x14) 39#64) 135#64 <<< 4 + (t.getMem (t.getReg .x5) >>> 25 &&& 15#64)).ult 1560#64 = decide (dgV3 a < 1560) := by
      rw [e28]; exact bv_ult_nat (by omega) (by decide)
    rw [p1]
    simp only [vckSymE.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.reduceToNat, Nat.reduceMod, e, decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  have hm1 : ∀ m, t1.getMem m = s.getMem m := fun m => (m1 m).trans (hm m)
  have r01 : RegsPreserved leafClob s t1 := hr.trans r1 (fun _ h => h) (fun _ h => h)
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, A, B, e7, e12, e28', hB0, hB, hval⟩ :
      ∃ t2 n2, n2 ≤ 3 ∧ SafeSteps image t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 36) ∧
      RegsPreserved [.x7, .x12, .x28] t1 t2 ∧ (∀ m, t2.getMem m = t1.getMem m) ∧
      ∃ A B, t2.getReg .x7 = BitVec.ofNat 64 B ∧ t2.getReg .x12 = BitVec.ofNat 64 A ∧
        t2.getReg .x28 = BitVec.ofNat 64 (dgV3 a - if dgV3 a < 1560 then 0 else 1560) ∧
        0 < B ∧ B < 7 ∧ pick 312 (dgV3 a) = A + (dgV3 a - if dgV3 a < 1560 then 0 else 1560) / B := by
    have hpk : pick 312 (dgV3 a) = if dgV3 a < 1560 then dgV3 a / 5 else 312 + (dgV3 a - 1560) / 6 := rfl
    rw [hpk]
    by_cases h : dgV3 a < 1560
    · rw [if_pos h] at p1'; simp only [if_pos h]
      exact ⟨t1, 0, by omega, SafeSteps.refl _, p1', fun _ _ => rfl, fun _ => rfl, 0, 5, v1 _, v1 _, f28, by decide, by decide, by omega⟩
    · rw [if_neg h] at p1'; simp only [if_neg h]
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := safe_plain_block hc 33 3 rfl (by decide) vckSymF rfl rfl rfl t1 p1'
      refine ⟨t2, 3, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [vckSymF.res, E.eval])), r2 _ rfl, m2, 312, 6, v2 _, v2 _, ?_, by decide, by decide, rfl⟩
      have e29 : t1.getReg .x29 = BitVec.ofNat 64 1560 := v1 _
      rw [v2]; simp only [vckSymF.res, RegFile.get, E.eval, BinOp.eval]
      rw [f28, e29, bv_ofNat_sub (by omega) (by omega)]
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := safe_plain_block hc 36 3 rfl (by decide) vckSymG rfl rfl rfl t2 p2
  replace r3 : RegsPreserved [.x10, .x12, .x28] t2 t3 := r3 _ rfl
  replace p3 : t3.pc = p + BitVec.ofNat 64 (4 * 39) := p3.trans (bv_reloc_off p _ _ _ (by simp [vckSymG.res, E.eval]))
  have r03 : RegsPreserved leafClob s t3 := (r01.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
  refine ⟨_, _, _, ?_, ?_, ((s1.trans s2).trans s3).trans (SafeSteps.of_ret hc 39 (by decide) t3 p3),
    ⟨?_, fun r h => MachineState.getReg_setPC.trans (r03 r h), fun m _ => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [vckSymE.res, vckSymG.res]; omega
  · simp only [vckSymE.res, vckSymG.res]; omega
  · change t3.getReg .x1 &&& ~~~1#64 = _; rw [r03 _ (by decide)]
  · exact (m3 m).trans ((m2 m).trans (hm1 m))
  · exact MachineState.getReg_setPC.trans (v3 _)
  · rw [MachineState.getReg_setPC, r3 _ (by decide), r2 _ (by decide), e11]
  · rw [MachineState.getReg_setPC, v3, hval]; simp only [vckSymG.res, RegFile.get, E.eval, BinOp.eval]
    rw [e7, e12, e28', rv64_divu_ofNat _ _ (by omega) hB0 (by omega), bv_ofNat_add]
  · rw [MachineState.getReg_setPC, r3 _ (by decide), r2 _ (by decide), e13]
theorem checkHmsg_run_safe {image : Image} {p : Word} (hc : CodeAt image p Mid.Gate.CODE_check_hmsg) (s : MachineState)
    (hpc : s.pc = p) (a : BitVec 256) (hro : ConstAt s) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 42 ∧ cyc ≤ 58 ∧ SafeSteps image s k cyc t ∧ Ret s t leafClob [] ∧
      match CodeW.Paired.decode a with
      | none => t.getReg .x10 = 0#64
      | some (pos, _, tag) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 tag.val ∧
          t.getReg .x12 = BitVec.ofNat 64 pos.lf3.val ∧ t.getReg .x13 = BitVec.ofNat 64 pos.lf2.val := by
  obtain ⟨c0, c2, c5, c6⟩ := id hro
  obtain ⟨f1, f2, f3, -⟩ := dg_fields a
  have l1 := dw_lt a 1
  have l3 := dw_lt a 3
  have hbad : ∀ t k cyc, k ≤ 16 → cyc ≤ 34 → SafeSteps image s k cyc t → t.pc = p + BitVec.ofNat 64 (4 * 40) →
      RegsPreserved leafClob s t → (∀ m, t.getMem m = s.getMem m) → ¬ good a →
      ∃ t k cyc, k ≤ 42 ∧ cyc ≤ 58 ∧ SafeSteps image s k cyc t ∧ Ret s t leafClob [] ∧
        match CodeW.Paired.decode a with
        | none => t.getReg .x10 = 0#64
        | some (pos, _, tag) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 tag.val ∧
            t.getReg .x12 = BitVec.ofNat 64 pos.lf3.val ∧ t.getReg .x13 = BitVec.ofNat 64 pos.lf2.val := by
    intro t k cyc hk hcyc st pt rt mt hno
    obtain ⟨u, su, ru, vu⟩ := ck_fail_safe hc s t pt rt mt
    refine ⟨u, _, _, by omega, by omega, st.trans su, ru, ?_⟩
    rw [CodeW.Paired.decode, dif_neg fun h => hno ((allowed_iff a).1 h)]; exact vu
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := safe_read_block hc 0 8 rfl (by decide) vckSymA rfl rfl s
    (hpc.trans (BitVec.add_zero p).symm) (by simp [obligsSafe, vckSymA.res, obligAllSafe])
  replace r1 : RegsPreserved leafClob s t1 := r1 _ rfl
  have e14 : t1.getReg .x14 = BitVec.ofNat 64 (dgF1 a) := by
    rw [v1, f1, ← shr_nat 26 l1, ← hout_dw hout 1 (by decide)]; rfl
  have g5 : t1.getReg .x5 = 0x1040#64 := v1 _
  have g6 : t1.getReg .x6 = 0xff2568#64 := v1 _
  have g7 : t1.getReg .x7 = BitVec.ofNat 64 (Mid.Gate.HMSG_Q1 * Mid.Gate.HMSG_BASE) := (v1 _).trans c0
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgF1 a < Mid.Gate.HMSG_Q1 * Mid.Gate.HMSG_BASE then 8 else 40) := by
    have e : (t1.getReg .x14).ult (t1.getReg .x7) = decide (dgF1 a < Mid.Gate.HMSG_Q1 * Mid.Gate.HMSG_BASE) := by
      rw [e14, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (!(t1.getReg .x14).ult (t1.getReg .x7)) = true then 0x10a0#64 else 0x1020#64) +
        (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]
    by_cases h : dgF1 a < Mid.Gate.HMSG_Q1 * Mid.Gate.HMSG_BASE
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  by_cases h1 : dgF1 a < Mid.Gate.HMSG_Q1 * Mid.Gate.HMSG_BASE
  swap
  · rw [if_neg h1] at p1'
    exact hbad t1 _ _ (by decide) (by decide) s1 p1' r1 m1 fun h => h1 h.1
  rw [if_pos h1] at p1'
  obtain ⟨t4, s4, v4, p4, r4, m4⟩ := safe_read_block hc 8 8 rfl (by decide) vckSymD rfl rfl t1 p1' (by
    simp only [obligsSafe, vckSymD.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, g5, g6]; decide)
  replace r4 : RegsPreserved [.x7, .x16, .x28, .x29] t1 t4 := r4 _ rfl
  have hG : joint a < 2 ^ 64 := by unfold joint; omega
  have d3 : s.getMem 0x1058#64 = BitVec.ofNat 64 (dgF3 a) := by
    rw [f3, pow_zero, Nat.div_one]; exact hout_dw hout 3 (by decide)
  have e28 : t4.getReg .x28 = BitVec.ofNat 64 (joint a) := by
    rw [v4]; simp only [vckSymD.res, RegFile.get, E.eval, BinOp.eval, g5, g6, BitVec.reduceAdd, m1, c2, e14, d3,
      BitVec.reduceToNat, Nat.reduceMod]
    rw [rv64_divu_ofNat _ Mid.Gate.HMSG_BASE (by omega) (by decide) (by decide),
      shl_nat 16 (by decide) (by unfold Mid.Gate.HMSG_BASE; omega), shr_nat 48 (by omega), bv_ofNat_add]; rfl
  have g7 : t4.getReg .x7 = BitVec.ofNat 64 (Mid.Gate.HMSG_K * Mid.Gate.HMSG_T) := by
    rw [v4, ← c5, ← m1]; simp only [vckSymD.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p4' : t4.pc = p + BitVec.ofNat 64 (4 * if joint a < Mid.Gate.HMSG_K * Mid.Gate.HMSG_T then 16 else 40) := by
    have e : (t4.getReg .x28).ult (t4.getReg .x7) = decide (joint a < Mid.Gate.HMSG_K * Mid.Gate.HMSG_T) := by
      rw [e28, g7]; exact bv_ult_nat hG (by decide)
    have e' : t4.pc = (if (!(t4.getReg .x28).ult (t4.getReg .x7)) = true then 0x1080#64 else 0x1020#64) +
        (p + BitVec.ofNat 64 (4 * 8) - 0x1000#64) := by rw [p4, v4, v4]; rfl
    rw [e', e]
    by_cases h : joint a < Mid.Gate.HMSG_K * Mid.Gate.HMSG_T
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r04 : RegsPreserved leafClob s t4 := r1.trans r4 (fun _ h => h) (by decide)
  have m04 : ∀ m, t4.getMem m = s.getMem m := fun m => (m4 m).trans (m1 m)
  have s04 := s1.trans s4
  by_cases h4 : joint a < Mid.Gate.HMSG_K * Mid.Gate.HMSG_T
  swap
  · rw [if_neg h4] at p4'
    exact hbad t4 _ _ (by decide) (by decide) s04 p4' r04 m04 fun h => h4 h.2
  rw [if_pos h4] at p4'
  obtain ⟨u, k, cyc, hk, hcyc, su, ru, e10, e11, e12, e13⟩ := ck_good_safe hc s t4 p4' r04 m04 a (joint a) hG hro hout
    ((r4 _ (by decide)).trans g5) ((r4 _ (by decide)).trans g6) ((r4 _ (by decide)).trans e14) e28
  refine ⟨u, _, _, ?_, ?_, s04.trans su, ru, ?_⟩
  · simp only [vckSymA.res, vckSymD.res]; omega
  · simp only [vckSymA.res, vckSymD.res]; omega
  · have hh := (allowed_iff a).2 ⟨h1, h4⟩
    rw [CodeW.Paired.decode, dif_pos hh]
    change _ ∧ _ = BitVec.ofNat 64 (out (readAll a hh)).2.2.val ∧
      _ = BitVec.ofNat 64 (item a hh).pos.lf3.val ∧ _ = BitVec.ofNat 64 (item a hh).pos.lf2.val
    rw [carry, saved_position]
    exact ⟨e10, e11, e12, e13⟩
end GateSafe
section UnpackSafe
open ShrincsGolfCandidate.S2769.Machine.Mid.Unpack
open ShrincsGolfCandidate.S2769.Machine.Mid (evenRow oddRow)
private def vupSetup := code.take 7
private def vupStep := (code.drop 7).take 14
shrincs_block vupSetupSym := symRun {} vupSetup 0x1000#64 7
shrincs_block vupStepSym := symRun {} vupStep 0x1000#64 14
theorem unpack_single_safe {image : Image} {p : Word} (hc : CodeAt image p code)
    (A Y Z B : Nat) (hA8 : A % 8 = 0) (hA : A < 0x1570)
    (hy : Y < 2^64) (hz : Z < 2^64) (hb : B < 2^64)
    (s : MachineState) (hpc : s.pc = p + W (4*7))
    (h16 : s.getReg .x16 = W A) (h30 : s.getReg .x30 = 0x1570#64)
    (h31 : s.getReg .x31 = 256#64) (h28 : s.getReg .x28 = W B)
    (h6 : s.getReg .x6 = W Y) (h7 : s.getReg .x7 = W Z) :
    ∃ t, SafeSteps image s 14 14 t ∧ t.pc = p + W (4 * if A+16 < 0x1570 then 7 else 21) ∧
      RegsPreserved writes s t ∧ t.getReg .x16 = W (A+16) ∧
      t.getReg .x6 = W (Y/256) ∧ t.getReg .x7 = W (Z/256) ∧ t.getReg .x28 = W (B/2) ∧
      t.getMem (W A) = W (evenRow Y B) ∧ t.getMem (W (A+8)) = W (oddRow Z B) ∧
      ∀ m, m ≠ W A → m ≠ W (A+8) → t.getMem m = s.getMem m := by
  have hsf := symRun_safe_reloc vupStepSym rfl (CodeAt.sub hc 7 14 (by decide)) s hpc (by
    simp only [obligsSafe, vupStepSym.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, h16, BitVec.add_zero]
    rw [show W A + 8#64 = W (A + 8) from bv_ofNat_add _ 8]
    exact ⟨safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)),
      safeAccessValid_of_align8 hA8 (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega))⟩)
  obtain ⟨t, hst, hpost⟩ := single hc A Y Z B hA8 hA hy hz hb s hpc h16 h30 h31 h28 h6 h7
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem unpack_scan_safe {image : Image} {p : Word} (hc : CodeAt image p code) :
    ∀ n A Y Z B, A+16*(n+1) = 0x1570 → A%8 = 0 → Y < 2^64 → Z < 2^64 → B < 2^64 →
    ∀ s : MachineState, s.pc = p + W (4*7) → s.getReg .x16 = W A →
      s.getReg .x30 = 0x1570#64 → s.getReg .x31 = 256#64 →
      s.getReg .x28 = W B → s.getReg .x6 = W Y → s.getReg .x7 = W Z →
    ∃ t, SafeSteps image s (14*(n+1)) (14*(n+1)) t ∧ t.pc = p + W (4*21) ∧
      RegsPreserved writes s t ∧ Pairs t A Y Z B n ∧ MemEqOutside [(A,0x1570)] s t := by
  have hsteps : ∀ n A Y Z B, A+16*(n+1) = 0x1570 → A%8 = 0 → Y < 2^64 → Z < 2^64 → B < 2^64 →
      ∀ s : MachineState, s.pc = p + W (4*7) → s.getReg .x16 = W A →
        s.getReg .x30 = 0x1570#64 → s.getReg .x31 = 256#64 →
        s.getReg .x28 = W B → s.getReg .x6 = W Y → s.getReg .x7 = W Z →
      ∃ t, SafeSteps image s (14*(n+1)) (14*(n+1)) t := by
    intro n; induction n with
    | zero =>
      intro A Y Z B hA h8 hy hz hb s pc a q c b y z
      obtain ⟨t, st, _⟩ := unpack_single_safe hc A Y Z B h8 (by omega) hy hz hb s pc a q c b y z
      exact ⟨t, st⟩
    | succ n ih =>
      intro A Y Z B hA h8 hy hz hb s pc a q c b y z
      obtain ⟨t, st, pt, rt, ta, ty, tz, tb, _⟩ := unpack_single_safe hc A Y Z B h8 (by omega) hy hz hb s pc a q c b y z
      rw [if_pos (by omega)] at pt
      obtain ⟨u, su⟩ := ih (A+16) (Y/256) (Z/256) (B/2) (by omega) (by omega) (by omega) (by omega) (by omega)
        t pt ta ((rt _ (by decide)).trans q) ((rt _ (by decide)).trans c) tb ty tz
      exact ⟨u, (st.trans su).of_eq (by omega) (by omega)⟩
  intro n A Y Z B hA h8 hy hz hb s pc a q c b y z
  obtain ⟨t1, hsf⟩ := hsteps n A Y Z B hA h8 hy hz hb s pc a q c b y z
  obtain ⟨t2, hst, hpost⟩ := scan hc n A Y Z B hA h8 hy hz hb s pc a q c b y z
  exact ⟨t1, hsf, Steps.det hsf.toSteps hst ▸ hpost⟩
theorem unpack_call_safe {image : Image} {pc : Word} (hl : Link image pc)
    (s : MachineState) (hp : s.pc = pc) (a : BitVec 256) (hout : HoutAt s a)
    (h5 : s.getReg .x5 = 0x1040#64) (h16 : s.getReg .x16 = 0x1470#64) :
    ∃ t, SafeSteps image s 93 93 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved leafClob s t ∧
      Pairs t 0x1510 (dw a 2/2^9) (dw a 3) (dw a 2/2^9/2^48) 5 ∧
      MemEqOutside [(0x1510,0x1570)] s t := by
  obtain ⟨w, off, site, dec, hc⟩ := hl
  have hf := (CodeAt.fetch_at site 0 w rfl s (by simpa using hp)).trans dec
  have first := SafeSteps.of_j hf
  let p := pc + signExtend21 off
  let u := s.setPC p
  have hp_eq : s.pc + signExtend21 off = p := by rw [hp]
  rw [hp_eq] at first
  have g5 : u.getReg .x5 = 0x1040#64 := h5
  have g16 : u.getReg .x16 = 0x1470#64 := h16
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  obtain ⟨v, st, vv, pv, _, _⟩ := safe_read_block hc 0 7 rfl (by decide) vupSetupSym rfl rfl u
    (BitVec.add_zero p).symm (by simp only [obligsSafe, vupSetupSym.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, g5]; decide)
  have e6 : v.getReg .x6 = W (dw a 2/2^9) := by
    have e : v.getReg .x6 = u.getMem (u.getReg .x5 + 16#64) >>> 9 := vv _
    rw [e, g5, show u.getMem (0x1040#64 + 16#64) = _ from hout_dw hout 2 (by decide), shr_nat 9 l2]
  have e7 : v.getReg .x7 = W (dw a 3) := by
    have e : v.getReg .x7 = u.getMem (u.getReg .x5 + 24#64) := vv _
    rw [e, g5]; exact hout_dw hout 3 (by decide)
  have e28 : v.getReg .x28 = W (dw a 2/2^9/2^48) := by
    have e : v.getReg .x28 = v.getReg .x6 >>> 48 := by rw [vv, vv]; rfl
    rw [e, e6, shr_nat 48 (by omega)]
  have e16 : v.getReg .x16 = 0x1510#64 := by have e : v.getReg .x16 = u.getReg .x16 + 160#64 := vv _; rw [e, g16]; rfl
  have e30 : v.getReg .x30 = 0x1570#64 := by rw [vv]; simp only [vupSetupSym.res, RegFile.get, E.eval, BinOp.eval, g16]; decide
  have e31 : v.getReg .x31 = 256#64 := vv _
  obtain ⟨t, run, pt, _⟩ := unpack_scan_safe hc 5 0x1510 (dw a 2/2^9) (dw a 3) (dw a 2/2^9/2^48)
    rfl rfl (by omega) l3 (by omega) v
    (pv.trans (bv_reloc_off _ _ _ _ (by simp [vupSetupSym.res, E.eval]))) e16 e30 e31 e28 e6 e7
  have hsf := ((first.trans st).trans run).trans (SafeSteps.of_ret hc 21 (by decide) t pt)
  obtain ⟨t2, hst, hpost⟩ := call ⟨w, off, site, dec, hc⟩ s hp a hout h5 h16
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
end UnpackSafe
section DecoderSafe
open ShrincsGolfCandidate.CodeW.Dig.M.Linked
open ShrincsGolfCandidate.S2769.Machine.Mid (item saved_position edge_ranks paired_ranks DigMem index)
open ShrincsGolfCandidate.CodeW.Paired (allowed)
open ShrincsGolfCandidate.CodeW.Dig.M.PairedPick (saved_of)
private abbrev decCode := ShrincsGolfCandidate.CodeW.Dig.M.Linked.CODE_decode_hmsg_fields
private abbrev dgPosM := ShrincsGolfCandidate.CodeW.Dig.M.dgPos
private abbrev LeafInvM := ShrincsGolfCandidate.CodeW.Dig.M.Linked.LeafInv
private def vdhA := decCode.take 17
private def vdhA2 := (decCode.drop 17).take 3
private def vdhA3 := (decCode.drop 20).take 2
private def vdhB := (decCode.drop 22).take 28
private def vdhC := (decCode.drop 50).take 1
private def vdhD := (decCode.drop 58).take 3
private def vdl4 := (decCode.drop 61).take 9
private def vdl3 := (decCode.drop 70).take 9
private def vdfA := (decCode.drop 79).take 3
private def vrk0 := ranksCode.take 7
shrincs_block vdhSymA := symRun {} vdhA 0x1000#64 50
shrincs_block vdhSymA2 := symRun {} vdhA2 0x1000#64 50
shrincs_block vdhSymA3 := symRun {} vdhA3 0x1000#64 50
shrincs_block vdhSymB := symRun {} vdhB 0x1000#64 50
shrincs_block vdhSymC := symRun {} vdhC 0x1000#64 50
shrincs_block vdhSymD := symRun {} vdhD 0x1000#64 3
shrincs_block vfinSym := symRun {} finishCode 0x1000#64 7
shrincs_block vdlSym4 := symRun {} vdl4 0x1000#64 50
shrincs_block vdlSym3 := symRun {} vdl3 0x1000#64 50
shrincs_block vdfJump := symRun {} vdfA 0x1000#64 3
shrincs_block vdfLast := symRun {} vrk0 0x1000#64 7
theorem dh_lf1_safe {image : Image} {p : Word} (hc : CodeAt image p decCode) (s : MachineState)
    (hpc : s.pc = p) (a : BitVec 256) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 22 ∧ cyc ≤ 28 ∧ SafeSteps image s k cyc t ∧ t.pc = p + BitVec.ofNat 64 (4 * 22) ∧
      RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28, .x29, .x31] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ t.getReg .x5 = 0x1040#64 ∧ t.getReg .x31 = 0x10e0#64 ∧
      t.getReg .x14 = BitVec.ofNat 64 (dw a 0) ∧ t.getReg .x15 = BitVec.ofNat 64 (dw a 1) ∧
      t.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a)) := by
  obtain ⟨f1, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := hout_dw hout 0 (by decide)
  have w1 := hout_dw hout 1 (by decide)
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := safe_read_block hc 0 17 rfl (by decide) vdhSymA rfl rfl s
    (hpc.trans (BitVec.add_zero p).symm) (by simp [obligsSafe, vdhSymA.res, obligAllSafe])
  replace r1 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28, .x29, .x31] s t1 := r1 _ rfl
  have hV : dgV1 a = dgF1 a % 39 * 2 ^ 7 + dw a 0 / 2 ^ 18 % 2 ^ 7 := by unfold dgV1; omega
  have hV1 := dgV1_lt a
  have e28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV1 a) := by
    have e : t1.getReg .x28 = rv64_remu (s.getMem 0x1048#64 >>> 26) 39#64 <<< 7 + (s.getMem 0x1040#64 >>> 18 &&& 127#64) := v1 _
    rw [e, show s.getMem 0x1048#64 = _ from w1, show s.getMem 0x1040#64 = _ from w0, shr_nat 26 l1, ← f1,
      shr_nat 18 l0, rv64_remu_ofNat _ 39 (by omega) (by decide) (by decide), shl_nat 7 (by decide) (by omega),
      show (127#64 : Word) = BitVec.ofNat 64 (2 ^ 7 - 1) from rfl, and_nat 7 (by decide) (by omega), bv_ofNat_add, hV]
  have e29 : t1.getReg .x29 = 4800#64 := v1 _
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV1 a < 4800 then 20 else 17) := by
    have e : (t1.getReg .x28).ult (t1.getReg .x29) = decide (dgV1 a < 4800) := by
      rw [e28, e29]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (t1.getReg .x28).ult (t1.getReg .x29) = true then 0x1050#64 else 0x1044#64) +
        (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]; simp only [decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, A, B, e7, e16, e28', hB0, hB, hval⟩ :
      ∃ t2 n2, n2 ≤ 3 ∧ SafeSteps image t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 20) ∧
      RegsPreserved [.x7, .x16, .x28] t1 t2 ∧ (∀ m, t2.getMem m = t1.getMem m) ∧
      ∃ A B, t2.getReg .x7 = BitVec.ofNat 64 B ∧ t2.getReg .x16 = BitVec.ofNat 64 A ∧
        t2.getReg .x28 = BitVec.ofNat 64 (dgV1 a - if dgV1 a < 4800 then 0 else 4800) ∧
        0 < B ∧ B < 7 ∧ pick 960 (dgV1 a) = A + (dgV1 a - if dgV1 a < 4800 then 0 else 4800) / B := by
    have hpk : pick 960 (dgV1 a) = if dgV1 a < 4800 then dgV1 a / 5 else 960 + (dgV1 a - 4800) / 6 := rfl
    rw [hpk]
    by_cases h : dgV1 a < 4800
    · rw [if_pos h] at p1'; simp only [if_pos h]
      exact ⟨t1, 0, by omega, SafeSteps.refl _, p1', fun _ _ => rfl, fun _ => rfl, 0, 5, v1 _, v1 _, e28, by decide, by decide, by omega⟩
    · rw [if_neg h] at p1'; simp only [if_neg h]
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := safe_plain_block hc 17 3 rfl (by decide) vdhSymA2 rfl rfl rfl t1 p1'
      refine ⟨t2, 3, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [vdhSymA2.res, E.eval])), r2 _ rfl, m2, 960, 6, v2 _, v2 _, ?_, by decide, by decide, rfl⟩
      have e : t2.getReg .x28 = t1.getReg .x28 - t1.getReg .x29 := v2 _
      rw [e, e28, e29]; exact bv_ofNat_sub (by omega) (by omega)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := safe_plain_block hc 20 2 rfl (by decide) vdhSymA3 rfl rfl rfl t2 p2
  replace r3 : RegsPreserved [.x16, .x28] t2 t3 := r3 _ rfl
  refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, p3.trans (bv_reloc_off p _ _ _ (by simp [vdhSymA3.res, E.eval])),
    (r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide),
    fun m => (m3 m).trans ((m2 m).trans (m1 m)), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [vdhSymA.res, vdhSymA3.res]; omega
  · simp only [vdhSymA.res, vdhSymA3.res]; omega
  · rw [r3 _ (by decide), r2 _ (by decide)]; exact v1 _
  · rw [r3 _ (by decide), r2 _ (by decide)]; exact v1 _
  · rw [r3 _ (by decide), r2 _ (by decide)]; exact (v1 _).trans w0
  · rw [r3 _ (by decide), r2 _ (by decide)]; exact (v1 _).trans w1
  · have e : t3.getReg .x16 = t2.getReg .x16 + rv64_divu (t2.getReg .x28) (t2.getReg .x7) := v3 _
    rw [e, e7, e16, e28', rv64_divu_ofNat _ _ (by omega) hB0 (by omega), bv_ofNat_add, hval]
theorem dh_store_safe {image : Image} {p : Word} (hc : CodeAt image p decCode) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * 22)) (a : BitVec 256)
    (h31 : s.getReg .x31 = 0x10e0#64) (h14 : s.getReg .x14 = BitVec.ofNat 64 (dw a 0))
    (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 1)) (h16 : s.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a)))
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (dgPosM a).lf2.val) (h12 : s.getReg .x12 = BitVec.ofNat 64 (dgPosM a).lf3.val) :
    ∃ t, SafeSteps image s 28 28 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 50) ∧ RegsPreserved [.x6, .x7, .x28, .x29] s t ∧
      MemEqOutside [(0x10e0, 0x1120)] s t ∧ HeadAt t (dgPosM a) (dw a 0 / 2 ^ 29 % 2 ^ (dgPosM a).uLog) ∧
      t.getReg .x6 = BitVec.ofNat 64 (leafRaw a / 2 ^ 35) ∧
      t.getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 29 % 2 ^ (dgPosM a).uLog) := by
  have hsf := symRun_safe_reloc vdhSymB rfl (CodeAt.sub hc 22 28 (by decide)) s hpc (by
    simp only [obligsSafe, vdhSymB.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, h31]; decide)
  obtain ⟨t, hst, hpost⟩ := dh_store hc s hpc a h31 h14 h15 h16 h13 h12
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem finish_digest_safe {image : Image} {p : Word} (hc : CodeAt image p decCode)
    (hf : CodeAt image (p + 0x2268#64) finishCode) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * 50)) (a : BitVec 256)
    (h5 : s.getReg .x5 = 0x1040#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 1))
    (hw : s.getMem 0x1050#64 = BitVec.ofNat 64 (dw a 2)) :
    ∃ t, SafeSteps image s 11 11 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 61) ∧
      RegsPreserved [.x16, .x17, .x29, .x30] s t ∧ MemEqOutside [(0x1500, 0x1510)] s t ∧
      t.getMem 0x1500#64 = BitVec.ofNat 64 (dw a 1 / 2^17 % 512) ∧
      t.getMem 0x1508#64 = BitVec.ofNat 64 (dw a 2 % 512) ∧
      t.getReg .x16 = 0x1400#64 ∧ t.getReg .x17 = 0x1470#64 ∧ t.getReg .x30 = 0x1410#64 := by
  obtain ⟨x, sx, _, px, rx, _⟩ := safe_plain_block hc 50 1 rfl (by decide) vdhSymC rfl rfl rfl s hpc
  replace rx : RegsPreserved [] s x := rx _ rfl
  have hp : x.pc = p + 0x2268#64 := px.trans (bv_reloc_off p _ _ _ (by simp [vdhSymC.res, E.eval]))
  have g5 := (rx .x5 (by decide)).trans h5
  have sy := symRun_safe_reloc vfinSym rfl hf x hp (by
    simp only [obligsSafe, vfinSym.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, g5]; decide)
  generalize hq : vfinSym.res.pc.eval x + (p + 0x2268#64 - 0x1000#64) = q at *
  have py : (vfinSym.res.st.toState x q).pc = p + BitVec.ofNat 64 (4 * 58) :=
    hq.symm.trans (bv_reloc_off p _ _ _ (by simp [vfinSym.res, E.eval]))
  obtain ⟨_, st, _, _, _, _⟩ := safe_plain_block hc 58 3 rfl (by decide) vdhSymD rfl rfl rfl _ py
  have hsf := (sx.trans sy).trans st
  obtain ⟨t, hst, hpost⟩ := finish_digest hc hf s hpc a h5 h15 hw
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem leaf_turn4_safe {image : Image} {p : Word} (hc : CodeAt image p decCode)
    (r T o : Nat) (hr : r < 2) (hT : T < 2 ^ 64) (ho : o < 512)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 61))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r)) (hB : s.getReg .x30 = BitVec.ofNat 64 (0x1400 + 8 * 2))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 T) (h28 : s.getReg .x28 = BitVec.ofNat 64 o) :
    ∃ t, SafeSteps image s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if r + 1 < 2 then 61 else 70) ∧
      RegsPreserved [.x6, .x16, .x28, .x29] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ 4) ∧
      t.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ 4 + T % 2 ^ 4) % 512) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ 4) ∧
      t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
  have hsf := symRun_safe_reloc vdlSym4 rfl (CodeAt.sub hc 61 9 (by decide)) s hpc (by
    simp only [obligsSafe, vdlSym4.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, h16, BitVec.add_zero]
    rw [show BitVec.ofNat 64 (0x1400 + 8 * r) + 128#64 = BitVec.ofNat 64 (0x1480 + 8 * r) from
      (bv_ofNat_add _ 128).trans (congrArg _ (by omega))]
    exact ⟨safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)),
      safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega))⟩)
  obtain ⟨t, hst, hpost⟩ := leaf_turn4 hc r T o hr hT ho s hpc h16 hB h6 h28
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem leaf_turn3_safe {image : Image} {p : Word} (hc : CodeAt image p decCode)
    (r T o : Nat) (hr : r < 14) (hT : T < 2 ^ 64) (ho : o < 512)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 70))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r)) (hB : s.getReg .x17 = BitVec.ofNat 64 (0x1400 + 8 * 14))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 T) (h28 : s.getReg .x28 = BitVec.ofNat 64 o) :
    ∃ t, SafeSteps image s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if r + 1 < 14 then 70 else 79) ∧
      RegsPreserved [.x6, .x16, .x28, .x29] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧ t.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ 3) ∧
      t.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ 3 + T % 2 ^ 3) % 512) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ 3) ∧
      t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
  have hsf := symRun_safe_reloc vdlSym3 rfl (CodeAt.sub hc 70 9 (by decide)) s hpc (by
    simp only [obligsSafe, vdlSym3.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, h16, BitVec.add_zero]
    rw [show BitVec.ofNat 64 (0x1400 + 8 * r) + 128#64 = BitVec.ofNat 64 (0x1480 + 8 * r) from
      (bv_ofNat_add _ 128).trans (congrArg _ (by omega))]
    exact ⟨safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega)),
      safeAccessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega) (Or.inl (by unfold VM_LO; omega))⟩)
  obtain ⟨t, hst, hpost⟩ := leaf_turn3 hc r T o hr hT ho s hpc h16 hB h6 h28
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem leaf_loop_safe {image : Image} {p : Word} (hc : CodeAt image p decCode)
    (X : Nat) (hX : X < 2 ^ 81) (O : Nat → Nat) (hO : ∀ r, O r < 512)
    (hOs : ∀ r < 14, O (r + 1) = (O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512) :
    ∀ n r, r + n = 14 → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * leafPc r) → LeafInvM s X O r →
    ∃ t, SafeSteps image s (9 * n) (9 * n) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 79) ∧
      RegsPreserved [.x6, .x16, .x28, .x29] s t ∧ LeafInvM t X O 14 ∧ MemEqOutside [(0x1400, 0x1500)] s t := by
  have hstep_safe : ∀ r < 14, ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * leafPc r) → LeafInvM s X O r →
      ∃ t, SafeSteps image s 9 9 t ∧ t.pc = p + BitVec.ofNat 64 (4 * leafPc (r + 1)) ∧
        RegsPreserved [.x6, .x16, .x28, .x29] s t ∧ LeafInvM t X O (r + 1) ∧ MemEqOutside [(0x1400, 0x1500)] s t := by
    intro r hr s hpc hi
    have hT : X / 2 ^ leafBit r < 2 ^ 64 := by
      have : 35 ≤ leafBit r := by interval_cases r <;> decide
      have : 2 ^ 35 ≤ 2 ^ leafBit r := Nat.pow_le_pow_right (by decide) this
      have := Nat.div_le_div_left this (by decide : 0 < 2 ^ 35) (a := X); omega
    obtain ⟨t2, hst, hpost⟩ := leaf_step hc X hX O hO hOs r hr s hpc hi
    by_cases h2 : r < 2
    · have hp : s.pc = p + BitVec.ofNat 64 (4 * 61) := by simpa [leafPc, h2] using hpc
      obtain ⟨t1, hsf, _⟩ := leaf_turn4_safe hc r (X / 2 ^ leafBit r) (O r) h2 hT (hO r) s hp hi.x16 (hi.x30 h2) hi.x6 hi.x28
      exact ⟨t1, hsf, Steps.det hsf.toSteps hst ▸ hpost⟩
    · have hp : s.pc = p + BitVec.ofNat 64 (4 * 70) := by simpa [leafPc, h2, hr] using hpc
      obtain ⟨t1, hsf, _⟩ := leaf_turn3_safe hc r (X / 2 ^ leafBit r) (O r) hr hT (hO r) s hp hi.x16 hi.x17 hi.x6 hi.x28
      exact ⟨t1, hsf, Steps.det hsf.toSteps hst ▸ hpost⟩
  have hsteps : ∀ n r, r + n = 14 → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * leafPc r) → LeafInvM s X O r →
      ∃ t, SafeSteps image s (9 * n) (9 * n) t := by
    intro n; induction n with
    | zero => intro r _ s _ _; exact ⟨s, SafeSteps.refl _⟩
    | succ n ih =>
      intro r hr s hpc hi
      obtain ⟨t, st, pt, _, it, _⟩ := hstep_safe r (by omega) s hpc hi
      obtain ⟨u, su⟩ := ih (r + 1) (by omega) t pt it
      exact ⟨u, (st.trans su).of_eq (by omega) (by omega)⟩
  intro n r hr s hpc hi
  obtain ⟨t1, hsf⟩ := hsteps n r hr s hpc hi
  obtain ⟨t2, hst, hpost⟩ := leaf_loop hc X hX O hO hOs n r hr s hpc hi
  exact ⟨t1, hsf, Steps.det hsf.toSteps hst ▸ hpost⟩
theorem df_mid_safe {image : Image} {p : Word} (hc : CodeAt image p decCode)
    (hr : CodeAt image (p + 0x2284#64) (ranksCode.take 7)) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * 79)) (W : Nat) (hW : W < 2 ^ 64)
    (h16 : s.getReg .x16 = 0x1470#64) (h15 : s.getReg .x15 = BitVec.ofNat 64 W) :
    ∃ t, SafeSteps image s 10 16 t ∧ t.pc = p + 0x2284#64 + BitVec.ofNat 64 (4 * 7) ∧
      RegsPreserved [.x6,.x7,.x28] s t ∧ t.getReg .x7 = 255#64 ∧
      t.getMem 0x1470#64 = s.getReg .x6 ∧ t.getMem 0x14f0#64 = s.getReg .x28 ∧
      t.getMem 0x1570#64 = BitVec.ofNat 64 (W / 2^26 / 5265 % 255) ∧
      MemEqOutside [(0x1470,0x1478), (0x14f0,0x14f8), (0x1570,0x1578)] s t := by
  have s1 := symRun_safe_reloc vdfJump rfl (CodeAt.sub hc 79 3 (by decide)) s hpc (by
    simp only [obligsSafe, vdfJump.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, h16]; decide)
  generalize hq1 : vdfJump.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 79) - 0x1000#64) = q1 at *
  have p1 : (vdfJump.res.st.toState s q1).pc = p + 0x2284#64 :=
    hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [vdfJump.res, E.eval]))
  have r1 : RegsPreserved [] s (vdfJump.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have g16 := (r1 .x16 (by decide)).trans h16
  have st := symRun_safe_reloc vdfLast rfl (CodeAt.sub hr 0 7 (by decide)) _
    (p1.trans (BitVec.add_zero _).symm) (by
      simp only [obligsSafe, vdfLast.res, obligAllSafe, obligHoldsSafe, Addr.eval, E.eval, g16]; decide)
  have hsf := s1.trans st
  obtain ⟨t, hst, hpost⟩ := PairedPick.df_mid hc hr s hpc W hW h16 h15
  exact ⟨_, Steps.det hsf.toSteps hst ▸ hsf, hpost⟩
theorem decodeHmsgFields_run_safe {image : Image} {p : Word} (hc : CodeAt image p decCode)
    (hf : CodeAt image (p + 0x2268#64) finishCode) (hrk : CodeAt image (p + 0x2284#64) (ranksCode.take 7))
    (s : MachineState) (hpc : s.pc = p)
    (a : BitVec 256) (ha : allowed a) (hout : HoutAt s a)
    (link : ShrincsGolfCandidate.S2769.Machine.Mid.Unpack.Link image (p + 0x2284#64 + BitVec.ofNat 64 (4 * 7)))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 (item a ha).pos.lf3.val)
    (ha3 : s.getReg .x13 = BitVec.ofNat 64 (item a ha).pos.lf2.val) :
    ∃ t k cyc, k ≤ 290 ∧ cyc ≤ 302 ∧ SafeSteps image s k cyc t ∧ Ret s t leafClob digestRange ∧
      DigMem t (item a ha) := by
  rw [saved_position] at ha2 ha3
  obtain ⟨-, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have hX : leafRaw a < 2 ^ 81 := Nat.mod_lt _ (by decide)
  have hu : (dgPosM a).uLog ≤ 6 := by simp only [CodeW.Dig.Pos.uLog, CodeW.Dig.Pos.sh, CodeW.Dig.shallow]; split_ifs <;> omega
  have hU : (dgPosM a).U ≤ 512 ∧ 0 < (dgPosM a).U :=
    ⟨le_trans (Nat.pow_le_pow_right (by decide) hu) (by decide), by unfold CodeW.Dig.Pos.U; positivity⟩
  have hO := owner_lt (dgPosM a).U hU.1 hU.2 (dgChoice a)
  have hO0 : CodeW.owner (dgPosM a).U (dgChoice a) 0 = dw a 0 / 2 ^ 29 % 2 ^ (dgPosM a).uLog := by
    have e : dgRaw a / 2 ^ 29 = dw a 0 / 2 ^ 29 + 64 * (dgRaw a / 2 ^ 64 * 2 ^ 29) := by omega
    change dgRaw a / 2 ^ 29 % 64 % 2 ^ (dgPosM a).uLog = _
    rw [e, Nat.add_mul_mod_self_left]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hu)
  have hOs : ∀ r < 14, CodeW.owner (dgPosM a).U (dgChoice a) (r + 1) =
      (CodeW.owner (dgPosM a).U (dgChoice a) r * 2 ^ roundL r + leafRaw a / 2 ^ leafBit r % 2 ^ roundL r) % 512 := fun r hr => by
    rw [CodeW.owner, dif_pos (by omega), ← leaf_val a (by omega : r < 15), CodeW.Choice.leaf, dif_pos (by omega)]; rfl
  obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, r1, m1, g5, g31, g14, g15, g16⟩ := dh_lf1_safe hc s hpc a hout
  obtain ⟨x, sx, px, rx, mx, H2, e6, e28⟩ := dh_store_safe hc t1 p1 a g31 g14 g15 g16
    ((r1 _ (by decide)).trans ha3) ((r1 _ (by decide)).trans ha2)
  obtain ⟨t2, sf, p2, rf, mf, k0, k1', e16, e17, e30⟩ := finish_digest_safe hc hf x px a
    ((rx _ (by decide)).trans g5) ((rx _ (by decide)).trans g15)
    ((mx _ (by decide)).trans ((m1 _).trans (hout_dw hout 2 (by decide))))
  have s2 := sx.trans sf
  have r2 : RegsPreserved [.x6,.x7,.x16,.x17,.x28,.x29,.x30] t1 t2 := rx.trans rf (by decide) (by decide)
  have m2 : MemEqOutside [(0x10e0,0x1120),(0x1500,0x1510)] t1 t2 := fun m hm =>
    (mf m (fun r h => hm r (List.mem_cons_of_mem _ h))).trans
      (mx m (fun r h => hm r (by rw [List.mem_singleton.1 h]; exact List.mem_cons_self ..)))
  obtain ⟨t3, s3, p3, r3, I3, m3⟩ := leaf_loop_safe hc (leafRaw a) hX _ hO hOs 14 0 rfl t2 p2
    ⟨e16, (rf _ (by decide)).trans e6, by rw [rf _ (by decide), e28, hO0], e17, fun _ => e30,
      fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
  obtain ⟨t4, s4, p4, r4, h7, w14, o14, k14, m4⟩ := df_mid_safe hc hrk t3 p3 (dw a 1) l1 I3.x16
    (by rw [r3 _ (by decide), r2 _ (by decide), g15])
  have M4 : MemEqOutside [(0x10e0, 0x1120), (0x1400, 0x1578)] s t4 := fun m hm => by
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [m4 m, m3 m, m2 m, m1 m] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
  have hout4 : HoutAt t4 a := fun i hi => (M4 _ (by interval_cases i <;> decide)).trans (hout i hi)
  obtain ⟨t5, s5, p5, r5, w5, m5⟩ := unpack_call_safe link t4 p4 a hout4
    (by rw [r4 _ (by decide), r3 _ (by decide), r2 _ (by decide), g5]) ((r4 _ (by decide)).trans I3.x16)
  have r04 : RegsPreserved leafClob s t4 :=
    ((r1.trans r2 (c := leafClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
  have r05 : RegsPreserved leafClob s t5 := r04.trans r5 (fun _ h => h) (by decide)
  have low : ∀ n < 0x1400, t5.getMem (BitVec.ofNat 64 n) = x.getMem (BitVec.ofNat 64 n) := fun n hn => by
    rw [m5, m4, m3, mf] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rw [hr]; simp only; omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have mid : ∀ n, 0x1400 ≤ n → n < 0x1510 → n < 0x1470 ∨ 0x1478 ≤ n ∧ n < 0x14f0 →
      t5.getMem (BitVec.ofNat 64 n) = t3.getMem (BitVec.ofNat 64 n) := fun n h1 h2 h3 => by
    rw [m5, m4] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have hi : ∀ m : Word, m.toNat < 0x1510 ∨ 0x1570 ≤ m.toNat → t5.getMem m = t4.getMem m := fun m h =>
    m5 m fun r hr => by rw [List.mem_singleton.1 hr]; exact h
  obtain ⟨q0, q1, q14⟩ := edge_ranks a ha
  refine ⟨t5, _, _, ?_, ?_, (((s1.trans s2).trans s3).trans s4).trans s5, ⟨by rw [p5, r04 _ (by decide)], r05, fun m hm => ?_⟩, ?_⟩
  · omega
  · omega
  · exact (hi m (by have h := hm (0x1400, 0x1578) (by simp [digestRange]); simp only at h; omega)).trans (M4 m hm)
  apply saved_of
  refine ⟨(low 0x10e0 (by decide)).trans H2.pos, fun l hl => ?_, ?_, (low 0x1118 (by decide)).trans H2.uLog,
    fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [low _ (by omega)]; exact H2.leaf l hl
  · exact ((low 0x1110 (by decide)).trans H2.own0).trans (by rw [← hO0]; rfl)
  · rw [leaf_val a hr]
    by_cases h : r = 14
    · subst h
      refine ((hi 0x1470#64 (by decide)).trans w14).trans (I3.x6.trans (congrArg _ ?_))
      rw [show leafBit 14 = 79 from rfl, show roundL 14 = 2 from rfl]; omega
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.leaf r (by omega)
  · rw [Good.owner]
    by_cases h : r = 14
    · subst h; exact ((hi 0x14f0#64 (by decide)).trans o14).trans I3.x28
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.own r (by omega)
  · obtain ⟨r, hr⟩ := r
    change t5.getMem (BitVec.ofNat 64 (0x1500 + 8*r)) = BitVec.ofNat 64 (index (item a ha) r)
    rcases (show r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r < 14) ∨ r = 14 by omega) with rfl | rfl | ⟨h1, h2⟩ | rfl
    · exact (hi 0x1500#64 (by decide)).trans ((m4 _ (by decide)).trans ((m3 _ (by decide)).trans
        (k0.trans (congrArg (BitVec.ofNat 64) q0.symm))))
    · exact (hi 0x1508#64 (by decide)).trans ((m4 _ (by decide)).trans ((m3 _ (by decide)).trans
        (k1'.trans (congrArg (BitVec.ofNat 64) q1.symm))))
    · let j := (r - 2) / 2
      have hj : j < 6 := by unfold j; omega
      obtain ⟨a0, a1⟩ := paired_ranks a ha j hj
      obtain ⟨b0, b1⟩ := w5 j (by omega)
      rcases (show r = 2 + 2 * j ∨ r = 3 + 2 * j by unfold j; omega) with e | e
      · rw [e, show 0x1500 + 8 * (2 + 2 * j) = 0x1510 + 16 * j by omega, a0]; exact b0
      · rw [e, show 0x1500 + 8 * (3 + 2 * j) = 0x1510 + 16 * j + 8 by omega, a1]; exact b1
    · exact (hi 0x1570#64 (by decide)).trans (k14.trans (congrArg (BitVec.ofNat 64) q14.symm))
end DecoderSafe
end ShrincsGolfCandidate.S2769.Machine.SignVmMid
