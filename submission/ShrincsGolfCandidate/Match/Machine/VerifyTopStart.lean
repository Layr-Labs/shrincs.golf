import ShrincsGolfCandidate.Match.Machine.VfBoot
import ShrincsGolfCandidate.Match.Machine.VerifyTopRun
import ShrincsGolfCandidate.Match.Machine.CkSG
import ShrincsGolfCandidate.Match.Machine.CodeWDigBV

/-! # The verify image's `check_hmsg`, inside `vf_start` (copy of `CkSG`): a rejected digest branches to the failing exit of the program, `0xb2c` bytes on;
an accepted one has the carry in `s0` (its `remu` writes it there) and falls into the next word. -/

namespace ShrincsGolfCandidate.CodeW.Dig.MV

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)
open ShrincsGolfCandidate.CodeW.Dig.M
open ShrincsGolfCandidate.S2769.Machine (CODE_VF_check_hmsg)

set_option maxRecDepth 8000

private def ckA : List (BitVec 32) := CODE_VF_check_hmsg.take 6
private def ckB : List (BitVec 32) := (CODE_VF_check_hmsg.drop 6).take 4
private def ckC : List (BitVec 32) := (CODE_VF_check_hmsg.drop 10).take 4
private def ckD : List (BitVec 32) := (CODE_VF_check_hmsg.drop 14).take 9
private def ckE : List (BitVec 32) := (CODE_VF_check_hmsg.drop 23).take 17
private def ckF : List (BitVec 32) := (CODE_VF_check_hmsg.drop 40).take 3
private def ckG : List (BitVec 32) := (CODE_VF_check_hmsg.drop 43).take 2
shrincs_block ckSymA := symRun {} ckA 0x1000#64 30
shrincs_block ckSymB := symRun {} ckB 0x1000#64 30
shrincs_block ckSymC := symRun {} ckC 0x1000#64 30
shrincs_block ckSymD := symRun {} ckD 0x1000#64 30
shrincs_block ckSymE := symRun {} ckE 0x1000#64 30
shrincs_block ckSymF := symRun {} ckF 0x1000#64 30
shrincs_block ckSymG := symRun {} ckG 0x1000#64 30
private theorem ckIndA : allPcIndep ckA = true := rfl
private theorem ckIndB : allPcIndep ckB = true := rfl
private theorem ckIndC : allPcIndep ckC = true := rfl
private theorem ckIndD : allPcIndep ckD = true := rfl
private theorem ckIndE : allPcIndep ckE = true := rfl
private theorem ckIndF : allPcIndep ckF = true := rfl
private theorem ckIndG : allPcIndep ckG = true := rfl

/-- Acceptance: entered at the last check, which holds. -/
theorem ckV_good {image : Image} {p : Word} (hc : CodeAt image p CODE_VF_check_hmsg) (s t : MachineState) (hpc : t.pc = p + BitVec.ofNat 64 (4 * 23)) (hr : RegsPreserved leafClob s t)
    (hm : ∀ m, t.getMem m = s.getMem m) (a : BitVec 256) (G : Nat) (hG : G < 2 ^ 64) (hro : ConstAt s) (hout : HoutAt s a) (h5 : t.getReg .x5 = 0x1000#64) (h6 : t.getReg .x6 = 0x1000000#64)
    (h14 : t.getReg .x14 = BitVec.ofNat 64 (dgF1 a)) (h28 : t.getReg .x28 = BitVec.ofNat 64 G) :
    ∃ u k cyc, k ≤ 24 ∧ cyc ≤ 36 ∧ Steps image t k cyc u ∧ u.pc = p + BitVec.ofNat 64 (4 * 45) ∧ RegsPreserved (.x8 :: leafClob) s u ∧ (∀ m, u.getMem m = s.getMem m) ∧
      u.getReg .x8 = BitVec.ofNat 64 (G % HMSG_T) ∧
      u.getReg .x12 = BitVec.ofNat 64 (pick 312 (dgV3 a)) ∧ u.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) ∧ u.getReg .x5 = 0x1000#64 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := id hro
  obtain ⟨f1, f2, f3, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := (hm _).trans (hout_dw hout 0 (by decide))
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 23 17 rfl (by decide) ckSymE ckIndE rfl t hpc (by
    simp only [Result.obligs, ckSymE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, h6]; decide)
  replace r1 : RegsPreserved (.x8 :: leafClob) t t1 := r1 _ rfl
  have e11 : t1.getReg .x8 = BitVec.ofNat 64 (G % HMSG_T) := by
    rw [v1]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, h6, h28, BitVec.reduceAdd]
    rw [hm, c6, rv64_remu_ofNat _ _ hG (by decide) (by decide)]
  have e13 : t1.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
    rw [v1]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, h5, BitVec.reduceAdd]
    rw [w0, show (9#64 : Word).toNat % 64 = 9 from rfl, shr_nat 9 l0]
    refine (and_nat 9 (by decide) (by omega)).trans (congrArg _ ?_)
    omega
  have hV : dgV3 a = dgF1 a / 39 % 135 * 2 ^ 4 + dw a 0 / 2 ^ 25 % 2 ^ 4 := by unfold dgV3; omega
  have hV3 := dgV3_lt a
  have e28 : rv64_remu (rv64_divu (t.getReg .x14) 39#64) 135#64 <<< 4 + (t.getMem (t.getReg .x5 + 64#64) >>> 25 &&& 15#64) = BitVec.ofNat 64 (dgV3 a) := by
    rw [h14, show t.getReg .x5 + 64#64 = 0x1040#64 from by rw [h5]; rfl, w0, shr_nat 25 l0, rv64_divu_ofNat _ 39 (by omega) (by decide) (by decide), rv64_remu_ofNat _ 135 (by omega) (by decide) (by decide), shl_nat 4 (by decide) (by omega)]
    rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, and_nat 4 (by decide) (by omega), bv_ofNat_add, hV]
  have f28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV3 a) := (v1 _).trans e28
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV3 a < 1560 then 43 else 40) := by
    have e : (rv64_remu (rv64_divu (t.getReg .x14) 39#64) 135#64 <<< 4 + (t.getMem (t.getReg .x5 + 64#64) >>> 25 &&& 15#64)).ult 1560#64 = decide (dgV3 a < 1560) := by
      rw [e28]; exact bv_ult_nat (by omega) (by decide)
    rw [p1]
    simp only [ckSymE.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.reduceToNat, Nat.reduceMod, e, decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  have hm1 : ∀ m, t1.getMem m = s.getMem m := fun m => (m1 m).trans (hm m)
  have r01 : RegsPreserved (.x8 :: leafClob) s t1 := hr.trans r1 (by decide) (fun _ h => h)
  -- deep or shallow leaf
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, A, B, e7, e12, e28', hB0, hB, hval⟩ : ∃ t2 n2, n2 ≤ 3 ∧ Steps image t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 43) ∧ RegsPreserved [.x7, .x12, .x28] t1 t2 ∧
      (∀ m, t2.getMem m = t1.getMem m) ∧ ∃ A B, t2.getReg .x7 = BitVec.ofNat 64 B ∧ t2.getReg .x12 = BitVec.ofNat 64 A ∧
        t2.getReg .x28 = BitVec.ofNat 64 (dgV3 a - if dgV3 a < 1560 then 0 else 1560) ∧ 0 < B ∧ B < 7 ∧ pick 312 (dgV3 a) = A + (dgV3 a - if dgV3 a < 1560 then 0 else 1560) / B := by
    have hpk : pick 312 (dgV3 a) = if dgV3 a < 1560 then dgV3 a / 5 else 312 + (dgV3 a - 1560) / 6 := rfl
    rw [hpk]
    by_cases h : dgV3 a < 1560
    · rw [if_pos h] at p1'
      simp only [if_pos h]
      exact ⟨t1, 0, by omega, Steps.refl _, p1', fun _ _ => rfl, fun _ => rfl, 0, 5, v1 _, v1 _, f28, by decide, by decide, by omega⟩
    · rw [if_neg h] at p1'
      simp only [if_neg h]
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := plain_block hc 40 3 rfl (by decide) ckSymF ckIndF rfl rfl t1 p1'
      refine ⟨t2, 3, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [ckSymF.res, E.eval])), r2 _ rfl, m2, 312, 6, v2 _, v2 _, ?_, by decide, by decide, rfl⟩
      have e29 : t1.getReg .x29 = BitVec.ofNat 64 1560 := v1 _
      rw [v2]; simp only [ckSymF.res, RegFile.get, E.eval, BinOp.eval]
      rw [f28, e29, bv_ofNat_sub (by omega) (by omega)]
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 43 2 rfl (by decide) ckSymG ckIndG rfl rfl t2 p2
  replace r3 : RegsPreserved [.x12, .x28] t2 t3 := r3 _ rfl
  replace p3 : t3.pc = p + BitVec.ofNat 64 (4 * 45) := p3.trans (bv_reloc_off p _ _ _ (by simp [ckSymG.res, E.eval]))
  have r03 : RegsPreserved (.x8 :: leafClob) s t3 := (r01.trans r2 (c := .x8 :: leafClob) (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
  refine ⟨_, _, _, ?_, ?_, (s1.trans s2).trans s3, p3, r03, fun m => (m3 m).trans ((m2 m).trans (hm1 m)), ?_, ?_, ?_, (r3 .x5 (by decide)).trans ((r2 .x5 (by decide)).trans ((v1 .x5).trans h5))⟩
  · simp only [ckSymE.res, ckSymG.res]; omega
  · simp only [ckSymE.res, ckSymG.res]; omega
  · exact (r3 _ (by decide)).trans ((r2 _ (by decide)).trans e11)
  · rw [v3, hval]; simp only [ckSymG.res, RegFile.get, E.eval, BinOp.eval]
    rw [e7, e12, e28', rv64_divu_ofNat _ _ (by omega) hB0 (by omega), bv_ofNat_add]
  · rw [r3 _ (by decide), r2 _ (by decide), e13]

theorem checkHmsgV_run {image : Image} {p : Word} (hc : CodeAt image p CODE_VF_check_hmsg) (s : MachineState) (hpc : s.pc = p)
    (a : BitVec 256) (hro : ConstAt s) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 51 ∧ cyc ≤ 73 ∧ Steps image s k cyc t ∧ RegsPreserved (.x8 :: leafClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      match dec ok60 a with
      | none => t.pc = p + BitVec.ofNat 64 0xb2c
      | some (gd, carry) => t.pc = p + BitVec.ofNat 64 (4 * 45) ∧ t.getReg .x8 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧ t.getReg .x5 = 0x1000#64 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := id hro
  obtain ⟨f1, f2, f3, -⟩ := dg_fields a
  have l1 := dw_lt a 1
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  have hbad : ∀ t k cyc, k ≤ 25 → cyc ≤ 34 → Steps image s k cyc t → t.pc = p + BitVec.ofNat 64 0xb2c → RegsPreserved leafClob s t → (∀ m, t.getMem m = s.getMem m) → ¬ dgOK a →
      ∃ t k cyc, k ≤ 51 ∧ cyc ≤ 73 ∧ Steps image s k cyc t ∧ RegsPreserved (.x8 :: leafClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
        match dec ok60 a with
        | none => t.pc = p + BitVec.ofNat 64 0xb2c
        | some (gd, carry) => t.pc = p + BitVec.ofNat 64 (4 * 45) ∧ t.getReg .x8 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧ t.getReg .x5 = 0x1000#64 := by
    intro t k cyc hk hcyc st pt rt mt hno
    refine ⟨t, k, cyc, by omega, by omega, st, rt.trans (RegsPreserved.refl [] t) (by decide) (by decide), mt, ?_⟩
    rw [dec, if_neg fun h => hno ((ok_iff a).1 h)]; exact pt
  -- first field
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 0 6 rfl (by decide) ckSymA ckIndA rfl s (hpc.trans (BitVec.add_zero p).symm) (by
    simp [Result.obligs, ckSymA.res, Oblig.all])
  replace r1 : RegsPreserved leafClob s t1 := r1 _ rfl
  have e14 : t1.getReg .x14 = BitVec.ofNat 64 (dgF1 a) := by
    rw [v1, f1, ← shr_nat 14 l1, ← hout_dw hout 1 (by decide)]; rfl
  have g5 : t1.getReg .x5 = 0x1000#64 := v1 _
  have g6 : t1.getReg .x6 = 0x1000000#64 := v1 _
  have g7 : t1.getReg .x7 = BitVec.ofNat 64 (HMSG_Q1 * HMSG_BASE) := (v1 _).trans c0
  have p1' : t1.pc = p + BitVec.ofNat 64 (if dgF1 a < HMSG_Q1 * HMSG_BASE then 4 * 6 else 0xb2c) := by
    have e : (t1.getReg .x14).ult (t1.getReg .x7) = decide (dgF1 a < HMSG_Q1 * HMSG_BASE) := by rw [e14, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (!(t1.getReg .x14).ult (t1.getReg .x7)) = true then 0x1b2c#64 else 0x1018#64) + (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]
    by_cases h : dgF1 a < HMSG_Q1 * HMSG_BASE
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  by_cases h1 : dgF1 a < HMSG_Q1 * HMSG_BASE
  swap
  · rw [if_neg h1] at p1'
    exact hbad t1 _ _ (by decide) (by decide) s1 p1' r1 m1 fun h => h1 h.1
  rw [if_pos h1] at p1'
  -- second field
  obtain ⟨t2, s2, v2, p2, r2, m2⟩ := read_block hc 6 4 rfl (by decide) ckSymB ckIndB rfl t1 p1' (by
    simp only [Result.obligs, ckSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5, g6]; decide)
  replace r2 : RegsPreserved [.x7, .x15] t1 t2 := r2 _ rfl
  have e15 : t2.getReg .x15 = BitVec.ofNat 64 (dgF2 a) := by
    rw [v2, f2, ← shr_nat 2 l2, ← hout_dw hout 2 (by decide), ← m1]; simp only [ckSymB.res, RegFile.get, E.eval, BinOp.eval, g5, BitVec.reduceAdd]; rfl
  have g7 : t2.getReg .x7 = BitVec.ofNat 64 (HMSG_Q2 * HMSG_MID) := by
    rw [v2, ← c1, ← m1]; simp only [ckSymB.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p2' : t2.pc = p + BitVec.ofNat 64 (if dgF2 a < HMSG_Q2 * HMSG_MID then 4 * 10 else 0xb2c) := by
    have e : (t2.getReg .x15).ult (t2.getReg .x7) = decide (dgF2 a < HMSG_Q2 * HMSG_MID) := by rw [e15, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t2.pc = (if (!(t2.getReg .x15).ult (t2.getReg .x7)) = true then 0x1b14#64 else 0x1010#64) + (p + BitVec.ofNat 64 (4 * 6) - 0x1000#64) := by rw [p2, v2, v2]; rfl
    rw [e', e]
    by_cases h : dgF2 a < HMSG_Q2 * HMSG_MID
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r02 : RegsPreserved leafClob s t2 := r1.trans r2 (fun _ h => h) (by decide)
  have m02 : ∀ m, t2.getMem m = s.getMem m := fun m => (m2 m).trans (m1 m)
  by_cases h2 : dgF2 a < HMSG_Q2 * HMSG_MID
  swap
  · rw [if_neg h2] at p2'
    exact hbad t2 _ _ (by decide) (by decide) (s1.trans s2) p2' r02 m02 fun h => h2 h.2.1
  rw [if_pos h2] at p2'
  -- third field
  replace g5 := (r2 .x5 (by decide)).trans g5
  replace g6 := (r2 .x6 (by decide)).trans g6
  replace e14 := (r2 .x14 (by decide)).trans e14
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := read_block hc 10 4 rfl (by decide) ckSymC ckIndC rfl t2 p2' (by
    simp only [Result.obligs, ckSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5, g6]; decide)
  replace r3 : RegsPreserved [.x7, .x16] t2 t3 := r3 _ rfl
  have e16 : t3.getReg .x16 = BitVec.ofNat 64 (dgF3 a) := by
    rw [v3, f3, ← shr_nat 1 l3, ← hout_dw hout 3 (by decide), ← m02]; simp only [ckSymC.res, RegFile.get, E.eval, BinOp.eval, g5, BitVec.reduceAdd]; rfl
  have g7 : t3.getReg .x7 = BitVec.ofNat 64 (HMSG_Q3 * HMSG_MID) := by
    rw [v3, ← c7, ← m02]; simp only [ckSymC.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p3' : t3.pc = p + BitVec.ofNat 64 (if dgF3 a < HMSG_Q3 * HMSG_MID then 4 * 14 else 0xb2c) := by
    have e : (t3.getReg .x16).ult (t3.getReg .x7) = decide (dgF3 a < HMSG_Q3 * HMSG_MID) := by rw [e16, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t3.pc = (if (!(t3.getReg .x16).ult (t3.getReg .x7)) = true then 0x1b04#64 else 0x1010#64) + (p + BitVec.ofNat 64 (4 * 10) - 0x1000#64) := by rw [p3, v3, v3]; rfl
    rw [e', e]
    by_cases h : dgF3 a < HMSG_Q3 * HMSG_MID
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r03 : RegsPreserved leafClob s t3 := r02.trans r3 (fun _ h => h) (by decide)
  have m03 : ∀ m, t3.getMem m = s.getMem m := fun m => (m3 m).trans (m02 m)
  by_cases h3 : dgF3 a < HMSG_Q3 * HMSG_MID
  swap
  · rw [if_neg h3] at p3'
    exact hbad t3 _ _ (by decide) (by decide) ((s1.trans s2).trans s3) p3' r03 m03 fun h => h3 h.2.2.1
  rw [if_pos h3] at p3'
  -- the gate
  replace g5 := (r3 .x5 (by decide)).trans g5
  replace g6 := (r3 .x6 (by decide)).trans g6
  replace e14 := (r3 .x14 (by decide)).trans e14
  have hG : dgGate a < 2 ^ 64 := by
    have a1 : dgF1 a / HMSG_BASE < 2 ^ 30 := (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (by decide))))
    have a2 : dgF3 a / HMSG_MID < 2 ^ 63 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have a3 : HMSG_Q3 < 2 ^ 30 := by decide
    have a4 := Nat.mul_le_mul a1.le a3.le
    unfold dgGate; omega
  obtain ⟨t4, s4, v4, p4, r4, m4⟩ := read_block hc 14 9 rfl (by decide) ckSymD ckIndD rfl t3 p3' (by
    simp only [Result.obligs, ckSymD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g6]; decide)
  replace r4 : RegsPreserved [.x7, .x28, .x29] t3 t4 := r4 _ rfl
  have e28 : t4.getReg .x28 = BitVec.ofNat 64 (dgGate a) := by
    rw [v4]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd, m03, c2, c3, c4, e14, e16]
    rw [rv64_divu_ofNat _ HMSG_BASE (by omega) (by decide) (by decide), rv64_divu_ofNat _ HMSG_MID (by omega) (by decide) (by decide), bv_ofNat_mul, bv_ofNat_add]; rfl
  have g7 : t4.getReg .x7 = BitVec.ofNat 64 (HMSG_K * HMSG_T) := by
    rw [v4, ← c5, ← m03]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p4' : t4.pc = p + BitVec.ofNat 64 (if dgGate a < HMSG_K * HMSG_T then 4 * 23 else 0xb2c) := by
    have e : (t4.getReg .x28).ult (t4.getReg .x7) = decide (dgGate a < HMSG_K * HMSG_T) := by rw [e28, g7]; exact bv_ult_nat hG (by decide)
    have e' : t4.pc = (if (!(t4.getReg .x28).ult (t4.getReg .x7)) = true then 0x1af4#64 else 0x1024#64) + (p + BitVec.ofNat 64 (4 * 14) - 0x1000#64) := by rw [p4, v4, v4]; rfl
    rw [e', e]
    by_cases h : dgGate a < HMSG_K * HMSG_T
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r04 : RegsPreserved leafClob s t4 := r03.trans r4 (fun _ h => h) (by decide)
  have m04 : ∀ m, t4.getMem m = s.getMem m := fun m => (m4 m).trans (m03 m)
  have s04 := ((s1.trans s2).trans s3).trans s4
  by_cases h4 : dgGate a < HMSG_K * HMSG_T
  swap
  · rw [if_neg h4] at p4'
    exact hbad t4 _ _ (by decide) (by decide) s04 p4' r04 m04 fun h => h4 h.2.2.2
  rw [if_pos h4] at p4'
  obtain ⟨u, k, cyc, hk, hcyc, su, pu, ru, mu, e11, e12, e13, e5⟩ := ckV_good hc s t4 p4' r04 m04 a (dgGate a) hG hro hout ((r4 _ (by decide)).trans g5) ((r4 _ (by decide)).trans g6)
    ((r4 _ (by decide)).trans e14) e28
  refine ⟨u, _, _, ?_, ?_, s04.trans su, ru, mu, ?_⟩
  · simp only [ckSymA.res, ckSymB.res, ckSymC.res, ckSymD.res]; omega
  · simp only [ckSymA.res, ckSymB.res, ckSymC.res, ckSymD.res]; omega
  · rw [dec, if_pos ((ok_iff a).2 ⟨h1, h2, h3, h4⟩), gate_eq]; exact ⟨pu, e11, e12, e13, e5⟩


end ShrincsGolfCandidate.CodeW.Dig.MV

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

/-- `check_hmsg` of the verify image: a rejected digest ends at `b + 0xb2c`, an accepted one at the next word with the carry in `s0`. -/
theorem checkHmsgV_spec {image : Image} {b : Word} (hc : CodeAt image b CODE_VF_check_hmsg) (s : MachineState) (hpc : s.pc = b)
    (ans : BitVec 256) (hro : RodataAt s) (hout : HoutAt s ans) :
    ∃ t k cyc, k ≤ 51 ∧ cyc ≤ 73 ∧ Steps image s k cyc t ∧ RegsPreserved (.x8 :: leafClob) s t ∧ (∀ m, t.getMem m = s.getMem m) ∧
      match decodeHMsg ans with
      | none => t.pc = b + BitVec.ofNat 64 0xb2c
      | some (gd, carry) => t.pc = b + BitVec.ofNat 64 (4 * 45) ∧ t.getReg .x8 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val ∧ t.getReg .x5 = 0x1000#64 := by
  obtain ⟨t, k, cyc, h1, h2, h3, h4, h5, h6⟩ := CodeW.Dig.MV.checkHmsgV_run hc s hpc ans (constAt_of hro) hout
  refine ⟨t, k, cyc, h1, h2, h3, h4, h5, ?_⟩
  rw [decodeHMsg_eq]
  rcases hd : CodeW.Dig.dec CodeW.Dig.ok60 ans with _ | ⟨g, c⟩ <;> rw [hd] at h6
  · exact h6
  · exact h6

end ShrincsGolfCandidate.S2769.Machine

/-! # The verify program, from its start to the counting tables -/

namespace ShrincsGolfCandidate.S2769.Machine.VerifyTopP

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000

variable {pk : PublicKey}

/-- Writes of a block at constant addresses. -/
theorem writes {st : SymState} {ws : List (Nat × Nat)} (s : MachineState) (pc : Word)
    (h : (st.mem.all fun kv => kv.1.base.isNone && ws.any fun w => decide (w.1 ≤ kv.1.off.toNat ∧ kv.1.off.toNat < w.2)) = true) :
    MemEqOutside ws s (st.toState s pc) := by
  refine SymState.memEqOutside s pc fun kv hkv a ha he => ?_
  have h1 := List.all_eq_true.mp h kv hkv
  obtain ⟨⟨b, off⟩, v⟩ := kv
  cases b with
  | some b => simp at h1
  | none =>
    simp only [Option.isNone_none, Bool.true_and, List.any_eq_true, decide_eq_true_eq] at h1
    obtain ⟨w, hw, h2⟩ := h1
    have := ha w hw
    rw [he] at this
    simp only [Addr.eval] at this
    omega

/-- Verification after the top sibling. A function of `o`: the kernel must not evaluate `authTopJoin`. -/
def afterJoin (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (o : Option Nat) : OracleComp HashSpec Bool :=
  match o with
  | none => pure false
  | some top =>
    if !padOK gd.pos p then pure false
    else ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)
/-- Verification after a good digest. -/
def afterDigest (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry : Nat) : OracleComp HashSpec Bool := afterJoin pk p gd (authTopJoin p.authTopRem carry)

/-- The received signature. -/
structure Raw (s : MachineState) (p : ParsedSig) : Prop where
  ex : ∃ sig, readBuffer s 80 S_BYTES = sig ∧ decodeSig sig = some p
theorem Raw.keep {s t : MachineState} {p : ParsedSig} (h : Raw s p) (e : EqOn rawR s t) : Raw t p := by
  obtain ⟨sig, h1, h2⟩ := h.ex
  exact ⟨sig, (raw_keep e).trans h1, h2⟩

/-- Storing the top sibling, then `path_slots`, whose `padOK` always holds. -/
theorem slots_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PM 19) (gd : GoodDigest) (p : ParsedSig) (top : Nat) (hf : Fr pk s) (hr : Raw s p)
    (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (hb : top * 2 ^ mBit 3 1 < MERKLE_RADIX) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (t0 : s.getReg .x29 = BitVec.ofNat 64 (top * 2 ^ mBit 3 1)) (t1 : s.getReg .x30 = BitVec.ofNat 64 (top * 2 ^ mBit 3 1 / 2 ^ 64)) :
    Sim s (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= fun m => layersM gd.pos p top 3 0 m >>= fun o => pure (final pk o)) 187147 184147 Done := by
  refine Sim.steps (blkM v50 (by decide) s hpc trivial) 10 (by decide) (by decide) (n := 187137) (K := 184137) ?_
  have hw : MemEqOutside [(0x3520, 0x3540)] s (v50.res.toState s) := writes s _ (by decide)
  set u := v50.res.toState s
  have fu : Fr pk u := hf.next rfl hw (by decide) (by decide)
  have su := sig_keep hsig (eqOn hw (by decide))
  have du := dg_keep hgd (eqOn hw (by decide))
  have au : TopSlot u top := ⟨t0, t1, rfl⟩
  have zu1 : Zero u 0x10000 := zero_keep z1 (eqOn hw (by decide))
  have zu2 : Zero u 0x28000 := zero_keep z2 (eqOn hw (by decide))
  obtain ⟨sig, r1, r2⟩ := (hr.keep (eqOn hw (by decide))).ex
  obtain ⟨t, k, c, hk, hc, hst, ⟨h1, h2, h3⟩, hpad, h4⟩ := PS u sig p gd rfl fu.ro r1 r2 su du
  refine Sim.steps hst 1700 hk hc (n := 185437) (K := 182437) ?_
  rw [if_neg (by simp [hpad])]
  exact (dp_run HT _ (h1.trans (by decide)) gd p top (fu.next (h2 .x2 (by decide)) h3 (by decide) (by decide)) hp
    (sig_keep su (eqOn h3 (by decide))) (dg_keep du (eqOn h3 (by decide))) hb h4 (top_keep au (eqOn h3 (by decide)))
    (zero_keep zu1 (eqOn h3 (by decide))) (zero_keep zu2 (eqOn h3 (by decide)))).mono (by decide) (by decide)

/-- A number below `2 ^ 109`, shifted by 19 bits in two words. -/
theorem shl19 {V : Nat} (hV : V < 2 ^ 109) : BitVec.ofNat 64 (V % 2 ^ 64) <<< 19 = BitVec.ofNat 64 (V * 2 ^ 19) ∧
    (BitVec.ofNat 64 (V / 2 ^ 64) <<< 19 ||| BitVec.ofNat 64 (V % 2 ^ 64) >>> 45) = BitVec.ofNat 64 (V * 2 ^ 19 / 2 ^ 64) := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      show V / 2 ^ 64 % 2 ^ 64 * 2 ^ 19 % 2 ^ 64 = 2 ^ 19 * (V / 2 ^ 64) by omega, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega

/-- The joined number `r * T + c`, shifted, as the program computes it. -/
theorem join_math {r T c : Nat} (hT : T = 110000) (hr : r < 2608 * 2 ^ 80) (hc : c < T) {a0 a1 wT w8 : Word} (h0 : a0 = BitVec.ofNat 64 (r % 2 ^ 64))
    (h1 : a1 = BitVec.ofNat 64 (r / 2 ^ 64)) (h2 : wT = BitVec.ofNat 64 T) (h3 : w8 = BitVec.ofNat 64 c) :
    r * T + c < 2 ^ 109 ∧ (a0 * wT + w8) <<< 19 = BitVec.ofNat 64 ((r * T + c) * 2 ^ 19) ∧
    ((rv64_mulhu a0 wT + a1 * wT + if (a0 * wT + w8).ult w8 = true then 1 else 0) <<< 19 ||| (a0 * wT + w8) >>> 45) = BitVec.ofNat 64 ((r * T + c) * 2 ^ 19 / 2 ^ 64) := by
  have hV : r * T + c < 2 ^ 109 := by subst hT; omega
  obtain ⟨m1, m2, -, -⟩ := u128_mul_add_merkle (rem := r) (T := T) (carry := c) (by omega) (by omega) (by omega)
  rw [← h0, ← h1, ← h2, ← h3] at m2
  rw [← h0, ← h2, ← h3] at m1
  obtain ⟨q1, q2⟩ := shl19 hV
  rw [← m1] at q1
  rw [← m1, ← m2] at q2
  exact ⟨hV, q1, q2⟩

theorem afterDigest_eq (pk : PublicKey) (p : ParsedSig) (gd : GoodDigest) (carry V : Nat) (hV : p.authTopRem * HMSG_T + carry = V) :
    afterDigest pk p gd carry = if V * 2 ^ mBit 3 1 < MERKLE_RADIX then
      (if !padOK gd.pos p then pure false else ftsVerifyM gd p >>= fun m => layersM gd.pos p V 3 0 m >>= fun o => pure (final pk o)) else pure false := by
  have e : authTopJoin p.authTopRem carry = if V * 2 ^ mBit 3 1 < MERKLE_RADIX then some V else none := by rw [← hV]; rfl
  unfold afterDigest
  rewrite [e]
  by_cases h : V * 2 ^ mBit 3 1 < MERKLE_RADIX
  · rewrite [if_pos h, if_pos h]; rfl
  · rewrite [if_neg h, if_neg h]; rfl

/-- The modulus in the data section. -/
theorem ro_T : roWords.getD 70 0 = BitVec.ofNat 64 HMSG_T := by decide +kernel

/-- The carried part of the top sibling. -/
theorem join_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PM 0) (gd : GoodDigest) (p : ParsedSig) (carry : Nat) (hc : carry < HMSG_T) (hf : Fr pk s)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (hgd : DigMem s gd) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 carry) : Sim s (afterDigest pk p gd carry) 187177 184177 Done := by
  refine Sim.steps (blkM v29 (by decide) s hpc trivial) 30 (by decide) (by decide) (n := 187147) (K := 184147) ?_
  have hr : p.authTopRem < 2608 * 2 ^ 80 := hp.2.2.1
  have hT : s.getMem 16776352#64 = BitVec.ofNat 64 HMSG_T := (hf.ro 70 (by decide)).trans ro_T
  have c0 : s.getMem 4240#64 = BitVec.ofNat 64 (p.authTopRem % 2 ^ 64) := hsig.top.1.trans (by
    apply BitVec.eq_of_toNat_eq; simp)
  have c1 : s.getMem 4248#64 = BitVec.ofNat 64 (p.authTopRem / 2 ^ 64) := hsig.top.2
  obtain ⟨hV', q1, q2⟩ := join_math (T := HMSG_T) rfl hr hc c0 c1 hT h8
  generalize hV : p.authTopRem * HMSG_T + carry = V at hV' q1 q2
  have x29 : (v29.res.toState s).getReg .x29 = BitVec.ofNat 64 (V * 2 ^ mBit 3 1) := q1
  have x30 : (v29.res.toState s).getReg .x30 = BitVec.ofNat 64 (V * 2 ^ mBit 3 1 / 2 ^ 64) := q2
  have pc1 : (v29.res.toState s).pc = if (!((v29.res.toState s).getReg .x30 >>> 56).ult 136#64) then PT 10 else PM 19 := rfl
  have ft : Fr pk (v29.res.toState s) := hf.same rfl fun _ => rfl
  have wt : Raw (v29.res.toState s) p := hraw.keep fun _ _ => rfl
  have gt : SigInMem (v29.res.toState s) p := sig_keep hsig fun _ _ => rfl
  have dt : DigMem (v29.res.toState s) gd := dg_keep hgd fun _ _ => rfl
  have y1 : Zero (v29.res.toState s) 0x10000 := z1
  have y2 : Zero (v29.res.toState s) 0x28000 := z2
  clear q1 q2 hT c0 c1
  generalize v29.res.toState s = t at *
  have hcmp : (t.getReg .x30 >>> 56).ult 136#64 = decide (V * 2 ^ mBit 3 1 < MERKLE_RADIX) := by
    have e19 : 2 ^ mBit 3 1 = 2 ^ 19 := rfl
    rw [x30, e19, BitVec.ult, bv_shr_ofNat_toNat _ 56 (by omega), show (136#64 : Word).toNat = 136 from rfl, show MERKLE_RADIX = 136 * 2 ^ 120 from rfl]
    congr 1; rw [eq_iff_iff]; omega
  rw [afterDigest_eq pk p gd carry V hV]
  by_cases h : V * 2 ^ mBit 3 1 < MERKLE_RADIX
  · rw [hcmp, decide_eq_true h, if_neg (by decide)] at pc1
    rw [if_pos h]
    exact slots_run HT PS _ pc1 gd p V ft wt hp gt dt h y1 y2 x29 x30
  · rw [hcmp, decide_eq_false h, if_pos (by decide)] at pc1
    rw [if_neg h]
    exact (fail_run _ pc1).mono (by decide) (by decide)

/-- Verification after the decoded digest. -/
def afterDecode (pk : PublicKey) (p : ParsedSig) (d : Option (GoodDigest × Nat)) : OracleComp HashSpec Bool :=
  match d with
  | none => pure false
  | some (gd, carry) => afterDigest pk p gd carry
/-- Verification after the first hash call. -/
def afterHash (pk : PublicKey) (p : ParsedSig) (a : BitVec 256) : OracleComp HashSpec Bool := afterDecode pk p (decodeHMsg a)

theorem carry_lt {a : BitVec 256} {gd : GoodDigest} {carry : Nat} (h : decodeHMsg a = some (gd, carry)) : carry < HMSG_T := by
  unfold decodeHMsg at h
  split at h
  · have := congrArg Prod.snd (Option.some.inj h)
    simp only at this
    rw [← this]; exact Nat.mod_lt _ (by decide)
  · cases h

/-- `check_hmsg` and `decode_hmsg_fields`. -/
theorem dig_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 20) (p : ParsedSig) (a : BitVec 256) (hf : Fr pk s) (hh : HoutAt s a)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) : Sim s (afterHash pk p a) 187854 184854 Done := by
  obtain ⟨t, k, c, hk, hc, hst, h2, h3, h4⟩ := checkHmsgV_spec codeAt_VF_VF_check_hmsg s (hpc.trans (by decide)) a hf.ro hh
  refine Sim.steps hst 73 (by omega) hc (n := 187781) (K := 184781) ?_
  unfold afterHash
  cases hd : decodeHMsg a with
  | none =>
    rw [hd] at h4
    exact (fail_run _ (h4.trans (by decide))).mono (by decide) (by decide)
  | some q =>
    obtain ⟨gd, carry⟩ := q
    rw [hd] at h4
    obtain ⟨r0, r1, r2, r3, r5⟩ := h4
    set u := t
    have hu : ∀ b, u.getMem b = s.getMem b := h3
    have fu : Fr pk u := hf.same (h2 .x2 (by decide)) hu
    obtain ⟨w, k', c', hk', hc', hst', ⟨g1, g2, g3⟩, g4⟩ := decodeHmsgFieldsV_spec codeAt_VF_decode_hmsg_fields u (r0.trans (by decide)) a gd carry
      (hout_keep hh fun b _ => hu b) fu.mt hd r2 r3 r5
    refine Sim.steps hst' 600 (by omega) hc' (n := 187181) (K := 184181) ?_
    exact (join_run HT PS w (g1.trans (by decide)) gd p carry (carry_lt hd) (fu.next (g2 .x2 (by decide)) g3 (by decide) (by decide))
      ((hraw.keep fun b _ => hu b).keep (eqOn g3 (by decide))) hp
      (sig_keep (sig_keep hsig fun b _ => hu b) (eqOn g3 (by decide))) (digMem_of g4) (zero_keep (zero_keep z1 fun b _ => hu b) (eqOn g3 (by decide)))
      (zero_keep (zero_keep z2 fun b _ => hu b) (eqOn g3 (by decide))) ((g2 .x8 (by decide)).trans r1)).mono (by decide) (by decide)

/-- The message hash. -/
theorem hash_run (HT : HtSpec) (PS : PathSpec) (s : MachineState) (hpc : s.pc = PV 0) (p : ParsedSig) (msg : Message) (hf : Fr pk s) (hmsg : MsgInMem s msg)
    (hraw : Raw s p) (hp : Encodable p) (hsig : SigInMem s p) (z1 : Zero s 0x10000) (z2 : Zero s 0x28000) :
    Sim s (hQuery (wireHMsg p.r msg) >>= afterHash pk p) 187877 184876 Done := by
  refine Sim.steps (blk v2 (by decide) s hpc trivial) 22 (by decide) (by decide) (n := 187855) (K := 184854) ?_
  have hw : MemEqOutside [(0x1000, 0x1040)] s (v2.res.toState s) := writes s _ (by decide)
  set u := v2.res.toState s with hu
  have hq : hashInput u = wireHMsg p.r msg := by
    refine hashInput_eq_mkQuery u 0x1000#64 1 le_rfl _ rfl rfl (by decide) (by decide) fun j hj => ?_
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, hsig.r0, hsig.r1, hmsg 0 (by decide), hmsg 1 (by decide), hmsg 2 (by decide), hmsg 3 (by decide), rfl]
  have hh := SimRun.of_hash (ecall_atS 19 rfl u rfl) rfl
    (hashArgumentsValid_of u 0x1000#64 0x1040#64 1 rfl rfl rfl le_rfl (by decide) (by decide) (by decide) (by decide)) hq
  refine Sim.bind (n := 1) (K := 0) (n' := 187854) (K' := 184854) (P := fun t a => t = writeHash u a) (SimRun.conseq hh le_rfl ?_) ?_
  · rintro t a c ⟨h1, rfl⟩ _
    exact ⟨h1, le_rfl⟩
  · rintro t a rfl
    have h12 : u.getReg .x12 = 0x1040#64 := rfl
    have hm : MemEqOutside [(0x1000, 0x1060)] s (writeHash u a) := fun b hb => by
      have hb' := hb _ (List.mem_singleton.mpr rfl)
      have ne : ∀ k : Nat, 0x1040 ≤ k → k < 0x1060 → b ≠ BitVec.ofNat 64 k := fun k h1 h2 he => by
        rw [he, bv_ofNat_toNat_of_lt (by omega)] at hb'; omega
      rw [writeHash_getMem_ne u a b (by rw [h12]; exact ne 0x1040 (by decide) (by decide)) (by rw [h12]; exact ne 0x1048 (by decide) (by decide))
        (by rw [h12]; exact ne 0x1050 (by decide) (by decide)) (by rw [h12]; exact ne 0x1058 (by decide) (by decide))]
      exact hw b (by simp only [List.mem_singleton, forall_eq]; omega)
    have hg : ∀ r, (writeHash u a).getReg r = u.getReg r := fun r => writeHash_regsPreserved [] u a r (by simp)
    obtain ⟨w0, w1, w2, w3⟩ := writeHash_getMem_words u a
    refine dig_run HT PS _ rfl p a (hf.next (hg .x2) hm (by decide) (by decide)) (fun i hi => ?_) (hraw.keep (eqOn hm (by decide))) hp (sig_keep hsig (eqOn hm (by decide)))
      (zero_keep z1 (eqOn hm (by decide))) (zero_keep z2 (eqOn hm (by decide)))
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    exacts [w0, w1, w2, w3]

theorem parsed_eq (msg : Message) (p : ParsedSig) : verifyParsedM pk msg p = hQuery (wireHMsg p.r msg) >>= afterHash pk p := by
  unfold verifyParsedM
  refine bind_congr fun a => ?_
  unfold afterHash
  rcases decodeHMsg a with _ | ⟨gd, carry⟩
  · rfl
  · unfold afterDecode afterDigest
    generalize authTopJoin = J
    simp only
    cases J p.authTopRem carry <;> rfl

/-- The whole program. -/
theorem all_run (UN : UnpackSpec) (HT : HtSpec) (PS : PathSpec) (msg : Message) (sig : Sig) : Sim (initialState vfSub .verify (msg, pk, sig)) (verifyIdeal pk msg sig) 256858 253857 Done := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := verify_init msg pk sig
  set s := initialState vfSub .verify (msg, pk, sig)
  obtain ⟨u, hst0, hu1, hux2, htabs, hmem, -, hu31⟩ := Rodec.vf_rodec s h1 h2 h6
  refine Sim.steps hst0 14480 (by decide) (by decide) (n := 242378) (K := 239377) ?_
  have eqall : ∀ rs : List (Nat × Nat), (∀ r ∈ rs, r.2 ≤ RO_R0) → EqOn rs s u := fun _ hle a ⟨r, hr, ha⟩ =>
    hmem a (by have := hle r hr; omega)
  have fu : Fr pk u := ⟨hux2, htabs.2.2.2.2, ⟨(hmem _ (by decide)).trans h3.1, (hmem _ (by decide)).trans h3.2⟩,
    ⟨fun i hi => (htabs.1 i hi).trans (r0_words i hi),
     fun i hi => (htabs.2.1 i hi).trans (r1_words i hi),
     fun i hi => (htabs.2.2.1 i hi).trans (r14_words i hi),
     fun i hi => (htabs.2.2.2.1 i hi).trans (mt_words i hi)⟩⟩
  have h4' : MsgInMem u msg := msg_keep h4 (eqall ioR (by decide))
  have h5' : readBuffer u 80 S_BYTES = sig := (raw_keep (eqall rawR (by decide))).trans h5
  have h7' : ∀ a : Word, 2856 ≤ a.toNat → a.toNat < RO_R0 → u.getMem a = 0 := fun a h h' => (hmem a h').trans (h7 a h h')
  obtain ⟨t, k, c, hk, hc, hst, g4⟩ := UN u sig hu1 fu.ro h5' (fu.ok (by decide)) fu.hi hu31
  refine Sim.steps hst 54500 hk hc (n := 187878) (K := 184877) ?_
  rw [verifyIdeal_eq]
  cases hd : decodeSig sig with
  | none =>
    rw [hd] at g4
    exact (fail_run _ (Eq.trans g4 (by decide))).mono (by decide) (by decide)
  | some p =>
    rw [hd] at g4
    obtain ⟨⟨g1, g2, g3⟩, g5⟩ := g4
    rw [fu.stk] at g3
    simp only
    rw [parsed_eq]
    have z : ∀ b, 2856 ≤ b → b + 0x18000 ≤ RO_R0 → Zero u b := fun b h h' a ha ha' => h7' a (by omega) (by omega)
    exact (hash_run HT PS _ (g1.trans (by decide)) p msg (fu.next (g2 .x2 (by decide)) g3 (by decide) (by decide))
      (msg_keep (s := u) h4' (eqOn g3 (by decide))) ⟨sig, (raw_keep (s := u) (eqOn g3 (by decide))).trans h5', hd⟩ (Bind2.encode_decode hd).1 g5
      (zero_keep (s := u) (z 0x10000 (by decide) (by decide)) (eqOn g3 (by decide)))
      (zero_keep (s := u) (z 0x28000 (by decide) (by decide)) (eqOn g3 (by decide)))).mono (by decide) (by decide)

end ShrincsGolfCandidate.S2769.Machine.VerifyTopP
