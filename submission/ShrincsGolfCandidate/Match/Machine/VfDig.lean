import ShrincsGolfCandidate.Match.Machine.Dig
import ShrincsGolfCandidate.Match.Machine.DigCw
import ShrincsGolfCandidate.Match.Machine.DataBoot
import ShrincsGolfCandidate.Match.Machine.VmSafe

/-! # Compact inlined Verify digest & unrank_cw proofs (`VfDig.lean`) -/

namespace ShrincsGolfCandidate.CodeW.Dig.M

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)
open ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000

/-! ### InlineV (42w `check_hmsg` and 99w `decode_hmsg_fields` for compact Verify) -/

namespace InlineV
private def CODE_check_hmsgV : List (BitVec 32) := [
  0x00000513#32, 0x0481b703#32, 0x00e75713#32, 0xc7023383#32, 0x08777c63#32, 0x0501b783#32, 0x0027d793#32, 0xc7823383#32, 0x0877f463#32, 0x0581b803#32,
  0x00185813#32, 0xca823383#32, 0x06787c63#32, 0xc8023383#32, 0x02775e33#32, 0xc9023383#32, 0x027e0e33#32, 0xc8823383#32, 0x02785eb3#32, 0x01de0e33#32,
  0xc9823383#32, 0x047e7a63#32, 0xca023383#32, 0x027e75b3#32, 0x0401bf03#32, 0x009f5693#32, 0x1ff6f693#32, 0x02700393#32, 0x02775e33#32, 0x08700393#32,
  0x027e7e33#32, 0x004e1e13#32, 0x019f5e93#32, 0x00fefe93#32, 0x01de0e33#32, 0x61800e93#32, 0x00500393#32, 0x01de6663#32, 0x138e0e13#32, 0x00600393#32,
  0x027e5633#32, 0x00100513#32, 0x00008067#32]
private def CODE_decode_hmsg_fieldsV : List (BitVec 32) := [
  0x0401b703#32, 0x0481b783#32, 0x00e7d513#32, 0x02700393#32, 0x02757e33#32, 0x007e1e13#32, 0x01275e93#32, 0x07fefe93#32, 0x01de0e33#32, 0x2c018e93#32,
  0x00500393#32, 0x01de6663#32, 0x3c0e0e13#32, 0x00600393#32, 0x027e5833#32, 0x1ff77e13#32, 0x0fc1b423#32, 0x0f01b823#32, 0x0ed1bc23#32, 0x10c1b023#32,
  0x00981e93#32, 0x01de6e33#32, 0x01369e93#32, 0x01de6e33#32, 0x01c61e93#32, 0x01de6e33#32, 0x0fc1b023#32, 0x13863e13#32, 0x41c383b3#32, 0x1071bc23#32,
  0x01d75e13#32, 0xfff00e93#32, 0x007e9eb3#32, 0xfffece93#32, 0x01de7e33#32, 0x11c1b823#32, 0x02375313#32, 0x03279e93#32, 0x015ede93#32, 0x01d36333#32,
  0x0501b703#32, 0x00377e93#32, 0x02be9e93#32, 0x01d36333#32, 0x0581b783#32, 0x0017fe93#32, 0x02de9e93#32, 0x01d36333#32, 0x40018813#32, 0x07080893#32,
  0x01080f13#32, 0x00400393#32, 0x00f00f93#32, 0x01f37eb3#32, 0x00735333#32, 0x01d83023#32, 0x09c83023#32, 0x007e1e33#32, 0x01de6e33#32, 0x1ffe7e13#32,
  0x00880813#32, 0x01e81663#32, 0xfff38393#32, 0x001fdf93#32, 0xfd186ae3#32, 0x00683023#32, 0x09c83023#32, 0x49118393#32, 0x02755333#32, 0x0ff00393#32,
  0x00ffeeb7#32, 0x02737e33#32, 0x02735333#32, 0x01de0e33#32, 0x4f0e4e03#32, 0x09c83823#32, 0x02737e33#32, 0x02735333#32, 0x01de0e33#32, 0x5f0e4e03#32,
  0x09c83c23#32, 0x02737e33#32, 0x01de0e33#32, 0x6f0e4e03#32, 0x11c83023#32, 0x0a080813#32, 0x00275313#32, 0x03080f13#32, 0x06080f93#32, 0x02737e33#32,
  0x02735333#32, 0x004e0e33#32, 0x970e4e03#32, 0x01c83023#32, 0x00880813#32, 0xffe864e3#32, 0x0017d313#32, 0x030f0f13#32, 0xfdf86ee3#32, 0x00008067#32]

def CODE_check_hmsgI : List (BitVec 32) := CODE_check_hmsgV.take 42
def CODE_decode_hmsg_fieldsI : List (BitVec 32) := CODE_decode_hmsg_fieldsV.take 99

private def ckA : List (BitVec 32) := CODE_check_hmsgV.take 5
private def ckB : List (BitVec 32) := (CODE_check_hmsgV.drop 5).take 4
private def ckC : List (BitVec 32) := (CODE_check_hmsgV.drop 9).take 4
private def ckD : List (BitVec 32) := (CODE_check_hmsgV.drop 13).take 9
private def ckE : List (BitVec 32) := (CODE_check_hmsgV.drop 22).take 16
private def ckF : List (BitVec 32) := (CODE_check_hmsgV.drop 38).take 2
private def ckG : List (BitVec 32) := (CODE_check_hmsgV.drop 40).take 2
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

/-- Rejection. -/
theorem ck_fail {image : Image} {p : Word} (s t : MachineState) (hpc : t.pc = p + BitVec.ofNat 64 (4 * 42)) (hr : RegsPreserved leafClob s t)
    (hm : ∀ m, t.getMem m = s.getMem m) (h10 : t.getReg .x10 = 0#64) :
    ∃ u, Steps image t 0 0 u ∧ (u.pc = p + BitVec.ofNat 64 (4 * 42) ∧ RegsPreserved leafClob s u ∧ MemEqOutside [] s u) ∧ u.getReg .x10 = 0#64 :=
  ⟨t, Steps.refl t, ⟨hpc, hr, fun m _ => hm m⟩, h10⟩

/-- Acceptance: entered at the last check, which holds. -/
theorem ck_good {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsgI) (s t : MachineState) (hpc : t.pc = p + BitVec.ofNat 64 (4 * 22)) (hr : RegsPreserved leafClob s t)
    (hm : ∀ m, t.getMem m = s.getMem m) (a : BitVec 256) (G : Nat) (hG : G < 2 ^ 64) (hro : ConstAt s) (hout : HoutAt s a) (hgp : t.getReg .x3 = 0x1000#64) (htp : t.getReg .x4 = 0x1000000#64)
    (h14 : t.getReg .x14 = BitVec.ofNat 64 (dgF1 a)) (h28 : t.getReg .x28 = BitVec.ofNat 64 G) :
    ∃ u k cyc, k ≤ 21 ∧ cyc ≤ 32 ∧ Steps image t k cyc u ∧ (u.pc = p + BitVec.ofNat 64 (4 * 42) ∧ RegsPreserved leafClob s u ∧ MemEqOutside [] s u) ∧ u.getReg .x10 = 1#64 ∧ u.getReg .x11 = BitVec.ofNat 64 (G % HMSG_T) ∧
      u.getReg .x12 = BitVec.ofNat 64 (pick 312 (dgV3 a)) ∧ u.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := id hro
  obtain ⟨f1, f2, f3, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := (hm _).trans (hout_dw hout 0 (by decide))
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 22 16 rfl (by decide) ckSymE ckIndE rfl t hpc (by
    simp only [Result.obligs, ckSymE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp, htp]; decide)
  replace r1 : RegsPreserved leafClob t t1 := r1 _ rfl
  have e11 : t1.getReg .x11 = BitVec.ofNat 64 (G % HMSG_T) := by
    rw [v1]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, htp, h28, BitVec.reduceAdd]
    rw [hm, c6, rv64_remu_ofNat _ _ hG (by decide) (by decide)]
  have e13 : t1.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
    rw [v1]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, hgp, BitVec.reduceAdd]
    rw [w0, show (9#64 : Word).toNat % 64 = 9 from rfl, shr_nat 9 l0]
    refine (and_nat 9 (by decide) (by omega)).trans (congrArg _ ?_)
    omega
  have hV : dgV3 a = dgF1 a / 39 % 135 * 2 ^ 4 + dw a 0 / 2 ^ 25 % 2 ^ 4 := by unfold dgV3; omega
  have hV3 := dgV3_lt a
  have e28 : rv64_remu (rv64_divu (t.getReg .x14) 39#64) 135#64 <<< 4 + (t.getMem (t.getReg .x3 + 64#64) >>> 25 &&& 15#64) = BitVec.ofNat 64 (dgV3 a) := by
    rw [h14, hgp, show (0x1000#64 : Word) + 64#64 = 0x1040#64 from rfl, w0, shr_nat 25 l0, rv64_divu_ofNat _ 39 (by omega) (by decide) (by decide), rv64_remu_ofNat _ 135 (by omega) (by decide) (by decide), shl_nat 4 (by decide) (by omega)]
    rw [show (15#64 : Word) = BitVec.ofNat 64 (2 ^ 4 - 1) from rfl, and_nat 4 (by decide) (by omega), bv_ofNat_add, hV]
  have f28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV3 a) := (v1 _).trans e28
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV3 a < 1560 then 40 else 38) := by
    have e : (rv64_remu (rv64_divu (t.getReg .x14) 39#64) 135#64 <<< 4 + (t.getMem (t.getReg .x3 + 64#64) >>> 25 &&& 15#64)).ult 1560#64 = decide (dgV3 a < 1560) := by
      rw [e28]; exact bv_ult_nat (by omega) (by decide)
    rw [p1]
    simp only [ckSymE.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.reduceToNat, Nat.reduceMod, e, decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  have hm1 : ∀ m, t1.getMem m = s.getMem m := fun m => (m1 m).trans (hm m)
  have r01 : RegsPreserved leafClob s t1 := hr.trans r1 (fun _ h => h) (fun _ h => h)
  -- deep or shallow leaf
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, B, e7, e28', hB0, hB, hval⟩ : ∃ t2 n2, n2 ≤ 2 ∧ Steps image t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 40) ∧ RegsPreserved [.x7, .x28] t1 t2 ∧
      (∀ m, t2.getMem m = t1.getMem m) ∧ ∃ B, t2.getReg .x7 = BitVec.ofNat 64 B ∧
        t2.getReg .x28 = BitVec.ofNat 64 (dgV3 a + if dgV3 a < 1560 then 0 else 312) ∧ 0 < B ∧ B < 7 ∧ pick 312 (dgV3 a) = (dgV3 a + if dgV3 a < 1560 then 0 else 312) / B := by
    have hpk : pick 312 (dgV3 a) = if dgV3 a < 1560 then dgV3 a / 5 else 312 + (dgV3 a - 1560) / 6 := rfl
    rw [hpk]
    by_cases h : dgV3 a < 1560
    · rw [if_pos h] at p1'
      simp only [if_pos h, Nat.add_zero]
      exact ⟨t1, 0, by omega, Steps.refl _, p1', fun _ _ => rfl, fun _ => rfl, 5, v1 _, f28, by decide, by decide, rfl⟩
    · rw [if_neg h] at p1'
      simp only [if_neg h]
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := plain_block hc 38 2 rfl (by decide) ckSymF ckIndF rfl rfl t1 p1'
      refine ⟨t2, 2, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [ckSymF.res, E.eval])), r2 _ rfl, m2, 6, v2 _, ?_, by decide, by decide, by omega⟩
      rw [v2]; simp only [ckSymF.res, RegFile.get, E.eval, BinOp.eval, f28, bv_ofNat_add]
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 40 2 rfl (by decide) ckSymG ckIndG rfl rfl t2 p2
  replace r3 : RegsPreserved [.x10, .x12] t2 t3 := r3 _ rfl
  replace p3 : t3.pc = p + BitVec.ofNat 64 (4 * 42) := p3.trans (bv_reloc_off p _ _ _ (by simp [ckSymG.res, E.eval]))
  have r03 : RegsPreserved leafClob s t3 := (r01.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
  refine ⟨_, _, _, ?_, ?_, (s1.trans s2).trans s3, ⟨p3, fun r h => r03 r h, fun m _ => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [ckSymE.res, ckSymG.res]; omega
  · simp only [ckSymE.res, ckSymG.res]; omega
  · exact (m3 m).trans ((m2 m).trans (hm1 m))
  · exact v3 _
  · rw [r3 _ (by decide), r2 _ (by decide), e11]
  · rw [v3, hval]; simp only [ckSymG.res, RegFile.get, E.eval, BinOp.eval]
    rw [e7, e28', rv64_divu_ofNat _ _ (by split_ifs <;> omega) hB0 (by omega)]
  · rw [r3 _ (by decide), r2 _ (by decide), e13]

theorem checkHmsg_runI {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsgI) (s : MachineState) (hpc : s.pc = p)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (a : BitVec 256) (hro : ConstAt s) (hout : HoutAt s a) :
    ∃ u k cyc, k ≤ 50 ∧ cyc ≤ 63 ∧ Steps image s k cyc u ∧ (u.pc = p + BitVec.ofNat 64 (4 * 42) ∧ RegsPreserved leafClob s u ∧ MemEqOutside [] s u) ∧
      match dec ok60 a with
      | none => u.getReg .x10 = 0#64
      | some (gd, carry) => u.getReg .x10 = 1#64 ∧ u.getReg .x11 = BitVec.ofNat 64 carry ∧ u.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧ u.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := id hro
  obtain ⟨f1, f2, f3, -⟩ := dg_fields a
  have l1 := dw_lt a 1
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  have hbad : ∀ t k cyc, k ≤ 26 → cyc ≤ 35 → Steps image s k cyc t → t.pc = p + BitVec.ofNat 64 (4 * 42) → RegsPreserved leafClob s t → (∀ m, t.getMem m = s.getMem m) → t.getReg .x10 = 0#64 → ¬ dgOK a →
      ∃ t k cyc, k ≤ 50 ∧ cyc ≤ 63 ∧ Steps image s k cyc t ∧ (t.pc = p + BitVec.ofNat 64 (4 * 42) ∧ RegsPreserved leafClob s t ∧ MemEqOutside [] s t) ∧
        match dec ok60 a with
        | none => t.getReg .x10 = 0#64
        | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
    intro t k cyc hk hcyc st pt rt mt h10 hno
    obtain ⟨u, su, ru, vu⟩ := ck_fail s t pt rt mt h10
    refine ⟨u, _, _, by omega, by omega, st.trans su, ru, ?_⟩
    rw [dec, if_neg fun h => hno ((ok_iff a).1 h)]; exact vu
  -- first field
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 0 5 rfl (by decide) ckSymA ckIndA rfl s (hpc.trans (BitVec.add_zero p).symm) (by
    simp only [Result.obligs, ckSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp, htp]; decide)
  replace r1 : RegsPreserved leafClob s t1 := r1 _ rfl
  have e10 : t1.getReg .x10 = 0#64 := v1 _
  have e14 : t1.getReg .x14 = BitVec.ofNat 64 (dgF1 a) := by
    rw [v1, f1, ← shr_nat 14 l1, ← hout_dw hout 1 (by decide)]; simp only [ckSymA.res, RegFile.get, E.eval, BinOp.eval, hgp, BitVec.reduceAdd]; rfl
  have g3 : t1.getReg .x3 = 0x1000#64 := (r1 .x3 (by decide)).trans hgp
  have g4 : t1.getReg .x4 = 0x1000000#64 := (r1 .x4 (by decide)).trans htp
  have g7 : t1.getReg .x7 = BitVec.ofNat 64 (HMSG_Q1 * HMSG_BASE) := by
    rw [v1]; simp only [ckSymA.res, RegFile.get, E.eval, BinOp.eval, htp, BitVec.reduceAdd]; exact c0
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgF1 a < HMSG_Q1 * HMSG_BASE then 5 else 42) := by
    have e : (t1.getReg .x14).ult (t1.getReg .x7) = decide (dgF1 a < HMSG_Q1 * HMSG_BASE) := by rw [e14, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (!(t1.getReg .x14).ult (t1.getReg .x7)) = true then 0x10a8#64 else 0x1014#64) + (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]
    by_cases h : dgF1 a < HMSG_Q1 * HMSG_BASE
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  by_cases h1 : dgF1 a < HMSG_Q1 * HMSG_BASE
  swap
  · rw [if_neg h1] at p1'
    exact hbad t1 _ _ (by decide) (by decide) s1 p1' r1 m1 e10 fun h => h1 h.1
  rw [if_pos h1] at p1'
  -- second field
  obtain ⟨t2, s2, v2, p2, r2, m2⟩ := read_block hc 5 4 rfl (by decide) ckSymB ckIndB rfl t1 p1' (by
    simp only [Result.obligs, ckSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g3, g4]; decide)
  replace r2 : RegsPreserved [.x7, .x15] t1 t2 := r2 _ rfl
  have e15 : t2.getReg .x15 = BitVec.ofNat 64 (dgF2 a) := by
    rw [v2, f2, ← shr_nat 2 l2, ← hout_dw hout 2 (by decide), ← m1]; simp only [ckSymB.res, RegFile.get, E.eval, BinOp.eval, g3, BitVec.reduceAdd]; rfl
  have g7 : t2.getReg .x7 = BitVec.ofNat 64 (HMSG_Q2 * HMSG_MID) := by
    rw [v2, ← c1, ← m1]; simp only [ckSymB.res, RegFile.get, E.eval, BinOp.eval, g4, BitVec.reduceAdd]
  have p2' : t2.pc = p + BitVec.ofNat 64 (4 * if dgF2 a < HMSG_Q2 * HMSG_MID then 9 else 42) := by
    have e : (t2.getReg .x15).ult (t2.getReg .x7) = decide (dgF2 a < HMSG_Q2 * HMSG_MID) := by rw [e15, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t2.pc = (if (!(t2.getReg .x15).ult (t2.getReg .x7)) = true then 0x1094#64 else 0x1010#64) + (p + BitVec.ofNat 64 (4 * 5) - 0x1000#64) := by rw [p2, v2, v2]; rfl
    rw [e', e]
    by_cases h : dgF2 a < HMSG_Q2 * HMSG_MID
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r02 : RegsPreserved leafClob s t2 := r1.trans r2 (fun _ h => h) (by decide)
  have m02 : ∀ m, t2.getMem m = s.getMem m := fun m => (m2 m).trans (m1 m)
  replace e10 : t2.getReg .x10 = 0#64 := (r2 .x10 (by decide)).trans e10
  by_cases h2 : dgF2 a < HMSG_Q2 * HMSG_MID
  swap
  · rw [if_neg h2] at p2'
    exact hbad t2 _ _ (by decide) (by decide) (s1.trans s2) p2' r02 m02 e10 fun h => h2 h.2.1
  rw [if_pos h2] at p2'
  -- third field
  replace g3 := (r2 .x3 (by decide)).trans g3
  replace g4 := (r2 .x4 (by decide)).trans g4
  replace e14 := (r2 .x14 (by decide)).trans e14
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := read_block hc 9 4 rfl (by decide) ckSymC ckIndC rfl t2 p2' (by
    simp only [Result.obligs, ckSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g3, g4]; decide)
  replace r3 : RegsPreserved [.x7, .x16] t2 t3 := r3 _ rfl
  have e16 : t3.getReg .x16 = BitVec.ofNat 64 (dgF3 a) := by
    rw [v3, f3, ← shr_nat 1 l3, ← hout_dw hout 3 (by decide), ← m02]; simp only [ckSymC.res, RegFile.get, E.eval, BinOp.eval, g3, BitVec.reduceAdd]; rfl
  have g7 : t3.getReg .x7 = BitVec.ofNat 64 (HMSG_Q3 * HMSG_MID) := by
    rw [v3, ← c7, ← m02]; simp only [ckSymC.res, RegFile.get, E.eval, BinOp.eval, g4, BitVec.reduceAdd]
  have p3' : t3.pc = p + BitVec.ofNat 64 (4 * if dgF3 a < HMSG_Q3 * HMSG_MID then 13 else 42) := by
    have e : (t3.getReg .x16).ult (t3.getReg .x7) = decide (dgF3 a < HMSG_Q3 * HMSG_MID) := by rw [e16, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t3.pc = (if (!(t3.getReg .x16).ult (t3.getReg .x7)) = true then 0x1084#64 else 0x1010#64) + (p + BitVec.ofNat 64 (4 * 9) - 0x1000#64) := by rw [p3, v3, v3]; rfl
    rw [e', e]
    by_cases h : dgF3 a < HMSG_Q3 * HMSG_MID
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r03 : RegsPreserved leafClob s t3 := r02.trans r3 (fun _ h => h) (by decide)
  have m03 : ∀ m, t3.getMem m = s.getMem m := fun m => (m3 m).trans (m02 m)
  replace e10 : t3.getReg .x10 = 0#64 := (r3 .x10 (by decide)).trans e10
  by_cases h3 : dgF3 a < HMSG_Q3 * HMSG_MID
  swap
  · rw [if_neg h3] at p3'
    exact hbad t3 _ _ (by decide) (by decide) ((s1.trans s2).trans s3) p3' r03 m03 e10 fun h => h3 h.2.2.1
  rw [if_pos h3] at p3'
  -- the gate
  replace g3 := (r3 .x3 (by decide)).trans g3
  replace g4 := (r3 .x4 (by decide)).trans g4
  replace e14 := (r3 .x14 (by decide)).trans e14
  have hG : dgGate a < 2 ^ 64 := by
    have a1 : dgF1 a / HMSG_BASE < 2 ^ 30 := (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (by decide))))
    have a2 : dgF3 a / HMSG_MID < 2 ^ 63 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
    have a3 : HMSG_Q3 < 2 ^ 30 := by decide
    have a4 := Nat.mul_le_mul a1.le a3.le
    unfold dgGate; omega
  obtain ⟨t4, s4, v4, p4, r4, m4⟩ := read_block hc 13 9 rfl (by decide) ckSymD ckIndD rfl t3 p3' (by
    simp only [Result.obligs, ckSymD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g4]; decide)
  replace r4 : RegsPreserved [.x7, .x28, .x29] t3 t4 := r4 _ rfl
  have e28 : t4.getReg .x28 = BitVec.ofNat 64 (dgGate a) := by
    rw [v4]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g4, BitVec.reduceAdd, m03, c2, c3, c4, e14, e16]
    rw [rv64_divu_ofNat _ HMSG_BASE (by omega) (by decide) (by decide), rv64_divu_ofNat _ HMSG_MID (by omega) (by decide) (by decide), bv_ofNat_mul, bv_ofNat_add]; rfl
  have g7 : t4.getReg .x7 = BitVec.ofNat 64 (HMSG_K * HMSG_T) := by
    rw [v4, ← c5, ← m03]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g4, BitVec.reduceAdd]
  have p4' : t4.pc = p + BitVec.ofNat 64 (4 * if dgGate a < HMSG_K * HMSG_T then 22 else 42) := by
    have e : (t4.getReg .x28).ult (t4.getReg .x7) = decide (dgGate a < HMSG_K * HMSG_T) := by rw [e28, g7]; exact bv_ult_nat hG (by decide)
    have e' : t4.pc = (if (!(t4.getReg .x28).ult (t4.getReg .x7)) = true then 0x1074#64 else 0x1024#64) + (p + BitVec.ofNat 64 (4 * 13) - 0x1000#64) := by rw [p4, v4, v4]; rfl
    rw [e', e]
    by_cases h : dgGate a < HMSG_K * HMSG_T
    · rw [if_pos h, decide_eq_true h, Bool.not_true, if_neg Bool.false_ne_true]; exact bv_reloc_off p _ _ _ (by decide)
    · rw [if_neg h, decide_eq_false h, Bool.not_false, if_pos rfl]; exact bv_reloc_off p _ _ _ (by decide)
  have r04 : RegsPreserved leafClob s t4 := r03.trans r4 (fun _ h => h) (by decide)
  have m04 : ∀ m, t4.getMem m = s.getMem m := fun m => (m4 m).trans (m03 m)
  have s04 := ((s1.trans s2).trans s3).trans s4
  replace e10 : t4.getReg .x10 = 0#64 := (r4 .x10 (by decide)).trans e10
  by_cases h4 : dgGate a < HMSG_K * HMSG_T
  swap
  · rw [if_neg h4] at p4'
    exact hbad t4 _ _ (by decide) (by decide) s04 p4' r04 m04 e10 fun h => h4 h.2.2.2
  rw [if_pos h4] at p4'
  obtain ⟨u, k, cyc, hk, hcyc, su, ru, e10, e11, e12, e13⟩ := ck_good hc s t4 p4' r04 m04 a (dgGate a) hG hro hout ((r4 _ (by decide)).trans g3) ((r4 _ (by decide)).trans g4)
    ((r4 _ (by decide)).trans e14) e28
  refine ⟨u, _, _, ?_, ?_, s04.trans su, ru, ?_⟩
  · simp only [ckSymA.res, ckSymB.res, ckSymC.res, ckSymD.res]; omega
  · simp only [ckSymA.res, ckSymB.res, ckSymC.res, ckSymD.res]; omega
  · rw [dec, if_pos ((ok_iff a).2 ⟨h1, h2, h3, h4⟩), gate_eq]; exact ⟨e10, e11, e12, e13⟩

end InlineV

abbrev CODE_check_hmsgI := InlineV.CODE_check_hmsgI
abbrev CODE_decode_hmsg_fieldsI := InlineV.CODE_decode_hmsg_fieldsI
abbrev checkHmsg_runI := @InlineV.checkHmsg_runI


end ShrincsGolfCandidate.CodeW.Dig.M

namespace ShrincsGolfCandidate.S2769.Machine.Dig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000

private theorem wof {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := bv_ofNat_toNat_of_lt h
private theorem adr_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => by
  have := congrArg BitVec.toNat e; rw [wof ha, wof hb] at this; exact h this

/-! ### InlineV (24-word inlined `unrank_cw` for compact Verify) -/

namespace InlineV
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.NibbleTail
def cwIn (q e : Nat) : Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, _, _ => none
  | f + 1, k, d =>
    if d ≤ e ∧ 832 + 32 * q + (e - d) < 1424 then
      if k < rob (832 + 32 * q + (e - d)) then some (k, d, 2)
      else (cwIn q e f (k - rob (832 + 32 * q + (e - d))) (d + 1)).map fun x => (x.1, x.2.1, x.2.2 + 6)
    else none

/-- Outer loop: the digits from number `i` on, and the steps. -/
def cwOut (r n q : Nat) : Nat → Nat → Nat → Nat → Option (List Nat × Nat)
  | 0, _, _, _ => none
  | f + 1, i, e, k =>
    if i < 4 ∧ e < 256 ∧ k < 256 then
      match cwIn (q + i) e 20 k 0 with
      | none => none
      | some (k', d, st) =>
        if d ≤ e then
          if i + 1 < n then (cwOut r n q f (i + 1) (e - d) k').map fun x => (d :: x.1, x.2 + (st + 8))
          else some ([d], st + 8)
        else none
    else none

/-- The whole routine. -/
def cwRun (r k : Nat) : Option (List Nat × Nat) := cwOut r (rob (712 + 8 * r + 4)) (rob (712 + 8 * r + 6)) 4 0 (rob (712 + 8 * r + 5)) k

/-- Result and step count are right for all 1047 words. -/
def cwCheck (r : Nat) : Bool :=
  (rob (712 + 8 * r + 4) == (CodeW.caps r).length) &&
  (List.range (CodeW.plainN r)).map (fun k => match cwRun r k with | some (ds, st) => if st ≤ 280 then some ds else none | none => none) == (CodeW.plainWords r).map some

theorem cwCheck_all : ∀ r < 15, cwCheck r = true := by decide +kernel

theorem lbu_ro_psteps {image : Image} {P : Word → Prop} {p : Word} {code : List (BitVec 32)} (hc : CodeAt image p code)
    (idx : Nat) {w : BitVec 32} (hw : code[idx]? = some w)
    {rd rs : Reg} {off : BitVec 12} (hd : decodeInstruction w = some (.base (.LBU rd rs off))) (hrd : rd ≠ .x0)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx)) (hP : P (p + BitVec.ofNat 64 (4 * idx)))
    (hro : VfRodataAt s) {a : Nat} (ha : a < 1424) (hlo : 712 ≤ a) (hA : s.getReg rs + signExtend12 off = BitVec.ofNat 64 (RODATA_LO + a)) :
    ∃ t, PSteps image P s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * (idx + 1)) ∧ RegsPreserved [rd] s t ∧ t.getReg rd = BitVec.ofNat 64 (rob a) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have st := PSteps.of_lbu (P := P) (hpc ▸ hP) ((CodeAt.fetch_at hc idx w hw s hpc).trans hd)
    (accessValid_of_nat _ _ (by rw [hA, wof (by omega)]; omega) (by omega))
    (by rw [hA]; exact safeRange_hi_1 (by unfold VM_HI; omega) (by omega))
  rw [hA, ro_byte_vf hro ha hlo] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc]; congr 1; exact bv_ofNat_add _ 4
  · rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s rd r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq hrd
  · simp

def CODE_unrank_cwI : List (BitVec 32) := [0x24018993#32, 0xdb020913#32, 0x000a8d13#32, 0x005ccd83#32, 0x006cce03#32, 0x005e1e13#32, 0x01c90933#32, 0x01b90f33#32, 0x00000e93#32, 0x000f4f83#32, 0x01f5ea63#32, 0x41f585b3#32, 0x001e8e93#32, 0xffff0f13#32, 0xfedff06f#32, 0x01d9b023#32, 0x00898993#32, 0x41dd8db3#32, 0x02090913#32, 0xfffd0d13#32, 0xfc0d16e3#32]

private def cwA : List (BitVec 32) := CODE_unrank_cwI.take 3
private def cwB : List (BitVec 32) := (CODE_unrank_cwI.drop 5).take 2
private def cwC : List (BitVec 32) := (CODE_unrank_cwI.drop 7).take 2
private def cwH : List (BitVec 32) := (CODE_unrank_cwI.drop 10).take 1
private def cwI : List (BitVec 32) := (CODE_unrank_cwI.drop 11).take 4
private def cwJ : List (BitVec 32) := (CODE_unrank_cwI.drop 15).take 6
shrincs_block cwSymA := symRun {} cwA 0x1000#64 30
shrincs_block cwSymB := symRun {} cwB 0x1000#64 30
shrincs_block cwSymC := symRun {} cwC 0x1000#64 30
shrincs_block cwSymH := symRun {} cwH 0x1000#64 30
shrincs_block cwSymI := symRun {} cwI 0x1000#64 30
shrincs_block cwSymJ := symRun {} cwJ 0x1000#64 30
private theorem cwIndA : allPcIndep cwA = true := rfl
private theorem cwIndB : allPcIndep cwB = true := rfl
private theorem cwIndC : allPcIndep cwC = true := rfl
private theorem cwIndH : allPcIndep cwH = true := rfl
private theorem cwIndI : allPcIndep cwI = true := rfl
private theorem cwIndJ : allPcIndep cwJ = true := rfl



theorem plain_block_psteps {image : Image} {P : Word → Prop} {p : Word} {code sub : List (BitVec 32)} {res : Result} {fuel : Nat}
    (hc : CodeAt image p code) (idx len : Nat) (hs : (code.drop idx).take len = sub)
    (hlen : idx + len ≤ code.length) (hrun : symRun {} sub 0x1000#64 fuel = some res) (hind : allPcIndep sub = true)
    (hobl : res.st.obl = []) (hmem : res.st.mem = [])
    (hP : ∀ i < sub.length, P ((p + BitVec.ofNat 64 (4 * idx)) + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx)) (hcs : symRunConstSafe {} sub 0x1000#64 fuel SymState.init = true := by decide) :
    ∃ t, PSteps image P s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧ t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧ ∀ m, t.getMem m = s.getMem m :=
  ⟨_, symRun_psteps_reloc hrun hind (hs ▸ CodeAt.sub hc idx len hlen) hP s hpc (by rw [Result.obligsSafe, hobl]; trivial) hcs,
    fun r => SymState.toState_getReg .., rfl, fun _ h => SymState.regsPreserved h s _, SymState.memEq_of_nil hmem s _⟩

theorem read_block_psteps {image : Image} {P : Word → Prop} {p : Word} {code sub : List (BitVec 32)} {res : Result} {fuel : Nat}
    (hc : CodeAt image p code) (idx len : Nat) (hs : (code.drop idx).take len = sub)
    (hlen : idx + len ≤ code.length) (hrun : symRun {} sub 0x1000#64 fuel = some res) (hind : allPcIndep sub = true)
    (hmem : res.st.mem = [])
    (hP : ∀ i < sub.length, P ((p + BitVec.ofNat 64 (4 * idx)) + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx)) (hobl : res.obligsSafe s) (hcs : symRunConstSafe {} sub 0x1000#64 fuel SymState.init = true := by decide) :
    ∃ t, PSteps image P s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧ t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧ ∀ m, t.getMem m = s.getMem m :=
  ⟨_, symRun_psteps_reloc hrun hind (hs ▸ CodeAt.sub hc idx len hlen) hP s hpc hobl hcs,
    fun r => SymState.toState_getReg .., rfl, fun _ h => SymState.regsPreserved h s _, SymState.memEq_of_nil hmem s _⟩


/-- The inner loop (words 9..14). -/
theorem cw_in {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cwI) (hP : ∀ i < 21, P (p + BitVec.ofNat 64 (4 * i))) (q e : Nat) (he : e < 256) :
    ∀ f k d k' d' st, k < 256 → cwIn q e f k d = some (k', d', st) → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 9) → VfRodataAt s →
      s.getReg .x30 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * q + (e - d))) → s.getReg .x29 = BitVec.ofNat 64 d →
      s.getReg .x11 = BitVec.ofNat 64 k →
      ∃ t, PSteps image P s st st t ∧ t.pc = p + BitVec.ofNat 64 (4 * 15) ∧ RegsPreserved [.x11, .x29, .x30, .x31] s t ∧
        t.getReg .x11 = BitVec.ofNat 64 k' ∧ t.getReg .x29 = BitVec.ofNat 64 d' ∧ ∀ m, t.getMem m = s.getMem m := by
  have hk : RODATA_LO = 0xfffa70 := rfl
  intro f
  induction f with
  | zero => intro k d k' d' st _ h; simp [cwIn] at h
  | succ f ih =>
    intro k d k' d' st hk256 h s hpc hro h30 h29 h11
    rw [cwIn] at h
    by_cases hg : d ≤ e ∧ 832 + 32 * q + (e - d) < 1424
    swap
    · rw [if_neg hg] at h; cases h
    rw [if_pos hg] at h
    obtain ⟨t2, s2, p2, r2, e31, m2⟩ := lbu_ro_psteps hc 9 rfl (rd := .x31) (rs := .x30) (off := 0#12) rfl (by decide) s hpc (hP 9 (by decide)) hro hg.2 (by omega) ((BitVec.add_zero _).trans h30)
    obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block_psteps hc 10 1 rfl (by decide) cwSymH cwIndH rfl rfl (hP_sub (k := 10) (m := 1) hP (by decide)) t2 p2
    replace r3 : RegsPreserved [] t2 t3 := r3 _ rfl
    have hC := rob_lt (832 + 32 * q + (e - d))
    generalize rob (832 + 32 * q + (e - d)) = C at *
    have r13 : RegsPreserved [.x31] s t3 := r2.trans r3 (fun _ h => h) (by decide)
    have p3' : t3.pc = p + BitVec.ofNat 64 (4 * if k < C then 15 else 11) := by
      rw [p3]
      simp only [cwSymH.res, E.eval, CmpOp.eval, e31, (r2 .x11 (by decide)).trans h11, bv_ult_nat (by omega : k < 2 ^ 64) (by omega : C < 2 ^ 64), decide_eq_true_eq]
      split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
    have mm : ∀ m, t3.getMem m = s.getMem m := fun m => (m3 m).trans (m2 m)
    split_ifs at h with hlt
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [if_pos hlt] at p3'
      exact ⟨t3, s2.trans s3, p3', r13.mono (by decide), (r13 _ (by decide)).trans h11, (r13 _ (by decide)).trans h29, mm⟩
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨⟨k1, d1, st1⟩, h, hx⟩ := h
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      rw [if_neg hlt] at p3'
      have hd1 : d + 1 ≤ e := by
        cases f with
        | zero => simp [cwIn] at h
        | succ f' =>
          rw [cwIn] at h
          by_contra hc'; rw [if_neg (fun h' => hc' h'.1)] at h; cases h
      obtain ⟨t4, s4, v4, p4, r4, m4⟩ := plain_block_psteps hc 11 4 rfl (by decide) cwSymI cwIndI rfl rfl (hP_sub (k := 11) (m := 4) hP (by decide)) t3 p3'
      replace r4 : RegsPreserved [.x11, .x29, .x30] t3 t4 := r4 _ rfl
      have f29 : t4.getReg .x29 = BitVec.ofNat 64 (d + 1) := by
        rw [v4]; simp only [cwSymI.res, RegFile.get, E.eval, BinOp.eval]
        rw [r13 .x29 (by decide), h29]; exact bv_ofNat_add _ 1
      have f11 : t4.getReg .x11 = BitVec.ofNat 64 (k - C) := by
        rw [v4]; simp only [cwSymI.res, RegFile.get, E.eval, BinOp.eval]
        rw [r13 .x11 (by decide), h11, r3 .x31 (by decide), e31, bv_ofNat_sub (by omega) (by omega)]
      have f30 : t4.getReg .x30 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * q + (e - (d + 1)))) := by
        rw [v4]; simp only [cwSymI.res, RegFile.get, E.eval, BinOp.eval]
        rw [r13 .x30 (by decide), h30]
        rw [show RODATA_LO + (832 + 32 * q + (e - d)) = RODATA_LO + (832 + 32 * q + (e - (d + 1))) + 1 by omega]
        exact bv_add_neg_one (by omega)
      have p4' : t4.pc = p + BitVec.ofNat 64 (4 * 9) := p4.trans (bv_reloc_off p _ _ _ (by simp [cwSymI.res, E.eval]))
      obtain ⟨t5, s5, p5, r5, e11, e29', m5⟩ := ih _ _ _ _ _ (by omega) h t4 p4' ⟨fun i hi => (m4 _).trans ((mm _).trans (hro.1 i hi)), fun i h1 h2 => (m4 _).trans ((mm _).trans (hro.2 i h1 h2))⟩ f30 f29 f11
      exact ⟨t5, (((s2.trans s3).trans s4).trans s5).of_eq (by simp only [cwSymH.res, cwSymI.res]; omega) (by simp only [cwSymH.res, cwSymI.res]; omega),
        p5, (r13.trans r4 (by decide) (by decide)).trans r5 (fun _ h => h) (fun _ h => h), e11, e29', fun m => (m5 m).trans ((m4 m).trans (mm m))⟩

/-- Registers at the head of the outer loop (word 7). -/
structure CwSt (t : MachineState) (n q i e k : Nat) : Prop where
  x11 : t.getReg .x11 = BitVec.ofNat 64 k
  x26 : t.getReg .x26 = BitVec.ofNat 64 (n - i)
  x27 : t.getReg .x27 = BitVec.ofNat 64 e
  x18 : t.getReg .x18 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * (q + i)))
  x19 : t.getReg .x19 = BitVec.ofNat 64 (0x1240 + 8 * i)

def cwClob : List Reg := [.x11, .x18, .x19, .x26, .x27, .x28, .x29, .x30, .x31]

/-- One turn of the outer loop. -/
theorem cw_turn {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cwI) (hP : ∀ i < 21, P (p + BitVec.ofNat 64 (4 * i))) (n q i e k k' d st f : Nat) (hn : n < 256) (hq : q < 256) (hi : i < 4) (hin_lt : i < n) (he : e < 256)
    (hk : k < 256) (hin : cwIn (q + i) e f k 0 = some (k', d, st)) (hd : d ≤ e) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 7))
    (hro : VfRodataAt s) (hS : CwSt s n q i e k) :
    ∃ t N, N ≤ st + 8 ∧ PSteps image P s N N t ∧ t.pc = p + BitVec.ofNat 64 (4 * if i + 1 < n then 7 else 21) ∧ RegsPreserved cwClob s t ∧ CwSt t n q (i + 1) (e - d) k' ∧
      t.getMem (BitVec.ofNat 64 (0x1240 + 8 * i)) = BitVec.ofNat 64 d ∧ ∀ m, m ≠ BitVec.ofNat 64 (0x1240 + 8 * i) → t.getMem m = s.getMem m := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block_psteps hc 7 2 rfl (by decide) cwSymC cwIndC rfl rfl (hP_sub (k := 7) (m := 2) hP (by decide)) s hpc
  replace r1 : RegsPreserved [.x29, .x30] s t1 := r1 _ rfl
  replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 9) := p1.trans (bv_reloc_off p _ _ _ (by simp [cwSymC.res, E.eval]))
  have e30 : t1.getReg .x30 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * (q + i) + (e - 0))) := by
    rw [v1]; simp only [cwSymC.res, RegFile.get, E.eval, BinOp.eval, hS.x18, hS.x27, Nat.sub_zero]
    rw [bv_ofNat_add, Nat.add_assoc]
  obtain ⟨t6, s6, p6, r6, f11, f29, m6⟩ := cw_in hc hP (q + i) e he f k 0 k' d st hk hin t1 p1 ⟨fun j hj => (m1 _).trans (hro.1 j hj), fun j h1 h2 => (m1 _).trans (hro.2 j h1 h2)⟩ e30 (v1 _) ((r1 _ (by decide)).trans hS.x11)
  have r16 : RegsPreserved [.x11, .x29, .x30, .x31] s t6 := r1.trans r6 (by decide) (by decide)
  have hA : t6.getReg .x19 = BitVec.ofNat 64 (0x1240 + 8 * i) := (r16 _ (by decide)).trans hS.x19
  have s7 := symRun_psteps_reloc cwSymJ cwIndJ (CodeAt.sub hc 15 6 (by decide)) (hP_sub (k := 15) (m := 6) hP (by decide)) t6 p6 (by
    simp only [Result.obligsSafe, cwSymJ.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hA, BitVec.add_zero]
    exact safeAccessValid_of_accessValid (by lane_acc) (Or.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)))
  set u := cwSymJ.res.st.toState t6 (cwSymJ.res.pc.eval t6 + (p + BitVec.ofNat 64 (4 * 15) - 0x1000#64)) with hu
  have m7 : ∀ m, u.getMem m = if m = BitVec.ofNat 64 (0x1240 + 8 * i) then BitVec.ofNat 64 d else t6.getMem m := fun m => by
    rw [hu, ← hA, ← f29, SymState.toState_getMem]
    simp only [cwSymJ.res, memEval, Addr.eval, E.eval, BitVec.add_zero]
  have r7 : RegsPreserved [.x18, .x19, .x26, .x27] t6 u := SymState.regsPreserved rfl t6 _
  have r17 : RegsPreserved cwClob s u := r16.trans r7 (by decide) (by decide)
  have e26 : t6.getReg .x26 + 0xffffffffffffffff#64 = BitVec.ofNat 64 (n - (i + 1)) := by
    rw [r16 _ (by decide), hS.x26, show n - i = n - (i + 1) + 1 by omega]
    exact bv_add_neg_one (by omega)
  refine ⟨u, _, ?_, (s1.trans s6).trans s7, ?_, r17, ⟨(r7 _ (by decide)).trans f11, ?_, ?_, ?_, ?_⟩, ?_, fun m hm => ?_⟩
  · simp only [cwSymC.res, cwSymJ.res]; omega
  · simp only [hu, SymState.toState_pc, cwSymJ.res, E.eval, BinOp.eval, CmpOp.eval, e26]
    by_cases hlt : i + 1 < n
    · have hne : (BitVec.ofNat 64 (n - (i + 1)) != 0#64) = true := by
        rw [bne_iff_ne]; intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this; omega
      rw [if_pos hlt, if_pos hne]; exact bv_reloc_off p _ _ _ (by decide)
    · have hze : n - (i + 1) = 0 := by omega
      rw [if_neg hlt, hze]; exact bv_reloc_off p _ _ _ (by decide)
  · simp only [hu, SymState.toState_getReg, cwSymJ.res, RegFile.get, E.eval, BinOp.eval]; exact e26
  · simp only [hu, SymState.toState_getReg, cwSymJ.res, RegFile.get, E.eval, BinOp.eval]
    rw [r16 _ (by decide), hS.x27, f29, bv_ofNat_sub hd (by omega)]
  · simp only [hu, SymState.toState_getReg, cwSymJ.res, RegFile.get, E.eval, BinOp.eval]
    rw [r16 .x18 (by decide), hS.x18, bv_ofNat_add]; congr 1
  · simp only [hu, SymState.toState_getReg, cwSymJ.res, RegFile.get, E.eval, BinOp.eval, hA, bv_ofNat_add]; congr 1
  · rw [m7, if_pos rfl]
  · rw [m7, if_neg hm, m6, m1]

/-- The outer loop. -/
theorem cw_out {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cwI) (hP : ∀ i < 21, P (p + BitVec.ofNat 64 (4 * i))) (r n q : Nat) (hn : n < 256) (hq : q < 256) :
    ∀ f i e k ds st, cwOut r n q f i e k = some (ds, st) → i < n → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 7) → VfRodataAt s → CwSt s n q i e k →
      ∃ t N, N ≤ st ∧ PSteps image P s N N t ∧ t.pc = p + BitVec.ofNat 64 (4 * 21) ∧ t.getReg .x26 = 0#64 ∧ RegsPreserved cwClob s t ∧ n ≤ 4 ∧
        (∀ j, i ≤ j → j < n → t.getMem (BitVec.ofNat 64 (0x1240 + 8 * j)) = BitVec.ofNat 64 (ds.getD (j - i) 0)) ∧ MemEqOutside [(0x1240 + 8 * i, 0x1260)] s t := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  intro f
  induction f with
  | zero => intro i e k ds st h; simp [cwOut] at h
  | succ f ih =>
    intro i e k ds st h hin s hpc hro hS
    rw [cwOut] at h
    by_cases hg : i < 4 ∧ e < 256 ∧ k < 256
    swap
    · rw [if_neg hg] at h; cases h
    rw [if_pos hg] at h
    split at h
    · cases h
    · rename_i k' d st1 h1
      by_cases hd : d ≤ e
      swap
      · rw [if_neg hd] at h; cases h
      rw [if_pos hd] at h
      split_ifs at h with hn1
      · rw [Option.map_eq_some_iff] at h
        obtain ⟨⟨ds2, st2⟩, h, hx⟩ := h
        simp only [Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        obtain ⟨t, N, hN, s1, p1, r1, S1, w1, m1⟩ := cw_turn hc hP n q i e k k' d st1 _ hn hq hg.1 hin hg.2.1 hg.2.2 h1 hd s hpc hro hS
        rw [if_pos hn1] at p1
        have hro1 : VfRodataAt t := ⟨fun j hj => (m1 _ (adr_ne (by unfold VF_RO_LO; omega) (by omega) (by unfold VF_RO_LO; omega))).trans (hro.1 j hj), fun j h1 h2 => (m1 _ (adr_ne (by omega) (by omega) (by omega))).trans (hro.2 j h1 h2)⟩
        obtain ⟨u, N2, hN2, s2, p2, u26, r2, n4, w2, m2⟩ := ih (i + 1) _ _ _ _ h hn1 t p1 hro1 S1
        refine ⟨u, N + N2, by omega, s1.trans s2, p2, u26, r1.trans r2 (fun _ h => h) (fun _ h => h), n4, fun j h1 h2 => ?_, fun m hm => ?_⟩
        · by_cases hj : j = i
          · subst hj
            rw [m2, w1, Nat.sub_self]; · rfl
            intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
          · rw [w2 j (by omega) h2, show j - i = j - (i + 1) + 1 by omega, List.getD_cons_succ]
        · have h0 := hm _ (List.mem_singleton_self _)
          simp only at h0
          rw [m2, m1]
          · rintro rfl
            rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
          · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨t, N, hN, s1, p1, r1, S1, w1, m1⟩ := cw_turn hc hP n q i e k k' d st1 _ hn hq hg.1 hin hg.2.1 hg.2.2 h1 hd s hpc hro hS
        rw [if_neg hn1] at p1
        refine ⟨t, N, hN, s1, p1, by rw [S1.x26, show n - (i + 1) = 0 by omega], r1, by omega, fun j h1 h2 => ?_, fun m hm => m1 m ?_⟩
        · obtain rfl : j = i := by omega
          rw [w1, Nat.sub_self]; rfl
        · rintro rfl
          have h0 := hm _ (List.mem_singleton_self _)
          rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega

theorem cwRun_spec (r k : Nat) (hr : r < 15) (hk : k < CodeW.plainN r) : rob (712 + 8 * r + 4) = (CodeW.caps r).length ∧ ∃ st ≤ 280, cwRun r k = some (CodeW.plainDigitsOf r k, st) := by
  have h := cwCheck_all r hr
  rw [cwCheck, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  refine ⟨h.1, ?_⟩
  have h2 := congrArg (fun l => l[k]?) h.2
  have hl : k < (CodeW.plainWords r).length := by rw [CodeW.plainWords_length r hr]; exact hk
  simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, List.getElem?_eq_getElem hl, Option.some.injEq] at h2
  have e : CodeW.plainDigitsOf r k = (CodeW.plainWords r)[k] := by rw [CodeW.plainDigitsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl
  rw [e]
  revert h2
  rcases cwRun r k with _ | ⟨ds, st⟩
  · simp
  · simp only
    split_ifs with h4
    · intro h5; exact ⟨st, h4, by rw [Option.some.inj h5]⟩
    · simp

theorem unrankCw_runI_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_unrank_cwI) (hP : ∀ i < 21, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : VfRodataAt s)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (CodeW.caps r).length) (h25 : s.getReg .x25 = BitVec.ofNat 64 (RO_RND + 8 * r))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 k) :
    ∃ t n cyc, n ≤ 299 ∧ cyc ≤ 299 ∧ PSteps image P s n cyc t ∧
      (t.pc = p + BitVec.ofNat 64 (4 * 21) ∧ RegsPreserved cwClob s t ∧ MemEqOutside [(0x1240, 0x1260)] s t) ∧
      FDigs t r (CodeW.plainDigitsOf r k) ∧ t.getReg .x26 = 0#64 := by
  have hK : RODATA_LO = 0xfffa70 := rfl
  have hR : RO_RND = RODATA_LO + 712 := rfl
  obtain ⟨hn, st, hst, hrun⟩ := cwRun_spec r k hr hk
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block_psteps hc 0 3 rfl (by decide) cwSymA cwIndA rfl rfl (hP_sub (k := 0) (m := 3) hP (by decide)) s (hpc.trans (BitVec.add_zero p).symm)
  replace r1 : RegsPreserved [.x18, .x19, .x26] s t1 := r1 _ rfl
  replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 3) := p1.trans (bv_reloc_off p _ _ _ (by simp [cwSymA.res, E.eval]))
  have e19 : t1.getReg .x19 = BitVec.ofNat 64 (0x1240 + 8 * 0) := by
    rw [v1]; simp only [cwSymA.res, RegFile.get, E.eval, BinOp.eval, hgp]; rfl
  have e18 : t1.getReg .x18 = BitVec.ofNat 64 (RODATA_LO + 832) := by
    rw [v1]; simp only [cwSymA.res, RegFile.get, E.eval, BinOp.eval, htp]; rfl
  have e26 : t1.getReg .x26 = BitVec.ofNat 64 (rob (712 + 8 * r + 4)) := by
    rw [v1]; simp only [cwSymA.res, RegFile.get, E.eval, h21, hn]
  have e25 : t1.getReg .x25 = BitVec.ofNat 64 (RODATA_LO + (712 + 8 * r)) := by
    rw [r1 .x25 (by decide), h25, hR, Nat.add_assoc]
  obtain ⟨t2, s2, p2, r2, e27, m2⟩ := lbu_ro_psteps hc 3 rfl (rd := .x27) (rs := .x25) (off := 5#12) rfl (by decide) t1 p1 (hP 3 (by decide)) ⟨fun i hi => (m1 _).trans (hro.1 i hi), fun i h1 h2 => (m1 _).trans (hro.2 i h1 h2)⟩ (a := 712 + 8 * r + 5) (by omega) (by omega)
    (by rw [e25]; exact bv_ofNat_add _ 5)
  have g2 : ∀ m, t2.getMem m = s.getMem m := fun m => (m2 m).trans (m1 m)
  obtain ⟨t3, s3, p3, r3, e28, m3⟩ := lbu_ro_psteps hc 4 rfl (rd := .x28) (rs := .x25) (off := 6#12) rfl (by decide) t2 p2 (hP 4 (by decide)) ⟨fun i hi => (g2 _).trans (hro.1 i hi), fun i h1 h2 => (g2 _).trans (hro.2 i h1 h2)⟩ (a := 712 + 8 * r + 6) (by omega) (by omega)
    (by rw [r2 _ (by decide), e25]; exact bv_ofNat_add _ 6)
  have g3 : ∀ m, t3.getMem m = s.getMem m := fun m => (m3 m).trans (g2 m)
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := plain_block_psteps hc 5 2 rfl (by decide) cwSymB cwIndB rfl rfl (hP_sub (k := 5) (m := 2) hP (by decide)) t3 p3
  replace r5 : RegsPreserved [.x18, .x28] t3 t5 := r5 _ rfl
  replace p5 : t5.pc = p + BitVec.ofNat 64 (4 * 7) := p5.trans (bv_reloc_off p _ _ _ (by simp [cwSymB.res, E.eval]))
  have r04 : RegsPreserved cwClob s t5 :=
    ((r1.trans r2 (c := cwClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)
  have e18_5 : t5.getReg .x18 = BitVec.ofNat 64 (RODATA_LO + (832 + 32 * (rob (712 + 8 * r + 6) + 0))) := by
    rw [v5]; simp only [cwSymB.res, RegFile.get, E.eval, BinOp.eval]
    rw [r3 .x18 (by decide), r2 .x18 (by decide), e18, e28,
      show (5#64 : Word).toNat % 64 = 5 from rfl, bv_shl_ofNat_eq _ 5 (by decide) (by have := rob_lt (712 + 8 * r + 6); omega), bv_ofNat_add]
    congr 1; omega
  have hS : CwSt t5 (rob (712 + 8 * r + 4)) (rob (712 + 8 * r + 6)) 0 (rob (712 + 8 * r + 5)) k :=
    ⟨(r5 _ (by decide)).trans ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans ((r1 _ (by decide)).trans ha1))),
     by rw [r5 _ (by decide), r3 _ (by decide), r2 _ (by decide), e26, Nat.sub_zero],
     by rw [r5 _ (by decide), r3 _ (by decide), e27], e18_5,
     (r5 _ (by decide)).trans ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans e19))⟩
  have hpos : 0 < (CodeW.caps r).length := by unfold CodeW.caps; split_ifs <;> simp
  obtain ⟨t6, N, hN, s6, p6, t6_26, r6, hn4, w6, m6⟩ := cw_out hc hP r _ _ (rob_lt _) (rob_lt _) 4 0 _ k _ st hrun (by omega) t5 p5 ⟨fun i hi => (m5 _).trans ((g3 _).trans (hro.1 i hi)), fun i h1 h2 => (m5 _).trans ((g3 _).trans (hro.2 i h1 h2))⟩ hS
  have r07 : RegsPreserved cwClob s t6 := r04.trans r6 (fun _ h => h) (fun _ h => h)
  refine ⟨t6, _, _, ?_, ?_, (((s1.trans s2).trans s3).trans s5).trans s6, ⟨p6, r07, fun m hm => ?_⟩, fun d hd => ?_, t6_26⟩
  · simp only [cwSymA.res, cwSymB.res]; omega
  · simp only [cwSymA.res, cwSymB.res]; omega
  · exact (m6 m hm).trans ((m5 m).trans (g3 m))
  · have h := w6 d (by omega) (by have := CodeW.caps_length_s2795 r; omega)
    rw [← bv_ofNat_add, Nat.sub_zero] at h
    exact h

theorem unrankCw_runI {image : Image} {p : Word} (hc : CodeAt image p CODE_unrank_cwI) (s : MachineState) (hpc : s.pc = p)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : VfRodataAt s)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (CodeW.caps r).length) (h25 : s.getReg .x25 = BitVec.ofNat 64 (RO_RND + 8 * r))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 k) :
    ∃ t n cyc, n ≤ 299 ∧ cyc ≤ 299 ∧ Steps image s n cyc t ∧
      (t.pc = p + BitVec.ofNat 64 (4 * 21) ∧ RegsPreserved cwClob s t ∧ MemEqOutside [(0x1240, 0x1260)] s t) ∧
      FDigs t r (CodeW.plainDigitsOf r k) ∧ t.getReg .x26 = 0#64 := by
  obtain ⟨t, n, cyc, hn, hcyc, st, rest⟩ := unrankCw_runI_psteps (P := fun _ => True) hc (fun _ _ => trivial) s hpc hgp htp r k hr hk hro h21 h25 ha1
  exact ⟨t, n, cyc, hn, hcyc, st.toSteps, rest⟩

end InlineV

abbrev CODE_unrank_cwI := InlineV.CODE_unrank_cwI
abbrev unrankCw_runI := @InlineV.unrankCw_runI


end ShrincsGolfCandidate.S2769.Machine.Dig

namespace ShrincsGolfCandidate.CodeW.Dig.M

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun
open ShrincsGolfCandidate.S2769.Machine.Dig (plain_block bv_ult_nat)
open ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000

private theorem hP_sub {P : Word → Prop} {p : Word} {n k m : Nat}
    (hP : ∀ i < n, P (p + BitVec.ofNat 64 (4 * i))) (hkm : k + m ≤ n) :
    ∀ j < m, P ((p + BitVec.ofNat 64 (4 * k)) + BitVec.ofNat 64 (4 * j)) := fun j hj => by
  have heq : (p + BitVec.ofNat 64 (4 * k)) + BitVec.ofNat 64 (4 * j) = p + BitVec.ofNat 64 (4 * (k + j)) := by
    rw [BitVec.add_assoc, bv_ofNat_add]; congr 2; omega
  rw [heq]; exact hP (k + j) (by omega)

private theorem psteps_of_lbu {image : Image} {P : Word → Prop} {s : MachineState} {rd rs1 : Reg} {off : BitVec 12}
    (hf : fetch image s = some (.base (.LBU rd rs1 off)))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true)
    (hsafe : SafeWord (s.getReg rs1 + signExtend12 off))
    (hp : P s.pc) :
    PSteps image P s 1 1 ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.LBU rd rs1 off)) =
      some ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, hv, execInstrBr]
  exact PSteps.step hf hs (by simpa [SafeInstr, memAccess] using hsafe) hp (PSteps.refl _)

/-! ### InlineV (99-word inlined `decode_hmsg_fields` for compact Verify) -/

namespace InlineV
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.NibbleTail

private def dhA : List (BitVec 32) := CODE_decode_hmsg_fieldsI.take 12
private def dhA2 : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 12).take 2
private def dhA3 : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 14).take 1
private def dhB : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 15).take 25
private def dhC : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 40).take 11
shrincs_block dhSymA := symRun {} dhA 0x1000#64 50
shrincs_block dhSymA2 := symRun {} dhA2 0x1000#64 50
shrincs_block dhSymA3 := symRun {} dhA3 0x1000#64 50
shrincs_block dhSymB := symRun {} dhB 0x1000#64 50
shrincs_block dhSymC := symRun {} dhC 0x1000#64 50
private theorem dhIndA : allPcIndep dhA = true := rfl
private theorem dhIndA2 : allPcIndep dhA2 = true := rfl
private theorem dhIndA3 : allPcIndep dhA3 = true := rfl
private theorem dhIndB : allPcIndep dhB = true := rfl
private theorem dhIndC : allPcIndep dhC = true := rfl


/-- The number of round-0 owners, as a logarithm. -/
theorem uLog_val (b d : Nat) (hb : b < 992) (hd : d < 412) :
    BitVec.ofNat 64 (5 + shallow 960 b) - (if (BitVec.ofNat 64 d).ult 312#64 = true then (1 : Word) else 0) =
      BitVec.ofNat 64 (4 + (shallow 960 b + shallow 312 d)) := by
  rw [show (BitVec.ofNat 64 d).ult 312#64 = decide (d < 312) from bv_ult_nat (by omega) (by decide),
    show shallow 960 b = if 960 ≤ b then 1 else 0 from rfl, show shallow 312 d = if 312 ≤ d then 1 else 0 from rfl]
  by_cases h1 : 960 ≤ b <;> by_cases h2 : d < 312
  · rw [if_pos h1, decide_eq_true h2, if_pos rfl, if_neg (by omega)]; rfl
  · rw [if_pos h1, decide_eq_false h2, if_neg Bool.false_ne_true, if_pos (by omega)]; rfl
  · rw [if_neg h1, decide_eq_true h2, if_pos rfl, if_neg (by omega)]; rfl
  · rw [if_neg h1, decide_eq_false h2, if_neg Bool.false_ne_true, if_pos (by omega)]; rfl

/-- The first owner. -/
theorem own0_val (w u : Nat) (hw : w < 2 ^ 64) (h4 : 4 ≤ u) (h6 : u ≤ 6) :
    BitVec.ofNat 64 w >>> 29 &&& (18446744073709551615#64 <<< ((BitVec.ofNat 64 u).toNat % 64) ^^^ 18446744073709551615#64) = BitVec.ofNat 64 (w / 2 ^ 29 % 2 ^ u) := by
  rw [shr_nat 29 hw]
  have e : 18446744073709551615#64 <<< ((BitVec.ofNat 64 u).toNat % 64) ^^^ 18446744073709551615#64 = BitVec.ofNat 64 (2 ^ u - 1) := by
    interval_cases u <;> decide
  rw [e, and_nat u (by omega) (by omega)]

/-! ### Blocks -/

/-- Registers with digest words, and the leaf of layer 1. -/
theorem dh_lf1 {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (hP : ∀ i < 99, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p) (hgp : s.getReg .x3 = 0x1000#64) (a : BitVec 256) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 22 ∧ cyc ≤ 28 ∧ PSteps image P s k cyc t ∧ t.pc = p + BitVec.ofNat 64 (4 * 15) ∧ RegsPreserved [.x7, .x10, .x14, .x15, .x16, .x28, .x29] s t ∧
      (∀ m, t.getMem m = s.getMem m) ∧ t.getReg .x14 = BitVec.ofNat 64 (dw a 0) ∧ t.getReg .x15 = BitVec.ofNat 64 (dw a 1) ∧
      t.getReg .x10 = BitVec.ofNat 64 (dgF1 a) ∧ t.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (5 + shallow 960 (pick 960 (dgV1 a))) := by
  obtain ⟨f1, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := hout_dw hout 0 (by decide)
  have w1 := hout_dw hout 1 (by decide)
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := S2769.Machine.Dig.InlineV.read_block_psteps hc 0 12 rfl (by decide) dhSymA dhIndA rfl (hP_sub (k := 0) (m := 12) hP (by decide)) s (hpc.trans (BitVec.add_zero p).symm) (by simp [Result.obligsSafe, dhSymA.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp]; decide)
  replace r1 : RegsPreserved [.x7, .x10, .x14, .x15, .x28, .x29] s t1 := r1 _ rfl
  have hV : dgV1 a = dgF1 a % 39 * 2 ^ 7 + dw a 0 / 2 ^ 18 % 2 ^ 7 := by unfold dgV1; omega
  have hV1 := dgV1_lt a
  have e10 : t1.getReg .x10 = BitVec.ofNat 64 (dgF1 a) := by
    have e : t1.getReg .x10 = s.getMem 0x1048#64 >>> 14 := by rw [v1 .x10]; simp [dhSymA.res, RegFile.get, E.eval, BinOp.eval, hgp]
    rw [e, show s.getMem 0x1048#64 = _ from w1, shr_nat 14 l1, f1]
  have e28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV1 a) := by
    have e : t1.getReg .x28 = rv64_remu (s.getMem 0x1048#64 >>> 14) 39#64 <<< 7 + (s.getMem 0x1040#64 >>> 18 &&& 127#64) := by rw [v1 .x28]; simp [dhSymA.res, RegFile.get, E.eval, BinOp.eval, hgp]
    rw [e, show s.getMem 0x1048#64 = _ from w1, show s.getMem 0x1040#64 = _ from w0, shr_nat 14 l1, ← f1, shr_nat 18 l0, rv64_remu_ofNat _ 39 (by omega) (by decide) (by decide),
      shl_nat 7 (by decide) (by omega), show (127#64 : Word) = BitVec.ofNat 64 (2 ^ 7 - 1) from rfl, and_nat 7 (by decide) (by omega), bv_ofNat_add, hV]
  have e29 : t1.getReg .x29 = 4800#64 := by rw [v1 .x29]; simp [dhSymA.res, RegFile.get, E.eval, BinOp.eval, hgp]
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV1 a < 4800 then 14 else 12) := by
    have e : (t1.getReg .x28).ult (t1.getReg .x29) = decide (dgV1 a < 4800) := by rw [e28, e29]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (t1.getReg .x28).ult (t1.getReg .x29) = true then 0x1038#64 else 0x1030#64) + (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
    rw [e', e]
    simp only [decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, B, e7, e28', hB0, hB, hval, hsh⟩ : ∃ t2 n2, n2 ≤ 2 ∧ PSteps image P t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 14) ∧ RegsPreserved [.x7, .x28] t1 t2 ∧
      (∀ m, t2.getMem m = t1.getMem m) ∧ ∃ B, t2.getReg .x7 = BitVec.ofNat 64 B ∧
        t2.getReg .x28 = BitVec.ofNat 64 (dgV1 a + if dgV1 a < 4800 then 0 else 960) ∧ 0 < B ∧ B < 7 ∧
        pick 960 (dgV1 a) = (dgV1 a + if dgV1 a < 4800 then 0 else 960) / B ∧ B = 5 + shallow 960 (pick 960 (dgV1 a)) := by
    have hpk : pick 960 (dgV1 a) = if dgV1 a < 4800 then dgV1 a / 5 else 960 + (dgV1 a - 4800) / 6 := rfl
    rw [hpk]
    by_cases h : dgV1 a < 4800
    · rw [if_pos h] at p1'
      simp only [if_pos h, Nat.add_zero]
      exact ⟨t1, 0, by omega, PSteps.refl _, p1', fun _ _ => rfl, fun _ => rfl, 5, v1 _, e28, by decide, by decide, rfl, by unfold shallow; split_ifs <;> omega⟩
    · rw [if_neg h] at p1'
      simp only [if_neg h]
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := S2769.Machine.Dig.InlineV.plain_block_psteps hc 12 2 rfl (by decide) dhSymA2 dhIndA2 rfl rfl (hP_sub (k := 12) (m := 2) hP (by decide)) t1 p1'
      refine ⟨t2, 2, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [dhSymA2.res, E.eval])), r2 _ rfl, m2, 6, v2 _, ?_, by decide, by decide, by omega, by unfold shallow; split_ifs <;> omega⟩
      rw [v2]; simp only [dhSymA2.res, RegFile.get, E.eval, BinOp.eval, e28, bv_ofNat_add]
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := S2769.Machine.Dig.InlineV.plain_block_psteps hc 14 1 rfl (by decide) dhSymA3 dhIndA3 rfl rfl (hP_sub (k := 14) (m := 1) hP (by decide)) t2 p2
  replace r3 : RegsPreserved [.x16] t2 t3 := r3 _ rfl
  refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, p3.trans (bv_reloc_off p _ _ _ (by simp [dhSymA3.res, E.eval])),
    (r1.trans r2 (by decide) (by decide)).trans r3 (fun _ h => h) (by decide), fun m => (m3 m).trans ((m2 m).trans (m1 m)), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [dhSymA.res, dhSymA3.res]; omega
  · simp only [dhSymA.res, dhSymA3.res]; omega
  · rw [r3 _ (by decide), r2 _ (by decide), v1 .x14]; simp [dhSymA.res, RegFile.get, E.eval, Addr.eval, hgp]; exact w0
  · rw [r3 _ (by decide), r2 _ (by decide), v1 .x15]; simp [dhSymA.res, RegFile.get, E.eval, Addr.eval, hgp]; exact w1
  · rw [r3 _ (by decide), r2 _ (by decide), e10]
  · have e : t3.getReg .x16 = rv64_divu (t2.getReg .x28) (t2.getReg .x7) := v3 _
    rw [e, e7, e28', rv64_divu_ofNat _ _ (by split_ifs <;> omega) hB0 (by omega), hval]
  · rw [r3 _ (by decide), e7, hsh]

/-- What the first part stores. -/
structure HeadAt (t : MachineState) (P : Pos p60) (o : Nat) : Prop where
  pos : t.getMem 0x10e0#64 = BitVec.ofNat 64 P.nat
  leaf : ∀ l < 4, t.getMem (BitVec.ofNat 64 (0x10e8 + 8 * l)) = BitVec.ofNat 64 (P.leafAt l)
  own0 : t.getMem 0x1110#64 = BitVec.ofNat 64 o
  uLog : t.getMem 0x1118#64 = BitVec.ofNat 64 P.uLog

theorem leafAt_eq (P : Pos p60) : P.leafAt 0 = P.lf0.val ∧ P.leafAt 1 = P.lf1.val ∧ P.leafAt 2 = P.lf2.val ∧ P.leafAt 3 = P.lf3.val := ⟨rfl, rfl, rfl, rfl⟩

/-- The stores of the first part, and the leaf bits. -/
theorem dh_store {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (hP : ∀ i < 99, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 15)) (a : BitVec 256) (hout : HoutAt s a)
    (hgp : s.getReg .x3 = 0x1000#64) (h14 : s.getReg .x14 = BitVec.ofNat 64 (dw a 0)) (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 1))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (pick 960 (dgV1 a))) (h7 : s.getReg .x7 = BitVec.ofNat 64 (5 + shallow 960 (pick 960 (dgV1 a))))
    (h13 : s.getReg .x13 = BitVec.ofNat 64 (dgPos a).lf2.val) (h12 : s.getReg .x12 = BitVec.ofNat 64 (dgPos a).lf3.val) :
    ∃ t, PSteps image P s 36 36 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 51) ∧ RegsPreserved [.x6, .x7, .x14, .x15, .x16, .x17, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x10e0, 0x1120)] s t ∧ HeadAt t (dgPos a) (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) ∧
      t.getReg .x6 = BitVec.ofNat 64 (dgRaw a / 2 ^ 35) ∧ t.getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) ∧
      t.getReg .x14 = BitVec.ofNat 64 (dw a 2) ∧ t.getReg .x15 = BitVec.ofNat 64 (dw a 3) ∧
      t.getReg .x16 = 0x1400#64 ∧ t.getReg .x17 = 0x1470#64 ∧ t.getReg .x30 = 0x1410#64 := by
  obtain ⟨-, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  have hL := pos_lt (dgPos a)
  have hu : 4 ≤ (dgPos a).uLog ∧ (dgPos a).uLog ≤ 6 := by
    simp only [Pos.uLog, Pos.sh, shallow]; split_ifs <;> omega
  have h16' : s.getReg .x16 = BitVec.ofNat 64 (dgPos a).lf1.val := h16
  have h7' : s.getReg .x7 = BitVec.ofNat 64 (5 + shallow 960 (dgPos a).lf1.val) := h7
  have s1 := symRun_psteps_reloc dhSymB dhIndB (CodeAt.sub hc 15 25 (by decide)) (hP_sub (k := 15) (m := 25) hP (by decide)) s hpc (by
    simp only [Result.obligsSafe, dhSymB.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, hgp]; decide)
  generalize hq1 : dhSymB.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 15) - 0x1000#64) = q1 at *
  have eU := uLog_val _ _ hL.2.1 hL.2.2.2
  rw [← h7', ← h12] at eU
  have e511 : s.getReg .x14 &&& 511#64 = BitVec.ofNat 64 (dgPos a).lf0.val := by
    rw [h14]; refine (and_nat 9 (by decide) l0).trans (congrArg _ ?_)
    change _ = dgRaw a % 512; omega
  have e7 : (dhSymB.res.st.toState s q1).getReg .x7 = BitVec.ofNat 64 (dgPos a).uLog := eU
  have e28 : (dhSymB.res.st.toState s q1).getReg .x28 = BitVec.ofNat 64 (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) := by
    rw [← own0_val _ _ l0 hu.1 hu.2, ← h14, ← e7]; rfl
  have e6 : (dhSymB.res.st.toState s q1).getReg .x6 = BitVec.ofNat 64 (dw a 0 / 2 ^ 35 + dw a 1 % 2 ^ 14 * 2 ^ 29) := by
    rw [← or_nat 29 (by decide) (by omega) (by omega), ← shr_nat 35 l0, ← and_nat 14 (by decide) l1, ← h14, ← h15, ← hi_bits]; rfl
  have rd : ∀ (off : Nat) {v : E}, readMem {} ⟨some (.reg .x3), BitVec.ofNat 64 (224 + off)⟩ dhSymB.res.st.mem = some (v, []) →
      (dhSymB.res.st.toState s q1).getMem (BitVec.ofNat 64 (0x10e0 + off)) = v.eval s := fun off v h => by
    rw [← read_reg _ s q1 .x3 _ h, hgp, show (0x1000#64 : Word) = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add]; congr 2; omega
  have H : HeadAt (dhSymB.res.st.toState s q1) (dgPos a) (dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog) := by
    refine ⟨(rd 0 rfl).trans ?_, fun l hl => ?_, (rd 48 rfl).trans e28, (rd 56 rfl).trans e7⟩
    · have e := pos_val _ _ _ _ hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
      rw [← e511, ← h16', ← h13, ← h12] at e
      rw [Pos.nat, ← e]
      simp only [E.eval, BinOp.eval, BitVec.reduceToNat, Nat.reduceMod]
    · interval_cases l
      · rw [show 0x10e8 + 8 * 0 = 0x10e0 + 8 from rfl, rd 8 rfl, (leafAt_eq _).1]; exact e511
      · rw [show 0x10e8 + 8 * 1 = 0x10e0 + 16 from rfl, rd 16 rfl, (leafAt_eq _).2.1]; exact h16'
      · rw [show 0x10e8 + 8 * 2 = 0x10e0 + 24 from rfl, rd 24 rfl, (leafAt_eq _).2.2.1]; exact h13
      · rw [show 0x10e8 + 8 * 3 = 0x10e0 + 32 from rfl, rd 32 rfl, (leafAt_eq _).2.2.2]; exact h12
  have m1 : MemEqOutside [(0x10e0, 0x1120)] s (dhSymB.res.st.toState s q1) := by
    refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    simp only at h1
    simp only [dhSymB.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Addr.eval, E.eval, hgp] <;> lane_ne
  have r1 : RegsPreserved [.x6, .x7, .x28, .x29] s (dhSymB.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have p1 : (dhSymB.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 40) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [dhSymB.res, E.eval]))
  generalize dhSymB.res.st.toState s q1 = t1 at *
  have g5 := (r1 .x3 (by decide)).trans hgp
  obtain ⟨t2, s2, v2, p2, r2, m2⟩ := S2769.Machine.Dig.InlineV.read_block_psteps hc 40 11 rfl (by decide) dhSymC dhIndC rfl (hP_sub (k := 40) (m := 11) hP (by decide)) t1 p1 (by
    simp only [Result.obligsSafe, dhSymC.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, g5]; decide)
  replace r2 : RegsPreserved [.x6, .x14, .x15, .x16, .x17, .x29, .x30] t1 t2 := r2 _ rfl
  have w2 : t1.getMem 0x1050#64 = BitVec.ofNat 64 (dw a 2) := (m1 _ (by decide)).trans (hout_dw hout 2 (by decide))
  have w3 : t1.getMem 0x1058#64 = BitVec.ofNat 64 (dw a 3) := (m1 _ (by decide)).trans (hout_dw hout 3 (by decide))
  refine ⟨t2, s1.trans s2, p2.trans (bv_reloc_off p _ _ _ (by simp [dhSymC.res, E.eval])), r1.trans r2 (by decide) (by decide), fun m hm => (m2 m).trans (m1 m hm),
    ⟨(m2 _).trans H.pos, fun l hl => (m2 _).trans (H.leaf l hl), (m2 _).trans H.own0, (m2 _).trans H.uLog⟩, ?_, (r2 _ (by decide)).trans e28, ?_, ?_, ?_, ?_, ?_⟩
  · have e : t2.getReg .x6 = t1.getReg .x6 ||| (t1.getMem (t1.getReg .x3 + 80#64) &&& 3#64) <<< 43 ||| (t1.getMem (t1.getReg .x3 + 88#64) &&& 1#64) <<< 45 := v2 _
    rw [e, g5, show t1.getMem (0x1000#64 + 88#64) = _ from w3, show t1.getMem (0x1000#64 + 80#64) = _ from w2, e6, show (3#64 : Word) = BitVec.ofNat 64 (2 ^ 2 - 1) from rfl,
      and_nat 2 (by decide) l2, or_nat 43 (by decide) (by omega) (by omega), show (1#64 : Word) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, and_nat 1 (by decide) l3,
      or_nat 45 (by decide) (by omega) (by omega)]
    congr 1; omega
  · rw [v2 .x14]; simp [dhSymC.res, RegFile.get, E.eval, Addr.eval, g5]; exact w2
  · rw [v2 .x15]; simp [dhSymC.res, RegFile.get, E.eval, Addr.eval, g5]; exact w3
  · rw [v2]; simp [dhSymC.res, RegFile.get, E.eval, BinOp.eval, g5]
  · rw [v2]; simp [dhSymC.res, RegFile.get, E.eval, BinOp.eval, g5]
  · rw [v2]; simp [dhSymC.res, RegFile.get, E.eval, BinOp.eval, g5]

private def dlInit : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 51).take 2
private def dlBody : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 53).take 9
private def dlFix  : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 62).take 2
private def dlBack : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 64).take 1
shrincs_block dlSymInit := symRun {} dlInit 0x1000#64 10
shrincs_block dlSymBody := symRun {} dlBody 0x1000#64 50
shrincs_block dlSymFix  := symRun {} dlFix  0x1000#64 10
shrincs_block dlSymBack := symRun {} dlBack 0x1000#64 10
private theorem dlIndInit : allPcIndep dlInit = true := rfl
private theorem dlIndBody : allPcIndep dlBody = true := rfl
private theorem dlIndFix  : allPcIndep dlFix  = true := rfl
private theorem dlIndBack : allPcIndep dlBack = true := rfl

/-! ### Leaves and owners -/

/-- One turn of the unified 4-bit/3-bit leaf loop (`53..64`). -/
theorem leaf_turn {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (hP : ∀ i < 99, P (p + BitVec.ofNat 64 (4 * i))) (r T o : Nat) (hr : r < 14) (hT : T < 2 ^ 64) (ho : o < 512)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 53))
    (h16 : s.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (0x1400 + 8 * 2))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 (0x1400 + 8 * 14))
    (h6 : s.getReg .x6 = BitVec.ofNat 64 T) (h28 : s.getReg .x28 = BitVec.ofNat 64 o)
    (h7 : s.getReg .x7 = if r < 2 then 4#64 else 3#64)
    (h31 : s.getReg .x31 = if r < 2 then 15#64 else 7#64) :
    ∃ t k, k ≤ 12 ∧ PSteps image P s k k t ∧ t.pc = p + BitVec.ofNat 64 (4 * if r + 1 < 14 then 53 else 65) ∧
      RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x31] s t ∧
      t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ roundL r) ∧
      t.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ roundL r + T % 2 ^ roundL r) % 512) ∧
      t.getReg .x7 = (if r + 1 < 2 then 4#64 else 3#64) ∧
      t.getReg .x31 = (if r + 1 < 2 then 15#64 else 7#64) ∧
      t.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ roundL r) ∧
      t.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o ∧
      ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have e128 : BitVec.ofNat 64 (0x1400 + 8 * r) + 128#64 = BitVec.ofNat 64 (0x1480 + 8 * r) := (bv_ofNat_add _ 128).trans (congrArg _ (by omega))
  have s1 := symRun_psteps_reloc dlSymBody dlIndBody (CodeAt.sub hc 53 9 (by decide)) (hP_sub (k := 53) (m := 9) hP (by decide)) s hpc (by
    simp only [Result.obligsSafe, dlSymBody.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h16]
    refine ⟨safeAccessValid_of_accessValid (by lane_acc) (Or.inl (by rw [e128, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)), safeAccessValid_of_accessValid (by lane_acc) (Or.inl (by rw [BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega))⟩)
  set t1 := dlSymBody.res.st.toState s (dlSymBody.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 53) - 0x1000#64)) with ht1
  have e16 : s.getReg .x16 + 8#64 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) := by rw [h16]; exact bv_ofNat_add _ 8
  have eT : s.getReg .x6 &&& s.getReg .x31 = BitVec.ofNat 64 (T % 2 ^ roundL r) := by
    rw [h6, h31]; by_cases h2 : r < 2
    · rw [if_pos h2, roundL, if_pos h2]; exact and_nat 4 (by decide) hT
    · rw [if_neg h2, roundL, if_neg h2, if_pos hr]; exact and_nat 3 (by decide) hT
  have hm1 : ∀ m, m ≠ BitVec.ofNat 64 (0x1400 + 8 * r) → m ≠ BitVec.ofNat 64 (0x1480 + 8 * r) → t1.getMem m = s.getMem m := fun m h1 h2 => by
    rw [ht1, SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv
    simp only [dlSymBody.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h16, e128, BitVec.add_zero]
    · exact h2
    · exact h1
  have hreg1 : RegsPreserved [.x6, .x16, .x28, .x29] s t1 := SymState.regsPreserved rfl s _
  have ht1_16 : t1.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) := by
    rw [ht1, SymState.toState_getReg]; simp [dlSymBody.res, RegFile.get, E.eval, BinOp.eval, e16]
  have ht1_6 : t1.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ roundL r) := by
    rw [ht1, SymState.toState_getReg]; simp only [dlSymBody.res, RegFile.get, E.eval, BinOp.eval, h6, h7]
    by_cases h2 : r < 2
    · rw [if_pos h2, roundL, if_pos h2, show (4#64 : Word).toNat % 64 = 4 from rfl]; exact shr_nat 4 hT
    · rw [if_neg h2, roundL, if_neg h2, if_pos hr, show (3#64 : Word).toNat % 64 = 3 from rfl]; exact shr_nat 3 hT
  have ht1_28 : t1.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ roundL r + T % 2 ^ roundL r) % 512) := by
    rw [ht1, SymState.toState_getReg]; simp only [dlSymBody.res, RegFile.get, E.eval, BinOp.eval, eT, h28, h7]
    by_cases h2 : r < 2
    · rw [if_pos h2, roundL, if_pos h2, show 512 = 2 ^ 9 from rfl, ← and_nat 9 (by decide) (by omega),
          Nat.add_comm, ← or_nat 4 (by decide) (Nat.mod_lt _ (by decide)) (by omega), BitVec.or_comm]; rfl
    · rw [if_neg h2, roundL, if_neg h2, if_pos hr, show 512 = 2 ^ 9 from rfl, ← and_nat 9 (by decide) (by omega),
          Nat.add_comm, ← or_nat 3 (by decide) (Nat.mod_lt _ (by decide)) (by omega), BitVec.or_comm]; rfl
  have hm1_l : t1.getMem (BitVec.ofNat 64 (0x1400 + 8 * r)) = BitVec.ofNat 64 (T % 2 ^ roundL r) := by
    have h := read_reg dlSymBody.res.st s (dlSymBody.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 53) - 0x1000#64)) .x16 0#64 rfl
    rw [BitVec.add_zero, h16] at h; exact h.trans eT
  have hm1_o : t1.getMem (BitVec.ofNat 64 (0x1480 + 8 * r)) = BitVec.ofNat 64 o := by
    have h := read_reg dlSymBody.res.st s (dlSymBody.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 53) - 0x1000#64)) .x16 128#64 rfl
    rw [h16, e128] at h; exact h.trans h28
  have hmid : ∃ t2 k2, k2 ≤ 11 ∧ PSteps image P s k2 k2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 64) ∧
      RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x31] s t2 ∧
      t2.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ∧
      t2.getReg .x6 = BitVec.ofNat 64 (T / 2 ^ roundL r) ∧
      t2.getReg .x28 = BitVec.ofNat 64 ((o * 2 ^ roundL r + T % 2 ^ roundL r) % 512) ∧
      t2.getReg .x7 = (if r + 1 < 2 then 4#64 else 3#64) ∧
      t2.getReg .x31 = (if r + 1 < 2 then 15#64 else 7#64) ∧
      (∀ m, t2.getMem m = t1.getMem m) := by
    by_cases h1 : r = 1
    · have hp1 : t1.pc = p + BitVec.ofNat 64 (4 * 62) := by
        rw [ht1, SymState.toState_pc]; simp only [dlSymBody.res, E.eval, BinOp.eval, CmpOp.eval, e16, h30, h1]
        exact bv_reloc_off p _ _ _ (by decide)
      have s2 := symRun_psteps_reloc dlSymFix dlIndFix (CodeAt.sub hc 62 2 (by decide)) (hP_sub (k := 62) (m := 2) hP (by decide)) t1 hp1 (by simp [Result.obligsSafe, dlSymFix.res, Oblig.allSafe])
      set t2 := dlSymFix.res.st.toState t1 (dlSymFix.res.pc.eval t1 + (p + BitVec.ofNat 64 (4 * 62) - 0x1000#64)) with ht2
      have hreg2 : RegsPreserved [.x7, .x31] t1 t2 := SymState.regsPreserved rfl t1 _
      have ht1_7 : t1.getReg .x7 = 4#64 := (hreg1 .x7 (by decide)).trans (by rw [h7, if_pos (by omega)])
      have ht1_31 : t1.getReg .x31 = 15#64 := (hreg1 .x31 (by decide)).trans (by rw [h31, if_pos (by omega)])
      refine ⟨t2, 11, le_rfl, s1.trans s2, ?_, hreg1.trans hreg2 (by decide) (by decide),
        (hreg2 .x16 (by decide)).trans ht1_16, (hreg2 .x6 (by decide)).trans ht1_6, (hreg2 .x28 (by decide)).trans ht1_28,
        ?_, ?_, SymState.memEq_of_nil rfl t1 _⟩
      · rw [ht2, SymState.toState_pc]; simp only [dlSymFix.res, E.eval]; exact bv_reloc_off p _ _ _ (by decide)
      · rw [if_neg (by omega), ht2, SymState.toState_getReg]; simp [dlSymFix.res, RegFile.get, E.eval, BinOp.eval, ht1_7]
      · rw [if_neg (by omega), ht2, SymState.toState_getReg]; simp [dlSymFix.res, RegFile.get, E.eval, BinOp.eval, ht1_31]
    · have hne : BitVec.ofNat 64 (0x1400 + 8 * (r + 1)) ≠ BitVec.ofNat 64 (0x1400 + 8 * 2) := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
      have hp1 : t1.pc = p + BitVec.ofNat 64 (4 * 64) := by
        rw [ht1, SymState.toState_pc]; simp only [dlSymBody.res, E.eval, BinOp.eval, CmpOp.eval, e16, h30, bne_iff_ne, if_pos hne]
        exact bv_reloc_off p _ _ _ (by decide)
      have hiff : (r + 1 < 2) ↔ (r < 2) := by omega
      refine ⟨t1, 9, by omega, s1, hp1, hreg1.mono (by decide), ht1_16, ht1_6, ht1_28,
        (hreg1 .x7 (by decide)).trans (by rw [h7]; simp [hiff]),
        (hreg1 .x31 (by decide)).trans (by rw [h31]; simp [hiff]), fun _ => rfl⟩
  obtain ⟨t2, k2, hk2, st2, pt2, r2, t2_16, t2_6, t2_28, t2_7, t2_31, m2⟩ := hmid
  have s3 := symRun_psteps_reloc dlSymBack dlIndBack (CodeAt.sub hc 64 1 (by decide)) (hP_sub (k := 64) (m := 1) hP (by decide)) t2 pt2 (by simp [Result.obligsSafe, dlSymBack.res, Oblig.allSafe])
  set t3 := dlSymBack.res.st.toState t2 (dlSymBack.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 64) - 0x1000#64)) with ht3
  have hreg3 : RegsPreserved [] t2 t3 := SymState.regsPreserved rfl t2 _
  have hm3 : ∀ m, t3.getMem m = t2.getMem m := SymState.memEq_of_nil rfl t2 _
  have t2_17 : t2.getReg .x17 = BitVec.ofNat 64 (0x1400 + 8 * 14) := (r2 .x17 (by decide)).trans h17
  refine ⟨t3, k2 + 1, by omega, st2.trans s3, ?_, r2.trans hreg3 (fun _ h => h) (by decide),
    (hreg3 .x16 (by simp)).trans t2_16, (hreg3 .x6 (by simp)).trans t2_6, (hreg3 .x28 (by simp)).trans t2_28,
    (hreg3 .x7 (by simp)).trans t2_7, (hreg3 .x31 (by simp)).trans t2_31,
    (hm3 _).trans ((m2 _).trans hm1_l), (hm3 _).trans ((m2 _).trans hm1_o),
    fun m h1 h2 => (hm3 m).trans ((m2 m).trans (hm1 m h1 h2))⟩
  rw [ht3, SymState.toState_pc]
  simp only [dlSymBack.res, E.eval, CmpOp.eval, t2_16, t2_17,
    bv_ult_nat (by omega : 0x1400 + 8 * (r + 1) < 2 ^ 64) (by omega : 0x1400 + 8 * 14 < 2 ^ 64), decide_eq_true_eq]
  by_cases h : r + 1 < 14
  · rw [if_pos h, if_pos (by omega)]; exact bv_reloc_off p _ _ _ (by decide)
  · rw [if_neg h, if_neg (by omega)]; exact bv_reloc_off p _ _ _ (by decide)

/-- Loop state: the rounds below `r` are stored. `X` is the raw part of the digest and `O` the owners. -/
structure LeafInv (t : MachineState) (X : Nat) (O : Nat → Nat) (r : Nat) : Prop where
  x16 : t.getReg .x16 = BitVec.ofNat 64 (0x1400 + 8 * r)
  x6 : t.getReg .x6 = BitVec.ofNat 64 (X / 2 ^ leafBit r)
  x28 : t.getReg .x28 = BitVec.ofNat 64 (O r)
  x17 : t.getReg .x17 = 0x1470#64
  x30 : t.getReg .x30 = 0x1410#64
  x7 : t.getReg .x7 = if r < 2 then 4#64 else 3#64
  x31 : t.getReg .x31 = if r < 2 then 15#64 else 7#64
  leaf : ∀ j < r, t.getMem (BitVec.ofNat 64 (0x1400 + 8 * j)) = BitVec.ofNat 64 (X / 2 ^ leafBit j % 2 ^ roundL j)
  own : ∀ j < r, t.getMem (BitVec.ofNat 64 (0x1480 + 8 * j)) = BitVec.ofNat 64 (O j)

/-- Where the loop for round `r` starts. -/
def leafPc (r : Nat) : Nat := if r < 14 then 53 else 65

theorem leaf_step {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (hP : ∀ i < 99, P (p + BitVec.ofNat 64 (4 * i))) (X : Nat) (hX : X < 2 ^ 81) (O : Nat → Nat) (hO : ∀ r, O r < 512)
    (hOs : ∀ r < 14, O (r + 1) = (O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512) (r : Nat) (hr : r < 14) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * leafPc r)) (hI : LeafInv s X O r) :
    ∃ t k, k ≤ 12 ∧ PSteps image P s k k t ∧ t.pc = p + BitVec.ofNat 64 (4 * leafPc (r + 1)) ∧ RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x31] s t ∧ LeafInv t X O (r + 1) ∧
      MemEqOutside [(0x1400, 0x1500)] s t := by
  have hB : 35 ≤ leafBit r := by unfold leafBit; split_ifs <;> omega
  have hT : X / 2 ^ leafBit r < 2 ^ 64 := by
    refine lt_of_le_of_lt (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hB) (by decide)) ?_; omega
  have hbs : leafBit (r + 1) = leafBit r + roundL r := by unfold leafBit roundL; split_ifs <;> omega
  rw [leafPc, if_pos hr] at hpc
  obtain ⟨t, k, hk, st, pt, rt, e16, e6, e28, e7, e31, w1, w2, mt⟩ :=
    leaf_turn hc hP r _ (O r) hr hT (hO r) s hpc hI.x16 hI.x30 hI.x17 hI.x6 hI.x28 hI.x7 hI.x31
  refine ⟨t, k, hk, st, by rw [pt, leafPc], rt,
    ⟨e16, ?_, by rw [e28, hOs r hr], (rt _ (by decide)).trans hI.x17, (rt _ (by decide)).trans hI.x30, e7, e31, fun j hj => ?_, fun j hj => ?_⟩, fun m hm => ?_⟩
  · rw [e6, Nat.div_div_eq_div_mul, ← pow_add, hbs]
  · by_cases h : j = r
    · rw [h, w1]
    · rw [mt _ (adr_ne (by omega) (by omega) (by omega)) (adr_ne (by omega) (by omega) (by omega)), hI.leaf j (by omega)]
  · by_cases h : j = r
    · rw [h, w2]
    · rw [mt _ (adr_ne (by omega) (by omega) (by omega)) (adr_ne (by omega) (by omega) (by omega)), hI.own j (by omega)]
  · have h0 := hm _ (List.mem_singleton_self _)
    simp only at h0
    apply mt
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
    · rintro rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega

theorem leaf_loop {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (hP : ∀ i < 99, P (p + BitVec.ofNat 64 (4 * i))) (X : Nat) (hX : X < 2 ^ 81) (O : Nat → Nat) (hO : ∀ r, O r < 512)
    (hOs : ∀ r < 14, O (r + 1) = (O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512) :
    ∀ n r, r + n = 14 → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * leafPc r) → LeafInv s X O r →
      ∃ t k, k ≤ 12 * n ∧ PSteps image P s k k t ∧ t.pc = p + BitVec.ofNat 64 (4 * 65) ∧ RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x31] s t ∧ LeafInv t X O 14 ∧
        MemEqOutside [(0x1400, 0x1500)] s t := by
  intro n
  induction n with
  | zero =>
    rintro r hr s hpc hI
    obtain rfl : r = 14 := hr
    exact ⟨s, 0, by omega, PSteps.refl _, hpc, fun _ _ => rfl, hI, fun _ _ => rfl⟩
  | succ n ih =>
    intro r hr s hpc hI
    obtain ⟨t, k1, hk1, st, pt, rt, It, mt⟩ := leaf_step hc hP X hX O hO hOs r (by omega) s hpc hI
    obtain ⟨u, k2, hk2, su, pu, ru, Iu, mu⟩ := ih (r + 1) (by omega) t pt It
    exact ⟨u, k1 + k2, by omega, st.trans su, pu, rt.trans ru (fun _ h => h) (fun _ h => h), Iu, mt.trans mu⟩

theorem leaf_loop_all {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (hP : ∀ i < 99, P (p + BitVec.ofNat 64 (4 * i))) (X : Nat) (hX : X < 2 ^ 81) (O : Nat → Nat) (hO : ∀ r, O r < 512)
    (hOs : ∀ r < 14, O (r + 1) = (O r * 2 ^ roundL r + X / 2 ^ leafBit r % 2 ^ roundL r) % 512)
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 51))
    (h16 : s.getReg .x16 = 0x1400#64) (h6 : s.getReg .x6 = BitVec.ofNat 64 (X / 2 ^ leafBit 0))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (O 0)) (h17 : s.getReg .x17 = 0x1470#64) (h30 : s.getReg .x30 = 0x1410#64) :
    ∃ t k, k ≤ 170 ∧ PSteps image P s k k t ∧ t.pc = p + BitVec.ofNat 64 (4 * 65) ∧ RegsPreserved [.x6, .x7, .x16, .x28, .x29, .x31] s t ∧ LeafInv t X O 14 ∧
      MemEqOutside [(0x1400, 0x1500)] s t := by
  have si := symRun_psteps_reloc dlSymInit dlIndInit (CodeAt.sub hc 51 2 (by decide)) (hP_sub (k := 51) (m := 2) hP (by decide)) s hpc (by simp [Result.obligsSafe, dlSymInit.res, Oblig.allSafe])
  set s1 := dlSymInit.res.st.toState s (dlSymInit.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 51) - 0x1000#64)) with hs1
  have hp1 : s1.pc = p + BitVec.ofNat 64 (4 * 53) := by
    rw [hs1, SymState.toState_pc]; simp only [dlSymInit.res, E.eval]; exact bv_reloc_off p _ _ _ (by decide)
  have hri : RegsPreserved [.x7, .x31] s s1 := SymState.regsPreserved rfl s _
  have hmi : ∀ m, s1.getMem m = s.getMem m := SymState.memEq_of_nil rfl s _
  obtain ⟨t, k, hk, st, pt, rt, It, mt⟩ := leaf_loop hc hP X hX O hO hOs 14 0 rfl s1 hp1
    ⟨(hri .x16 (by decide)).trans h16, (hri .x6 (by decide)).trans h6, (hri .x28 (by decide)).trans h28,
     (hri .x17 (by decide)).trans h17, (hri .x30 (by decide)).trans h30,
     by rw [hs1, SymState.toState_getReg]; simp [dlSymInit.res, RegFile.get, E.eval],
     by rw [hs1, SymState.toState_getReg]; simp [dlSymInit.res, RegFile.get, E.eval],
     fun j hj => absurd hj (by omega), fun j hj => absurd hj (by omega)⟩
  exact ⟨t, 2 + k, by omega, si.trans st, pt, hri.trans rt (by decide) (fun _ h => h), It, fun m hm => (mt m hm).trans (hmi m)⟩

/-! ### Word numbers of the weighted rounds -/

private def dlK1 : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 89).take 3
private def dlK2 : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 93).take 3
shrincs_block dlSymK1 := symRun {} dlK1 0x1000#64 50
shrincs_block dlSymK2 := symRun {} dlK2 0x1000#64 50
private theorem dlIndK1 : allPcIndep dlK1 = true := rfl
private theorem dlIndK2 : allPcIndep dlK2 = true := rfl

theorem tab_byte : ∀ k < 255, tabWord (k / 8) / 2 ^ (8 * (k % 8)) % 256 = midTab.getD k 0 ∧ tabWord (k / 8) < 2 ^ 64 := by decide +kernel
theorem r0_tab_byte : ∀ k < 255, r0TabWord (k / 8) / 2 ^ (8 * (k % 8)) % 256 = r0Tab.getD k 0 ∧ r0TabWord (k / 8) < 2 ^ 64 := by decide +kernel
theorem r1_tab_byte : ∀ k < 255, r1TabWord (k / 8) / 2 ^ (8 * (k % 8)) % 256 = r1Tab.getD k 0 ∧ r1TabWord (k / 8) < 2 ^ 64 := by decide +kernel
theorem r14_tab_byte : ∀ k < 255, r14TabWord (k / 8) / 2 ^ (8 * (k % 8)) % 256 = r14Tab.getD k 0 ∧ r14TabWord (k / 8) < 2 ^ 64 := by decide +kernel

theorem tab_byte_mem {s : MachineState} {base : Nat} {tab : List Nat} {tw : Nat → Nat} (hb8 : base % 8 = 0) (hb : base + 256 < 2 ^ 64)
    (hmem : ∀ i < 32, s.getMem (BitVec.ofNat 64 (base + 8 * i)) = BitVec.ofNat 64 (tw i))
    (htb : ∀ k < 255, tw (k / 8) / 2 ^ (8 * (k % 8)) % 256 = tab.getD k 0 ∧ tw (k / 8) < 2 ^ 64) {k : Nat} (hk : k < 255) :
    (s.getByte (BitVec.ofNat 64 (base + k))).zeroExtend 64 = BitVec.ofNat 64 (tab.getD k 0) := by
  have e1 : (BitVec.ofNat 64 base).toNat = base := bv_ofNat_toNat_of_lt (by omega)
  have h1 := getByte_aligned_eq s (BitVec.ofNat 64 base) (by omega) (k / 8) (k % 8) (Nat.mod_lt _ (by decide)) (by omega)
  obtain ⟨t1, t2⟩ := htb k hk
  have t3 : tab.getD k 0 < 256 := t1 ▸ Nat.mod_lt _ (by decide)
  rw [e1, Nat.div_add_mod, bv_ofNat_add, hmem _ (by omega)] at h1
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (lt_trans t3 (by decide)), BitVec.zeroExtend, BitVec.toNat_setWidth, extractByte, BitVec.truncate, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt t2, Nat.mul_comm (k % 8) 8]
  generalize 8 * (k % 8) = z at *
  generalize tw (k / 8) / 2 ^ z = y at *
  omega

theorem MidTabAt.of_words {s : MachineState}
    (hr0 : ∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe4f0 + 8 * i)) = BitVec.ofNat 64 (r0TabWord i))
    (hr1 : ∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe5f0 + 8 * i)) = BitVec.ofNat 64 (r1TabWord i))
    (hr14 : ∀ i < 32, s.getMem (BitVec.ofNat 64 (0xffe6f0 + 8 * i)) = BitVec.ofNat 64 (r14TabWord i))
    (hmid : ∀ i < 32, s.getMem (BitVec.ofNat 64 (0xfff970 + 8 * i)) = BitVec.ofNat 64 (tabWord i)) : MidTabAt s :=
  ⟨hr0, hr1, hr14, hmid⟩

theorem mt_byte {s : MachineState} (h : MidTabAt s) {k : Nat} (hk : k < 255) : (s.getByte (BitVec.ofNat 64 (0xfff970 + k))).zeroExtend 64 = BitVec.ofNat 64 (midTab.getD k 0) :=
  tab_byte_mem (by decide) (by decide) h.mid tab_byte hk
theorem r0_byte {s : MachineState} (h : MidTabAt s) {k : Nat} (hk : k < 255) : (s.getByte (BitVec.ofNat 64 (0xffe4f0 + k))).zeroExtend 64 = BitVec.ofNat 64 (r0Tab.getD k 0) :=
  tab_byte_mem (by decide) (by decide) h.r0 r0_tab_byte hk
theorem r1_byte {s : MachineState} (h : MidTabAt s) {k : Nat} (hk : k < 255) : (s.getByte (BitVec.ofNat 64 (0xffe5f0 + k))).zeroExtend 64 = BitVec.ofNat 64 (r1Tab.getD k 0) :=
  tab_byte_mem (by decide) (by decide) h.r1 r1_tab_byte hk
theorem r14_byte {s : MachineState} (h : MidTabAt s) {k : Nat} (hk : k < 255) : (s.getByte (BitVec.ofNat 64 (0xffe6f0 + k))).zeroExtend 64 = BitVec.ofNat 64 (r14Tab.getD k 0) :=
  tab_byte_mem (by decide) (by decide) h.r14 r14_tab_byte hk

/-- The `lbu` of the middle-round loop: from a rank to a plain word number. -/
theorem lbu_mt {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (hP : ∀ i < 99, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 92)) (hro : MidTabAt s) {k : Nat} (hk : k < 255)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (k + 0x1000000)) :
    ∃ t, PSteps image P s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 93) ∧ RegsPreserved [.x28] s t ∧ t.getReg .x28 = BitVec.ofNat 64 (midTab.getD k 0) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : s.getReg .x28 + signExtend12 0x970#12 = BitVec.ofNat 64 (0xfff970 + k) := by
    rw [h28, show signExtend12 0x970#12 = BitVec.ofNat 64 (2 ^ 64 - 1680) from by decide, bv_ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have st := PSteps.of_lbu (P := P) (hpc ▸ hP 92 (by decide)) (rd := .x28) (rs1 := .x28) (off := 0x970#12) ((CodeAt.fetch_at hc 92 _ rfl s hpc).trans rfl) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega)) (by rw [hA]; exact safeRange_hi_1 (by unfold VM_HI; omega) (by omega))
  rw [hA, mt_byte hro hk] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _
    rw [hpc, BitVec.add_assoc]; congr 1
  · rw [MachineState.getReg_setPC]
    exact MachineState.getReg_setReg_ne s .x28 r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · simp

theorem MidTabAt.keep {s t : MachineState} (h : MidTabAt s) (hm : ∀ n, 0x2000 ≤ n → n < 2 ^ 64 → t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n)) : MidTabAt t :=
  ⟨fun i hi => (hm _ (by omega) (by omega)).trans (h.r0 i hi),
   fun i hi => (hm _ (by omega) (by omega)).trans (h.r1 i hi),
   fun i hi => (hm _ (by omega) (by omega)).trans (h.r14 i hi),
   fun i hi => (hm _ (by omega) (by omega)).trans (h.mid i hi)⟩

theorem rk_turn {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (hP : ∀ i < 99, P (p + BitVec.ofNat 64 (4 * i))) (A Q T : Nat) (hA8 : A % 8 = 0) (hA : A < 0x2000) (hE : Q < 0x2000) (hT : T < 2 ^ 64) (s : MachineState)
    (hpc : s.pc = p + BitVec.ofNat 64 (4 * 89)) (hro : MidTabAt s)
    (h16 : s.getReg .x16 = BitVec.ofNat 64 A) (h30 : s.getReg .x30 = BitVec.ofNat 64 Q) (h7 : s.getReg .x7 = 255#64) (htp : s.getReg .x4 = 0x1000000#64) (h6 : s.getReg .x6 = BitVec.ofNat 64 T) :
    ∃ t, PSteps image P s 7 13 t ∧ t.pc = p + BitVec.ofNat 64 (4 * if A + 8 < Q then 89 else 96) ∧ RegsPreserved [.x6, .x16, .x28] s t ∧ t.getReg .x16 = BitVec.ofNat 64 (A + 8) ∧
      t.getReg .x6 = BitVec.ofNat 64 (T / 255) ∧ t.getMem (BitVec.ofNat 64 A) = BitVec.ofNat 64 (midTab.getD (T % 255) 0) ∧ ∀ m, m ≠ BitVec.ofNat 64 A → t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := S2769.Machine.Dig.InlineV.plain_block_psteps hc 89 3 rfl (by decide) dlSymK1 dlIndK1 rfl rfl (hP_sub (k := 89) (m := 3) hP (by decide)) s hpc
  replace r1 : RegsPreserved [.x6, .x28] s t1 := r1 _ rfl
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (T / 255) := by
    rw [← rv64_divu_ofNat T 255 hT (by decide) (by decide), ← h6, ← h7]; exact v1 _
  have e28 : t1.getReg .x28 = BitVec.ofNat 64 (T % 255 + 0x1000000) := by
    rw [← bv_ofNat_add, ← rv64_remu_ofNat T 255 hT (by decide) (by decide), ← h6, ← h7, ← htp]; exact v1 _
  obtain ⟨t2, s2, p2, r2, f28, m2⟩ := lbu_mt hc hP t1 (p1.trans (bv_reloc_off p _ _ _ (by simp [dlSymK1.res, E.eval]))) (hro.keep fun n _ _ => m1 _) (Nat.mod_lt _ (by decide)) e28
  have r02 : RegsPreserved [.x6, .x28] s t2 := r1.trans r2 (fun _ h => h) (by decide)
  have g16 := (r02 .x16 (by decide)).trans h16
  have g30 := (r02 .x30 (by decide)).trans h30
  have s3 := symRun_psteps_reloc dlSymK2 dlIndK2 (CodeAt.sub hc 93 3 (by decide)) (hP_sub (k := 93) (m := 3) hP (by decide)) t2 p2 (by
    simp only [Result.obligsSafe, dlSymK2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, g16]
    exact safeAccessValid_of_accessValid (by lane_acc) (Or.inl (by rw [BitVec.add_zero, bv_ofNat_toNat_of_lt (by omega)]; unfold VM_LO; omega)))
  generalize hq1 : dlSymK2.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 93) - 0x1000#64) = q1 at *
  have e16 : t2.getReg .x16 + 8#64 = BitVec.ofNat 64 (A + 8) := by rw [g16]; exact bv_ofNat_add _ 8
  have r3 : RegsPreserved [.x16] t2 (dlSymK2.res.st.toState t2 q1) := SymState.regsPreserved rfl t2 _
  refine ⟨_, ((s1.trans s2).trans s3).of_eq rfl rfl, ?_, (r02.mono (by decide)).trans r3 (c := [.x6, .x16, .x28]) (fun _ h => h) (by decide), e16, (r3 _ (by decide)).trans ((r2 _ (by decide)).trans e6), ?_, fun m h => ?_⟩
  · rw [SymState.toState_pc, ← hq1]
    simp only [dlSymK2.res, E.eval, BinOp.eval, CmpOp.eval, e16, g30, bv_ult_nat (by omega : A + 8 < 2 ^ 64) (by omega : Q < 2 ^ 64), decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  · have h := read_reg dlSymK2.res.st t2 q1 .x16 0#64 rfl
    rw [BitVec.add_zero, g16] at h
    exact h.trans f28
  · rw [SymState.toState_getMem, memEval_eq_of_ne, m2, m1]
    intro kv hkv
    simp only [dlSymK2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv
    simpa only [Addr.eval, E.eval, g16, BitVec.add_zero] using h

theorem rk_loop {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (hP : ∀ i < 99, P (p + BitVec.ofNat 64 (4 * i))) (Q : Nat) (hE : Q < 0x2000) :
    ∀ n A T, A + 8 * (n + 1) = Q → A % 8 = 0 → T < 2 ^ 64 → ∀ s : MachineState, s.pc = p + BitVec.ofNat 64 (4 * 89) → MidTabAt s → s.getReg .x16 = BitVec.ofNat 64 A → s.getReg .x30 = BitVec.ofNat 64 Q →
      s.getReg .x7 = 255#64 → s.getReg .x4 = 0x1000000#64 → s.getReg .x6 = BitVec.ofNat 64 T →
      ∃ t, PSteps image P s (7 * (n + 1)) (13 * (n + 1)) t ∧ t.pc = p + BitVec.ofNat 64 (4 * 96) ∧ RegsPreserved [.x6, .x16, .x28] s t ∧ t.getReg .x16 = BitVec.ofNat 64 Q ∧
        (∀ j ≤ n, t.getMem (BitVec.ofNat 64 (A + 8 * j)) = BitVec.ofNat 64 (midTab.getD (T / 255 ^ j % 255) 0)) ∧ MemEqOutside [(A, Q)] s t := by
  intro n
  induction n with
  | zero =>
    intro A T hA h8 hT s hpc hro h16 h30 h7 htp h6
    obtain ⟨t, st, pt, rt, e16, e6, w, mt⟩ := rk_turn hc hP A Q T h8 (by omega) hE hT s hpc hro h16 h30 h7 htp h6
    rw [if_neg (by omega)] at pt
    refine ⟨t, st, pt, rt, by rw [e16, ← hA], fun j hj => ?_, fun m hm => mt m ?_⟩
    · obtain rfl : j = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, w, pow_zero, Nat.div_one]
    · rintro rfl
      have h0 := hm _ (List.mem_singleton_self _)
      rw [bv_ofNat_toNat_of_lt (by omega)] at h0; simp only at h0; omega
  | succ n ih =>
    intro A T hA h8 hT s hpc hro h16 h30 h7 htp h6
    obtain ⟨t, st, pt, rt, e16, e6, w, mt⟩ := rk_turn hc hP A Q T h8 (by omega) hE hT s hpc hro h16 h30 h7 htp h6
    rw [if_pos (by omega)] at pt
    obtain ⟨u, su, pu, ru, f16, wu, mu⟩ := ih (A + 8) (T / 255) (by omega) (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) hT) t pt (hro.keep fun n h1 h2 => mt _ (adr_ne (by omega) (by omega) (by omega))) e16
      ((rt _ (by decide)).trans h30) ((rt _ (by decide)).trans h7) ((rt _ (by decide)).trans htp) e6
    refine ⟨u, (st.trans su).of_eq (by ring) (by ring), pu, rt.trans ru (fun _ h => h) (fun _ h => h), f16, fun j hj => ?_, fun m hm => ?_⟩
    · cases j with
      | zero =>
        rw [mu, Nat.mul_zero, Nat.add_zero, w, pow_zero, Nat.div_one]
        intro r hr; rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
      | succ j =>
        have h := wu j (by omega)
        rw [Nat.div_div_eq_div_mul, ← pow_succ', show A + 8 + 8 * j = A + 8 * (j + 1) by omega] at h
        exact h
    · have h0 := hm _ (List.mem_singleton_self _)
      simp only at h0
      rw [mu, mt]
      · rintro rfl
        rw [bv_ofNat_toNat_of_lt (by omega)] at h0; omega
      · intro r hr; rw [List.mem_singleton.1 hr]; simp only; omega

private def dfA0 : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 65).take 9
private def dfA1 : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 75).take 4
private def dfA2 : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 80).take 3
private def dfA3 : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 84).take 1
private def dfB : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 85).take 4
private def dfC : List (BitVec 32) := (CODE_decode_hmsg_fieldsI.drop 96).take 3
shrincs_block dfSymA0 := symRun {} dfA0 0x1000#64 50
shrincs_block dfSymA1 := symRun {} dfA1 0x1000#64 50
shrincs_block dfSymA2 := symRun {} dfA2 0x1000#64 50
shrincs_block dfSymA3 := symRun {} dfA3 0x1000#64 50
shrincs_block dfSymB := symRun {} dfB 0x1000#64 50
shrincs_block dfSymC := symRun {} dfC 0x1000#64 50
private theorem dfIndA0 : allPcIndep dfA0 = true := rfl
private theorem dfIndA1 : allPcIndep dfA1 = true := rfl
private theorem dfIndA2 : allPcIndep dfA2 = true := rfl
private theorem dfIndA3 : allPcIndep dfA3 = true := rfl
private theorem dfIndB : allPcIndep dfB = true := rfl
private theorem dfIndC : allPcIndep dfC = true := rfl

private theorem lbu_r0 {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (hP : ∀ i < 99, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 74)) (hro : MidTabAt s) {k : Nat} (hk : k < 255)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (k + 0xffe000)) :
    ∃ t, PSteps image P s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 75) ∧ RegsPreserved [.x28] s t ∧ t.getReg .x28 = BitVec.ofNat 64 (r0Tab.getD k 0) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : s.getReg .x28 + signExtend12 0x4f0#12 = BitVec.ofNat 64 (0xffe4f0 + k) := by
    rw [h28, show signExtend12 0x4f0#12 = BitVec.ofNat 64 0x4f0 from by decide, bv_ofNat_add]; congr 1; omega
  have st := PSteps.of_lbu (P := P) (hpc ▸ hP 74 (by decide)) (rd := .x28) (rs1 := .x28) (off := 0x4f0#12) ((CodeAt.fetch_at hc 74 _ rfl s hpc).trans rfl) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega)) (by rw [hA]; exact safeRange_hi_1 (by unfold VM_HI; omega) (by omega))
  rw [hA, r0_byte hro hk] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; congr 1
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne s .x28 r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · simp

private theorem lbu_r1 {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (hP : ∀ i < 99, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 79)) (hro : MidTabAt s) {k : Nat} (hk : k < 255)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (k + 0xffe000)) :
    ∃ t, PSteps image P s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 80) ∧ RegsPreserved [.x28] s t ∧ t.getReg .x28 = BitVec.ofNat 64 (r1Tab.getD k 0) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : s.getReg .x28 + signExtend12 0x5f0#12 = BitVec.ofNat 64 (0xffe5f0 + k) := by
    rw [h28, show signExtend12 0x5f0#12 = BitVec.ofNat 64 0x5f0 from by decide, bv_ofNat_add]; congr 1; omega
  have st := PSteps.of_lbu (P := P) (hpc ▸ hP 79 (by decide)) (rd := .x28) (rs1 := .x28) (off := 0x5f0#12) ((CodeAt.fetch_at hc 79 _ rfl s hpc).trans rfl) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega)) (by rw [hA]; exact safeRange_hi_1 (by unfold VM_HI; omega) (by omega))
  rw [hA, r1_byte hro hk] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; congr 1
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne s .x28 r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · simp

private theorem lbu_r14 {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (hP : ∀ i < 99, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 83)) (hro : MidTabAt s) {k : Nat} (hk : k < 255)
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (k + 0xffe000)) :
    ∃ t, PSteps image P s 1 1 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 84) ∧ RegsPreserved [.x28] s t ∧ t.getReg .x28 = BitVec.ofNat 64 (r14Tab.getD k 0) ∧ ∀ m, t.getMem m = s.getMem m := by
  have hMB : MEMORY_BYTES = 2 ^ 24 := rfl
  have hA : s.getReg .x28 + signExtend12 0x6f0#12 = BitVec.ofNat 64 (0xffe6f0 + k) := by
    rw [h28, show signExtend12 0x6f0#12 = BitVec.ofNat 64 0x6f0 from by decide, bv_ofNat_add]; congr 1; omega
  have st := PSteps.of_lbu (P := P) (hpc ▸ hP 83 (by decide)) (rd := .x28) (rs1 := .x28) (off := 0x6f0#12) ((CodeAt.fetch_at hc 83 _ rfl s hpc).trans rfl) (accessValid_of_nat _ _ (by rw [hA, wof]; omega) (by omega)) (by rw [hA]; exact safeRange_hi_1 (by unfold VM_HI; omega) (by omega))
  rw [hA, r14_byte hro hk] at st
  refine ⟨_, st, ?_, fun r hr => ?_, ?_, fun m => ?_⟩
  · change s.pc + 4#64 = _; rw [hpc, BitVec.add_assoc]; congr 1
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne s .x28 r _ (fun h => hr (by simp [h]))
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq (by decide)
  · simp

/-- Last leaf and owner, and the weighted word numbers of rounds 0, 1 and 14. -/
theorem df_mid {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (hP : ∀ i < 99, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 65)) (hgp : s.getReg .x3 = 0x1000#64) (hro : MidTabAt s) (F : Nat) (hF : F < 2 ^ 64)
    (h16 : s.getReg .x16 = 0x1470#64) (h10 : s.getReg .x10 = BitVec.ofNat 64 F) :
    ∃ t, PSteps image P s 20 38 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 85) ∧ RegsPreserved [.x6, .x7, .x28, .x29] s t ∧ t.getReg .x7 = 255#64 ∧
      t.getMem 0x1470#64 = s.getReg .x6 ∧ t.getMem 0x14f0#64 = s.getReg .x28 ∧ t.getMem 0x1500#64 = BitVec.ofNat 64 (r0Tab.getD (F / 5265 % 255) 0) ∧
      t.getMem 0x1508#64 = BitVec.ofNat 64 (r1Tab.getD (F / 5265 / 255 % 255) 0) ∧ t.getMem 0x1570#64 = BitVec.ofNat 64 (r14Tab.getD (F / 5265 / 255 / 255 % 255) 0) ∧
      MemEqOutside [(0x1470, 0x1478), (0x14f0, 0x1510), (0x1570, 0x1578)] s t := by
  have s1 := symRun_psteps_reloc dfSymA0 dfIndA0 (CodeAt.sub hc 65 9 (by decide)) (hP_sub (k := 65) (m := 9) hP (by decide)) s hpc (by
    simp only [Result.obligsSafe, dfSymA0.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, h16]; decide)
  generalize hq1 : dfSymA0.res.pc.eval s + (p + BitVec.ofNat 64 (4 * 65) - 0x1000#64) = q1 at *
  have p1 : (dfSymA0.res.st.toState s q1).pc = p + BitVec.ofNat 64 (4 * 74) := hq1.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymA0.res, E.eval]))
  have r1 : RegsPreserved [.x6, .x7, .x28, .x29] s (dfSymA0.res.st.toState s q1) := SymState.regsPreserved rfl s _
  have m1 : MemEqOutside [(0x1470, 0x1478), (0x14f0, 0x1510), (0x1570, 0x1578)] s (dfSymA0.res.st.toState s q1) := by
    refine SymState.memEqOutside s _ fun kv hkv m hm => ?_
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    simp only [dfSymA0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> simp only [Addr.eval, E.eval, h16] <;> lane_ne
  have w14 : (dfSymA0.res.st.toState s q1).getMem 0x1470#64 = s.getReg .x6 := by
    have h := read_reg dfSymA0.res.st s q1 .x16 0#64 rfl; rw [h16, BitVec.add_zero] at h; exact h
  have o14 : (dfSymA0.res.st.toState s q1).getMem 0x14f0#64 = s.getReg .x28 := by
    have h := read_reg dfSymA0.res.st s q1 .x16 128#64 rfl; rw [h16] at h; exact h
  have e1 : rv64_divu (s.getReg .x10) 5265#64 = BitVec.ofNat 64 (F / 5265) := by rw [h10]; exact rv64_divu_ofNat _ _ hF (by decide) (by decide)
  have e2 : rv64_divu (rv64_divu (s.getReg .x10) 5265#64) 255#64 = BitVec.ofNat 64 (F / 5265 / 255) := by rw [e1]; exact rv64_divu_ofNat _ _ (by omega) (by decide) (by decide)
  have g1 : rv64_remu (rv64_divu (s.getReg .x10) 5265#64) 255#64 = BitVec.ofNat 64 (F / 5265 % 255) := by rw [e1]; exact rv64_remu_ofNat _ _ (by omega) (by decide) (by decide)
  have t1_6 : (dfSymA0.res.st.toState s q1).getReg .x6 = BitVec.ofNat 64 (F / 5265 / 255) := by
    simpa only [SymState.toState_getReg, dfSymA0.res, RegFile.get, E.eval, BinOp.eval, hgp, show (0x1000#64 + 1169#64 : Word) = 5265#64 from rfl] using e2
  have t1_7 : (dfSymA0.res.st.toState s q1).getReg .x7 = 255#64 := rfl
  have t1_29 : (dfSymA0.res.st.toState s q1).getReg .x29 = 0xffe000#64 := rfl
  have t1_28 : (dfSymA0.res.st.toState s q1).getReg .x28 = BitVec.ofNat 64 (F / 5265 % 255 + 0xffe000) := by
    have : (dfSymA0.res.st.toState s q1).getReg .x28 = rv64_remu (rv64_divu (s.getReg .x10) 5265#64) 255#64 + 0xffe000#64 := by simp only [SymState.toState_getReg, dfSymA0.res, RegFile.get, E.eval, BinOp.eval, hgp, show (0x1000#64 + 1169#64 : Word) = 5265#64 from rfl]
    rw [this, g1, bv_ofNat_add]
  generalize dfSymA0.res.st.toState s q1 = t1 at *
  have hro1 : MidTabAt t1 := hro.keep fun n h1 h2 => m1 _ fun r hr => by
    rw [bv_ofNat_toNat_of_lt h2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp only <;> omega
  obtain ⟨t2, s2, p2, r2, t2_28, m2⟩ := lbu_r0 hc hP t1 p1 hro1 (Nat.mod_lt _ (by decide)) t1_28
  have t2_16 : t2.getReg .x16 = 0x1470#64 := (r2 .x16 (by decide)).trans ((r1 .x16 (by decide)).trans h16)
  have t2_6 : t2.getReg .x6 = BitVec.ofNat 64 (F / 5265 / 255) := (r2 .x6 (by decide)).trans t1_6
  have t2_7 : t2.getReg .x7 = 255#64 := (r2 .x7 (by decide)).trans t1_7
  have t2_29 : t2.getReg .x29 = 0xffe000#64 := (r2 .x29 (by decide)).trans t1_29
  have s3 := symRun_psteps_reloc dfSymA1 dfIndA1 (CodeAt.sub hc 75 4 (by decide)) (hP_sub (k := 75) (m := 4) hP (by decide)) t2 p2 (by
    simp only [Result.obligsSafe, dfSymA1.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, t2_16]; decide)
  generalize hq3 : dfSymA1.res.pc.eval t2 + (p + BitVec.ofNat 64 (4 * 75) - 0x1000#64) = q3 at *
  have p3 : (dfSymA1.res.st.toState t2 q3).pc = p + BitVec.ofNat 64 (4 * 79) := hq3.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymA1.res, E.eval]))
  have r3 : RegsPreserved [.x6, .x28] t2 (dfSymA1.res.st.toState t2 q3) := SymState.regsPreserved rfl t2 _
  have m3 : ∀ m, m ≠ 0x1500#64 → (dfSymA1.res.st.toState t2 q3).getMem m = t2.getMem m := fun m hm => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [dfSymA1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    simpa only [Addr.eval, E.eval, t2_16, show (5232#64 + 144#64 : Word) = 5376#64 from rfl] using hm
  have k0 : (dfSymA1.res.st.toState t2 q3).getMem 0x1500#64 = BitVec.ofNat 64 (r0Tab.getD (F / 5265 % 255) 0) := by
    have h := read_reg dfSymA1.res.st t2 q3 .x16 144#64 rfl; rw [t2_16] at h; exact h.trans t2_28
  have t3_6 : (dfSymA1.res.st.toState t2 q3).getReg .x6 = BitVec.ofNat 64 (F / 5265 / 255 / 255) := by
    have : (dfSymA1.res.st.toState t2 q3).getReg .x6 = rv64_divu (t2.getReg .x6) (t2.getReg .x7) := rfl
    rw [this, t2_6, t2_7]; exact rv64_divu_ofNat _ _ (by omega) (by decide) (by decide)
  have t3_28 : (dfSymA1.res.st.toState t2 q3).getReg .x28 = BitVec.ofNat 64 (F / 5265 / 255 % 255 + 0xffe000) := by
    have : (dfSymA1.res.st.toState t2 q3).getReg .x28 = rv64_remu (t2.getReg .x6) (t2.getReg .x7) + t2.getReg .x29 := rfl
    rw [this, t2_6, t2_7, t2_29, rv64_remu_ofNat _ _ (by omega) (by decide) (by decide), bv_ofNat_add]
  generalize dfSymA1.res.st.toState t2 q3 = t3 at *
  have hro3 : MidTabAt t3 := hro1.keep fun n h1 h2 => (m3 _ (adr_ne (by omega) (by decide) (by omega))).trans (m2 _)
  obtain ⟨t4, s4, p4, r4, t4_28, m4⟩ := lbu_r1 hc hP t3 p3 hro3 (Nat.mod_lt _ (by decide)) t3_28
  have t4_16 : t4.getReg .x16 = 0x1470#64 := (r4 .x16 (by decide)).trans ((r3 .x16 (by decide)).trans t2_16)
  have t4_6 : t4.getReg .x6 = BitVec.ofNat 64 (F / 5265 / 255 / 255) := (r4 .x6 (by decide)).trans t3_6
  have t4_7 : t4.getReg .x7 = 255#64 := (r4 .x7 (by decide)).trans ((r3 .x7 (by decide)).trans t2_7)
  have t4_29 : t4.getReg .x29 = 0xffe000#64 := (r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans t2_29)
  have s5 := symRun_psteps_reloc dfSymA2 dfIndA2 (CodeAt.sub hc 80 3 (by decide)) (hP_sub (k := 80) (m := 3) hP (by decide)) t4 p4 (by
    simp only [Result.obligsSafe, dfSymA2.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, t4_16]; decide)
  generalize hq5 : dfSymA2.res.pc.eval t4 + (p + BitVec.ofNat 64 (4 * 80) - 0x1000#64) = q5 at *
  have p5 : (dfSymA2.res.st.toState t4 q5).pc = p + BitVec.ofNat 64 (4 * 83) := hq5.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymA2.res, E.eval]))
  have r5 : RegsPreserved [.x28] t4 (dfSymA2.res.st.toState t4 q5) := SymState.regsPreserved rfl t4 _
  have m5 : ∀ m, m ≠ 0x1508#64 → (dfSymA2.res.st.toState t4 q5).getMem m = t4.getMem m := fun m hm => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [dfSymA2.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    simpa only [Addr.eval, E.eval, t4_16, show (5232#64 + 152#64 : Word) = 5384#64 from rfl] using hm
  have k1 : (dfSymA2.res.st.toState t4 q5).getMem 0x1508#64 = BitVec.ofNat 64 (r1Tab.getD (F / 5265 / 255 % 255) 0) := by
    have h := read_reg dfSymA2.res.st t4 q5 .x16 152#64 rfl; rw [t4_16] at h; exact h.trans t4_28
  have t5_28 : (dfSymA2.res.st.toState t4 q5).getReg .x28 = BitVec.ofNat 64 (F / 5265 / 255 / 255 % 255 + 0xffe000) := by
    have : (dfSymA2.res.st.toState t4 q5).getReg .x28 = rv64_remu (t4.getReg .x6) (t4.getReg .x7) + t4.getReg .x29 := rfl
    rw [this, t4_6, t4_7, t4_29, rv64_remu_ofNat _ _ (by omega) (by decide) (by decide), bv_ofNat_add]
  generalize dfSymA2.res.st.toState t4 q5 = t5 at *
  have hro5 : MidTabAt t5 := hro3.keep fun n h1 h2 => (m5 _ (adr_ne (by omega) (by decide) (by omega))).trans (m4 _)
  obtain ⟨t6, s6, p6, r6, t6_28, m6⟩ := lbu_r14 hc hP t5 p5 hro5 (Nat.mod_lt _ (by decide)) t5_28
  have t6_16 : t6.getReg .x16 = 0x1470#64 := (r6 .x16 (by decide)).trans ((r5 .x16 (by decide)).trans t4_16)
  have s7 := symRun_psteps_reloc dfSymA3 dfIndA3 (CodeAt.sub hc 84 1 (by decide)) (hP_sub (k := 84) (m := 1) hP (by decide)) t6 p6 (by
    simp only [Result.obligsSafe, dfSymA3.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, t6_16]; decide)
  generalize hq7 : dfSymA3.res.pc.eval t6 + (p + BitVec.ofNat 64 (4 * 84) - 0x1000#64) = q7 at *
  have p7 : (dfSymA3.res.st.toState t6 q7).pc = p + BitVec.ofNat 64 (4 * 85) := hq7.symm.trans (bv_reloc_off p _ _ _ (by simp [dfSymA3.res, E.eval]))
  have r7 : RegsPreserved [] t6 (dfSymA3.res.st.toState t6 q7) := SymState.regsPreserved rfl t6 _
  have m7 : ∀ m, m ≠ 0x1570#64 → (dfSymA3.res.st.toState t6 q7).getMem m = t6.getMem m := fun m hm => by
    rw [SymState.toState_getMem, memEval_eq_of_ne]
    intro kv hkv; simp only [dfSymA3.res, List.mem_cons, List.not_mem_nil, or_false] at hkv; subst hkv
    simpa only [Addr.eval, E.eval, t6_16, show (5232#64 + 256#64 : Word) = 5488#64 from rfl] using hm
  have k14 : (dfSymA3.res.st.toState t6 q7).getMem 0x1570#64 = BitVec.ofNat 64 (r14Tab.getD (F / 5265 / 255 / 255 % 255) 0) := by
    have h := read_reg dfSymA3.res.st t6 q7 .x16 256#64 rfl; rw [t6_16] at h; exact h.trans t6_28
  generalize dfSymA3.res.st.toState t6 q7 = t7 at *
  have r07 : RegsPreserved [.x6, .x7, .x28, .x29] s t7 :=
    (((((r1.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)).trans r6 (fun _ h => h) (by decide)).trans r7 (fun _ h => h) (by decide)
  refine ⟨t7, ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).of_eq rfl rfl, p7, r07,
    (r7 .x7 (by decide)).trans ((r6 .x7 (by decide)).trans ((r5 .x7 (by decide)).trans t4_7)),
    (m7 _ (by decide)).trans ((m6 _).trans ((m5 _ (by decide)).trans ((m4 _).trans ((m3 _ (by decide)).trans ((m2 _).trans w14))))),
    (m7 _ (by decide)).trans ((m6 _).trans ((m5 _ (by decide)).trans ((m4 _).trans ((m3 _ (by decide)).trans ((m2 _).trans o14))))),
    (m7 _ (by decide)).trans ((m6 _).trans ((m5 _ (by decide)).trans ((m4 _).trans k0))),
    (m7 _ (by decide)).trans ((m6 _).trans k1), k14, fun m hm => ?_⟩
  have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h3 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  simp only at h2 h3
  rw [m7 m (by rintro rfl; simp at h3), m6 m, m5 m (by rintro rfl; simp at h2), m4 m, m3 m (by rintro rfl; simp at h2), m2 m, m1 m hm]

/-- The word numbers of rounds 2 to 13, and the return. One loop runs twice. -/
theorem df_words {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (hP : ∀ i < 99, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * 85)) (a : BitVec 256) (hro : MidTabAt s)
    (htp : s.getReg .x4 = 0x1000000#64) (h7 : s.getReg .x7 = 255#64) (h16 : s.getReg .x16 = 0x1470#64)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (dw a 2)) (h15 : s.getReg .x15 = BitVec.ofNat 64 (dw a 3)) :
    ∃ t, PSteps image P s 94 166 t ∧ t.pc = p + BitVec.ofNat 64 (4 * 99) ∧ RegsPreserved [.x6, .x16, .x28, .x30, .x31] s t ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1510 + 8 * j)) = BitVec.ofNat 64 (midTab.getD (dgF2 a / 255 ^ j % 255) 0)) ∧
      (∀ j < 6, t.getMem (BitVec.ofNat 64 (0x1540 + 8 * j)) = BitVec.ofNat 64 (midTab.getD (dgF3 a / 255 ^ j % 255) 0)) ∧ MemEqOutside [(0x1510, 0x1570)] s t := by
  obtain ⟨-, f2, f3, -⟩ := dg_fields a
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := S2769.Machine.Dig.InlineV.plain_block_psteps hc 85 4 rfl (by decide) dfSymB dfIndB rfl rfl (hP_sub (k := 85) (m := 4) hP (by decide)) s hpc
  replace r1 : RegsPreserved [.x6, .x16, .x30, .x31] s t1 := r1 _ rfl
  have e6 : t1.getReg .x6 = BitVec.ofNat 64 (dgF2 a) := by
    have e : t1.getReg .x6 = s.getReg .x14 >>> 2 := v1 _
    rw [e, h14, shr_nat 2 l2, f2]
  have e16a : t1.getReg .x16 = 0x1510#64 := by
    have e : t1.getReg .x16 = s.getReg .x16 + 160#64 := v1 _
    rw [e, h16]; rfl
  have e30 : t1.getReg .x30 = 0x1540#64 := by
    rw [v1 .x30]; simp only [dfSymB.res, RegFile.get, E.eval, BinOp.eval, h16]; decide
  have e31 : t1.getReg .x31 = 0x1570#64 := by
    rw [v1 .x31]; simp only [dfSymB.res, RegFile.get, E.eval, BinOp.eval, h16]; decide
  have e7 : t1.getReg .x7 = 255#64 := (r1 .x7 (by decide)).trans h7
  have e29 : t1.getReg .x4 = 0x1000000#64 := (r1 .x4 (by decide)).trans htp
  have o1 : MidTabAt t1 := hro.keep fun n _ _ => m1 _
  obtain ⟨t2, s2, p2, r2, e16, w2, m2⟩ := rk_loop hc hP 0x1540 (by decide) 5 0x1510 _ rfl rfl (by rw [f2]; omega) t1 (p1.trans (bv_reloc_off p _ _ _ (by simp [dfSymB.res, E.eval]))) o1
    e16a e30 e7 e29 e6
  have e15 : t2.getReg .x15 = BitVec.ofNat 64 (dw a 3) := (r2 .x15 (by decide)).trans ((r1 .x15 (by decide)).trans h15)
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := S2769.Machine.Dig.InlineV.plain_block_psteps hc 96 3 rfl (by decide) dfSymC dfIndC rfl rfl (hP_sub (k := 96) (m := 3) hP (by decide)) t2 p2
  replace r3 : RegsPreserved [.x6, .x30] t2 t3 := r3 _ rfl
  have f6 : t3.getReg .x6 = BitVec.ofNat 64 (dgF3 a) := by
    have e : t3.getReg .x6 = t2.getReg .x15 >>> 1 := v3 _
    rw [e, e15, shr_nat 1 l3, f3]
  have f30 : t3.getReg .x30 = 0x1570#64 := by
    have e : t3.getReg .x30 = t2.getReg .x30 + 48#64 := v3 _
    rw [e, r2 _ (by decide), e30]; rfl
  have q3 : t3.pc = p + BitVec.ofNat 64 (4 * 89) := by
    rw [p3]; simp only [dfSymC.res, E.eval, CmpOp.eval, e16, (r2 .x31 (by decide)).trans e31]
    exact bv_reloc_off p _ _ _ (by decide)
  have o3 : MidTabAt t3 := o1.keep fun n h1 h2 => (m3 _).trans (m2 _ fun r hr => by rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt h2]; right; simp only; omega)
  obtain ⟨t4, s4, p4, r4, f16, w4, m4⟩ := rk_loop hc hP 0x1570 (by decide) 5 0x1540 _ rfl rfl (by rw [f3]; omega) t3 q3 o3
    ((r3 _ (by decide)).trans e16) f30 ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans e7)) ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans e29)) f6
  obtain ⟨t5, s5, v5, p5, r5, m5⟩ := S2769.Machine.Dig.InlineV.plain_block_psteps hc 96 3 rfl (by decide) dfSymC dfIndC rfl rfl (hP_sub (k := 96) (m := 3) hP (by decide)) t4 p4
  replace r5 : RegsPreserved [.x6, .x30] t4 t5 := r5 _ rfl
  have q5 : t5.pc = p + BitVec.ofNat 64 (4 * 99) := by
    rw [p5]; simp only [dfSymC.res, E.eval, CmpOp.eval, f16, (r4 .x31 (by decide)).trans ((r3 .x31 (by decide)).trans ((r2 .x31 (by decide)).trans e31))]
    exact bv_reloc_off p _ _ _ (by decide)
  have r15 : RegsPreserved [.x6, .x16, .x28, .x30, .x31] s t5 := (((r1.trans r2 (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)).trans r5 (fun _ h => h) (by decide)
  refine ⟨t5, ((((s1.trans s2).trans s3).trans s4).trans s5).of_eq rfl rfl, q5, r15, fun j hj => ?_, fun j hj => (m5 _).trans (w4 j (by omega)), fun m hm => ?_⟩
  · refine Eq.trans ?_ (w2 j (by omega))
    refine (m5 _).trans ((m4 _ fun r hr => ?_).trans (m3 _))
    rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt (by omega)]; left; simp only; omega
  · have h0 := hm _ (List.mem_singleton_self _)
    simp only at h0
    refine (m5 m).trans (((m4 m fun r hr => ?_).trans (m3 m)).trans ((m2 m fun r hr => ?_).trans (m1 m))) <;> (rw [List.mem_singleton.1 hr]; simp only; omega)

theorem owner_lt (U : Nat) (hU : U ≤ 512) (hU0 : 0 < U) (c : Choice) : ∀ r, owner U c r < 512
  | 0 => lt_of_lt_of_le (Nat.mod_lt _ hU0) hU
  | r + 1 => by rw [owner]; split_ifs; exacts [Nat.mod_lt _ (by decide), by decide]

/-- Word numbers of a digest. -/
theorem wd_val (a : BitVec 256) : word p60 a 0 = dgF1 a / 5265 ∧ word p60 a 1 = dgF1 a / 5265 / 255 ∧ word p60 a 14 = dgF1 a / 5265 / 255 / 255 ∧
    (∀ j < 6, word p60 a (2 + j) = dgF2 a / 255 ^ j) ∧ ∀ j < 6, word p60 a (8 + j) = dgF3 a / 255 ^ j := by
  refine ⟨rfl, ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [Nat.div_div_eq_div_mul]; rfl
  · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; rfl
  · rw [word, if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; rfl
  · rw [word, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]; rfl

theorem decodeHmsgFields_runI_psteps {image : Image} {P : Word → Prop} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (hP : ∀ i < 99, P (p + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = p) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (a : BitVec 256) (gd : Good p60) (carry : Nat) (hout : HoutAt s a) (hro : MidTabAt s) (hgd : dec ok60 a = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 499 ∧ cyc ≤ 599 ∧ PSteps image P s k cyc t ∧ (t.pc = p + BitVec.ofNat 64 (4 * 99) ∧ RegsPreserved leafClob s t ∧ MemEqOutside digestRange s t) ∧ DigestInMem t gd := by
  obtain rfl : gd = ⟨dgPos a, dgChoice a⟩ := by
    rw [dec] at hgd
    split_ifs at hgd
    exact (Prod.mk.inj (Option.some.inj hgd)).1.symm
  obtain ⟨f1, -, -, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have hX : dgRaw a < 2 ^ 81 := by omega
  have hu : (dgPos a).uLog ≤ 6 := by simp only [Pos.uLog, Pos.sh, shallow]; split_ifs <;> omega
  have hU : (dgPos a).U ≤ 512 ∧ 0 < (dgPos a).U := ⟨le_trans (Nat.pow_le_pow_right (by decide) hu) (by decide), by unfold Pos.U; positivity⟩
  -- owners
  have hO := owner_lt (dgPos a).U hU.1 hU.2 (dgChoice a)
  have hO0 : owner (dgPos a).U (dgChoice a) 0 = dw a 0 / 2 ^ 29 % 2 ^ (dgPos a).uLog := by
    have e : dgRaw a / 2 ^ 29 = dw a 0 / 2 ^ 29 + 64 * (dgRaw a / 2 ^ 64 * 2 ^ 29) := by omega
    change dgRaw a / 2 ^ 29 % 64 % 2 ^ (dgPos a).uLog = _
    rw [e, Nat.add_mul_mod_self_left]
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hu)
  have hOs : ∀ r < 14, owner (dgPos a).U (dgChoice a) (r + 1) = (owner (dgPos a).U (dgChoice a) r * 2 ^ roundL r + dgRaw a / 2 ^ leafBit r % 2 ^ roundL r) % 512 := fun r hr => by
    rw [owner, dif_pos (by omega), ← leaf_val a (by omega : r < 15), Choice.leaf, dif_pos (by omega)]; rfl
  obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, r1, m1, g14, g15, g10, g16, g7⟩ := dh_lf1 hc hP s hpc hgp a hout
  have gp1 : t1.getReg .x3 = 0x1000#64 := (r1 .x3 (by decide)).trans hgp
  have hout1 : HoutAt t1 a := fun i hi => (m1 _).trans (hout i hi)
  obtain ⟨t2, s2, p2, r2, m2, H2, e6, e28, w2_14, w3_15, e16, e17, e30⟩ := dh_store hc hP t1 p1 a hout1 gp1 g14 g15 g16 g7 ((r1 _ (by decide)).trans ha3) ((r1 _ (by decide)).trans ha2)
  obtain ⟨t3, k3, hk3, s3, p3, r3, I3, m3⟩ := leaf_loop_all hc hP (dgRaw a) hX _ hO hOs t2 p2 e16 e6 (by rw [e28, hO0]) e17 e30
  have hro3 : MidTabAt t3 := hro.keep fun n h1 h2 => by
    rw [m3, m2, m1] <;> intro r hr <;> rw [List.mem_singleton.1 hr, bv_ofNat_toNat_of_lt h2] <;> simp only <;> omega
  obtain ⟨t4, s4, p4, r4, h7, w14, o14, k0, k1', k14, m4⟩ := df_mid hc hP t3 p3 ((r3 .x3 (by decide)).trans ((r2 .x3 (by decide)).trans gp1)) hro3 (dgF1 a) (by rw [f1]; omega) I3.x16 (by rw [r3 _ (by decide), r2 _ (by decide), g10])
  have M4 : MemEqOutside [(0x10e0, 0x1120), (0x1400, 0x1578)] s t4 := fun m hm => by
    have h1 := hm _ (List.mem_cons_self ..)
    have h2 := hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only at h1 h2
    rw [m4 m, m3 m, m2 m, m1 m] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
  obtain ⟨t5, s5, p5, r5, w5, w6, m5⟩ := df_words hc hP t4 p4 a (hro.keep fun n h1 h2 => M4 _ fun r hr => by
    rw [bv_ofNat_toNat_of_lt h2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp only <;> omega) ((r4 .x4 (by decide)).trans ((r3 .x4 (by decide)).trans ((r2 .x4 (by decide)).trans ((r1 .x4 (by decide)).trans htp)))) h7 ((r4 _ (by decide)).trans I3.x16) ((r4 .x14 (by decide)).trans ((r3 .x14 (by decide)).trans w2_14)) ((r4 .x15 (by decide)).trans ((r3 .x15 (by decide)).trans w3_15))
  have r04 : RegsPreserved leafClob s t4 := ((r1.trans r2 (c := leafClob) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide)).trans r4 (fun _ h => h) (by decide)
  have r05 : RegsPreserved leafClob s t5 := r04.trans r5 (fun _ h => h) (by decide)
  -- words below the loops are kept to the end
  have low : ∀ n < 0x1400, t5.getMem (BitVec.ofNat 64 n) = t2.getMem (BitVec.ofNat 64 n) := fun n hn => by
    rw [m5, m4, m3] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rw [hr]; simp only; omega
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have mid : ∀ n, 0x1400 ≤ n → n < 0x1510 → n < 0x1470 ∨ 0x1478 ≤ n ∧ n < 0x14f0 → t5.getMem (BitVec.ofNat 64 n) = t3.getMem (BitVec.ofNat 64 n) := fun n h1 h2 h3 => by
    rw [m5, m4] <;> intro r hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> rw [bv_ofNat_toNat_of_lt (by omega)]
    · rcases hr with rfl | rfl | rfl <;> simp only <;> omega
    · rw [hr]; simp only; omega
  have hi : ∀ m : Word, m.toNat < 0x1510 ∨ 0x1570 ≤ m.toNat → t5.getMem m = t4.getMem m := fun m h => m5 m fun r hr => by rw [List.mem_singleton.1 hr]; exact h
  obtain ⟨q0, q1, q14, q2, q3⟩ := wd_val a
  refine ⟨t5, _, _, ?_, ?_, (((s1.trans s2).trans s3).trans s4).trans s5, ⟨p5, r05, fun m hm => ?_⟩, ?_⟩
  · omega
  · omega
  · exact (hi m (by have h := hm (0x1400, 0x1578) (by simp [digestRange]); simp only at h; omega)).trans (M4 m hm)
  refine ⟨(low 0x10e0 (by decide)).trans H2.pos, fun l hl => ?_, ?_, (low 0x1118 (by decide)).trans H2.uLog, fun r hr => ?_, fun r hr => ?_, fun r => ?_⟩
  · rw [low _ (by omega)]
    exact H2.leaf l hl
  · exact ((low 0x1110 (by decide)).trans H2.own0).trans (by rw [← hO0]; rfl)
  · rw [leaf_val a hr]
    by_cases h : r = 14
    · subst h
      refine ((hi 0x1470#64 (by decide)).trans w14).trans (I3.x6.trans (congrArg _ ?_))
      rw [show leafBit 14 = 79 from rfl, show roundL 14 = 2 from rfl]; omega
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.leaf r (by omega)
  · rw [Good.owner]
    by_cases h : r = 14
    · subst h
      exact ((hi 0x14f0#64 (by decide)).trans o14).trans I3.x28
    · rw [mid _ (by omega) (by omega) (by omega)]; exact I3.own r (by omega)
  · obtain ⟨r, hr⟩ := r
    change t5.getMem (BitVec.ofNat 64 (0x1500 + 8 * r)) = BitVec.ofNat 64 (plainNo r (word p60 a r % roundN r))
    rcases (show r = 0 ∨ r = 1 ∨ (2 ≤ r ∧ r < 8) ∨ (8 ≤ r ∧ r < 14) ∨ r = 14 by omega) with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
    · rw [plainNo, if_pos rfl, q0, show roundN 0 = 255 from rfl]; exact (hi 0x1500#64 (by decide)).trans k0
    · rw [plainNo, if_neg (by decide), if_pos rfl, q1, show roundN 1 = 255 from rfl]; exact (hi 0x1508#64 (by decide)).trans k1'
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [plainNo, if_neg (by omega), if_neg (by omega), if_pos (by omega), q2 j (by omega), show roundN (2 + j) = 255 from rfl, ← w5 j (by omega)]; congr 2; omega
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [plainNo, if_neg (by omega), if_neg (by omega), if_pos (by omega), q3 j (by omega), show roundN (8 + j) = 255 from rfl, ← w6 j (by omega)]; congr 2; omega
    · rw [plainNo, if_neg (by decide), if_neg (by decide), if_neg (by decide), q14, show roundN 14 = 255 from rfl]; exact (hi 0x1570#64 (by decide)).trans k14


theorem decodeHmsgFields_runI {image : Image} {p : Word} (hc : CodeAt image p CODE_decode_hmsg_fieldsI) (s : MachineState) (hpc : s.pc = p) (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (a : BitVec 256) (gd : Good p60) (carry : Nat) (hout : HoutAt s a) (hro : MidTabAt s) (hgd : dec ok60 a = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 499 ∧ cyc ≤ 599 ∧ Steps image s k cyc t ∧ (t.pc = p + BitVec.ofNat 64 (4 * 99) ∧ RegsPreserved leafClob s t ∧ MemEqOutside digestRange s t) ∧ DigestInMem t gd := by
  obtain ⟨t, k, cyc, hk, hcyc, st, rest⟩ := decodeHmsgFields_runI_psteps (P := fun _ => True) hc (fun _ _ => trivial) s hpc hgp htp a gd carry hout hro hgd ha2 ha3
  exact ⟨t, k, cyc, hk, hcyc, st.toSteps, rest⟩

end InlineV

abbrev decodeHmsgFields_runI := @InlineV.decodeHmsgFields_runI


end ShrincsGolfCandidate.CodeW.Dig.M

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000

/-! ### InlineV (inlined Verify specs) -/

theorem checkHmsg_specI {image : Image} {b : Word} (hc : CodeAt image b CodeW.Dig.M.CODE_check_hmsgI) (s : MachineState) (hpc : s.pc = b)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (ans : BitVec 256) (hro : RodataAt s) (hout : HoutAt s ans) :
    ∃ t k cyc, k ≤ 50 ∧ cyc ≤ 63 ∧ Steps image s k cyc t ∧ (t.pc = b + BitVec.ofNat 64 (4 * 42) ∧ RegsPreserved leafClob s t ∧ MemEqOutside [] s t) ∧
      match decodeHMsg ans with
      | none => t.getReg .x10 = 0#64
      | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  obtain ⟨t, k, cyc, hk, hcyc, st, rt, hr⟩ := CodeW.Dig.M.checkHmsg_runI hc s hpc hgp htp ans (constAt_of hro) hout
  refine ⟨t, k, cyc, hk, hcyc, st, rt, ?_⟩
  rw [decodeHMsg_eq]
  rcases hd : CodeW.Dig.dec CodeW.Dig.ok60 ans with _ | ⟨g, c⟩ <;> rw [hd] at hr
  · exact hr
  · exact hr

theorem decodeHmsgFields_specI {image : Image} {b : Word} (hc : CodeAt image b CodeW.Dig.M.CODE_decode_hmsg_fieldsI) (s : MachineState) (hpc : s.pc = b)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64)
    (ans : BitVec 256) (gd : GoodDigest) (carry : Nat) (hout : HoutAt s ans) (hmt : CodeW.Dig.M.MidTabAt s) (hgd : decodeHMsg ans = some (gd, carry))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val) (ha3 : s.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val) :
    ∃ t k cyc, k ≤ 499 ∧ cyc ≤ 599 ∧ Steps image s k cyc t ∧ (t.pc = b + BitVec.ofNat 64 (4 * 99) ∧ RegsPreserved leafClob s t ∧ MemEqOutside digestRange s t) ∧ CodeW.Dig.M.DigestInMem t (goodEquiv60 gd) :=
  CodeW.Dig.M.decodeHmsgFields_runI hc s hpc hgp htp ans (goodEquiv60 gd) carry hout hmt (decodeHMsg_some.1 hgd) ha2 ha3

theorem unrankCw_specI {image : Image} {b : Word} (hc : CodeAt image b Dig.CODE_unrank_cwI) (s : MachineState) (hpc : s.pc = b)
    (hgp : s.getReg .x3 = 0x1000#64) (htp : s.getReg .x4 = 0x1000000#64) (r k : Nat)
    (hr : r < 15) (hk : k < CodeW.plainN r) (hro : VfRodataAt s)
    (h21 : s.getReg .x21 = BitVec.ofNat 64 (CodeW.caps r).length) (h25 : s.getReg .x25 = BitVec.ofNat 64 (RO_RND + 8 * r))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 k) :
    ∃ t n cyc, n ≤ 299 ∧ cyc ≤ 299 ∧ Steps image s n cyc t ∧
      (t.pc = b + BitVec.ofNat 64 (4 * 21) ∧ RegsPreserved Dig.InlineV.cwClob s t ∧ MemEqOutside [(0x1240, 0x1260)] s t) ∧
      FDigs t r (CodeW.plainDigitsOf r k) ∧ t.getReg .x26 = 0#64 :=
  Dig.unrankCw_runI hc s hpc hgp htp r k hr hk hro h21 h25 ha1



end ShrincsGolfCandidate.S2769.Machine
