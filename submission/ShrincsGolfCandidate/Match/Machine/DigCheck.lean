import ShrincsGolfCandidate.Match.Machine.DigCw

/-! # Lane D, part 3: `check_hmsg` -/

namespace ShrincsGolfCandidate.S2769.Machine.Dig

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Img hiding CODE_check_hmsg
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.FieldRun

set_option maxRecDepth 8000

/-! ### The digest as four words -/

/-- Word `i` of a hash answer. -/
def dw (a : BitVec 256) (i : Nat) : Nat := (a.extractLsb' (64 * i) 64).toNat

theorem dw_lt (a : BitVec 256) (i : Nat) : dw a i < 2 ^ 64 := (a.extractLsb' (64 * i) 64).isLt

theorem hout_dw {s : MachineState} {a : BitVec 256} (h : HoutAt s a) (i : Nat) (hi : i < 4) : s.getMem (BitVec.ofNat 64 (0x1040 + 8 * i)) = BitVec.ofNat 64 (dw a i) := by
  rw [dw, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← h i hi, ← bv_ofNat_add]

theorem dg_fields (a : BitVec 256) : dgF1 a = dw a 1 / 2 ^ 7 ∧ dgF2 a = dw a 2 / 2 ^ 7 ∧ dgF3 a = dw a 3 / 2 ^ 7 ∧
    dgRaw a = dw a 0 + dw a 1 % 2 ^ 7 * 2 ^ 64 + dw a 2 % 2 ^ 7 * 2 ^ 71 + dw a 3 % 2 ^ 7 * 2 ^ 78 := by
  have := a.isLt
  simp only [dgF1, dgF2, dgF3, dgRaw, dw, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  generalize a.toNat = x at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Nat.reducePow] <;> omega

/-! ### Arithmetic on register values -/

theorem shr_nat {n : Nat} (k : Nat) (h : n < 2 ^ 64) : BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n / 2 ^ k) := bv_shr_ofNat_eq n k h
theorem shl_nat {n : Nat} (k : Nat) (hk : k < 64) (h : n * 2 ^ k < 2 ^ 64) : BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := bv_shl_ofNat_eq n k hk h
theorem and_nat {n : Nat} (k : Nat) (hk : k < 64) (h : n < 2 ^ 64) : BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (n % 2 ^ k) := by
  rw [bv_and_mask_eq _ k hk, bv_ofNat_toNat_of_lt h]

/-- A block that only reads memory. -/
theorem read_block {image : Image} {p : Word} {code sub : List (BitVec 32)} {res : Result} {fuel : Nat} (hc : CodeAt image p code) (idx len : Nat) (hs : (code.drop idx).take len = sub)
    (hlen : idx + len ≤ code.length) (hrun : symRun {} sub 0x1000#64 fuel = some res) (hind : allPcIndep sub = true) (hmem : res.st.mem = [])
    (s : MachineState) (hpc : s.pc = p + BitVec.ofNat 64 (4 * idx)) (hobl : res.obligs s) :
    ∃ t, Steps image s res.steps res.cycles t ∧ (∀ r, t.getReg r = (res.st.regs.get r).eval s) ∧ t.pc = res.pc.eval s + (p + BitVec.ofNat 64 (4 * idx) - 0x1000#64) ∧
      (∀ clob, regFilePreserved clob res.st.regs = true → RegsPreserved clob s t) ∧ ∀ m, t.getMem m = s.getMem m :=
  ⟨_, symRun_reloc hrun hind (hs ▸ CodeAt.sub hc idx len hlen) s hpc hobl, fun r => SymState.toState_getReg .., rfl,
    fun _ h => SymState.regsPreserved h s _, SymState.memEq_of_nil hmem s _⟩

private def ckA : List (BitVec 32) := CODE_check_hmsg.take 7
private def ckB : List (BitVec 32) := (CODE_check_hmsg.drop 7).take 4
private def ckC : List (BitVec 32) := (CODE_check_hmsg.drop 11).take 4
private def ckD : List (BitVec 32) := (CODE_check_hmsg.drop 15).take 9
private def ckE : List (BitVec 32) := (CODE_check_hmsg.drop 24).take 17
private def ckF : List (BitVec 32) := (CODE_check_hmsg.drop 41).take 3
private def ckG : List (BitVec 32) := (CODE_check_hmsg.drop 44).take 3
private def ckH : List (BitVec 32) := (CODE_check_hmsg.drop 48).take 1
shrincs_block ckSymA := symRun {} ckA 0x1000#64 30
shrincs_block ckSymB := symRun {} ckB 0x1000#64 30
shrincs_block ckSymC := symRun {} ckC 0x1000#64 30
shrincs_block ckSymD := symRun {} ckD 0x1000#64 30
shrincs_block ckSymE := symRun {} ckE 0x1000#64 30
shrincs_block ckSymF := symRun {} ckF 0x1000#64 30
shrincs_block ckSymG := symRun {} ckG 0x1000#64 30
shrincs_block ckSymH := symRun {} ckH 0x1000#64 30
private theorem ckIndA : allPcIndep ckA = true := rfl
private theorem ckIndB : allPcIndep ckB = true := rfl
private theorem ckIndC : allPcIndep ckC = true := rfl
private theorem ckIndD : allPcIndep ckD = true := rfl
private theorem ckIndE : allPcIndep ckE = true := rfl
private theorem ckIndF : allPcIndep ckF = true := rfl
private theorem ckIndG : allPcIndep ckG = true := rfl
private theorem ckIndH : allPcIndep ckH = true := rfl

/-- Constants of the checks. -/
theorem ck_const {s : MachineState} (h : RodataAt s) : s.getMem 0xfffc70#64 = BitVec.ofNat 64 (HMSG_Q1 * HMSG_BASE) ∧ s.getMem 0xfffc78#64 = BitVec.ofNat 64 (HMSG_Q2 * HMSG_MID) ∧
    s.getMem 0xfffc80#64 = BitVec.ofNat 64 HMSG_BASE ∧ s.getMem 0xfffc88#64 = BitVec.ofNat 64 HMSG_MID ∧ s.getMem 0xfffc90#64 = BitVec.ofNat 64 HMSG_Q3 ∧
    s.getMem 0xfffc98#64 = BitVec.ofNat 64 (HMSG_K * HMSG_T) ∧ s.getMem 0xfffca0#64 = BitVec.ofNat 64 HMSG_T ∧ s.getMem 0xfffca8#64 = BitVec.ofNat 64 (HMSG_Q3 * HMSG_MID) :=
  ⟨(h 64 (by decide)).trans (by decide +kernel), (h 65 (by decide)).trans (by decide +kernel), (h 66 (by decide)).trans (by decide +kernel), (h 67 (by decide)).trans (by decide +kernel),
    (h 68 (by decide)).trans (by decide +kernel), (h 69 (by decide)).trans (by decide +kernel), (h 70 (by decide)).trans (by decide +kernel), (h 71 (by decide)).trans (by decide +kernel)⟩

/-- Rejection. -/
theorem ck_fail {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsg) (s t : MachineState) (hpc : t.pc = p + BitVec.ofNat 64 (4 * 48)) (hr : RegsPreserved leafClob s t)
    (hm : ∀ m, t.getMem m = s.getMem m) : ∃ u, Steps image t 2 2 u ∧ Ret s u leafClob [] ∧ u.getReg .x10 = 0#64 := by
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := plain_block hc 48 1 rfl (by decide) ckSymH ckIndH rfl rfl t hpc
  replace r1 : RegsPreserved [.x10] t t1 := r1 _ rfl
  replace p1 : t1.pc = p + BitVec.ofNat 64 (4 * 49) := p1.trans (bv_reloc_off p _ _ _ (by simp [ckSymH.res, E.eval]))
  have r2 : RegsPreserved leafClob s t1 := hr.trans r1 (fun _ h => h) (by decide)
  refine ⟨_, s1.trans (Steps.of_ret hc 49 rfl t1 p1), ⟨?_, fun r h => MachineState.getReg_setPC.trans (r2 r h), fun m _ => (m1 m).trans (hm m)⟩, ?_⟩
  · change t1.getReg .x1 &&& ~~~1#64 = _
    rw [r2 _ (by decide)]
  · exact MachineState.getReg_setPC.trans (v1 _)

/-- Acceptance: entered at the last check, which holds. -/
theorem ck_good {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsg) (s t : MachineState) (hpc : t.pc = p + BitVec.ofNat 64 (4 * 24)) (hr : RegsPreserved leafClob s t)
    (hm : ∀ m, t.getMem m = s.getMem m) (a : BitVec 256) (G : Nat) (hG : G < 2 ^ 64) (hro : RodataAt s) (hout : HoutAt s a) (h5 : t.getReg .x5 = 0x1040#64) (h6 : t.getReg .x6 = 0xfffc70#64)
    (h14 : t.getReg .x14 = BitVec.ofNat 64 (dgF1 a)) (h28 : t.getReg .x28 = BitVec.ofNat 64 G) :
    ∃ u k cyc, k ≤ 24 ∧ cyc ≤ 36 ∧ Steps image t k cyc u ∧ Ret s u leafClob [] ∧ u.getReg .x10 = 1#64 ∧ u.getReg .x11 = BitVec.ofNat 64 (G % HMSG_T) ∧
      u.getReg .x12 = BitVec.ofNat 64 (pickLeaf 3 (dgV3 a)) ∧ u.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := ck_const hro
  obtain ⟨f1, f2, f3, fr⟩ := dg_fields a
  have l0 := dw_lt a 0
  have l1 := dw_lt a 1
  have w0 := (hm _).trans (hout_dw hout 0 (by decide))
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 24 17 rfl (by decide) ckSymE ckIndE rfl t hpc (by
    simp only [Result.obligs, ckSymE.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5, h6]; decide)
  replace r1 : RegsPreserved leafClob t t1 := r1 _ rfl
  have e11 : t1.getReg .x11 = BitVec.ofNat 64 (G % HMSG_T) := by
    rw [v1]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, h6, h28, BitVec.reduceAdd]
    rw [hm, c6, rv64_remu_ofNat _ _ hG (by decide) (by decide)]
  have e13 : t1.getReg .x13 = BitVec.ofNat 64 (dgRaw a / 2 ^ 9 % 512) := by
    rw [v1]; simp only [ckSymE.res, RegFile.get, E.eval, BinOp.eval, h5]
    rw [w0, show (9#64 : Word).toNat % 64 = 9 from rfl, shr_nat 9 l0]
    refine (and_nat 9 (by decide) (by omega)).trans (congrArg _ ?_)
    omega
  have hV : dgV3 a = dgF1 a / 19 % 17 * 2 ^ 7 + dw a 0 / 2 ^ 26 % 2 ^ 7 := by unfold dgV3; omega
  have hV3 := dgV3_lt a
  rw [lwTot_eq.2] at hV3
  have e28 : rv64_remu (rv64_divu (t.getReg .x14) 19#64) 17#64 <<< 7 + (t.getMem (t.getReg .x5) >>> 26 &&& 127#64) = BitVec.ofNat 64 (dgV3 a) := by
    rw [h14, h5, w0, shr_nat 26 l0, rv64_divu_ofNat _ 19 (by omega) (by decide) (by decide), rv64_remu_ofNat _ 17 (by omega) (by decide) (by decide), shl_nat 7 (by decide) (by omega)]
    rw [show (127#64 : Word) = BitVec.ofNat 64 (2 ^ 7 - 1) from rfl, and_nat 7 (by decide) (by omega), bv_ofNat_add, hV]
  have f28 : t1.getReg .x28 = BitVec.ofNat 64 (dgV3 a) := (v1 _).trans e28
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgV3 a < 1600 then 44 else 41) := by
    have e : (rv64_remu (rv64_divu (t.getReg .x14) 19#64) 17#64 <<< 7 + (t.getMem (t.getReg .x5) >>> 26 &&& 127#64)).ult 1600#64 = decide (dgV3 a < 1600) := by
      rw [e28]; exact bv_ult_nat (by omega) (by decide)
    rw [p1]
    simp only [ckSymE.res, E.eval, BinOp.eval, CmpOp.eval, BitVec.reduceToNat, Nat.reduceMod, e, decide_eq_true_eq]
    split_ifs <;> exact bv_reloc_off p _ _ _ (by decide)
  have hm1 : ∀ m, t1.getMem m = s.getMem m := fun m => (m1 m).trans (hm m)
  have r01 : RegsPreserved leafClob s t1 := hr.trans r1 (fun _ h => h) (fun _ h => h)
  -- deep or shallow leaf
  obtain ⟨t2, n2, hn2, s2, p2, r2, m2, A, B, e7, e12, e28', hB0, hB, hval⟩ : ∃ t2 n2, n2 ≤ 3 ∧ Steps image t1 n2 n2 t2 ∧ t2.pc = p + BitVec.ofNat 64 (4 * 44) ∧ RegsPreserved [.x7, .x12, .x28] t1 t2 ∧
      (∀ m, t2.getMem m = t1.getMem m) ∧ ∃ A B, t2.getReg .x7 = BitVec.ofNat 64 B ∧ t2.getReg .x12 = BitVec.ofNat 64 A ∧
        t2.getReg .x28 = BitVec.ofNat 64 (dgV3 a - if dgV3 a < 1600 then 0 else 1600) ∧ 0 < B ∧ B < 7 ∧ pickLeaf 3 (dgV3 a) = A + (dgV3 a - if dgV3 a < 1600 then 0 else 1600) / B := by
    have hpk : pickLeaf 3 (dgV3 a) = if dgV3 a < 1600 then dgV3 a / 5 else 320 + (dgV3 a - 1600) / 6 := rfl
    rw [hpk]
    by_cases h : dgV3 a < 1600
    · rw [if_pos h] at p1'
      simp only [if_pos h]
      exact ⟨t1, 0, by omega, Steps.refl _, p1', fun _ _ => rfl, fun _ => rfl, 0, 5, v1 _, v1 _, f28, by decide, by decide, by omega⟩
    · rw [if_neg h] at p1'
      simp only [if_neg h]
      obtain ⟨t2, s2, v2, p2, r2, m2⟩ := plain_block hc 41 3 rfl (by decide) ckSymF ckIndF rfl rfl t1 p1'
      refine ⟨t2, 3, le_rfl, s2, p2.trans (bv_reloc_off p _ _ _ (by simp [ckSymF.res, E.eval])), r2 _ rfl, m2, 320, 6, v2 _, v2 _, ?_, by decide, by decide, rfl⟩
      have e29 : t1.getReg .x29 = BitVec.ofNat 64 1600 := v1 _
      rw [v2]; simp only [ckSymF.res, RegFile.get, E.eval, BinOp.eval]
      rw [f28, e29, bv_ofNat_sub (by omega) (by omega)]
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := plain_block hc 44 3 rfl (by decide) ckSymG ckIndG rfl rfl t2 p2
  replace r3 : RegsPreserved [.x10, .x12, .x28] t2 t3 := r3 _ rfl
  replace p3 : t3.pc = p + BitVec.ofNat 64 (4 * 47) := p3.trans (bv_reloc_off p _ _ _ (by simp [ckSymG.res, E.eval]))
  have r03 : RegsPreserved leafClob s t3 := (r01.trans r2 (fun _ h => h) (by decide)).trans r3 (fun _ h => h) (by decide)
  refine ⟨_, _, _, ?_, ?_, ((s1.trans s2).trans s3).trans (Steps.of_ret hc 47 rfl t3 p3), ⟨?_, fun r h => MachineState.getReg_setPC.trans (r03 r h), fun m _ => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [ckSymE.res, ckSymG.res]; omega
  · simp only [ckSymE.res, ckSymG.res]; omega
  · change t3.getReg .x1 &&& ~~~1#64 = _
    rw [r03 _ (by decide)]
  · exact (m3 m).trans ((m2 m).trans (hm1 m))
  · exact MachineState.getReg_setPC.trans (v3 _)
  · rw [MachineState.getReg_setPC, r3 _ (by decide), r2 _ (by decide), e11]
  · rw [MachineState.getReg_setPC, v3, hval]; simp only [ckSymG.res, RegFile.get, E.eval, BinOp.eval]
    rw [e7, e12, e28', rv64_divu_ofNat _ _ (by omega) hB0 (by omega), bv_ofNat_add]
  · rw [MachineState.getReg_setPC, r3 _ (by decide), r2 _ (by decide), e13]

theorem checkHmsg_run {image : Image} {p : Word} (hc : CodeAt image p CODE_check_hmsg) (s : MachineState) (hpc : s.pc = p)
    (hgp : s.getReg .x3 = 0x1000#64) (a : BitVec 256) (hro : RodataAt s) (hout : HoutAt s a) :
    ∃ t k cyc, k ≤ 51 ∧ cyc ≤ 73 ∧ Steps image s k cyc t ∧ Ret s t leafClob [] ∧
      match decodeHMsg a with
      | none => t.getReg .x10 = 0#64
      | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := ck_const hro
  obtain ⟨f1, f2, f3, -⟩ := dg_fields a
  have l1 := dw_lt a 1
  have l2 := dw_lt a 2
  have l3 := dw_lt a 3
  have hbad : ∀ t k cyc, k ≤ 25 → cyc ≤ 34 → Steps image s k cyc t → t.pc = p + BitVec.ofNat 64 (4 * 48) → RegsPreserved leafClob s t → (∀ m, t.getMem m = s.getMem m) → ¬ dgOK a →
      ∃ t k cyc, k ≤ 51 ∧ cyc ≤ 73 ∧ Steps image s k cyc t ∧ Ret s t leafClob [] ∧
        match decodeHMsg a with
        | none => t.getReg .x10 = 0#64
        | some (gd, carry) => t.getReg .x10 = 1#64 ∧ t.getReg .x11 = BitVec.ofNat 64 carry ∧ t.getReg .x12 = BitVec.ofNat 64 gd.pos.lf3.val ∧
          t.getReg .x13 = BitVec.ofNat 64 gd.pos.lf2.val := by
    intro t k cyc hk hcyc st pt rt mt hno
    obtain ⟨u, su, ru, vu⟩ := ck_fail hc s t pt rt mt
    refine ⟨u, _, _, by omega, by omega, st.trans su, ru, ?_⟩
    rw [decodeHMsg, if_neg hno]; exact vu
  -- first field
  obtain ⟨t1, s1, v1, p1, r1, m1⟩ := read_block hc 0 7 rfl (by decide) ckSymA ckIndA rfl s (hpc.trans (BitVec.add_zero p).symm) (by
    simp only [Result.obligs, ckSymA.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hgp]; decide)
  replace r1 : RegsPreserved leafClob s t1 := r1 _ rfl
  have e14 : t1.getReg .x14 = BitVec.ofNat 64 (dgF1 a) := by
    rw [v1, f1, ← shr_nat 7 l1, ← hout_dw hout 1 (by decide)]
    simp only [ckSymA.res, RegFile.get, E.eval, BinOp.eval, hgp]; rfl
  have g5 : t1.getReg .x5 = 0x1040#64 := by
    rw [v1]; simp only [ckSymA.res, RegFile.get, E.eval, BinOp.eval, hgp]; rfl
  have g6 : t1.getReg .x6 = 0xfffc70#64 := v1 _
  have g7 : t1.getReg .x7 = BitVec.ofNat 64 (HMSG_Q1 * HMSG_BASE) := (v1 _).trans c0
  have p1' : t1.pc = p + BitVec.ofNat 64 (4 * if dgF1 a < HMSG_Q1 * HMSG_BASE then 7 else 48) := by
    have e : (t1.getReg .x14).ult (t1.getReg .x7) = decide (dgF1 a < HMSG_Q1 * HMSG_BASE) := by rw [e14, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t1.pc = (if (!(t1.getReg .x14).ult (t1.getReg .x7)) = true then 0x10c0#64 else 0x101c#64) + (p + BitVec.ofNat 64 (4 * 0) - 0x1000#64) := by rw [p1, v1, v1]; rfl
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
  obtain ⟨t2, s2, v2, p2, r2, m2⟩ := read_block hc 7 4 rfl (by decide) ckSymB ckIndB rfl t1 p1' (by
    simp only [Result.obligs, ckSymB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5, g6]; decide)
  replace r2 : RegsPreserved [.x7, .x15] t1 t2 := r2 _ rfl
  have e15 : t2.getReg .x15 = BitVec.ofNat 64 (dgF2 a) := by
    rw [v2, f2, ← shr_nat 7 l2, ← hout_dw hout 2 (by decide), ← m1]; simp only [ckSymB.res, RegFile.get, E.eval, BinOp.eval, g5, BitVec.reduceAdd]; rfl
  have g7 : t2.getReg .x7 = BitVec.ofNat 64 (HMSG_Q2 * HMSG_MID) := by
    rw [v2, ← c1, ← m1]; simp only [ckSymB.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p2' : t2.pc = p + BitVec.ofNat 64 (4 * if dgF2 a < HMSG_Q2 * HMSG_MID then 11 else 48) := by
    have e : (t2.getReg .x15).ult (t2.getReg .x7) = decide (dgF2 a < HMSG_Q2 * HMSG_MID) := by rw [e15, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t2.pc = (if (!(t2.getReg .x15).ult (t2.getReg .x7)) = true then 0x10a4#64 else 0x1010#64) + (p + BitVec.ofNat 64 (4 * 7) - 0x1000#64) := by rw [p2, v2, v2]; rfl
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
  obtain ⟨t3, s3, v3, p3, r3, m3⟩ := read_block hc 11 4 rfl (by decide) ckSymC ckIndC rfl t2 p2' (by
    simp only [Result.obligs, ckSymC.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g5, g6]; decide)
  replace r3 : RegsPreserved [.x7, .x16] t2 t3 := r3 _ rfl
  have e16 : t3.getReg .x16 = BitVec.ofNat 64 (dgF3 a) := by
    rw [v3, f3, ← shr_nat 7 l3, ← hout_dw hout 3 (by decide), ← m02]; simp only [ckSymC.res, RegFile.get, E.eval, BinOp.eval, g5, BitVec.reduceAdd]; rfl
  have g7 : t3.getReg .x7 = BitVec.ofNat 64 (HMSG_Q3 * HMSG_MID) := by
    rw [v3, ← c7, ← m02]; simp only [ckSymC.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p3' : t3.pc = p + BitVec.ofNat 64 (4 * if dgF3 a < HMSG_Q3 * HMSG_MID then 15 else 48) := by
    have e : (t3.getReg .x16).ult (t3.getReg .x7) = decide (dgF3 a < HMSG_Q3 * HMSG_MID) := by rw [e16, g7]; exact bv_ult_nat (by omega) (by decide)
    have e' : t3.pc = (if (!(t3.getReg .x16).ult (t3.getReg .x7)) = true then 0x1094#64 else 0x1010#64) + (p + BitVec.ofNat 64 (4 * 11) - 0x1000#64) := by rw [p3, v3, v3]; rfl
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
  obtain ⟨t4, s4, v4, p4, r4, m4⟩ := read_block hc 15 9 rfl (by decide) ckSymD ckIndD rfl t3 p3' (by
    simp only [Result.obligs, ckSymD.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, g6]; decide)
  replace r4 : RegsPreserved [.x7, .x28, .x29] t3 t4 := r4 _ rfl
  have e28 : t4.getReg .x28 = BitVec.ofNat 64 (dgGate a) := by
    rw [v4]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd, m03, c2, c3, c4, e14, e16]
    rw [rv64_divu_ofNat _ HMSG_BASE (by omega) (by decide) (by decide), rv64_divu_ofNat _ HMSG_MID (by omega) (by decide) (by decide), bv_ofNat_mul, bv_ofNat_add]; rfl
  have g7 : t4.getReg .x7 = BitVec.ofNat 64 (HMSG_K * HMSG_T) := by
    rw [v4, ← c5, ← m03]; simp only [ckSymD.res, RegFile.get, E.eval, BinOp.eval, g6, BitVec.reduceAdd]
  have p4' : t4.pc = p + BitVec.ofNat 64 (4 * if dgGate a < HMSG_K * HMSG_T then 24 else 48) := by
    have e : (t4.getReg .x28).ult (t4.getReg .x7) = decide (dgGate a < HMSG_K * HMSG_T) := by rw [e28, g7]; exact bv_ult_nat hG (by decide)
    have e' : t4.pc = (if (!(t4.getReg .x28).ult (t4.getReg .x7)) = true then 0x1084#64 else 0x1024#64) + (p + BitVec.ofNat 64 (4 * 15) - 0x1000#64) := by rw [p4, v4, v4]; rfl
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
  obtain ⟨u, k, cyc, hk, hcyc, su, ru, e10, e11, e12, e13⟩ := ck_good hc s t4 p4' r04 m04 a (dgGate a) hG hro hout ((r4 _ (by decide)).trans g5) ((r4 _ (by decide)).trans g6)
    ((r4 _ (by decide)).trans e14) e28
  refine ⟨u, _, _, ?_, ?_, s04.trans su, ru, ?_⟩
  · simp only [ckSymA.res, ckSymB.res, ckSymC.res, ckSymD.res]; omega
  · simp only [ckSymA.res, ckSymB.res, ckSymC.res, ckSymD.res]; omega
  · rw [decodeHMsg, if_pos ⟨h1, h2, h3, h4⟩]; exact ⟨e10, e11, e12, e13⟩

end ShrincsGolfCandidate.S2769.Machine.Dig
