import ShrincsGolfCandidate.Bgs4.Machine.DrScan

/-!
# Direct-rank `decode_wots` (`DrFull.lean`)

`decode_wots`' entry word is `jal zero, dr_full`; `dr_full` (96 words, identical in both images, appended after the
fold stubs) decodes the 136-bit `H_wots` value `A = w0 + 2^64 w1'` (iface v2): `Q = A div N_HTX l` and `A mod N_HTX l`
by a 25-step 3-limb restoring division, accept iff `Q < T·489`, carry `Q / 489` (`divu`), then the table unrank
(`drUnrankList`) over the count table `wotsCnt` read from the data blob (`SelTableAt`).
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.DrLemmas

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

/-! ### Division (words 15..39) and position loop (words 55..91) -/

shrincs_block drSymSetup := symRun {} (drb 0 15) 0x1000#64 16
shrincs_block drSymSlli := symRun {} (drb 15 1) 0x1000#64 2
shrincs_block drSymB16 := symRun {} (drb 16 1) 0x1000#64 2
shrincs_block drSymB17 := symRun {} (drb 17 1) 0x1000#64 2
shrincs_block drSymB18 := symRun {} (drb 18 1) 0x1000#64 2
shrincs_block drSymB19 := symRun {} (drb 19 1) 0x1000#64 2
shrincs_block drSymB20 := symRun {} (drb 20 1) 0x1000#64 2
shrincs_block drSymSub := symRun {} (drb 21 19) 0x1000#64 20
shrincs_block drSymShr := symRun {} (drb 31 9) 0x1000#64 10

theorem drIndepSetup : allPcIndep (drb 0 15) = true := rfl
theorem drIndepSlli : allPcIndep (drb 15 1) = true := rfl
theorem drIndepB16 : allPcIndep (drb 16 1) = true := rfl
theorem drIndepB17 : allPcIndep (drb 17 1) = true := rfl
theorem drIndepB18 : allPcIndep (drb 18 1) = true := rfl
theorem drIndepB19 : allPcIndep (drb 19 1) = true := rfl
theorem drIndepB20 : allPcIndep (drb 20 1) = true := rfl
theorem drIndepSub : allPcIndep (drb 21 19) = true := rfl
theorem drIndepShr : allPcIndep (drb 31 9) = true := rfl

theorem sub3_nat {r0 r1 r2 d0 d1 d2 : Nat} (hr0 : r0 < 2 ^ 64) (hr1 : r1 < 2 ^ 64) (hr2 : r2 < 2 ^ 64)
    (hd0 : d0 < 2 ^ 64) (hd1 : d1 < 2 ^ 64) (hd2 : d2 < 2 ^ 64)
    (hge : d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 ≤ r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2) :
    ((r0 + (2 ^ 64 - d0)) % 2 ^ 64) +
      2 ^ 64 * (((r1 + (2 ^ 64 - d1)) % 2 ^ 64 + (2 ^ 64 - (if r0 < d0 then 1 else 0))) % 2 ^ 64) +
      2 ^ 128 * (((r2 + (2 ^ 64 - d2)) % 2 ^ 64 + (2 ^ 64 -
        (if (if r1 < d1 then 1 else 0) = 1 ∨
            (if (r1 + (2 ^ 64 - d1)) % 2 ^ 64 < (if r0 < d0 then 1 else 0) then 1 else 0) = 1 then 1 else 0)))
        % 2 ^ 64) =
      (r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2) - (d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2) := by
  have e0 : d0 + (2 ^ 64 - d0) = 2 ^ 64 := by omega
  have e1 : d1 + (2 ^ 64 - d1) = 2 ^ 64 := by omega
  have e2 : d2 + (2 ^ 64 - d2) = 2 ^ 64 := by omega
  have eD : (d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2) +
      ((r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2) - (d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2)) =
      r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2 := by omega
  generalize (r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2) - (d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2) = Δ at *
  generalize 2 ^ 64 - d0 = a0 at *
  generalize 2 ^ 64 - d1 = a1 at *
  generalize 2 ^ 64 - d2 = a2 at *
  have f0 : ((if r0 < d0 then 1 else 0) = 1 ∧ r0 < d0) ∨ ((if r0 < d0 then 1 else 0) = 0 ∧ d0 ≤ r0) := by
    split_ifs <;> omega
  have f1 : ((if r1 < d1 then 1 else 0) = 1 ∧ r1 < d1) ∨ ((if r1 < d1 then 1 else 0) = 0 ∧ d1 ≤ r1) := by
    split_ifs <;> omega
  generalize (if r0 < d0 then 1 else 0) = b0 at *
  generalize (if r1 < d1 then 1 else 0) = c1 at *
  have fX : ((if (r1 + a1) % 2 ^ 64 < b0 then 1 else 0) = 1 ∧ (r1 + a1) % 2 ^ 64 < b0) ∨
      ((if (r1 + a1) % 2 ^ 64 < b0 then 1 else 0) = 0 ∧ b0 ≤ (r1 + a1) % 2 ^ 64) := by
    split_ifs <;> omega
  generalize (if (r1 + a1) % 2 ^ 64 < b0 then 1 else 0) = bx at *
  have fB : ((if c1 = 1 ∨ bx = 1 then 1 else 0) = 1 ∧ (c1 = 1 ∨ bx = 1)) ∨
      ((if c1 = 1 ∨ bx = 1 then 1 else 0) = 0 ∧ ¬(c1 = 1 ∨ bx = 1)) := by
    split_ifs with h <;> simp [h]
  generalize (if c1 = 1 ∨ bx = 1 then 1 else 0) = b1 at *
  omega

theorem shr3_nat (d0 d1 d2 : Nat) :
    (d0 / 2 + d1 % 2 * 2 ^ 63) + 2 ^ 64 * (d1 / 2 + d2 % 2 * 2 ^ 63) + 2 ^ 128 * (d2 / 2) =
      (d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2) / 2 := by
  omega

theorem bv_shr_or (lo hi : Nat) (hlo : lo < 2 ^ 64) :
    (BitVec.ofNat 64 lo >>> 1) ||| (BitVec.ofNat 64 hi <<< 63) = BitVec.ofNat 64 (lo / 2 + hi % 2 * 2 ^ 63) := by
  rw [bv_ofNat_shr hlo, show BitVec.ofNat 64 hi <<< 63 = BitVec.ofNat 64 (hi % 2) <<< 63 by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega]
  exact bv_or_shift_eq_add (by omega) (by norm_num) (by omega)

theorem bv_or1_shl (q : Nat) (hq : 2 * q + 1 < 2 ^ 64) :
    (BitVec.ofNat 64 q <<< 1) ||| 1#64 = BitVec.ofNat 64 (2 * q + 1) := by
  rw [BitVec.or_comm, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl,
    bv_or_shift_eq_add (a := 1) (b := q) (k := 1) (by norm_num) (by norm_num) (by omega)]
  congr 1; omega

/-! ### Division: compare chain (words 16..20) -/

theorem dr_div_cmp {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (s : MachineState)
    (r0 r1 r2 d0 d1 d2 : Nat) (hr0 : r0 < 2 ^ 64) (hr1 : r1 < 2 ^ 64) (hr2 : r2 < 2 ^ 64)
    (hd0 : d0 < 2 ^ 64) (hd1 : d1 < 2 ^ 64) (hd2 : d2 < 2 ^ 64)
    (hpc : s.pc = fb + BitVec.ofNat 64 (4 * 16))
    (h13 : s.getReg .x13 = BitVec.ofNat 64 r0) (h14 : s.getReg .x14 = BitVec.ofNat 64 r1)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 r2) (h28 : s.getReg .x28 = BitVec.ofNat 64 d0)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 d1) (h30 : s.getReg .x30 = BitVec.ofNat 64 d2) :
    ∃ (t : MachineState) (n : Nat), Steps image s n n t ∧ n ≤ 5 ∧
      t.pc = fb + BitVec.ofNat 64 (4 * (if d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 ≤ r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2
        then 21 else 31)) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hlt := lt3_iff (x2 := r2) (y2 := d2) hr0 hr1 hd0 hd1
  obtain ⟨s1, hst1, hpc1, hr1', hm1⟩ := drBr drSymB16 drIndepB16 (CodeAt.sub hcode 16 1 (by decide)) rfl rfl rfl
    rfl rfl s hpc
  simp only [drSymB16.res, E.eval, CmpOp.eval, h15, h30, bv_ult_ofNat' hr2 hd2] at hpc1
  by_cases c1 : r2 < d2
  · refine ⟨s1, 1, hst1, by omega, ?_, hr1', hm1⟩
    rw [if_neg (by omega), hpc1, if_pos (by simpa using c1)]
    exact drPcRel (by decide)
  rw [if_neg (by simpa using c1)] at hpc1
  replace hpc1 : s1.pc = fb + BitVec.ofNat 64 (4 * 17) := hpc1.trans (drPcRel (by decide))
  obtain ⟨s2, hst2, hpc2, hr2', hm2⟩ := drBr drSymB17 drIndepB17 (CodeAt.sub hcode 17 1 (by decide)) rfl rfl rfl
    rfl rfl s1 hpc1
  simp only [drSymB17.res, E.eval, CmpOp.eval, hr1', h15, h30, bv_ofNat_bne hr2 hd2] at hpc2
  by_cases c2 : r2 = d2
  swap
  · refine ⟨s2, 2, Steps.of_eq (hst1.trans hst2) rfl rfl, by omega, ?_, fun r => (hr2' r).trans (hr1' r),
      fun a => (hm2 a).trans (hm1 a)⟩
    rw [if_pos (by omega), hpc2, if_pos (by simpa using c2)]
    exact drPcRel (by decide)
  rw [if_neg (by simpa using c2)] at hpc2
  replace hpc2 : s2.pc = fb + BitVec.ofNat 64 (4 * 18) := hpc2.trans (drPcRel (by decide))
  obtain ⟨s3, hst3, hpc3, hr3', hm3⟩ := drBr drSymB18 drIndepB18 (CodeAt.sub hcode 18 1 (by decide)) rfl rfl rfl
    rfl rfl s2 hpc2
  simp only [drSymB18.res, E.eval, CmpOp.eval, hr2', hr1', h14, h29, bv_ult_ofNat' hr1 hd1] at hpc3
  by_cases c3 : r1 < d1
  · refine ⟨s3, 3, Steps.of_eq ((hst1.trans hst2).trans hst3) rfl rfl, by omega, ?_,
      fun r => ((hr3' r).trans (hr2' r)).trans (hr1' r), fun a => ((hm3 a).trans (hm2 a)).trans (hm1 a)⟩
    rw [if_neg (by omega), hpc3, if_pos (by simpa using c3)]
    exact drPcRel (by decide)
  rw [if_neg (by simpa using c3)] at hpc3
  replace hpc3 : s3.pc = fb + BitVec.ofNat 64 (4 * 19) := hpc3.trans (drPcRel (by decide))
  obtain ⟨s4, hst4, hpc4, hr4', hm4⟩ := drBr drSymB19 drIndepB19 (CodeAt.sub hcode 19 1 (by decide)) rfl rfl rfl
    rfl rfl s3 hpc3
  simp only [drSymB19.res, E.eval, CmpOp.eval, hr3', hr2', hr1', h14, h29, bv_ofNat_bne hr1 hd1] at hpc4
  by_cases c4 : r1 = d1
  swap
  · refine ⟨s4, 4, Steps.of_eq (((hst1.trans hst2).trans hst3).trans hst4) rfl rfl, by omega, ?_,
      fun r => (((hr4' r).trans (hr3' r)).trans (hr2' r)).trans (hr1' r),
      fun a => (((hm4 a).trans (hm3 a)).trans (hm2 a)).trans (hm1 a)⟩
    rw [if_pos (by omega), hpc4, if_pos (by simpa using c4)]
    exact drPcRel (by decide)
  rw [if_neg (by simpa using c4)] at hpc4
  replace hpc4 : s4.pc = fb + BitVec.ofNat 64 (4 * 20) := hpc4.trans (drPcRel (by decide))
  obtain ⟨s5, hst5, hpc5, hr5', hm5⟩ := drBr drSymB20 drIndepB20 (CodeAt.sub hcode 20 1 (by decide)) rfl rfl rfl
    rfl rfl s4 hpc4
  simp only [drSymB20.res, E.eval, CmpOp.eval, hr4', hr3', hr2', hr1', h13, h28, bv_ult_ofNat' hr0 hd0] at hpc5
  refine ⟨s5, 5, Steps.of_eq ((((hst1.trans hst2).trans hst3).trans hst4).trans hst5) rfl rfl, le_refl _, ?_,
    fun r => ((((hr5' r).trans (hr4' r)).trans (hr3' r)).trans (hr2' r)).trans (hr1' r),
    fun a => ((((hm5 a).trans (hm4 a)).trans (hm3 a)).trans (hm2 a)).trans (hm1 a)⟩
  by_cases c5 : r0 < d0
  · rw [if_neg (by omega), hpc5, if_pos (by simpa using c5)]
    exact drPcRel (by decide)
  · rw [if_pos (by omega), hpc5, if_neg (by simpa using c5)]
    exact drPcRel (by decide)


/-! ### Division: one iteration (words 15..39) -/

theorem dr_div_iter {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (s : MachineState)
    (q r0 r1 r2 d0 d1 d2 m : Nat) (hr0 : r0 < 2 ^ 64) (hr1 : r1 < 2 ^ 64) (hr2 : r2 < 2 ^ 64)
    (hd0 : d0 < 2 ^ 64) (hd1 : d1 < 2 ^ 64) (hd2 : d2 < 2 ^ 64) (hq : 2 * q + 1 < 2 ^ 64)
    (hm1 : 1 ≤ m) (hm : m < 2 ^ 64)
    (hpc : s.pc = fb + BitVec.ofNat 64 (4 * 15))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 q)
    (h13 : s.getReg .x13 = BitVec.ofNat 64 r0) (h14 : s.getReg .x14 = BitVec.ofNat 64 r1)
    (h15 : s.getReg .x15 = BitVec.ofNat 64 r2) (h28 : s.getReg .x28 = BitVec.ofNat 64 d0)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 d1) (h30 : s.getReg .x30 = BitVec.ofNat 64 d2)
    (h31 : s.getReg .x31 = BitVec.ofNat 64 m) :
    ∃ (t : MachineState) (n r0' r1' r2' : Nat), Steps image s n n t ∧ n ≤ 25 ∧
      t.pc = fb + BitVec.ofNat 64 (4 * (if m = 1 then 40 else 15)) ∧
      t.getReg .x12 = BitVec.ofNat 64 (2 * q +
        (if d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 ≤ r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2 then 1 else 0)) ∧
      t.getReg .x13 = BitVec.ofNat 64 r0' ∧ t.getReg .x14 = BitVec.ofNat 64 r1' ∧
      t.getReg .x15 = BitVec.ofNat 64 r2' ∧ r0' < 2 ^ 64 ∧ r1' < 2 ^ 64 ∧ r2' < 2 ^ 64 ∧
      r0' + 2 ^ 64 * r1' + 2 ^ 128 * r2' =
        (if d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 ≤ r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2
          then (r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2) - (d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2)
          else r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2) ∧
      t.getReg .x28 = BitVec.ofNat 64 (d0 / 2 + d1 % 2 * 2 ^ 63) ∧
      t.getReg .x29 = BitVec.ofNat 64 (d1 / 2 + d2 % 2 * 2 ^ 63) ∧
      t.getReg .x30 = BitVec.ofNat 64 (d2 / 2) ∧
      t.getReg .x31 = BitVec.ofNat 64 (m - 1) ∧
      RegsPreserved [.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  -- word 15: slli a2, a2, 1
  have hst1 := symRun_reloc drSymSlli drIndepSlli (CodeAt.sub hcode 15 1 (by decide)) s hpc trivial
  set s1 := drSymSlli.res.st.toState s (drSymSlli.res.pc.eval s + (fb + BitVec.ofNat 64 (4 * 15) - 0x1000#64))
    with hs1
  have hP1 : RegsPreserved [.x12] s s1 := SymState.regsPreserved (by rfl) s _
  have hM1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil (by rfl) s _
  have hpc1 : s1.pc = fb + BitVec.ofNat 64 (4 * 16) := by
    simp only [hs1, SymState.toState_pc, drSymSlli.res, E.eval]
    exact drPcRel (by decide)
  have h1_12 : s1.getReg .x12 = BitVec.ofNat 64 q <<< 1 := by
    simp only [hs1, SymState.toState_getReg, drSymSlli.res, RegFile.get, E.eval, BinOp.eval, h12]
    rfl
  have g : ∀ r, r ≠ .x12 → s1.getReg r = s.getReg r := fun r hr => hP1 r (by simpa using hr)
  -- words 16..20: compare chain
  obtain ⟨s2, n2, hst2, hn2, hpc2, hP2, hM2⟩ := dr_div_cmp hcode s1 r0 r1 r2 d0 d1 d2 hr0 hr1 hr2 hd0 hd1 hd2 hpc1
    ((g _ (by decide)).trans h13) ((g _ (by decide)).trans h14) ((g _ (by decide)).trans h15)
    ((g _ (by decide)).trans h28) ((g _ (by decide)).trans h29) ((g _ (by decide)).trans h30)
  have k12 : s2.getReg .x12 = BitVec.ofNat 64 q <<< 1 := (hP2 _).trans h1_12
  have k13 : s2.getReg .x13 = BitVec.ofNat 64 r0 := (hP2 _).trans ((g _ (by decide)).trans h13)
  have k14 : s2.getReg .x14 = BitVec.ofNat 64 r1 := (hP2 _).trans ((g _ (by decide)).trans h14)
  have k15 : s2.getReg .x15 = BitVec.ofNat 64 r2 := (hP2 _).trans ((g _ (by decide)).trans h15)
  have k28 : s2.getReg .x28 = BitVec.ofNat 64 d0 := (hP2 _).trans ((g _ (by decide)).trans h28)
  have k29 : s2.getReg .x29 = BitVec.ofNat 64 d1 := (hP2 _).trans ((g _ (by decide)).trans h29)
  have k30 : s2.getReg .x30 = BitVec.ofNat 64 d2 := (hP2 _).trans ((g _ (by decide)).trans h30)
  have k31 : s2.getReg .x31 = BitVec.ofNat 64 m := (hP2 _).trans ((g _ (by decide)).trans h31)
  have hreg2 : RegsPreserved [.x12] s s2 := fun r hr => (hP2 r).trans (hP1 r hr)
  have hsh1 : ((1#64 : Word).toNat % 64) = 1 := rfl
  have hsh63 : ((63#64 : Word).toNat % 64) = 63 := rfl
  have hpcm := dr_pc_m hm1 hm
  by_cases hge : d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 ≤ r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2
  · rw [if_pos hge] at hpc2
    have hst3 := symRun_reloc drSymSub drIndepSub (CodeAt.sub hcode 21 19 (by decide)) s2 hpc2 trivial
    set s3 := drSymSub.res.st.toState s2 (drSymSub.res.pc.eval s2 + (fb + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
      with hs3
    have hP3 : RegsPreserved [.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] s2 s3 :=
      SymState.regsPreserved (by rfl) s2 _
    have hM3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil (by rfl) s2 _
    have hb0 : (if r0 < d0 then 1 else 0 : Nat) < 2 ^ 64 := by split <;> omega
    have hx1 : (r1 + (2 ^ 64 - d1)) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by norm_num)
    have hb1 : (if (r1 + (2 ^ 64 - d1)) % 2 ^ 64 < (if r0 < d0 then 1 else 0) then 1 else 0 : Nat) < 2 := ite01_lt
    refine ⟨s3, n2 + 1 + 19, (r0 + (2 ^ 64 - d0)) % 2 ^ 64,
      ((r1 + (2 ^ 64 - d1)) % 2 ^ 64 + (2 ^ 64 - (if r0 < d0 then 1 else 0))) % 2 ^ 64,
      ((r2 + (2 ^ 64 - d2)) % 2 ^ 64 + (2 ^ 64 -
        (if (if r1 < d1 then 1 else 0) = 1 ∨
            (if (r1 + (2 ^ 64 - d1)) % 2 ^ 64 < (if r0 < d0 then 1 else 0) then 1 else 0) = 1 then 1 else 0)))
        % 2 ^ 64,
      Steps.of_eq ((hst1.trans hst2).trans hst3) (by simp only [drSymSlli.res, drSymSub.res]; omega)
        (by simp only [drSymSlli.res, drSymSub.res]; omega),
      by omega, ?_, ?_, ?_, ?_, ?_, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num),
      Nat.mod_lt _ (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_, fun a => (hM3 a).trans ((hM2 a).trans (hM1 a))⟩
    · simp only [hs3, SymState.toState_pc, drSymSub.res, E.eval, CmpOp.eval, BinOp.eval, k31, hpcm]
      by_cases h : m = 1
      · simp only [h, if_true]; exact drPcRel (by decide)
      · simp only [h, if_false]; exact drPcRel (by decide)
    · simp only [hs3, SymState.toState_getReg, drSymSub.res, RegFile.get, E.eval, BinOp.eval, k12, if_pos hge]
      exact bv_or1_shl q hq
    · simp only [hs3, SymState.toState_getReg, drSymSub.res, RegFile.get, E.eval, BinOp.eval, k13, k28]
      exact bv_sub_ofNat' hr0 hd0
    · simp only [hs3, SymState.toState_getReg, drSymSub.res, RegFile.get, E.eval, BinOp.eval, k13, k14, k28, k29,
        bv_sub_ofNat' hr1 hd1, bv_sltu_ofNat hr0 hd0]
      exact bv_sub_ofNat' hx1 hb0
    · simp only [hs3, SymState.toState_getReg, drSymSub.res, RegFile.get, E.eval, BinOp.eval, k13, k14, k15, k28,
        k29, k30, bv_sub_ofNat' hr1 hd1, bv_sltu_ofNat hr0 hd0, bv_sltu_ofNat hr1 hd1, bv_sltu_ofNat hx1 hb0,
        bv_or01 (ite01_lt) (ite01_lt), bv_sub_ofNat' hr2 hd2]
      exact bv_sub_ofNat' (Nat.mod_lt _ (by norm_num)) ite01_lt64
    · rw [if_pos hge]; exact sub3_nat hr0 hr1 hr2 hd0 hd1 hd2 hge
    · simp only [hs3, SymState.toState_getReg, drSymSub.res, RegFile.get, E.eval, BinOp.eval, k28, k29, hsh1, hsh63]
      exact bv_shr_or d0 d1 hd0
    · simp only [hs3, SymState.toState_getReg, drSymSub.res, RegFile.get, E.eval, BinOp.eval, k29, k30, hsh1, hsh63]
      exact bv_shr_or d1 d2 hd1
    · simp only [hs3, SymState.toState_getReg, drSymSub.res, RegFile.get, E.eval, BinOp.eval, k30, hsh1]
      exact bv_ofNat_shr hd2
    · simp only [hs3, SymState.toState_getReg, drSymSub.res, RegFile.get, E.eval, BinOp.eval, k31]
      exact bv_add_neg1 hm1 hm
    · exact hreg2.trans hP3 (by decide) (fun _ h => h)
  · rw [if_neg hge] at hpc2
    have hst3 := symRun_reloc drSymShr drIndepShr (CodeAt.sub hcode 31 9 (by decide)) s2 hpc2 trivial
    set s3 := drSymShr.res.st.toState s2 (drSymShr.res.pc.eval s2 + (fb + BitVec.ofNat 64 (4 * 31) - 0x1000#64))
      with hs3
    have hP3 : RegsPreserved [.x5, .x28, .x29, .x30, .x31] s2 s3 := SymState.regsPreserved (by rfl) s2 _
    have hM3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil (by rfl) s2 _
    refine ⟨s3, n2 + 1 + 9, r0, r1, r2,
      Steps.of_eq ((hst1.trans hst2).trans hst3) (by simp only [drSymSlli.res, drSymShr.res]; omega)
        (by simp only [drSymSlli.res, drSymShr.res]; omega),
      by omega, ?_, ?_, (hP3 _ (by decide)).trans k13, (hP3 _ (by decide)).trans k14, (hP3 _ (by decide)).trans k15,
      hr0, hr1, hr2, by rw [if_neg hge], ?_, ?_, ?_, ?_, ?_, fun a => (hM3 a).trans ((hM2 a).trans (hM1 a))⟩
    · simp only [hs3, SymState.toState_pc, drSymShr.res, E.eval, CmpOp.eval, BinOp.eval, k31, hpcm]
      by_cases h : m = 1
      · simp only [h, if_true]; exact drPcRel (by decide)
      · simp only [h, if_false]; exact drPcRel (by decide)
    · rw [(hP3 _ (by decide)).trans k12, if_neg hge, bv_ofNat_shl]; congr 1; omega
    · simp only [hs3, SymState.toState_getReg, drSymShr.res, RegFile.get, E.eval, BinOp.eval, k28, k29, hsh1, hsh63]
      exact bv_shr_or d0 d1 hd0
    · simp only [hs3, SymState.toState_getReg, drSymShr.res, RegFile.get, E.eval, BinOp.eval, k29, k30, hsh1, hsh63]
      exact bv_shr_or d1 d2 hd1
    · simp only [hs3, SymState.toState_getReg, drSymShr.res, RegFile.get, E.eval, BinOp.eval, k30, hsh1]
      exact bv_ofNat_shr hd2
    · simp only [hs3, SymState.toState_getReg, drSymShr.res, RegFile.get, E.eval, BinOp.eval, k31]
      exact bv_add_neg1 hm1 hm
    · exact hreg2.trans (hP3.mono (by decide)) (by decide) (fun _ h => h)


/-! ### Division loop (`t6` = 25 .. 1) -/

theorem dr_div_loop {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (N A : Nat) (hN : 0 < N)
    (hN128 : N < 2 ^ 128) :
    ∀ (rem : Nat) (s : MachineState) (q r0 r1 r2 d0 d1 d2 : Nat),
      1 ≤ rem → rem ≤ 25 →
      s.pc = fb + BitVec.ofNat 64 (4 * 15) →
      s.getReg .x12 = BitVec.ofNat 64 q → s.getReg .x13 = BitVec.ofNat 64 r0 →
      s.getReg .x14 = BitVec.ofNat 64 r1 → s.getReg .x15 = BitVec.ofNat 64 r2 →
      s.getReg .x28 = BitVec.ofNat 64 d0 → s.getReg .x29 = BitVec.ofNat 64 d1 →
      s.getReg .x30 = BitVec.ofNat 64 d2 → s.getReg .x31 = BitVec.ofNat 64 rem →
      r0 < 2 ^ 64 → r1 < 2 ^ 64 → r2 < 2 ^ 64 → d0 < 2 ^ 64 → d1 < 2 ^ 64 → d2 < 2 ^ 64 →
      d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 = N * 2 ^ (rem - 1) →
      q * (N * 2 ^ rem) + (r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2) = A →
      r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2 < N * 2 ^ rem →
      q < 2 ^ (25 - rem) →
      ∃ (t : MachineState) (n : Nat), Steps image s n n t ∧ n ≤ 25 * rem ∧
        t.pc = fb + BitVec.ofNat 64 (4 * 40) ∧
        t.getReg .x12 = BitVec.ofNat 64 (A / N) ∧
        t.getReg .x13 = BitVec.ofNat 64 (A % N % 2 ^ 64) ∧
        t.getReg .x14 = BitVec.ofNat 64 (A % N / 2 ^ 64) ∧
        RegsPreserved [.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero => intros; omega
  | succ m ih =>
    intro s q r0 r1 r2 d0 d1 d2 h1 h25 hpc h12 h13 h14 h15 h28 h29 h30 h31 hr0 hr1 hr2 hd0 hd1 hd2 hD hA hR hq
    have hq25 : q < 2 ^ 25 := lt_of_lt_of_le hq (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hq2 : 2 * q + 1 < 2 ^ 64 := by omega
    obtain ⟨t1, n1, r0', r1', r2', hst1, hn1, hpc1, g12, g13, g14, g15, hr0', hr1', hr2', hsum, g28, g29, g30, g31,
      hP1, hM1⟩ := dr_div_iter hcode s q r0 r1 r2 d0 d1 d2 (m + 1) hr0 hr1 hr2 hd0 hd1 hd2 hq2 (by omega)
        (by omega) hpc h12 h13 h14 h15 h28 h29 h30 h31
    set P := N * 2 ^ m with hPdef
    have hD' : d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 = P := by rw [hD, Nat.add_sub_cancel]
    have h2P : N * 2 ^ (m + 1) = 2 * P := by rw [hPdef, pow_succ]; ring
    rw [h2P] at hA hR
    have eqP : q * (2 * P) = 2 * (q * P) := by ring
    set q' := 2 * q + (if d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 ≤ r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2 then 1 else 0)
      with hq'
    have hA' : q' * P + (r0' + 2 ^ 64 * r1' + 2 ^ 128 * r2') = A := by
      rw [hsum]
      by_cases hge : d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 ≤ r0 + 2 ^ 64 * r1 + 2 ^ 128 * r2
      · have e : q' = 2 * q + 1 := by rw [hq', if_pos hge]
        rw [if_pos hge, e, show (2 * q + 1) * P = 2 * (q * P) + P by ring]; omega
      · have e : q' = 2 * q := by rw [hq', if_neg hge, Nat.add_zero]
        rw [if_neg hge, e, show 2 * q * P = 2 * (q * P) by ring]; omega
    have hR' : r0' + 2 ^ 64 * r1' + 2 ^ 128 * r2' < P := by
      rw [hsum]; split_ifs <;> omega
    have hq'lt : q' < 2 * 2 ^ (25 - (m + 1)) := by rw [hq']; split_ifs <;> omega
    by_cases hm0 : m = 0
    · subst hm0
      have hPN : P = N := by simp [hPdef]
      rw [hPN] at hA' hR'
      have hdm : A / N = q' ∧ A % N = r0' + 2 ^ 64 * r1' + 2 ^ 128 * r2' :=
        (Nat.div_mod_unique hN).mpr ⟨by rw [Nat.mul_comm N q']; omega, hR'⟩
      have hr2z : r2' = 0 := by
        by_contra hne
        have : 2 ^ 128 ≤ 2 ^ 128 * r2' := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
        omega
      subst hr2z
      refine ⟨t1, n1, hst1, by omega, by simpa using hpc1, ?_, ?_, ?_, hP1, hM1⟩
      · rw [g12, hdm.1]
      · rw [g13, hdm.2]; congr 1; omega
      · rw [g14, hdm.2]; congr 1; omega
    · have hpc1' : t1.pc = fb + BitVec.ofNat 64 (4 * 15) := by
        rw [hpc1, if_neg (by omega)]
      have hPm : P = 2 * (N * 2 ^ (m - 1)) := by
        rw [hPdef, show m = (m - 1) + 1 by omega, pow_succ]; simp only [Nat.add_sub_cancel]; ring
      have hDn : (d0 / 2 + d1 % 2 * 2 ^ 63) + 2 ^ 64 * (d1 / 2 + d2 % 2 * 2 ^ 63) + 2 ^ 128 * (d2 / 2) =
          N * 2 ^ (m - 1) := by
        rw [shr3_nat, hD']; omega
      have hq'm : q' < 2 ^ (25 - m) := by
        rw [show 25 - m = (25 - (m + 1)) + 1 by omega, pow_succ]; omega
      obtain ⟨t, n, hst, hn, hpc, h12', h13', h14', hP, hM⟩ :=
        ih t1 q' r0' r1' r2' (d0 / 2 + d1 % 2 * 2 ^ 63) (d1 / 2 + d2 % 2 * 2 ^ 63) (d2 / 2) (by omega) (by omega)
          hpc1' g12 g13 g14 g15 g28 g29 g30 (by rw [g31, Nat.add_sub_cancel]) hr0' hr1' hr2' (by omega) (by omega)
          (by omega) (by rw [hDn]) hA' hR' hq'm
      refine ⟨t, n1 + n, Steps.of_eq (hst1.trans hst) rfl rfl, by omega, hpc, h12', h13', h14',
        hP1.trans hP (fun _ h => h) (fun _ h => h), fun a => (hM a).trans (hM1 a)⟩


/-! ### Position loop (words 55..59, 80..91) -/

shrincs_block drSymPos := symRun {} (drb 55 5) 0x1000#64 6
shrincs_block drSymTk1 := symRun {} (drb 81 2) 0x1000#64 3
shrincs_block drSymTk2 := symRun {} (drb 83 1) 0x1000#64 2
shrincs_block drSymTk3 := symRun {} (drb 84 8) 0x1000#64 9
shrincs_block drSymTn := symRun {} (drb 88 4) 0x1000#64 5

theorem drIndepPos : allPcIndep (drb 55 5) = true := rfl
theorem drIndepTk1 : allPcIndep (drb 81 2) = true := rfl
theorem drIndepTk2 : allPcIndep (drb 83 1) = true := rfl
theorem drIndepTk3 : allPcIndep (drb 84 8) = true := rfl
theorem drIndepTn : allPcIndep (drb 88 4) = true := rfl

theorem dr_decode_sb : decodeInstruction 0x01cf8023#32 = some (.base (.SB .x31 .x28 0#12)) := rfl

theorem dr_digits_valid {n : Nat} (hn : n < 24) : accessValid (ADDR_DIGITS + BitVec.ofNat 64 n) 1 = true := by
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 1
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by omega)

theorem dr_digits_ne {a b : Nat} (ha : a < 24) (hb : b < 24) (hne : a ≠ b) :
    ADDR_DIGITS + BitVec.ofNat 64 a ≠ ADDR_DIGITS + BitVec.ofNat 64 b := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

theorem dr_setByte_wotsMem (s : MachineState) {n : Nat} (hn : n < 24) (b : BitVec 8) :
    MemEqOutside decodeWotsMem s (s.setByte (ADDR_DIGITS + BitVec.ofNat 64 n) b) := by
  apply setByte_memEqOutside
  intro addr haddr heq
  have h1 := haddr (0x1300, 0x1318) (by simp [decodeWotsMem])
  rw [heq, alignToDword_toNat, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
      bv_ofNat_toNat_of_lt (by omega)] at h1
  omega

theorem dr_wotsMem_le_sel : ∀ rng ∈ decodeWotsMem, rng.2 ≤ SEL_LO := by
  intro rng h; simp only [decodeWotsMem, List.mem_singleton] at h; subst h; unfold SEL_LO; omega

theorem htW_ge43 (l : Nat) : 43 ≤ htW l := by unfold htW; split <;> omega
theorem htW_le65 (l : Nat) : htW l ≤ 65 := by unfold htW; split <;> omega
theorem htL_le22 (l : Nat) : htL l ≤ 22 := by unfold htL; split <;> omega
theorem htV_le524 (l : Nat) : htV l ≤ 524 := by unfold htV; split <;> omega
theorem drStride_le (l : Nat) : drStride l ≤ 16800 := by unfold drStride; have := htV_le524 l; omega
theorem drCntOff_le (l : Nat) : drCntOff l ≤ 346960 := by unfold drCntOff; split <;> omega

theorem dr_x17_next {C S k : Nat} (hk : 1 ≤ k) (hCS : SEL_LO + C + S * k < 2 ^ 64) :
    SEL_BASE + BitVec.ofNat 64 (C + S * k) - BitVec.ofNat 64 S = SEL_BASE + BitVec.ofNat 64 (C + S * (k - 1)) := by
  have hSk : S * k = S * (k - 1) + S := by
    rw [show k = (k - 1) + 1 by omega, Nat.mul_succ]; simp
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, SEL_BASE_toNat]
  unfold SEL_LO at hCS ⊢
  generalize S * (k - 1) = P at *
  generalize S * k = Q at *
  omega

theorem dr_x31_next (i : Nat) (hi : i < 24) :
    ADDR_DIGITS + BitVec.ofNat 64 i + 1#64 = ADDR_DIGITS + BitVec.ofNat 64 (i + 1) := by
  rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc, bv_ofNat_add]

theorem dr_a1_val (i : Nat) (hi : i < 24) :
    ADDR_DIGITS + BitVec.ofNat 64 i + 18446744073709546752#64 = BitVec.ofNat 64 i := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega : i < 2 ^ 64),
    show ADDR_DIGITS.toNat = 0x1300 from rfl,
    show (18446744073709546752#64 : Word).toNat = 18446744073709546752 from rfl]
  omega

/-- `tnext` (words 88..91): `t6 += 1`, `a7 -= a0`, `t5 -= 1`, `bne t5, zero, pos`. -/
theorem dr_tn {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (u : MachineState) (i k S C : Nat)
    (hi : i < 24) (hk64 : k + 1 < 2 ^ 64) (hCS : SEL_LO + C + S * k < 2 ^ 64)
    (hu : u.pc = fb + BitVec.ofNat 64 (4 * 88))
    (u10 : u.getReg .x10 = BitVec.ofNat 64 S) (u17 : u.getReg .x17 = SEL_BASE + BitVec.ofNat 64 (C + S * k))
    (u30 : u.getReg .x30 = BitVec.ofNat 64 (k + 1)) (u31 : u.getReg .x31 = ADDR_DIGITS + BitVec.ofNat 64 i) :
    ∃ v, Steps image u 4 4 v ∧ v.pc = fb + BitVec.ofNat 64 (4 * (if k = 0 then 92 else 55)) ∧
      v.getReg .x31 = ADDR_DIGITS + BitVec.ofNat 64 (i + 1) ∧
      (1 ≤ k → v.getReg .x17 = SEL_BASE + BitVec.ofNat 64 (C + S * (k - 1))) ∧
      v.getReg .x30 = BitVec.ofNat 64 k ∧
      RegsPreserved [.x17, .x30, .x31] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hpcm := dr_pc_m (m := k + 1) (by omega) hk64
  have hst := symRun_reloc drSymTn drIndepTn (CodeAt.sub hcode 88 4 (by decide)) u hu trivial
  refine ⟨_, hst, ?_, ?_, ?_, ?_, SymState.regsPreserved (by rfl) u _, SymState.memEq_of_nil (by rfl) u _⟩
  · simp only [SymState.toState_pc, drSymTn.res, E.eval, CmpOp.eval, BinOp.eval, u30, hpcm]
    by_cases hk0 : k = 0
    · simp only [hk0, if_true, Nat.zero_add]; exact drPcRel (by decide)
    · simp only [hk0, if_false, show k + 1 ≠ 1 by omega]; exact drPcRel (by decide)
  · simp only [SymState.toState_getReg, drSymTn.res, RegFile.get, E.eval, BinOp.eval, u31]
    exact dr_x31_next i hi
  · intro hk1
    simp only [SymState.toState_getReg, drSymTn.res, RegFile.get, E.eval, BinOp.eval, u17, u10]
    exact dr_x17_next hk1 hCS
  · simp only [SymState.toState_getReg, drSymTn.res, RegFile.get, E.eval, BinOp.eval, u30]
    rw [bv_add_neg1 (by omega) hk64, Nat.add_sub_cancel]

/-- Step-1 bookkeeping + `tnext` (words 84..91). -/
theorem dr_tk3 {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (u : MachineState) (i k S C : Nat)
    (hi : i < 24) (hk64 : k + 1 < 2 ^ 64) (hCS : SEL_LO + C + S * k < 2 ^ 64)
    (hu : u.pc = fb + BitVec.ofNat 64 (4 * 84))
    (u10 : u.getReg .x10 = BitVec.ofNat 64 S) (u17 : u.getReg .x17 = SEL_BASE + BitVec.ofNat 64 (C + S * k))
    (u30 : u.getReg .x30 = BitVec.ofNat 64 (k + 1)) (u31 : u.getReg .x31 = ADDR_DIGITS + BitVec.ofNat 64 i) :
    ∃ v, Steps image u 8 8 v ∧ v.pc = fb + BitVec.ofNat 64 (4 * (if k = 0 then 92 else 55)) ∧
      v.getReg .x16 = BitVec.ofNat 64 0 ∧ v.getReg .x11 = BitVec.ofNat 64 i ∧
      v.getReg .x31 = ADDR_DIGITS + BitVec.ofNat 64 (i + 1) ∧
      (1 ≤ k → v.getReg .x17 = SEL_BASE + BitVec.ofNat 64 (C + S * (k - 1))) ∧
      v.getReg .x30 = BitVec.ofNat 64 k ∧
      RegsPreserved [.x5, .x11, .x16, .x17, .x30, .x31] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hpcm := dr_pc_m (m := k + 1) (by omega) hk64
  have hst := symRun_reloc drSymTk3 drIndepTk3 (CodeAt.sub hcode 84 8 (by decide)) u hu trivial
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved (by rfl) u _, SymState.memEq_of_nil (by rfl) u _⟩
  · simp only [SymState.toState_pc, drSymTk3.res, E.eval, CmpOp.eval, BinOp.eval, u30, hpcm]
    by_cases hk0 : k = 0
    · simp only [hk0, if_true, Nat.zero_add]; exact drPcRel (by decide)
    · simp only [hk0, if_false, show k + 1 ≠ 1 by omega]; exact drPcRel (by decide)
  · simp only [SymState.toState_getReg, drSymTk3.res, RegFile.get, E.eval]
  · simp only [SymState.toState_getReg, drSymTk3.res, RegFile.get, E.eval, BinOp.eval, u31]
    exact dr_a1_val i hi
  · simp only [SymState.toState_getReg, drSymTk3.res, RegFile.get, E.eval, BinOp.eval, u31]
    exact dr_x31_next i hi
  · intro hk1
    simp only [SymState.toState_getReg, drSymTk3.res, RegFile.get, E.eval, BinOp.eval, u17, u10]
    exact dr_x17_next hk1 hCS
  · simp only [SymState.toState_getReg, drSymTk3.res, RegFile.get, E.eval, BinOp.eval, u30]
    rw [bv_add_neg1 (by omega) hk64, Nat.add_sub_cancel]

theorem dr_mem_x5 : ∀ r ∈ ([.x17, .x30, .x31] : List Reg), r ∈ ([.x5, .x11, .x16, .x17, .x30, .x31] : List Reg) := by
  decide

/-- Words 81..91 after `sub a5, a5, t3` (from `bne t3, t4` at 82): step-1 bookkeeping (`Tk2`, `Tk3`) or plain
    `tnext` (`Tn`), then `bne t5, zero, pos`. -/
theorem dr_take_tail {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (s4 : MachineState)
    (d w2 b i a k S C : Nat) (hb : b ≤ 1) (hi : i < 24) (hk64 : k + 1 < 2 ^ 64)
    (hCS : SEL_LO + C + S * k < 2 ^ 64)
    (hpc : s4.pc = fb + BitVec.ofNat 64 (4 * (if d = w2 then 83 else 88)))
    (h10 : s4.getReg .x10 = BitVec.ofNat 64 S) (h11 : s4.getReg .x11 = BitVec.ofNat 64 a)
    (h16 : s4.getReg .x16 = BitVec.ofNat 64 b)
    (h17 : s4.getReg .x17 = SEL_BASE + BitVec.ofNat 64 (C + S * k))
    (h30 : s4.getReg .x30 = BitVec.ofNat 64 (k + 1)) (h31 : s4.getReg .x31 = ADDR_DIGITS + BitVec.ofNat 64 i) :
    ∃ (s5 : MachineState) (m5 : Nat), Steps image s4 m5 m5 s5 ∧ m5 ≤ 9 ∧
      s5.pc = fb + BitVec.ofNat 64 (4 * (if k = 0 then 92 else 55)) ∧
      s5.getReg .x16 = BitVec.ofNat 64 (if d = w2 then b - 1 else b) ∧
      s5.getReg .x11 = BitVec.ofNat 64 (if d = w2 ∧ b ≠ 0 then i else a) ∧
      s5.getReg .x31 = ADDR_DIGITS + BitVec.ofNat 64 (i + 1) ∧
      (1 ≤ k → s5.getReg .x17 = SEL_BASE + BitVec.ofNat 64 (C + S * (k - 1))) ∧
      s5.getReg .x30 = BitVec.ofNat 64 k ∧
      RegsPreserved [.x5, .x11, .x16, .x17, .x30, .x31] s4 s5 ∧ (∀ a, s5.getMem a = s4.getMem a) := by
  by_cases hdw : d = w2
  · rw [if_pos hdw] at hpc
    obtain ⟨u, hstu, hpcu, hru, hmu⟩ := drBr drSymTk2 drIndepTk2 (CodeAt.sub hcode 83 1 (by decide)) rfl rfl rfl
      rfl rfl s4 hpc
    simp only [drSymTk2.res, E.eval, CmpOp.eval, h16] at hpcu
    rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_beq (show b < 2 ^ 64 by omega) (by norm_num)]
      at hpcu
    by_cases hb0 : b = 0
    · rw [if_pos (by simpa using hb0)] at hpcu
      obtain ⟨v, hstv, hpcv, hv31, hv17, hv30, hrv, hmv⟩ := dr_tn hcode u i k S C hi hk64 hCS
        (hpcu.trans (drPcRel (by decide))) ((hru _).trans h10) ((hru _).trans h17) ((hru _).trans h30)
        ((hru _).trans h31)
      refine ⟨v, 1 + 4, Steps.of_eq (hstu.trans hstv) rfl rfl, by omega, hpcv, ?_, ?_, hv31, hv17, hv30,
        fun r hr => (hrv r (fun hm => hr (dr_mem_x5 r hm))).trans (hru r), fun a => (hmv a).trans (hmu a)⟩
      · rw [hrv _ (by decide), hru, h16, if_pos hdw, hb0]
      · rw [hrv _ (by decide), hru, h11, if_neg (by omega)]
    · rw [if_neg (by simpa using hb0)] at hpcu
      obtain ⟨v, hstv, hpcv, hv16, hv11, hv31, hv17, hv30, hrv, hmv⟩ := dr_tk3 hcode u i k S C hi hk64 hCS
        (hpcu.trans (drPcRel (by decide))) ((hru _).trans h10) ((hru _).trans h17) ((hru _).trans h30)
        ((hru _).trans h31)
      refine ⟨v, 1 + 8, Steps.of_eq (hstu.trans hstv) rfl rfl, by omega, hpcv, ?_, ?_, hv31, hv17, hv30,
        fun r hr => (hrv r hr).trans (hru r), fun a => (hmv a).trans (hmu a)⟩
      · rw [hv16, if_pos hdw, show b - 1 = 0 by omega]
      · rw [hv11, if_pos ⟨hdw, hb0⟩]
  · rw [if_neg hdw] at hpc
    obtain ⟨v, hstv, hpcv, hv31, hv17, hv30, hrv, hmv⟩ := dr_tn hcode s4 i k S C hi hk64 hCS hpc h10 h17 h30 h31
    refine ⟨v, 4, hstv, by omega, hpcv, ?_, ?_, hv31, hv17, hv30, hrv.mono dr_mem_x5, hmv⟩
    · rw [hrv _ (by decide), h16, if_neg hdw]
    · rw [hrv _ (by decide), h11, if_neg (fun h => hdw h.1)]

theorem dr_not_mem_of_sub {r : Reg} {l1 l2 : List Reg} (h : r ∉ l2) (hsub : ∀ x ∈ l1, x ∈ l2) : r ∉ l1 :=
  fun h1 => h (hsub r h1)

theorem dr_getByte_eq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (x : Word) :
    t.getByte x = s.getByte x := by
  unfold MachineState.getByte; rw [h]

theorem dr_pos_loop {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (l : Nat) (hl : l < 4) :
    ∀ (n : Nat) (st : MachineState) (s b r i a : Nat),
      i + n = htL l → 1 ≤ n → s ≤ htV l → b ≤ 1 → r < 2 ^ 128 →
      st.pc = fb + BitVec.ofNat 64 (4 * 55) →
      st.getReg .x10 = BitVec.ofNat 64 (drStride l) →
      st.getReg .x11 = BitVec.ofNat 64 a →
      st.getReg .x13 = BitVec.ofNat 64 (r % 2 ^ 64) → st.getReg .x14 = BitVec.ofNat 64 (r / 2 ^ 64) →
      st.getReg .x15 = BitVec.ofNat 64 s → st.getReg .x16 = BitVec.ofNat 64 b →
      st.getReg .x17 = SEL_BASE + BitVec.ofNat 64 (drCntOff l + drStride l * (n - 1)) →
      st.getReg .x29 = BitVec.ofNat 64 (htW l - 2) → st.getReg .x30 = BitVec.ofNat 64 n →
      st.getReg .x31 = ADDR_DIGITS + BitVec.ofNat 64 i →
      SelTableAt st →
      ∃ (t : MachineState) (m : Nat), Steps image st m m t ∧ m ≤ 30 * n + 16 * s ∧
        t.pc = fb + BitVec.ofNat 64 (4 * 92) ∧
        t.getReg .x11 = BitVec.ofNat 64 (drA1 l n s b r i a) ∧
        (∀ j < n, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 (i + j))).toNat = (drUnrankList l n s b r).getD j 0) ∧
        (∀ j < i, t.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) = st.getByte (ADDR_DIGITS + BitVec.ofNat 64 j)) ∧
        RegsPreserved [.x5, .x6, .x7, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x30, .x31] st t ∧
        MemEqOutside decodeWotsMem st t := by
  intro n
  induction n with
  | zero => intros; omega
  | succ k ih =>
    intro st s b r i a hin hn1 hs hb hr hpc h10 h11 h13 h14 h15 h16 h17 h29 h30 h31 hsel
    have hw43 := htW_ge43 l
    have hw65 := htW_le65 l
    have hL22 := htL_le22 l
    have hV := htV_le524 l
    have hstr := drStride_le l
    have hoff := drCntOff_le l
    have hk : k < htL l := by omega
    have hi24 : i < 24 := by omega
    -- 1. Pos (words 55..59)
    have hstP := symRun_reloc drSymPos drIndepPos (CodeAt.sub hcode 55 5 (by decide)) st hpc trivial
    set s1 := drSymPos.res.st.toState st (drSymPos.res.pc.eval st + (fb + BitVec.ofNat 64 (4 * 55) - 0x1000#64))
      with hs1
    have hP1 : RegsPreserved [.x5, .x7, .x28] st s1 := SymState.regsPreserved (by rfl) st _
    have hM1 : ∀ a, s1.getMem a = st.getMem a := SymState.memEq_of_nil (by rfl) st _
    have hpc1 : s1.pc = fb + BitVec.ofNat 64 (4 * 60) := by
      simp only [hs1, SymState.toState_pc, drSymPos.res, E.eval]
      exact drPcRel (by decide)
    have h1_28 : s1.getReg .x28 = BitVec.ofNat 64 0 := by
      simp only [hs1, SymState.toState_getReg, drSymPos.res, RegFile.get, E.eval]
    have h1_7 : s1.getReg .x7 = SEL_BASE + BitVec.ofNat 64 (drCntOff l + drStride l * k + 32 * (s - 0) + 16 * b) := by
      simp only [hs1, SymState.toState_getReg, drSymPos.res, RegFile.get, E.eval, BinOp.eval, h15, h16, h17]
      rw [show ((5#64 : Word).toNat % 64) = 5 from rfl, show ((4#64 : Word).toNat % 64) = 4 from rfl,
        bv_ofNat_shl, bv_ofNat_shl, show k + 1 - 1 = k by omega]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have g : ∀ r, r ≠ .x5 → r ≠ .x7 → r ≠ .x28 → s1.getReg r = st.getReg r := fun r h5 h7 h28 =>
      hP1 r (by simp [h5, h7, h28])
    have hsel1 : SelTableAt s1 := hsel.of_getMem_eq fun a _ => hM1 a
    -- 2. scan
    obtain ⟨s2, n2, hst2, hn2, hpc2, h2_28, h2_13, h2_14, hP2, hM2⟩ :=
      dr_scan_loop hcode l hl k s b hk hs hb (htW l) 0 r s1 (by omega) (by omega) (by omega) hr hpc1 h1_28 h1_7
        ((g _ (by decide) (by decide) (by decide)).trans h13) ((g _ (by decide) (by decide) (by decide)).trans h14)
        ((g _ (by decide) (by decide) (by decide)).trans h15) ((g _ (by decide) (by decide) (by decide)).trans h16)
        ((g _ (by decide) (by decide) (by decide)).trans h29) hsel1
    set d := (drScanDigit l k s b (htW l) 0 r).1 with hd
    set r' := (drScanDigit l k s b (htW l) 0 r).2 with hr'
    obtain ⟨hd0, hds, hdw, hrr⟩ := drScanDigit_spec l k s b (htW l) 0 r (Nat.zero_le _) (Nat.zero_le _)
    have hn2' : n2 ≤ 16 * d + 13 := by
      have : (if 0 = htW l - 1 then 3 else 13) = 13 := if_neg (by omega)
      rw [this, Nat.sub_zero] at hn2; exact hn2
    have g2 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x13 → r ≠ .x14 → r ≠ .x28 → s2.getReg r = s1.getReg r :=
      fun r h5 h6 h7 h13 h14 h28 => hP2 r (by simp [h5, h6, h7, h13, h14, h28])
    have k31 : s2.getReg .x31 = ADDR_DIGITS + BitVec.ofNat 64 i :=
      (g2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((g _ (by decide) (by decide) (by decide)).trans h31)
    -- 3. sb t3, 0(t6)
    have hfetch : fetch image s2 = some (.base (.SB .x31 .x28 0#12)) := by
      rw [CodeAt.fetch_at hcode 80 0x01cf8023#32 rfl s2 hpc2, dr_decode_sb]
    have hvalid : accessValid (s2.getReg .x31 + signExtend12 0#12) 1 = true := by
      rw [k31, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]; exact dr_digits_valid hi24
    have hstSb := Steps.of_sb hfetch hvalid
    set s3 := (s2.setByte (s2.getReg .x31 + signExtend12 0#12) ((s2.getReg .x28).truncate 8)).setPC
      (s2.pc + 4#64) with hs3
    have hs3_addr : s2.getReg .x31 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 i := by
      rw [k31, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
    have hP3 : RegsPreserved [] s2 s3 := fun r _ => rfl
    have hM3 : MemEqOutside decodeWotsMem s2 s3 := fun a ha => by
      simp only [hs3, MachineState.getMem_setPC, hs3_addr]
      exact dr_setByte_wotsMem s2 hi24 _ a ha
    have hpc3 : s3.pc = fb + BitVec.ofNat 64 (4 * 81) := by
      simp only [hs3]; change s2.pc + 4#64 = _; rw [hpc2]
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, BitVec.add_assoc, bv_ofNat_add]
    have hbyte : s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 i) = BitVec.ofNat 8 d := by
      simp only [hs3]; change (s2.setByte _ _).getByte _ = _
      rw [hs3_addr, getByte_setByte_eq, h2_28]
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
    have hbyte_ne : ∀ j < 24, j ≠ i →
        s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) = s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) := by
      intro j hj hne
      simp only [hs3]; change (s2.setByte _ _).getByte _ = _
      rw [hs3_addr, getByte_setByte_ne _ _ _ _ (dr_digits_ne hj hi24 hne)]
    -- 4. Tk1 (words 81..82): a5 = s - d; bne t3, t4
    have hstT1 := symRun_reloc drSymTk1 drIndepTk1 (CodeAt.sub hcode 81 2 (by decide)) s3 hpc3 trivial
    set s4 := drSymTk1.res.st.toState s3 (drSymTk1.res.pc.eval s3 + (fb + BitVec.ofNat 64 (4 * 81) - 0x1000#64))
      with hs4
    have hP4 : RegsPreserved [.x15] s3 s4 := SymState.regsPreserved (by rfl) s3 _
    have hM4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil (by rfl) s3 _
    have k3 : ∀ r, s3.getReg r = s2.getReg r := fun r => rfl
    have k3_28 : s3.getReg .x28 = BitVec.ofNat 64 d := h2_28
    have k3_15 : s3.getReg .x15 = BitVec.ofNat 64 s :=
      (g2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((g _ (by decide) (by decide) (by decide)).trans h15)
    have k3_29 : s3.getReg .x29 = BitVec.ofNat 64 (htW l - 2) :=
      (g2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((g _ (by decide) (by decide) (by decide)).trans h29)
    have k3_16 : s3.getReg .x16 = BitVec.ofNat 64 b :=
      (g2 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((g _ (by decide) (by decide) (by decide)).trans h16)
    have h4_15 : s4.getReg .x15 = BitVec.ofNat 64 (s - d) := by
      simp only [hs4, SymState.toState_getReg, drSymTk1.res, RegFile.get, E.eval, BinOp.eval, k3_15, k3_28]
      exact bv_ofNat_sub hds (by omega)
    have hdw64 : htW l - 2 < 2 ^ 64 := by omega
    have h4_pc : s4.pc = fb + BitVec.ofNat 64 (4 * (if d = htW l - 2 then 83 else 88)) := by
      simp only [hs4, SymState.toState_pc, drSymTk1.res, E.eval, CmpOp.eval, k3_28, k3_29,
        bv_ofNat_bne (show d < 2 ^ 64 by omega) hdw64]
      by_cases hdw2 : d = htW l - 2
      · rw [if_neg (by simpa using hdw2), if_pos hdw2]; exact drPcRel (by decide)
      · rw [if_pos (by simpa using hdw2), if_neg hdw2]; exact drPcRel (by decide)
    have kk : ∀ r, r ∉ ([.x5, .x6, .x7, .x13, .x14, .x15, .x28] : List Reg) → s4.getReg r = st.getReg r := by
      intro r hr
      rw [hP4 r (dr_not_mem_of_sub hr (by decide)), k3, hP2 r (dr_not_mem_of_sub hr (by decide)),
        hP1 r (dr_not_mem_of_sub hr (by decide))]
    have r10 : s4.getReg .x10 = BitVec.ofNat 64 (drStride l) := (kk .x10 (by decide)).trans h10
    have r11 : s4.getReg .x11 = BitVec.ofNat 64 a := (kk .x11 (by decide)).trans h11
    have r16 : s4.getReg .x16 = BitVec.ofNat 64 b := (kk .x16 (by decide)).trans h16
    have r17 : s4.getReg .x17 = SEL_BASE + BitVec.ofNat 64 (drCntOff l + drStride l * k) := by
      rw [kk .x17 (by decide), h17, show k + 1 - 1 = k by omega]
    have r29 : s4.getReg .x29 = BitVec.ofNat 64 (htW l - 2) := (kk .x29 (by decide)).trans h29
    have r30 : s4.getReg .x30 = BitVec.ofNat 64 (k + 1) := (kk .x30 (by decide)).trans h30
    have r31 : s4.getReg .x31 = ADDR_DIGITS + BitVec.ofNat 64 i := (kk .x31 (by decide)).trans h31
    have r13 : s4.getReg .x13 = BitVec.ofNat 64 (r' % 2 ^ 64) := (hP4 .x13 (by decide)).trans ((k3 .x13).trans h2_13)
    have r14 : s4.getReg .x14 = BitVec.ofNat 64 (r' / 2 ^ 64) := (hP4 .x14 (by decide)).trans ((k3 .x14).trans h2_14)
    have hk64 : k + 1 < 2 ^ 64 := by omega
    have hCS : SEL_LO + drCntOff l + drStride l * k < 2 ^ 64 := by
      have : drStride l * k ≤ 16800 * 22 := Nat.mul_le_mul hstr (by omega)
      unfold SEL_LO; omega
    obtain ⟨s5, m5, hst5, hm5, hpc5, h5_16, h5_11, h5_31, h5_17, h5_30, hP5, hM5⟩ :=
      dr_take_tail hcode s4 d (htW l - 2) b i a k (drStride l) (drCntOff l) hb hi24 hk64 hCS h4_pc r10 r11 r16 r17
        r30 r31
    -- frames from `st` to `s5`
    have hstAll : Steps image st (5 + n2 + 1 + 2 + m5) (5 + n2 + 1 + 2 + m5) s5 :=
      Steps.of_eq ((((hstP.trans hst2).trans hstSb).trans hstT1).trans hst5)
        (by simp only [drSymPos.res, drSymTk1.res]) (by simp only [drSymPos.res, drSymTk1.res])
    have hRall : RegsPreserved [.x5, .x6, .x7, .x11, .x13, .x14, .x15, .x16, .x17, .x28, .x30, .x31] st s5 := by
      intro r hr
      rw [hP5 r (dr_not_mem_of_sub hr (by decide)), kk r (dr_not_mem_of_sub hr (by decide))]
    have hMall : MemEqOutside decodeWotsMem st s5 := by
      intro x hx
      rw [hM5, hM4, hM3 x hx, hM2, hM1]
    have hm53 : ∀ x, s5.getMem x = s3.getMem x := fun x => (hM5 x).trans (hM4 x)
    have hm21 : ∀ x, s2.getMem x = st.getMem x := fun x => (hM2 x).trans (hM1 x)
    have hbyte5 : (s5.getByte (ADDR_DIGITS + BitVec.ofNat 64 i)).toNat = d := by
      rw [dr_getByte_eq hm53, hbyte, BitVec.toNat_ofNat]; omega
    have hpre5 : ∀ j < i, s5.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) = st.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) := by
      intro j hj
      rw [dr_getByte_eq hm53, hbyte_ne j (by omega) (by omega), dr_getByte_eq hm21]
    have hlist : drUnrankList l (k + 1) s b r =
        d :: drUnrankList l k (s - d) (if d = htW l - 2 then b - 1 else b) r' := rfl
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨s5, 5 + n2 + 1 + 2 + m5, hstAll, by omega, by rw [hpc5, if_pos rfl], ?_, ?_, hpre5, hRall, hMall⟩
      · rw [h5_11]; rfl
      · intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        rw [Nat.add_zero, hbyte5, hlist]; rfl
    · have hsel5 : SelTableAt s5 :=
        (((hsel.of_getMem_eq fun x _ => hm21 x).of_memEqOutside hM3 dr_wotsMem_le_sel).of_getMem_eq
          fun x _ => hm53 x)
      obtain ⟨t, m, hstT, hmT, hpcT, h11T, hbT, hpT, hRT, hMT⟩ :=
        ih s5 (s - d) (if d = htW l - 2 then b - 1 else b) r' (i + 1) (if d = htW l - 2 ∧ b ≠ 0 then i else a)
          (by omega) (by omega) (by omega) (by split_ifs <;> omega) (lt_of_le_of_lt hrr hr)
          (by rw [hpc5, if_neg hk0]) ((hP5 .x10 (by decide)).trans r10) h5_11
          ((hP5 .x13 (by decide)).trans r13) ((hP5 .x14 (by decide)).trans r14)
          ((hP5 .x15 (by decide)).trans h4_15) h5_16 (h5_17 (by omega))
          ((hP5 .x29 (by decide)).trans r29) h5_30 h5_31 hsel5
      refine ⟨t, 5 + n2 + 1 + 2 + m5 + m, Steps.of_eq (hstAll.trans hstT) rfl rfl, by omega, hpcT, ?_, ?_, ?_,
        hRall.trans hRT (fun _ h => h) (fun _ h => h), hMall.trans hMT⟩
      · rw [h11T]; rfl
      · intro j hj
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · subst hj0
          rw [Nat.add_zero, hpT i (by omega), hbyte5, hlist]; rfl
        · have h := hbT (j - 1) (by omega)
          rw [show i + 1 + (j - 1) = i + j by omega] at h
          rw [h, hlist, show j = (j - 1) + 1 by omega, List.getD_cons_succ, Nat.add_sub_cancel]
      · intro j hj
        rw [hpT j (by omega), hpre5 j hj]


/-! ### Blocks: accept test (40..41), accept setup (42..54), `a0 = 1` (92), `a0 = 0` (94) -/

shrincs_block drSymAcc0 := symRun {} (drb 40 2) 0x1000#64 3
shrincs_block drSymAcc := symRun {} (drb 42 13) 0x1000#64 14
shrincs_block drSymFin := symRun {} (drb 92 1) 0x1000#64 2
shrincs_block drSymRej := symRun {} (drb 94 1) 0x1000#64 2

theorem drIndepAcc0 : allPcIndep (drb 40 2) = true := rfl
theorem drIndepAcc : allPcIndep (drb 42 13) = true := rfl
theorem drIndepFin : allPcIndep (drb 92 1) = true := rfl
theorem drIndepRej : allPcIndep (drb 94 1) = true := rfl

/-! ### Constants -/

/-- Constant-block group of layer `l` (`16` dwords each, at `SEL_BASE + 10704 + 128 g`). -/
def drG (l : Nat) : Nat := if l < 2 then 0 else 1

theorem drG_le (l : Nat) : drG l ≤ 1 := by unfold drG; split <;> omega

/-- The constant-block dwords `dr_full` reads (dword map `[4] = T·489`, `[7..9]` = `N_HTX l << 24` limbs,
    `[12]` = row `L - 1` address, `[13]` = stride, `[14]` = `V`, `[15]` = `w | L << 32`). -/
theorem drConst_vals (l : Nat) (hl : l < 4) :
    BitVec.ofNat 64 (DrData.drConstNat >>> (64 * (16 * drG l + 4))) = BitVec.ofNat 64 (htCarryT l * 489) ∧
    BitVec.ofNat 64 (DrData.drConstNat >>> (64 * (16 * drG l + 7))) = BitVec.ofNat 64 (N_HTX l * 2 ^ 24 % 2 ^ 64) ∧
    BitVec.ofNat 64 (DrData.drConstNat >>> (64 * (16 * drG l + 8))) =
      BitVec.ofNat 64 (N_HTX l * 2 ^ 24 / 2 ^ 64 % 2 ^ 64) ∧
    BitVec.ofNat 64 (DrData.drConstNat >>> (64 * (16 * drG l + 9))) = BitVec.ofNat 64 (N_HTX l * 2 ^ 24 / 2 ^ 128) ∧
    BitVec.ofNat 64 (DrData.drConstNat >>> (64 * (16 * drG l + 12))) =
      SEL_BASE + BitVec.ofNat 64 (drCntOff l + drStride l * (htL l - 1)) ∧
    BitVec.ofNat 64 (DrData.drConstNat >>> (64 * (16 * drG l + 13))) = BitVec.ofNat 64 (drStride l) ∧
    BitVec.ofNat 64 (DrData.drConstNat >>> (64 * (16 * drG l + 14))) = BitVec.ofNat 64 (htV l) ∧
    (BitVec.ofNat 64 (DrData.drConstNat >>> (64 * (16 * drG l + 15))) &&& 2047#64) + 18446744073709551614#64 =
      BitVec.ofNat 64 (htW l - 2) ∧
    BitVec.ofNat 64 (DrData.drConstNat >>> (64 * (16 * drG l + 15))) >>> ((32#64 : Word).toNat % 64) =
      BitVec.ofNat 64 (htL l) := by
  interval_cases l <;> decide

theorem dr_t0 (l : Nat) (hl : l < 4) :
    ((if (BitVec.ofNat 64 l).ult 2#64 = true then (1 : Word) else 0) ^^^ 1#64) <<< ((7#64 : Word).toNat % 64) =
      BitVec.ofNat 64 (128 * drG l) := by
  interval_cases l <;> decide

/-- Constant-block address arithmetic: `128 g + (SEL + 10704 + 8 j) = SEL + 10704 + 8 (16 g + j)`. -/
theorem dr_caddr (l j c : Nat) (hc : c = 16157248 + 8 * j) :
    BitVec.ofNat 64 (128 * drG l) + BitVec.ofNat 64 c = SEL_BASE + BitVec.ofNat 64 (10704 + 8 * (16 * drG l + j)) := by
  subst hc
  rw [bv_ofNat_add, show SEL_BASE = BitVec.ofNat 64 16146544 from rfl, bv_ofNat_add,
    show 128 * drG l + (16157248 + 8 * j) = 16146544 + (10704 + 8 * (16 * drG l + j)) by omega]

theorem dr_saddr (a c : Nat) : SEL_BASE + BitVec.ofNat 64 a + BitVec.ofNat 64 c = SEL_BASE + BitVec.ofNat 64 (a + c) := by
  rw [BitVec.add_assoc, bv_ofNat_add]

/-- A constant-block dword through `x17 = SEL_BASE + 10704 + 128 g`. -/
theorem dr_cst {s : MachineState} (hsel : SelTableAt s) (l j c : Nat) (hj : j < 16) (hc : c = 8 * j) :
    s.getMem (SEL_BASE + BitVec.ofNat 64 (10704 + 128 * drG l) + BitVec.ofNat 64 c) =
      BitVec.ofNat 64 (DrData.drConstNat >>> (64 * (16 * drG l + j))) := by
  subst hc
  have hg := drG_le l
  rw [dr_saddr, show 10704 + 128 * drG l + 8 * j = 10704 + 8 * (16 * drG l + j) by ring]
  exact drConst_dword hsel _ (by omega)

theorem dr_cst_valid (l j c : Nat) (hj : j < 16) (hc : c = 8 * j) :
    accessValid (SEL_BASE + BitVec.ofNat 64 (10704 + 128 * drG l) + BitVec.ofNat 64 c) 8 = true := by
  subst hc
  have hg := drG_le l
  rw [dr_saddr]
  apply accessValid_of_nat
  · rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO MEMORY_BYTES; omega
  · rw [sel_addr_toNat _ (by omega)]; unfold SEL_LO; omega

/-! ### The `H_wots` value -/

theorem dr_hWotsA_lt (ans : BitVec 256) : hWotsA ans < 2 ^ 136 := by
  unfold hWotsA hWotsW0 hWotsW1
  have h0 := (ans.extractLsb' 0 64).isLt
  have h1 := (ans.extractLsb' 64 72).isLt
  omega

theorem dr_A_lo (ans : BitVec 256) : ans.extractLsb' 0 64 = BitVec.ofNat 64 (hWotsA ans % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have h0 := (ans.extractLsb' 0 64).isLt
  rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by norm_num))]
  unfold hWotsA hWotsW0 hWotsW1
  omega

theorem dr_A_mid (ans : BitVec 256) : ans.extractLsb' 64 64 = BitVec.ofNat 64 (hWotsA ans / 2 ^ 64 % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [bv_ofNat_toNat_of_lt (Nat.mod_lt _ (by norm_num))]
  unfold hWotsA hWotsW0 hWotsW1
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  generalize ans.toNat = X
  omega

theorem dr_A_hi (ans : BitVec 256) :
    BitVec.zeroExtend 64 (extractByte (ans.extractLsb' 128 64) 0) = BitVec.ofNat 64 (hWotsA ans / 2 ^ 128) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : hWotsA ans / 2 ^ 128 < 2 ^ 64 := by have := dr_hWotsA_lt ans; omega
  rw [bv_ofNat_toNat_of_lt hlt]
  simp only [extractByte, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.zeroExtend,
    BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  unfold hWotsA hWotsW0 hWotsW1
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  rw [show ans.toNat / 2 ^ 128 = ans.toNat / 2 ^ 64 / 2 ^ 64 by rw [Nat.div_div_eq_div_mul]; norm_num]
  generalize ans.toNat / 2 ^ 64 = X
  generalize ans.toNat = Y
  omega

theorem dr_N_pos (l : Nat) : 0 < N_HTX l := by
  unfold N_HTX N_HTX_0 N_HTX_2 N_HTX_3; split_ifs <;> norm_num

theorem dr_N_lt (l : Nat) : N_HTX l < 2 ^ 128 := by
  unfold N_HTX N_HTX_0 N_HTX_2 N_HTX_3; split_ifs <;> norm_num

theorem dr_N_big (l : Nat) : 2 ^ 136 ≤ N_HTX l * 2 ^ 25 := by
  unfold N_HTX N_HTX_0 N_HTX_2 N_HTX_3; split_ifs <;> norm_num

theorem dr_N24_hi (l : Nat) : N_HTX l * 2 ^ 24 / 2 ^ 128 < 2 ^ 64 := by
  have := dr_N_lt l; omega

/-! ### Setup (words 0..14) -/

theorem dr_setup {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (l : Nat) (hl : l < 4)
    (ans : BitVec 256) (s : MachineState) (hpc : s.pc = fb)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 l) (hsel : SelTableAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ t, Steps image s 15 15 t ∧ t.pc = fb + BitVec.ofNat 64 (4 * 15) ∧
      t.getReg .x12 = BitVec.ofNat 64 0 ∧
      t.getReg .x13 = BitVec.ofNat 64 (hWotsA ans % 2 ^ 64) ∧
      t.getReg .x14 = BitVec.ofNat 64 (hWotsA ans / 2 ^ 64 % 2 ^ 64) ∧
      t.getReg .x15 = BitVec.ofNat 64 (hWotsA ans / 2 ^ 128) ∧
      t.getReg .x17 = SEL_BASE + BitVec.ofNat 64 (10704 + 128 * drG l) ∧
      t.getReg .x28 = BitVec.ofNat 64 (N_HTX l * 2 ^ 24 % 2 ^ 64) ∧
      t.getReg .x29 = BitVec.ofNat 64 (N_HTX l * 2 ^ 24 / 2 ^ 64 % 2 ^ 64) ∧
      t.getReg .x30 = BitVec.ofNat 64 (N_HTX l * 2 ^ 24 / 2 ^ 128) ∧
      t.getReg .x31 = BitVec.ofNat 64 25 ∧
      RegsPreserved [.x5, .x6, .x12, .x13, .x14, .x15, .x17, .x28, .x29, .x30, .x31] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨_, c7, c8, c9, _, _, _, _, _⟩ := drConst_vals l hl
  have ht0 := dr_t0 l hl
  have hobl : drSymSetup.res.obligs s := by
    simp only [Result.obligs, drSymSetup.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h10, ht0,
      dr_caddr l 9 16157320 rfl, dr_caddr l 8 16157312 rfl, dr_caddr l 7 16157304 rfl]
    have hg := drG_le l
    refine ⟨?_, ?_, ?_⟩ <;> apply accessValid_of_nat <;> rw [sel_addr_toNat _ (by omega)] <;>
      (unfold SEL_LO; try unfold MEMORY_BYTES) <;> omega
  have hst := symRun_reloc drSymSetup drIndepSetup (CodeAt.sub hcode 0 15 (by decide)) s
    (by rw [hpc, show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero]) hobl
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved (by rfl) s _,
    SymState.memEq_of_nil (by rfl) s _⟩
  · simp only [SymState.toState_pc, drSymSetup.res, E.eval]; exact drPcRel (by decide)
  · simp only [SymState.toState_getReg, drSymSetup.res, RegFile.get, E.eval] <;> rfl
  · simp only [SymState.toState_getReg, drSymSetup.res, RegFile.get, E.eval]
    rw [show (4608#64 : Word) = ADDR_HOUT from rfl, hm0, dr_A_lo]
  · simp only [SymState.toState_getReg, drSymSetup.res, RegFile.get, E.eval]
    rw [show (4616#64 : Word) = ADDR_HOUT + 8#64 by decide, hm8, dr_A_mid]
  · simp only [SymState.toState_getReg, drSymSetup.res, RegFile.get, E.eval, UnOp.eval, LoadKind.fromWord]
    rw [show (4624#64 : Word) = ADDR_HOUT + 16#64 by decide, hm16, dr_A_hi]
  · simp only [SymState.toState_getReg, drSymSetup.res, RegFile.get, E.eval, BinOp.eval, h10, ht0]
    rw [show (16157248#64 : Word) = BitVec.ofNat 64 16157248 from rfl, bv_ofNat_add,
      show SEL_BASE = BitVec.ofNat 64 16146544 from rfl, bv_ofNat_add,
      show 128 * drG l + 16157248 = 16146544 + (10704 + 128 * drG l) by omega]
  · simp only [SymState.toState_getReg, drSymSetup.res, RegFile.get, E.eval, BinOp.eval, h10, ht0,
      dr_caddr l 7 16157304 rfl]
    rw [drConst_dword hsel _ (by have := drG_le l; omega), c7]
  · simp only [SymState.toState_getReg, drSymSetup.res, RegFile.get, E.eval, BinOp.eval, h10, ht0,
      dr_caddr l 8 16157312 rfl]
    rw [drConst_dword hsel _ (by have := drG_le l; omega), c8]
  · simp only [SymState.toState_getReg, drSymSetup.res, RegFile.get, E.eval, BinOp.eval, h10, ht0,
      dr_caddr l 9 16157320 rfl]
    rw [drConst_dword hsel _ (by have := drG_le l; omega), c9]
  · simp only [SymState.toState_getReg, drSymSetup.res, RegFile.get, E.eval] <;> rfl

/-! ### Accept test (words 40..41), reject / accept exits -/

theorem dr_acc0 {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (l : Nat) (hl : l < 4) (q : Nat)
    (hq : q < 2 ^ 64) (s : MachineState) (hpc : s.pc = fb + BitVec.ofNat 64 (4 * 40)) (hsel : SelTableAt s)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 q)
    (h17 : s.getReg .x17 = SEL_BASE + BitVec.ofNat 64 (10704 + 128 * drG l)) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = fb + BitVec.ofNat 64 (4 * (if q < htCarryT l * 489 then 42 else 94)) ∧
      RegsPreserved [.x5] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨c4, _, _, _, _, _, _, _, _⟩ := drConst_vals l hl
  have hT : htCarryT l * 489 < 2 ^ 64 := by
    unfold htCarryT htCarryT0 htCarryT1; interval_cases l <;> norm_num
  have hobl : drSymAcc0.res.obligs s := by
    simp only [Result.obligs, drSymAcc0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h17]
    exact dr_cst_valid l 4 32 (by omega) rfl
  have hst := symRun_reloc drSymAcc0 drIndepAcc0 (CodeAt.sub hcode 40 2 (by decide)) s hpc hobl
  refine ⟨_, hst, ?_, SymState.regsPreserved (by rfl) s _, SymState.memEq_of_nil (by rfl) s _⟩
  simp only [SymState.toState_pc, drSymAcc0.res, E.eval, CmpOp.eval, BinOp.eval, h12, h17]
  rw [dr_cst hsel l 4 32 (by omega) rfl, c4, bv_ult_ofNat' hq hT]
  by_cases hlt : q < htCarryT l * 489
  · rw [if_neg (by simpa using hlt), if_pos hlt]; exact drPcRel (by decide)
  · rw [if_pos (by simpa using hlt), if_neg hlt]; exact drPcRel (by decide)

theorem dr_exit {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (i : Nat) (v : Word) {X : Result}
    (hrun : symRun {} (drb i 1) 0x1000#64 2 = some X) (hind : allPcIndep (drb i 1) = true)
    (hi : i + 2 ≤ 96) (hret : drW[i + 1]? = some 0x00008067#32)
    (hreg : ∀ s : MachineState, (X.st.toState s (X.pc.eval s + (fb + BitVec.ofNat 64 (4 * i) - 0x1000#64))).getReg .x10 = v)
    (hpres : regFilePreserved [.x10] X.st.regs = true) (hmem : X.st.mem = []) (hobl : X.st.obl = [])
    (hsteps : X.steps = 1) (hcyc : X.cycles = 1) (hpcX : X.pc = E.c 4100#64)
    (s : MachineState) (hpc : s.pc = fb + BitVec.ofNat 64 (4 * i)) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = v ∧
      RegsPreserved [.x10] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hst := Steps.of_eq (symRun_reloc hrun hind (CodeAt.sub hcode i 1 (by rw [show drW.length = 96 from rfl]; omega)) s hpc
    (by simp [Result.obligs, hobl, Oblig.all])) hsteps hcyc
  set u := X.st.toState s (X.pc.eval s + (fb + BitVec.ofNat 64 (4 * i) - 0x1000#64)) with hu
  have hpcu : u.pc = fb + BitVec.ofNat 64 (4 * (i + 1)) := by
    rw [hu, SymState.toState_pc, hpcX]
    simp only [E.eval]
    have e : (4100#64 : Word) + BitVec.ofNat 64 (4 * i) = 0x1000#64 + BitVec.ofNat 64 (4 * (i + 1)) := by
      rw [show (4100#64 : Word) = BitVec.ofNat 64 4100 from rfl, show (0x1000#64 : Word) = BitVec.ofNat 64 4096 from rfl,
        bv_ofNat_add, bv_ofNat_add, show 4100 + 4 * i = 4096 + 4 * (i + 1) by ring]
    exact drPcRel e
  have hR : RegsPreserved [.x10] s u := SymState.regsPreserved hpres s _
  have hret' := Steps.of_ret hcode (i + 1) hret u hpcu
  refine ⟨_, Steps.of_eq (hst.trans hret') rfl rfl, ?_, ?_, ?_, ?_⟩
  · show u.getReg .x1 &&& ~~~1#64 = _
    rw [hR .x1 (by decide)]
  · rw [MachineState.getReg_setPC]; exact hreg s
  · intro r hr; rw [MachineState.getReg_setPC]; exact hR r hr
  · intro a; rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil hmem s _ a

/-! ### Accept setup (words 42..54) -/

theorem dr_divu_ofNat (n d : Nat) (hn : n < 2 ^ 64) (hd0 : 0 < d) (hd : d < 2 ^ 64) :
    rv64_divu (BitVec.ofNat 64 n) (BitVec.ofNat 64 d) = BitVec.ofNat 64 (n / d) := by
  unfold rv64_divu
  have hne : (BitVec.ofNat 64 d == 0#64) = false := by
    rw [beq_eq_false_iff_ne]
    intro h
    have h1 := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_of_lt hd] at h1
    simp at h1; omega
  rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bv_ofNat_toNat_of_lt hn, bv_ofNat_toNat_of_lt hd,
      bv_ofNat_toNat_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

theorem dr_acc {image : Image} {fb : Word} (hcode : CodeAt image fb drW) (l : Nat) (hl : l < 4) (q : Nat)
    (hq : q < 2 ^ 64) (s : MachineState) (hpc : s.pc = fb + BitVec.ofNat 64 (4 * 42)) (hsel : SelTableAt s)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 q)
    (h17 : s.getReg .x17 = SEL_BASE + BitVec.ofNat 64 (10704 + 128 * drG l)) :
    ∃ t, Steps image s 13 16 t ∧ t.pc = fb + BitVec.ofNat 64 (4 * 55) ∧
      t.getReg .x10 = BitVec.ofNat 64 (drStride l) ∧ t.getReg .x11 = BitVec.ofNat 64 0 ∧
      t.getReg .x12 = BitVec.ofNat 64 (q / 489) ∧ t.getReg .x15 = BitVec.ofNat 64 (htV l) ∧
      t.getReg .x16 = BitVec.ofNat 64 1 ∧
      t.getReg .x17 = SEL_BASE + BitVec.ofNat 64 (drCntOff l + drStride l * (htL l - 1)) ∧
      t.getReg .x29 = BitVec.ofNat 64 (htW l - 2) ∧ t.getReg .x30 = BitVec.ofNat 64 (htL l) ∧
      t.getReg .x31 = ADDR_DIGITS + BitVec.ofNat 64 0 ∧
      RegsPreserved [.x5, .x10, .x11, .x12, .x15, .x16, .x17, .x29, .x30, .x31] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  obtain ⟨_, _, _, _, c12, c13, c14, c15a, c15b⟩ := drConst_vals l hl
  have hobl : drSymAcc.res.obligs s := by
    simp only [Result.obligs, drSymAcc.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, h17]
    exact ⟨dr_cst_valid l 12 96 (by omega) rfl, dr_cst_valid l 15 120 (by omega) rfl,
      dr_cst_valid l 14 112 (by omega) rfl, dr_cst_valid l 13 104 (by omega) rfl⟩
  have hst := symRun_reloc drSymAcc drIndepAcc (CodeAt.sub hcode 42 13 (by decide)) s hpc hobl
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved (by rfl) s _,
    SymState.memEq_of_nil (by rfl) s _⟩
  · simp only [SymState.toState_pc, drSymAcc.res, E.eval]; exact drPcRel (by decide)
  · simp only [SymState.toState_getReg, drSymAcc.res, RegFile.get, E.eval, BinOp.eval, h17]
    rw [dr_cst hsel l 13 104 (by omega) rfl, c13]
  · simp only [SymState.toState_getReg, drSymAcc.res, RegFile.get, E.eval] <;> rfl
  · simp only [SymState.toState_getReg, drSymAcc.res, RegFile.get, E.eval, BinOp.eval, h12]
    exact dr_divu_ofNat q 489 hq (by norm_num) (by norm_num)
  · simp only [SymState.toState_getReg, drSymAcc.res, RegFile.get, E.eval, BinOp.eval, h17]
    rw [dr_cst hsel l 14 112 (by omega) rfl, c14]
  · simp only [SymState.toState_getReg, drSymAcc.res, RegFile.get, E.eval] <;> rfl
  · simp only [SymState.toState_getReg, drSymAcc.res, RegFile.get, E.eval, BinOp.eval, h17]
    rw [dr_cst hsel l 12 96 (by omega) rfl, c12]
  · simp only [SymState.toState_getReg, drSymAcc.res, RegFile.get, E.eval, BinOp.eval, h17]
    rw [dr_cst hsel l 15 120 (by omega) rfl, c15a]
  · simp only [SymState.toState_getReg, drSymAcc.res, RegFile.get, E.eval, BinOp.eval, h17]
    rw [dr_cst hsel l 15 120 (by omega) rfl, c15b]
  · simp only [SymState.toState_getReg, drSymAcc.res, RegFile.get, E.eval] <;> rfl

/-! ### Entry and assembly -/

theorem dr_steps_of_j0 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]; rfl
  exact Steps.step hf hs (Steps.refl _)

theorem dr_N_ge (l : Nat) : 2 ^ 72 ≤ N_HTX l := by
  unfold N_HTX N_HTX_0 N_HTX_2 N_HTX_3; split_ifs <;> norm_num

theorem dr_bound (l : Nat) (hl : l < 4) : 30 * htL l + 16 * htV l + 661 ≤ drMaxCycles l := by
  interval_cases l <;> decide

theorem dr_htL_pos (l : Nat) : 1 ≤ htL l := by unfold htL; split <;> omega

theorem dr_accept_iff (l : Nat) (ans : BitVec 256) :
    hWotsA ans / N_HTX l < htCarryT l * 489 ↔ hWotsA ans < htCarryT l * drM l := by
  rw [Nat.div_lt_iff_lt_mul (dr_N_pos l), drM, WOTS_HIT_K, Nat.mul_assoc]

/-- **`decode_wots` spec (direct-rank)**: for layer `l < 4`, with the data blob intact (`SelTableAt`) and the
    `H_wots` answer `ans` at `HOUT`, returns `a0 = 1`, `a1 = step1Idx l v`, `a2 = carry`, and the `htL l` digits of
    `v` at `DIGITS` iff `decodeHWotsCarry l ans = some (v, carry)`, else `a0 = 0`; `≤ drMaxCycles l` steps/cycles. -/
theorem decodeWots_spec {image : Image} {base : Word}
    (hcode : DrCodeAt image base)
    (l : Nat) (hl : l < 4) (ans : BitVec 256) (s : MachineState) (hpc : s.pc = base)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (htab : TablesAndCtrs.HtParamsTableAt s) (hsel : SelTableAt s)
    (hm0 : s.getMem ADDR_HOUT = ans.extractLsb' 0 64)
    (hm8 : s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64)
    (hm16 : s.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64) :
    ∃ (t : MachineState) (n c : Nat), Steps image s n c t ∧ n ≤ drMaxCycles l ∧ c ≤ drMaxCycles l ∧
      DwPost l ans s t := by
  obtain ⟨w, off, hc1, hdec, hc2⟩ := hcode
  rw [drFullCode_eq] at hc2
  -- entry `jal zero, dr_full`
  have hf : fetch image s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hc1 0 w rfl s (by rw [hpc, show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl, BitVec.add_zero]),
      hdec]
  have hs0 := dr_steps_of_j0 hf
  set s0 := s.setPC (s.pc + signExtend21 off) with hs0def
  have hpc0 : s0.pc = base + signExtend21 off := by rw [hs0def, hpc]; rfl
  have r0 : ∀ r, s0.getReg r = s.getReg r := fun r => MachineState.getReg_setPC
  have m0 : ∀ a, s0.getMem a = s.getMem a := fun a => MachineState.getMem_setPC
  -- words 0..14
  obtain ⟨s1, hst1, hpc1, h1_12, h1_13, h1_14, h1_15, h1_17, h1_28, h1_29, h1_30, h1_31, hP1, hM1⟩ :=
    dr_setup hc2 l hl ans s0 hpc0 ((r0 _).trans ha0) (hsel.of_getMem_eq fun a _ => m0 a)
      ((m0 _).trans hm0) ((m0 _).trans hm8) ((m0 _).trans hm16)
  -- words 15..39: `A div N`, `A mod N`
  have hAlt := dr_hWotsA_lt ans
  have hNpos := dr_N_pos l
  have hNlt := dr_N_lt l
  have hNbig := dr_N_big l
  have hNge := dr_N_ge l
  obtain ⟨s2, n2, hst2, hn2, hpc2, h2_12, h2_13, h2_14, hP2, hM2⟩ :=
    dr_div_loop hc2 (N_HTX l) (hWotsA ans) hNpos hNlt 25 s1 0 (hWotsA ans % 2 ^ 64) (hWotsA ans / 2 ^ 64 % 2 ^ 64)
      (hWotsA ans / 2 ^ 128) (N_HTX l * 2 ^ 24 % 2 ^ 64) (N_HTX l * 2 ^ 24 / 2 ^ 64 % 2 ^ 64)
      (N_HTX l * 2 ^ 24 / 2 ^ 128) (by norm_num) le_rfl hpc1 h1_12 h1_13 h1_14 h1_15 h1_28 h1_29 h1_30 h1_31
      (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) (by omega) (Nat.mod_lt _ (by norm_num))
      (Nat.mod_lt _ (by norm_num)) (dr_N24_hi l) (by rw [show 25 - 1 = 24 from rfl]; omega) (by omega) (by omega)
      (by norm_num)
  have hq64 : hWotsA ans / N_HTX l < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul hNpos]
    have : 2 ^ 64 * 2 ^ 72 ≤ 2 ^ 64 * N_HTX l := Nat.mul_le_mul_left _ hNge
    omega
  have k2 : ∀ r, r ∉ ([.x5, .x6, .x7, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31] : List Reg) →
      s2.getReg r = s.getReg r := fun r hr => by
    rw [hP2 r (dr_not_mem_of_sub hr (by decide)), hP1 r (dr_not_mem_of_sub hr (by decide)), r0]
  have mm2 : ∀ a, s2.getMem a = s.getMem a := fun a => by rw [hM2, hM1, m0]
  have hsel2 : SelTableAt s2 := hsel.of_getMem_eq fun a _ => mm2 a
  have h2_17 : s2.getReg .x17 = SEL_BASE + BitVec.ofNat 64 (10704 + 128 * drG l) := (hP2 .x17 (by decide)).trans h1_17
  -- words 40..41: accept test
  obtain ⟨s3, hst3, hpc3, hP3, hM3⟩ := dr_acc0 hc2 l hl _ hq64 s2 hpc2 hsel2 h2_12 h2_17
  have hsel3 : SelTableAt s3 := hsel2.of_getMem_eq fun a _ => hM3 a
  have hb := dr_bound l hl
  by_cases hacc : hWotsA ans / N_HTX l < htCarryT l * 489
  · rw [if_pos hacc] at hpc3
    have hlt : hWotsA ans < htCarryT l * drM l := (dr_accept_iff l ans).mp hacc
    -- words 42..54
    obtain ⟨s4, hst4, hpc4, h4_10, h4_11, h4_12, h4_15, h4_16, h4_17, h4_29, h4_30, h4_31, hP4, hM4⟩ :=
      dr_acc hc2 l hl _ hq64 s3 hpc3 hsel3 ((hP3 .x12 (by decide)).trans h2_12) ((hP3 .x17 (by decide)).trans h2_17)
    have hsel4 : SelTableAt s4 := hsel3.of_getMem_eq fun a _ => hM4 a
    have hrank : hWotsA ans % N_HTX l < 2 ^ 128 := lt_trans (Nat.mod_lt _ hNpos) hNlt
    -- words 55..91: the unrank
    obtain ⟨s5, m5, hst5, hm5, hpc5, h5_11, h5_by, _, hP5, hM5⟩ :=
      dr_pos_loop hc2 l hl (htL l) s4 (htV l) 1 (hWotsA ans % N_HTX l) 0 0 (by omega) (dr_htL_pos l) le_rfl le_rfl
        hrank hpc4 h4_10 h4_11 ((hP4 .x13 (by decide)).trans ((hP3 .x13 (by decide)).trans h2_13))
        ((hP4 .x14 (by decide)).trans ((hP3 .x14 (by decide)).trans h2_14)) h4_15 h4_16 h4_17 h4_29 h4_30 h4_31 hsel4
    -- words 92..93: `a0 = 1`, `ret`
    obtain ⟨s6, hst6, hpc6, h6_10, hP6, hM6⟩ :=
      dr_exit hc2 92 1#64 drSymFin drIndepFin (by norm_num) rfl
        (fun u => by simp [SymState.toState_getReg, drSymFin.res, RegFile.get, E.eval]) (by rfl) rfl rfl rfl rfl rfl
        s5 hpc5
    have hx1 : s5.getReg .x1 = s.getReg .x1 := by
      rw [hP5 .x1 (by decide), hP4 .x1 (by decide), hP3 .x1 (by decide), k2 .x1 (by decide)]
    refine ⟨s6, 1 + 15 + n2 + 2 + 13 + m5 + 2, 1 + 15 + n2 + 2 + 16 + m5 + 2,
      Steps.of_eq (hs0.trans (hst1.trans (hst2.trans (hst3.trans (hst4.trans (hst5.trans hst6))))))
        (by omega) (by omega), by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpc6, hx1]
    · intro v c hd
      unfold decodeHWotsCarry at hd
      rw [if_pos hlt] at hd
      injection hd with hd; injection hd with hv hc; subst hv; subst hc
      refine ⟨h6_10, ?_, ?_, ?_⟩
      · rw [hP6 .x11 (by decide), h5_11, step1Idx_unrankWotsX]
      · rw [hP6 .x12 (by decide), hP5 .x12 (by decide), h4_12, Nat.div_div_eq_div_mul, drM, WOTS_HIT_K,
          Nat.mul_comm (N_HTX l) 489]
      · intro i hi
        rw [dr_getByte_eq hM6, wotsNat_unrankWotsX l _ i hi, ← h5_by i (by omega), Nat.zero_add]
    · intro hd
      unfold decodeHWotsCarry at hd
      rw [if_pos hlt] at hd
      cases hd
    · intro r hr
      rw [hP6 r (dr_not_mem_of_sub hr (by decide)), hP5 r (dr_not_mem_of_sub hr (by decide)),
        hP4 r (dr_not_mem_of_sub hr (by decide)), hP3 r (dr_not_mem_of_sub hr (by decide)),
        k2 r (dr_not_mem_of_sub hr (by decide))]
    · intro a ha
      rw [hM6, hM5 a ha, hM4, hM3, mm2]
  · rw [if_neg hacc] at hpc3
    have hnlt : ¬ hWotsA ans < htCarryT l * drM l := fun h => hacc ((dr_accept_iff l ans).mpr h)
    -- words 94..95: `a0 = 0`, `ret`
    obtain ⟨s4, hst4, hpc4, h4_10, hP4, hM4⟩ :=
      dr_exit hc2 94 0#64 drSymRej drIndepRej (by norm_num) rfl
        (fun u => by simp [SymState.toState_getReg, drSymRej.res, RegFile.get, E.eval]) (by rfl) rfl rfl rfl rfl rfl
        s3 hpc3
    have hx1 : s3.getReg .x1 = s.getReg .x1 := by rw [hP3 .x1 (by decide), k2 .x1 (by decide)]
    refine ⟨s4, 1 + 15 + n2 + 2 + 2, 1 + 15 + n2 + 2 + 2,
      Steps.of_eq (hs0.trans (hst1.trans (hst2.trans (hst3.trans hst4)))) (by omega) (by omega),
      by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpc4, hx1]
    · intro v c hd
      unfold decodeHWotsCarry at hd
      rw [if_neg hnlt] at hd
      cases hd
    · intro _; exact h4_10
    · intro r hr
      rw [hP4 r (dr_not_mem_of_sub hr (by decide)), hP3 r (dr_not_mem_of_sub hr (by decide)),
        k2 r (dr_not_mem_of_sub hr (by decide))]
    · intro a _
      rw [hM4, hM3, mm2]

end ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
