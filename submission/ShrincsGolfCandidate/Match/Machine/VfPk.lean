import ShrincsGolfCandidate.Match.Machine.PkCalls
import ShrincsGolfCandidate.Match.Machine.SmAll
import ShrincsGolfCandidate.Match.Machine.HtVerChains

/-! # Compact Verify `CODE_pk_chainV` and `CODE_vf_join_top` (`VfPk.lean`) -/

namespace ShrincsGolfCandidate.S2769.Machine.Pk
open ShrincsGolf RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs ShrincsGolfCandidate.S2795.Machine.RepSpecs
open ShrincsGolfCandidate.S2769.Machine.HtVer (simPre simPure costMono costAdd costSteps)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

theorem end_carry_r (a b k r : Word) (n : Nat)
    (hs : a.toNat + 2^64*b.toNat + 2^128*k.toNat = n) (hn : n < 10 * 2^128) (hr : r.toNat < 5) :
    let kr := k + r
    let l := a + kr + carry b (carry a kr)
    let h := b + carry a kr
    let t := n % 2^128 + n / 2^128 + r.toNat
    l.toNat + 2^64*h.toNat = t % 2^128 + t / 2^128 := by
  intro kr l h t
  have hkr : kr.toNat = k.toNat + r.toNat := by
    dsimp [kr]; omega
  have A := carry_eq a kr
  have B := carry_eq b (carry a kr)
  have := a.isLt; have := b.isLt; have hL := (a + kr).isLt; have hH := (b + carry a kr).isLt
  have h1 : t = a.toNat + 2^64*b.toNat + kr.toNat := by
    dsimp [t]; have eq : n / 2^128 = k.toNat := by omega
    omega
  have h2 : t / 2^128 = (carry b (carry a kr)).toNat := by omega
  dsimp only [l, h]
  rw [BitVec.toNat_add (a + kr), Nat.mod_eq_of_lt (by omega)]
  omega

theorem canonical_r (a b : Word) (p : Node × Node) (z : BitVec 256)
    (hs : let n := 5 * (z.toNat % 2^128 + z.toNat / 2^128)
          let t := n % 2^128 + n / 2^128 + pkSumOf p.1 p.2
          a.toNat + 2^64*b.toNat = t % 2^128 + t / 2^128) :
    if (a &&& b) + 1#64 = 0#64 then (pkRootOf p z).toNat = 0
    else a.toNat + 2^64*b.toNat = (pkRootOf p z).toNat := by
  have hp : (pkRootOf p z).toNat = pkSumOf p.1 p.2 + rootFold z.toNat := by
    rw [rootFold_eq _ z.isLt, pkRootOf, pkPack_toNat,
      Nat.mod_eq_of_lt (pkSumOf_lt ..), Nat.mod_eq_of_lt (pkHashOf_lt _)]
    rfl
  have hr : pkSumOf p.1 p.2 < 5 := pkSumOf_lt ..
  have hz := z.isLt
  set n := 5 * (z.toNat % 2^128 + z.toNat / 2^128)
  set t0 := n % 2^128 + n / 2^128
  have hrf_def : rootFold z.toNat = if t0 < 2^128 - 1 then t0 else t0 - (2^128 - 1) := rfl
  have h5rf : 5 ∣ rootFold z.toNat := ⟨z.toNat % PK_MOD, rootFold_eq z.toNat hz⟩
  obtain ⟨q, hq⟩ := h5rf
  have ht0_lt : t0 < 2 * (2^128 - 1) := by dsimp [t0, n]; omega
  dsimp only at hs
  change a.toNat + 2^64 * b.toNat = (t0 + pkSumOf p.1 p.2) % 2^128 + (t0 + pkSumOf p.1 p.2) / 2^128 at hs
  split_ifs with hmax
  · rw [test_max] at hmax
    by_cases hlt : t0 < 2^128 - 1
    · rw [if_pos hlt] at hrf_def; omega
    · rw [if_neg hlt] at hrf_def
      by_cases heq : t0 = 2^128 - 1
      · by_cases hr0 : pkSumOf p.1 p.2 = 0
        · rw [hp, hrf_def]; omega
        · omega
      · omega
  · rw [test_max] at hmax
    by_cases hlt : t0 < 2^128 - 1
    · rw [if_pos hlt] at hrf_def; rw [hp, hrf_def]; omega
    · rw [if_neg hlt] at hrf_def
      by_cases heq : t0 = 2^128 - 1
      · by_cases hr0 : pkSumOf p.1 p.2 = 0
        · omega
        · rw [hp, hrf_def]; omega
      · rw [hp, hrf_def]; omega

theorem words_of_toNat_eq (a b : Word) (pk : PublicKey)
    (h : a.toNat + 2^64 * b.toNat = pk.toNat) :
    a = pk.extractLsb' 0 64 ∧ b = pk.extractLsb' 64 64 := by
  have := a.isLt; have := b.isLt; have := pk.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow] <;> omega

/-! ### Compact Verify `CODE_pk_chainV` (42 words at `VF_PC_pk_chainV`) -/

abbrev pcvV (i : Nat) : Word := VF_PC_pk_chainV + BitVec.ofNat 64 (4 * i)
def ppartV (i n : Nat) := (CODE_pk_chainV.drop i).take n

theorem vstep {r : Result} {i n : Nat} (hr : symRun { noAlias := true } (ppartV i n) (pcvV i) 60 = some r)
    (h : i + n ≤ 42) (s : MachineState) (hpc : s.pc = pcvV i) (ho : r.obligs s) :
    Steps verifyImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub codeAt_VF_pk_chainV i n (by show i + n ≤ CODE_pk_chainV.length; rw [show CODE_pk_chainV.length = 42 by decide]; omega)) s hpc ho

shrincs_block pvInit      := symRun { noAlias := true } (ppartV 0 16)  (pcvV 0)  60
shrincs_block pvMid       := symRun { noAlias := true } (ppartV 16 3)  (pcvV 16) 60
shrincs_block pvLoad      := symRun { noAlias := true } (ppartV 19 6)  (pcvV 19) 60
shrincs_block pvMulInit   := symRun { noAlias := true } (ppartV 25 4)  (pcvV 25) 60
shrincs_block pvMulCall   := symRun { noAlias := true } (ppartV 29 1)  (pcvV 29) 60
shrincs_block pvMulDec    := symRun { noAlias := true } (ppartV 30 2)  (pcvV 30) 60
shrincs_block pvCarryPre  := symRun { noAlias := true } (ppartV 32 4)  (pcvV 32) 60
shrincs_block pvCarryPost := symRun { noAlias := true } (ppartV 36 1)  (pcvV 36) 60
shrincs_block pvChk       := symRun { noAlias := true } (ppartV 37 3)  (pcvV 37) 60
shrincs_block pvZero      := symRun { noAlias := true } (ppartV 40 2)  (pcvV 40) 60

private def triple10 (s : MachineState) : Nat :=
  (s.getReg .x10).toNat + 2^64 * (s.getReg .x11).toNat + 2^128 * (s.getReg .x12).toNat

private theorem triple10_eq_val (s : MachineState) : triple10 s = SM.val (FtsVerP.abc s) := rfl

private theorem fold_run_V (s : MachineState) (p : Node × Node) (z : BitVec 256)
    (hp : s.pc = pcvV 19) (h12 : s.getReg .x12 = ADDR_HOUT)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2))
    (ho : HoutAt s z) :
    ∃ t n, n ≤ 90 ∧ Steps verifyImage s n n t ∧ t.pc = VF_PC_vf_end ∧
      t.getReg .x10 = (pkRootOf p z).extractLsb' 0 64 ∧
      t.getReg .x11 = (pkRootOf p z).extractLsb' 64 64 ∧
      RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have st0 := vstep pvLoad (by decide) s hp (by
    simp only [Result.obligs, pvLoad.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h12]; decide)
  set u0 := pvLoad.res.toState s with hu0
  have r0 : RegsPreserved [.x10, .x11, .x12, .x13, .x14, .x28] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have u0_28 : u0.getReg .x28 = pcvV 25 := rfl
  obtain ⟨u, st1, pu, ru1, mu1, hu_abc⟩ := FtsVerP.add2RunV (s := u0) rfl
  rw [u0_28] at pu
  have pu' : u.pc = pcvV 25 := pu.trans (by decide)
  have ru : RegsPreserved allClob s u := (r0.mono (by decide)).trans (ru1.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have mu : ∀ a, u.getMem a = s.getMem a := fun a => (mu1 a).trans (m0 a)
  have hu : triple10 u = z.toNat % 2^128 + z.toNat / 2^128 := by
    have e0 : s.getMem ADDR_HOUT = z.extractLsb' 0 64 := ho 0 (by decide)
    have e1 : s.getMem (ADDR_HOUT + 8#64) = z.extractLsb' 64 64 := ho 1 (by decide)
    have e2 : s.getMem (ADDR_HOUT + 16#64) = z.extractLsb' 128 64 := ho 2 (by decide)
    have e3 : s.getMem (ADDR_HOUT + 24#64) = z.extractLsb' 192 64 := ho 3 (by decide)
    have h10 : u.getReg .x10 = (SM.plus (FtsVerP.abc u0) ⟨u0.getReg .x13, u0.getReg .x14, 0#64⟩).l := congrArg SM.Trio.l hu_abc
    have h11 : u.getReg .x11 = (SM.plus (FtsVerP.abc u0) ⟨u0.getReg .x13, u0.getReg .x14, 0#64⟩).m := congrArg SM.Trio.m hu_abc
    have h12' : u.getReg .x12 = (SM.plus (FtsVerP.abc u0) ⟨u0.getReg .x13, u0.getReg .x14, 0#64⟩).h := congrArg SM.Trio.h hu_abc
    unfold triple10
    rw [h10, h11, h12']
    have hcc : ∀ x y, SM.carry x y = carry x y := fun x y => by
      unfold SM.carry carry; by_cases h : ((x + y).ult y = true) <;> simp [h]
    simp only [SM.plus, hcc, FtsVerP.abc, hu0, Result.toState_getReg, pvLoad.res,
      RegFile.get, E.eval, BinOp.eval, h12, BitVec.add_zero, BitVec.zero_add, e0, e1, e2, e3]
    exact sum_halves z
  have hn := z.isLt
  have hU : triple10 u < 2 * 2^128 := by omega
  have stMI := vstep pvMulInit (by decide) u pu' (by simp [Result.obligs, pvMulInit.res, Oblig.all])
  set v0 := pvMulInit.res.toState u with hv0
  have rMI : RegsPreserved [.x7, .x13, .x14, .x15] u v0 := SymState.regsPreserved rfl u _
  have mMI : ∀ a, v0.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  have v0_abc : FtsVerP.abc v0 = FtsVerP.abc u := rfl
  have v0_xyz : FtsVerP.xyz v0 = FtsVerP.abc u := by
    simp [hv0, FtsVerP.xyz, FtsVerP.abc, Result.toState_getReg, pvMulInit.res, RegFile.get, E.eval, BinOp.eval]
  -- 4 calls to add3RunV (note: add3RunV preserves x7, x13, x14, x15, x20!)
  have stepAdd : ∀ k < 4, ∀ (a : MachineState), a.pc = pcvV 29 → a.getReg .x7 = BitVec.ofNat 64 (4 - k) →
      triple10 a = (k + 1) * triple10 u → FtsVerP.xyz a = FtsVerP.abc u →
      a.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) →
      ∃ b, Steps verifyImage a 13 13 b ∧ b.pc = (if k + 1 < 4 then pcvV 29 else pcvV 32) ∧
        b.getReg .x7 = BitVec.ofNat 64 (4 - (k + 1)) ∧ triple10 b = (k + 2) * triple10 u ∧
        FtsVerP.xyz b = FtsVerP.abc u ∧ b.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) ∧
        RegsPreserved allClob a b ∧ ∀ x, b.getMem x = a.getMem x := by
    intro k hk a apc a7 a10 axyz a20
    have s1 := vstep pvMulCall (by decide) a apc (by simp [Result.obligs, pvMulCall.res, Oblig.all])
    set a1 := pvMulCall.res.toState a with ha1
    have ra1 : RegsPreserved [.x28] a a1 := SymState.regsPreserved rfl a _
    have ma1 : ∀ x, a1.getMem x = a.getMem x := SymState.memEq_of_nil rfl a _
    have a1_28 : a1.getReg .x28 = pcvV 30 := rfl
    have s2 := FtsVerP.vblk 27 10 FtsVerP.vsAdd3 rfl (by decide) a1 rfl (by simp [Result.obligs, FtsVerP.vsAdd3.res, Oblig.all])
    set a2 := FtsVerP.vsAdd3.res.toState a1 with ha2
    have ra2 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] a1 a2 := SymState.regsPreserved rfl a1 _
    have ma2 : ∀ x, a2.getMem x = a1.getMem x := SymState.memEq_of_nil rfl a1 _
    have a2pc : a2.pc = pcvV 30 := by
      simp only [ha2, Result.toState_pc, FtsVerP.vsAdd3.res, E.eval, BinOp.eval, BitVec.add_zero, a1_28]; decide
    have a2_7 : a2.getReg .x7 = BitVec.ofNat 64 (4 - k) := (ra2 .x7 (by decide)).trans ((ra1 .x7 (by decide)).trans a7)
    have a2_abc : FtsVerP.abc a2 = SM.plus (FtsVerP.abc a) (FtsVerP.xyz a) := by
      simp only [ha2, FtsVerP.abc, FtsVerP.xyz, SM.plus, SM.carry, Result.toState_getReg, FtsVerP.vsAdd3.res,
        RegFile.get, E.eval, BinOp.eval, ra1 .x10 (by decide), ra1 .x11 (by decide), ra1 .x12 (by decide),
        ra1 .x13 (by decide), ra1 .x14 (by decide), ra1 .x15 (by decide)]
      rfl
    have s3 := vstep pvMulDec (by decide) a2 a2pc (by simp [Result.obligs, pvMulDec.res, Oblig.all])
    set b := pvMulDec.res.toState a2 with hb
    have rb : RegsPreserved [.x7] a2 b := SymState.regsPreserved rfl a2 _
    have mb : ∀ x, b.getMem x = a2.getMem x := SymState.memEq_of_nil rfl a2 _
    have rAll : RegsPreserved allClob a b :=
      ((ra1.mono (by decide)).trans (ra2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (rb.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hdec : BitVec.ofNat 64 (4 - k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (4 - (k + 1)) := by
      have := bv_add_neg_one (n := 4 - (k + 1)) (by omega)
      rwa [show 4 - (k + 1) + 1 = 4 - k by omega] at this
    refine ⟨b, Steps.of_eq ((s1.trans s2).trans s3) rfl rfl, ?_, ?_, ?_, ?_, ?_, rAll, fun x => (mb x).trans ((ma2 x).trans (ma1 x))⟩
    · simp only [hb, Result.toState_pc, pvMulDec.res, E.eval, BinOp.eval, CmpOp.eval, a2_7, hdec]
      interval_cases k <;> decide
    · simp only [hb, Result.toState_getReg, pvMulDec.res, RegFile.get, E.eval, BinOp.eval, a2_7, hdec]
    · have hba : FtsVerP.abc b = FtsVerP.abc a2 := by
        simp only [FtsVerP.abc, rb .x10 (by decide), rb .x11 (by decide), rb .x12 (by decide)]
      rw [triple10_eq_val, hba, a2_abc, SM.plus_val, ← triple10_eq_val, a10, axyz, ← triple10_eq_val]
      · ring
      · rw [← triple10_eq_val, a10, axyz, ← triple10_eq_val]
        have hle : (k + 1) * triple10 u ≤ 4 * (2 * 2^128) := Nat.mul_le_mul (by omega) hU.le
        omega
    · simp only [FtsVerP.xyz, rb .x13 (by decide), rb .x14 (by decide), rb .x15 (by decide),
        ra2 .x13 (by decide), ra2 .x14 (by decide), ra2 .x15 (by decide),
        ra1 .x13 (by decide), ra1 .x14 (by decide), ra1 .x15 (by decide)]; exact axyz
    · exact (rb .x20 (by decide)).trans ((ra2 .x20 (by decide)).trans ((ra1 .x20 (by decide)).trans a20))
  have v0_20 : v0.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) :=
    (rMI .x20 (by decide)).trans ((ru1 .x20 (by decide)).trans ((r0 .x20 (by decide)).trans h20))
  obtain ⟨v1, sv1, pv1, v1_7, v1_10, v1_xyz, v1_20, rv1, mv1⟩ :=
    stepAdd 0 (by decide) v0 rfl rfl (by simp [v0_abc, triple10_eq_val]) v0_xyz v0_20
  obtain ⟨v2, sv2, pv2, v2_7, v2_10, v2_xyz, v2_20, rv2, mv2⟩ :=
    stepAdd 1 (by decide) v1 pv1 v1_7 v1_10 v1_xyz v1_20
  obtain ⟨v3, sv3, pv3, v3_7, v3_10, v3_xyz, v3_20, rv3, mv3⟩ :=
    stepAdd 2 (by decide) v2 pv2 v2_7 v2_10 v2_xyz v2_20
  obtain ⟨v, sv4, pv, -, v_10, -, v_20, rv4, mv4⟩ :=
    stepAdd 3 (by decide) v3 pv3 v3_7 v3_10 v3_xyz v3_20
  have stMul : Steps verifyImage u 56 56 v := (((stMI.trans sv1).trans sv2).trans sv3).trans sv4
  have rv : RegsPreserved allClob s v :=
    ((((ru.trans (rMI.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans rv1 (fun _ h => h) (fun _ h => h)).trans
      rv2 (fun _ h => h) (fun _ h => h)).trans rv3 (fun _ h => h) (fun _ h => h)).trans rv4 (fun _ h => h) (fun _ h => h)
  have mv : ∀ a, v.getMem a = s.getMem a := fun a => (mv4 a).trans ((mv3 a).trans ((mv2 a).trans ((mv1 a).trans ((mMI a).trans (mu a)))))
  have hv : triple10 v = 5 * (z.toNat % 2^128 + z.toNat / 2^128) := by rw [v_10, hu]
  -- Carry-fold: [32..35] pvCarryPre -> add2RunV -> [36] pvCarryPost
  have stCP := vstep pvCarryPre (by decide) v pv (by simp [Result.obligs, pvCarryPre.res, Oblig.all])
  set w0 := pvCarryPre.res.toState v with hw0
  have rw0 : RegsPreserved [.x12, .x13, .x14, .x28] v w0 := SymState.regsPreserved rfl v _
  have mw0 : ∀ a, w0.getMem a = v.getMem a := SymState.memEq_of_nil rfl v _
  have w0_28 : w0.getReg .x28 = pcvV 36 := rfl
  obtain ⟨w1, stC2, pw1, rw1, mw1, hw1_abc⟩ := FtsVerP.add2RunV (s := w0) rfl
  rw [w0_28] at pw1
  have stC3 := vstep pvCarryPost (by decide) w1 (pw1.trans (by decide)) (by simp [Result.obligs, pvCarryPost.res, Oblig.all])
  set w := pvCarryPost.res.toState w1 with hw_eq
  have rw2 : RegsPreserved [.x10] w1 w := SymState.regsPreserved rfl w1 _
  have mw2 : ∀ a, w.getMem a = w1.getMem a := SymState.memEq_of_nil rfl w1 _
  have rw' : RegsPreserved allClob s w :=
    ((rv.trans (rw0.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (rw1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (rw2.mono (by decide)) (fun _ h => h) (fun _ h => h)
  have mw : ∀ a, w.getMem a = s.getMem a := fun a => (mw2 a).trans ((mw1 a).trans ((mw0 a).trans (mv a)))
  have sw : Steps verifyImage s 85 85 w := ((((st0.trans st1).trans stMul).trans stCP).trans stC2).trans stC3
  have hr_nat : (v.getReg .x20).toNat = pkSumOf p.1 p.2 := by
    rw [v_20]; exact bv_ofNat_toNat_of_lt ((pkSumOf_lt ..).trans (by decide))
  have hw := canonical_r (w.getReg .x10) (w.getReg .x11) p z (by
    have hec := end_carry_r (v.getReg .x10) (v.getReg .x11) (v.getReg .x12) (v.getReg .x20)
      (5 * (z.toNat % 2^128 + z.toNat / 2^128)) hv (by omega) (by rw [hr_nat]; exact pkSumOf_lt ..)
    rw [hr_nat] at hec
    have hcc : ∀ x y, SM.carry x y = carry x y := fun x y => by
      unfold SM.carry carry; by_cases h : ((x + y).ult y = true) <;> simp [h]
    have h10_w1 : w1.getReg .x10 = (SM.plus (FtsVerP.abc w0) ⟨w0.getReg .x13, w0.getReg .x14, 0#64⟩).l := congrArg SM.Trio.l hw1_abc
    have h11_w1 : w1.getReg .x11 = (SM.plus (FtsVerP.abc w0) ⟨w0.getReg .x13, w0.getReg .x14, 0#64⟩).m := congrArg SM.Trio.m hw1_abc
    have h12_w1 : w1.getReg .x12 = (SM.plus (FtsVerP.abc w0) ⟨w0.getReg .x13, w0.getReg .x14, 0#64⟩).h := congrArg SM.Trio.h hw1_abc
    have hcarry0 : ∀ b : Word, carry b 0#64 = 0#64 := fun b => by unfold carry; simp [BitVec.ult]
    have hw10 : w.getReg .x10 = v.getReg .x10 + (v.getReg .x12 + v.getReg .x20) + carry (v.getReg .x11) (carry (v.getReg .x10) (v.getReg .x12 + v.getReg .x20)) := by
      simp only [hw_eq, Result.toState_getReg, pvCarryPost.res, RegFile.get, E.eval, BinOp.eval, h10_w1, h12_w1,
        SM.plus, hcc, FtsVerP.abc, hw0, pvCarryPre.res, BitVec.add_zero, BitVec.zero_add, hcarry0]
    have hw11 : w.getReg .x11 = v.getReg .x11 + carry (v.getReg .x10) (v.getReg .x12 + v.getReg .x20) := by
      rw [rw2 .x11 (by decide), h11_w1]
      simp only [SM.plus, hcc, FtsVerP.abc, hw0, Result.toState_getReg, pvCarryPre.res, RegFile.get, E.eval, BinOp.eval, BitVec.add_zero]
    rw [hw10, hw11]; exact hec)
  have wx := vstep pvChk (by decide) w rfl (by simp [Result.obligs, pvChk.res, Oblig.all])
  set x := pvChk.res.toState w with hx
  have rx : RegsPreserved allClob s x := rw'.trans (SymState.regsPreserved (clob := allClob) rfl w _) (fun _ h => h) (fun _ h => h)
  have mx : ∀ a, x.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl w _ a).trans (mw a)
  have px : x.pc = if (w.getReg .x10 &&& w.getReg .x11) + 1#64 = 0#64 then pcvV 40 else VF_PC_vf_end := by
    simp only [hx, Result.toState_pc, pvChk.res, E.eval, BinOp.eval, CmpOp.eval, bne_iff_ne]
    split_ifs <;> first | exact rfl | contradiction
  split_ifs at px hw with he
  · have xy := vstep pvZero (by decide) x px (by simp [Result.obligs, pvZero.res, Oblig.all])
    have hpk0 : (0#64 : Word).toNat + 2^64 * (0#64 : Word).toNat = (pkRootOf p z).toNat := by simp [hw]
    obtain ⟨h0, h1⟩ := words_of_toNat_eq 0#64 0#64 (pkRootOf p z) hpk0
    exact ⟨_, 90, le_rfl, (sw.trans wx).trans xy, rfl, h0, h1,
      rx.trans (SymState.regsPreserved (clob := allClob) rfl x _) (fun _ h => h) (fun _ h => h),
      fun a => (SymState.memEq_of_nil rfl x _ a).trans (mx a)⟩
  · have x10 : x.getReg .x10 = w.getReg .x10 := rfl
    have x11 : x.getReg .x11 = w.getReg .x11 := rfl
    obtain ⟨h0, h1⟩ := words_of_toNat_eq (w.getReg .x10) (w.getReg .x11) (pkRootOf p z) hw
    exact ⟨x, 88, by decide, sw.trans wx, px, x10.trans h0, x11.trans h1, rx, mx⟩

def FrameV (s t : MachineState) : Prop := RegsPreserved allClob s t ∧ MemEqOutside vfHashBufRange s t
theorem FrameV.trans {s t u : MachineState} (h1 : FrameV s t) (h2 : FrameV t u) : FrameV s u :=
  ⟨h1.1.trans h2.1 (fun _ h => h) (fun _ h => h), h1.2.trans h2.2⟩

/-- Compact Verify `CODE_pk_chainV` (42w): falls directly into `VF_PC_vf_end`
    with `pk` directly in registers `x10` (lo) and `x11` (hi). -/
theorem runV (s : MachineState) (p : Node × Node) (a : BitVec 256)
    (hp : s.pc = VF_PC_pk_chainV) (hgp : s.getReg .x3 = 0x1000#64)
    (hz48 : s.getMem 0x1030#64 = 0#64) (hz56 : s.getMem 0x1038#64 = 0#64)
    (hm16 : s.getMem 0x1010#64 = nodeLo0 p.1)
    (hx13 : s.getReg .x13 = nodeLo1 p.1) (hx15 : s.getReg .x15 = nodeLo0 p.2) (hx16 : s.getReg .x16 = nodeLo1 p.2)
    (ha : nodeHiBit p.1 = 0) (hb : nodeHiBit p.2 = 0) (ho : HoutAt s a) :
    SimRun verifyImage s (repeats p a) 159 (fun t pk c =>
      t.pc = VF_PC_vf_end ∧ t.getReg .x10 = pk.extractLsb' 0 64 ∧ t.getReg .x11 = pk.extractLsb' 64 64 ∧
      FrameV s t ∧ Cost c 166 2) := by
  have st0 := vstep pvInit (by decide) s (hp.trans (BitVec.add_zero _).symm) (by
    simp only [Result.obligs, pvInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hgp]; decide)
  set u0 := pvInit.res.toState s with hu0
  have c0 : pvInit.res.steps = 16 ∧ pvInit.res.cycles = 25 := ⟨rfl, rfl⟩
  rw [c0.1, c0.2] at st0
  have r0 : RegsPreserved [.x1, .x6, .x13, .x14, .x15, .x16, .x20, .x21] s u0 := SymState.regsPreserved rfl s _
  have m0 : MemEqOutside [(0x1008, 0x1010)] s u0 := by
    apply SymState.memEqOutside s _
    intro kv hkv z hz
    have h0 := hz (0x1008, 0x1010) (by simp)
    simp only [pvInit.res, List.mem_singleton] at hkv; subst hkv
    intro e; rw [e] at h0; simp [Addr.eval, E.eval, hgp] at h0
  have f0 : FrameV s u0 := ⟨r0.mono (by decide), m0.mono fun z hz r hr => by simp at hr; subst hr; have := hz (0x1000, 0x1030) (by simp [vfHashBufRange]); omega⟩
  have u0_3 : u0.getReg .x3 = 0x1000#64 := (r0 .x3 (by decide)).trans hgp
  have u0_1 : u0.getReg .x1 = pcvV 16 := rfl
  have u0_6 : u0.getReg .x6 = header 0 := rfl
  have u0_20 : u0.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) := by
    simp only [hu0, Result.toState_getReg, pvInit.res, RegFile.get, E.eval, BinOp.eval,
      BitVec.reduceToNat, Nat.reduceMod, hgp, BitVec.reduceAdd, hm16, hx13, hx15, hx16]
    exact residue_sum _ _ ha hb
  have u0_m8 : u0.getMem 0x1008#64 = 0#64 := by
    simp [hu0, Result.toState_getMem, pvInit.res, memEval, Addr.eval, E.eval, hgp]
  have u0_z48 : u0.getMem 0x1030#64 = 0#64 := (m0 _ (by decide)).trans hz48
  have u0_z56 : u0.getMem 0x1038#64 = 0#64 := (m0 _ (by decide)).trans hz56
  have u0_ho : HoutAt u0 a := fun i hi4 => by
    rw [m0 _ (by intro r hr; simp at hr; subst hr; interval_cases i <;> decide)]; exact ho i hi4
  have u0_pc : u0.pc = VF_PC_hash_merge_m + 64#64 := rfl
  let ws0 : Nat → Word := fun w =>
    if w = 0 then header 0 else if w = 1 then 0#64
    else if w = 2 then a.extractLsb' 0 64 else if w = 3 then a.extractLsb' 64 64
    else if w = 4 then a.extractLsb' 128 64 else if w = 5 then a.extractLsb' 192 64 else 0#64
  have hq0 : mkQuery 1 le_rfl ws0 = wireHRep 3 0 0 8 0 a := rfl
  have hh0 := ShrincsGolfCandidate.S2769.Machine.hash64CopyZero_specV codeAt_VF_hash_merge_m
    (by simpa only [show VF_PC_hash_merge_m + 64#64 = VF_PC_hash64_copy_zero from rfl] using codeAt_VF_hash64_copy_zero)
    u0 u0_pc u0_3 u0_z48 u0_z56 ws0 u0_6 u0_m8 (fun j hj => by interval_cases j <;> exact u0_ho _ (by decide)) rfl rfl
  rw [hq0] at hh0
  unfold repeats
  refine (simPre st0 (SimRun.bind_flat hh0 (m₂ := 118)
    (Q := fun t pk c => t.pc = VF_PC_vf_end ∧ t.getReg .x10 = pk.extractLsb' 0 64 ∧ t.getReg .x11 = pk.extractLsb' 64 64 ∧
      FrameV u0 t ∧ Cost c 141 2) ?_) (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  · rintro u1 b c1 ⟨p1, -, -, u1_11, -, b0, b8, b16, b24, u1_m8, r1, m1, rfl⟩ _
    have st1 := vstep pvMid (by decide) u1 (p1.trans (by rw [u0_1]; decide)) (by
      simp only [Result.obligs, pvMid.res, Oblig.all])
    have c1m : pvMid.res.steps = 3 ∧ pvMid.res.cycles = 3 := ⟨rfl, rfl⟩
    rw [c1m.1, c1m.2] at st1
    set v1 := pvMid.res.toState u1 with hv1
    have r1m : RegsPreserved [.x1, .x6, .x7] u1 v1 := SymState.regsPreserved rfl u1 _
    have m1m : ∀ z, v1.getMem z = u1.getMem z := SymState.memEq_of_nil rfl u1 _
    have f1 : FrameV u0 v1 := ⟨(r1.mono (by decide)).trans (r1m.mono (by decide)) (fun _ h => h) (fun _ h => h),
      m1.trans (fun z _ => m1m z)⟩
    have v1_3 : v1.getReg .x3 = 0x1000#64 := (r1m .x3 (by decide)).trans ((r1 .x3 (by decide)).trans u0_3)
    have v1_1 : v1.getReg .x1 = pcvV 19 := rfl
    have v1_6 : v1.getReg .x6 = header 1 := by
      simp [hv1, Result.toState_getReg, pvMid.res, RegFile.get, E.eval, BinOp.eval,
        (r1 .x6 (by decide)).trans u0_6, u1_11]; rfl
    have v1_m8 : v1.getMem 0x1008#64 = 0#64 := (m1m _).trans u1_m8
    have v1_z48 : v1.getMem 0x1030#64 = 0#64 := (m1m _).trans ((m1 _ (by simp [vfHashBufRange])).trans u0_z48)
    have v1_z56 : v1.getMem 0x1038#64 = 0#64 := (m1m _).trans ((m1 _ (by simp [vfHashBufRange])).trans u0_z56)
    have v1_ho : HoutAt v1 b := fun i hi4 => by
      rw [m1m]
      interval_cases i
      · simpa [ADDR_HOUT] using b0
      · exact b8
      · exact b16
      · exact b24
    have v1_pc : v1.pc = VF_PC_hash_merge_m + 64#64 := rfl
    let ws1 : Nat → Word := fun w =>
      if w = 0 then header 1 else if w = 1 then 0#64
      else if w = 2 then b.extractLsb' 0 64 else if w = 3 then b.extractLsb' 64 64
      else if w = 4 then b.extractLsb' 128 64 else if w = 5 then b.extractLsb' 192 64 else 0#64
    have hq1 : mkQuery 1 le_rfl ws1 = wireHRep 3 0 0 8 1 b := rfl
    have hh1 := ShrincsGolfCandidate.S2769.Machine.hash64CopyZero_specV codeAt_VF_hash_merge_m
      (by simpa only [show VF_PC_hash_merge_m + 64#64 = VF_PC_hash64_copy_zero from rfl] using codeAt_VF_hash64_copy_zero)
      v1 v1_pc v1_3 v1_z48 v1_z56 ws1 v1_6 v1_m8 (fun j hj => by interval_cases j <;> exact v1_ho _ (by decide)) rfl rfl
    rw [hq1] at hh1
    refine (simPre st1 (SimRun.bind_flat hh1 (m₂ := 90)
      (Q := fun t pk c => t.pc = VF_PC_vf_end ∧ t.getReg .x10 = pk.extractLsb' 0 64 ∧ t.getReg .x11 = pk.extractLsb' 64 64 ∧
        FrameV v1 t ∧ Cost c 114 1) ?_) (Q := _) ?_).conseq (by decide) (fun _ _ _ h _ => h)
    · rintro u2 z c2 ⟨p2, -, -, -, u2_12, z0, z8, z16, z24, -, r2, m2, rfl⟩ _
      have u2_ho : HoutAt u2 z := fun i hi4 => by
        interval_cases i
        · simpa [ADDR_HOUT] using z0
        · exact z8
        · exact z16
        · exact z24
      have u2_20 : u2.getReg .x20 = BitVec.ofNat 64 (pkSumOf p.1 p.2) :=
        (r2 .x20 (by decide)).trans ((r1m .x20 (by decide)).trans ((r1 .x20 (by decide)).trans u0_20))
      obtain ⟨t, n3, hn3, st3, p3, h10, h11, r3, m3⟩ :=
        fold_run_V u2 p z (p2.trans (by rw [v1_1]; decide)) u2_12 u2_20 u2_ho
      refine (simPure _ st3 ⟨p3, h10, h11,
        FrameV.trans ⟨r2.mono (by decide), m2⟩ ⟨r3, fun a _ => m3 a⟩,
        costMono (costAdd (show Cost ⟨16, 15 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩ 24 1 by simp [Cost]; omega) (costSteps _ _)) (by omega) le_rfl⟩).conseq (by omega) (fun _ _ _ h _ => h)
    · rintro t pk c ⟨pt, t10, t11, ft, ct⟩
      exact ⟨pt, t10, t11, f1.trans ft,
        costMono (costAdd (show Cost ⟨16, 15 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩ 24 1 by simp [Cost]; omega) (costAdd (costSteps 3 3) ct)) (by omega) (by decide)⟩
  · rintro t pk c ⟨pt, t10, t11, ft, ct⟩
    exact ⟨pt, t10, t11, f0.trans ft, costMono (costAdd (costSteps 16 25) ct) (by omega) (by decide)⟩

/-! ### Top-slot join in `verifyImage` (`CODE_vf_join_top`, 21 words at `0x1fd8`) -/

/-- Layer-3 top sibling slot in `verifyImage`: `mask = -1` triggers `blt x7, x0, vf_join_top`. -/
structure TopSlotV (s : MachineState) (u : Nat) : Prop where
  lo : s.getMem (BitVec.ofNat 64 (mnodeA 36)) = BitVec.ofNat 64 (u * 2 ^ mBit 3 1)
  hi : s.getMem (BitVec.ofNat 64 (mnodeA 36) + 8#64) = BitVec.ofNat 64 (u * 2 ^ mBit 3 1 / 2 ^ 64)
  mask : s.getMem (BitVec.ofNat 64 (mnodeA 36) + 24#64) = 0xffffffffffffffff#64

shrincs_block vfJoinTopPre  := symRun { noAlias := true } (CODE_vf_join_top.take 17) VF_PC_vf_join_top 60
shrincs_block vfJoinTopPost := symRun { noAlias := true } (CODE_vf_join_top.drop 17) (VF_PC_vf_join_top + 68#64) 16

private theorem missing_mul4 (p0 p1 : Word) (x : Node) (hx : nodeHiBit x = 0) :
    let a := rv64_remu p0 5#64 + rv64_remu p1 5#64
    let b := nodeLo0 x >>> 19 + (rv64_remu (nodeLo1 x) 5#64 <<< 1)
    rv64_remu (a + (b <<< 2)) 5#64 <<< 19 =
      BitVec.ofNat 64 ((((p0.toNat % 5 + p1.toNat % 5) % 5 % 5 + 5 - x.toNat / 2^19 % 5) % 5) * 2^19) := by
  intro a b
  have h5 : (5#64 : Word) ≠ 0#64 := by decide
  have hcr : b.toNat % 5 = x.toNat / 2^19 % 5 := by
    have h := curRem_nat x hx
    rw [curRem, rem5_nat] at h
    exact h
  have ha0 : (rv64_remu p0 5#64).toNat = p0.toNat % 5 := rv64_remu_toNat p0 5#64 h5
  have ha1 : (rv64_remu p1 5#64).toNat = p1.toNat % 5 := rv64_remu_toNat p1 5#64 h5
  have hb0 : (nodeLo0 x >>> 19).toNat < 2^45 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; have := (nodeLo0 x).isLt; omega
  have hb1 : (rv64_remu (nodeLo1 x) 5#64).toNat < 5 := by
    rw [rv64_remu_toNat _ _ h5]; exact Nat.mod_lt _ (by decide)
  have hb_lt : b.toNat < 2^46 := by
    change (nodeLo0 x >>> 19 + (rv64_remu (nodeLo1 x) 5#64 <<< 1)).toNat < 2^46
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  have ha_nat : a.toNat = p0.toNat % 5 + p1.toNat % 5 := by
    change (rv64_remu p0 5#64 + rv64_remu p1 5#64).toNat = _
    rw [BitVec.toNat_add, ha0, ha1]; omega
  have hcore : (rv64_remu (a + (b <<< 2)) 5#64).toNat =
      ((p0.toNat % 5 + p1.toNat % 5) % 5 % 5 + 5 - x.toNat / 2^19 % 5) % 5 := by
    rw [rv64_remu_toNat _ _ h5, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ha_nat,
        show (5#64 : Word).toNat = 5 from rfl,
        Nat.mod_eq_of_lt (a := b.toNat * 2^2) (by omega),
        Nat.mod_eq_of_lt (a := p0.toNat % 5 + p1.toNat % 5 + b.toNat * 2^2) (by omega),
        ← hcr]
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, hcore, BitVec.toNat_ofNat]

theorem vf_join_top_spec (s : MachineState) (x : Node) (u : Nat) (hx : nodeHiBit x = 0)
    (hpc : s.pc = VF_PC_vf_join_top) (h5 : s.getReg .x5 = BitVec.ofNat 64 (mnodeA 36))
    (h20 : s.getReg .x20 = nodeLo0 x) (h21 : s.getReg .x21 = nodeLo1 x)
    (ht : TopSlotV s u) (hu : u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) :
    let y := topJoin (pkSumIn s) u x
    ∃ t, Steps verifyImage s 29 50 t ∧ t.pc = VF_PC_vf_sib_ord + 36#64 ∧
      t.getReg .x15 = nodeLo0 y ∧ t.getReg .x16 = nodeLo1 y ∧ nodeHiBit y = 0 ∧
      RegsPreserved [.x1, .x5, .x7, .x10, .x11, .x15, .x16, .x17] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro y
  have st1 := symRun_sound vfJoinTopPre (by simpa using CodeAt.sub codeAt_VF_vf_join_top 0 17 (by decide)) s hpc (by
    simp only [Result.obligs, vfJoinTopPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h5]; decide)
  set v := vfJoinTopPre.res.toState s with hv
  have rv : RegsPreserved [.x1, .x7, .x10, .x11, .x15, .x16, .x17] s v := SymState.regsPreserved (by decide) s _
  have mv : ∀ a, v.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  let r := (pkSumIn s % 5 + 5 - x.toNat / 2^19 % 5) % 5
  have hr5 : r < 5 := Nat.mod_lt _ (by decide)
  have huB : u < 27 * 2^101 := (topSlot_range u).mp hu
  have hv15 : v.getReg .x15 = BitVec.ofNat 64 (u * 2^19) := by
    simp only [hv, Result.toState_getReg, vfJoinTopPre.res, RegFile.get, E.eval, h5, BitVec.add_zero]; exact ht.lo
  have hv16 : v.getReg .x16 = BitVec.ofNat 64 (u * 2^19 / 2^64) := by
    simp only [hv, Result.toState_getReg, vfJoinTopPre.res, RegFile.get, E.eval, h5]; exact ht.hi
  have hv17 : v.getReg .x17 = BitVec.ofNat 64 5 := rfl
  have hm := missing_mul4 (s.getMem 32#64) (s.getMem 40#64) x hx
  change _ = BitVec.ofNat 64 (r * 2^19) at hm
  have hv10 : v.getReg .x10 = BitVec.ofNat 64 (r * 2^19) := by
    refine Eq.trans ?_ hm
    simp only [hv, Result.toState_getReg, vfJoinTopPre.res, RegFile.get, E.eval, BinOp.eval, h20, h21, BitVec.reduceToNat, Nat.reduceMod]
  have hv1 : v.getReg .x1 = VF_PC_vf_join_top + 68#64 := rfl
  obtain ⟨w, st2, wp, w15, w16, rw2, mw2⟩ :=
    ShrincsGolfCandidate.S2769.Machine.vfMuladd128_specV codeAt_VF_vf_muladd128 v rfl
      (u * 2^19) 5 (r * 2^19) (by omega) (by decide) (by omega) hv15 hv16 hv17 hv10
  rw [hv1] at wp
  have st3 := symRun_sound vfJoinTopPost ((show (CODE_vf_join_top.drop 17).take 4 = CODE_vf_join_top.drop 17 by decide) ▸ CodeAt.sub codeAt_VF_vf_join_top 17 4 (by decide)) w (wp.trans rfl)
    (by simp [Result.obligs, vfJoinTopPost.res, Oblig.all])
  set t := vfJoinTopPost.res.toState w with ht'
  have rt : RegsPreserved [.x11, .x15] w t := SymState.regsPreserved (by decide) w _
  have mt : ∀ a, t.getMem a = w.getMem a := SymState.memEq_of_nil rfl w _
  have hmul : u * 2^19 * 5 + r * 2^19 = (u * 5 + r) * 2^19 := by ring
  have hw20 : w.getReg .x20 = nodeLo0 x := (rw2 .x20 (by decide)).trans ((rv .x20 (by decide)).trans h20)
  have hjw := join_words (v := (u * 5 + r) * 2^19) (b := 19) (by decide) (Nat.mul_mod_left _ _) (by omega) x
  have hmask : ((nodeLo0 x <<< 45) >>> 45) = (BitVec.ofNat 64 (2^19 - 1) &&& nodeLo0 x) := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_shl_shr_toNat _ 45 (by decide), BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 2^19 - 1 < 2^64), Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨t, Steps.of_eq ((st1.trans st2).trans st3) rfl rfl, rfl, ?_, ?_, hjw.2.2,
    (rv.trans (c := [.x1,.x5,.x7,.x10,.x11,.x15,.x16,.x17]) rw2 (by decide) (by decide)).trans rt (fun _ h => h) (by decide),
    fun a => (mt a).trans ((mw2 a).trans (mv a))⟩
  · simp only [ht', Result.toState_getReg, vfJoinTopPost.res, RegFile.get, E.eval, BinOp.eval, w15, hw20, hmul,
      BitVec.reduceToNat, Nat.reduceMod, hmask]
    exact hjw.1
  · rw [rt .x16 (by decide), w16, hmul]; exact hjw.2.1

/-- Full `vf_sib_ord` call when `addr = 0x3520 = mnodeA 36` (layer-3 top sibling): routes through `vf_join_top` -> `vf_sib_ord_done` -> `vf_lr_ord`. -/
theorem vf_sib_ht_top_spec (s : MachineState) (hpc : s.pc = VF_PC_vf_sib_ord) (idx : Nat) (hi : idx < 2 ^ 64)
    (a : Node) (u : Nat) (h5 : s.getReg .x5 = BitVec.ofNat 64 (mnodeA 36)) (h25 : s.getReg .x25 = BitVec.ofNat 64 idx)
    (h20 : s.getReg .x20 = nodeLo0 a) (h21 : s.getReg .x21 = nodeLo1 a) (ha2 : nodeHiBit a = 0)
    (ht : TopSlotV s u) (hu : u * (PK_R * 2 ^ mBit 3 1) < MERKLE_RADIX) :
    let b := topJoin (pkSumIn s) u a
    ∃ t n cyc, n ≤ 50 ∧ cyc ≤ 74 ∧ Steps verifyImage s n cyc t ∧ t.pc = s.getReg .x29 &&& ~~~1#64 ∧
      NodeRegs t .x12 .x13 .x14 (order idx a b).1 ∧ NodeRegs t .x15 .x16 .x17 (order idx a b).2 ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  intro b
  obtain ⟨v, st1, vpc, v5, _, va, rv, mv⟩ := FtsVerP.vf_sib_ht_pre s hpc (BitVec.ofNat 64 (mnodeA 36)) a h5 h20 h21 ha2 (by decide)
  rw [ht.mask, if_pos (by decide)] at vpc
  have vsum : pkSumIn v = pkSumIn s := by simp [pkSumIn, mv]
  have vtop : TopSlotV v u := ⟨(mv _).trans ht.lo, (mv _).trans ht.hi, (mv _).trans ht.mask⟩
  obtain ⟨w, st2, wpc, w15, w16, whi, rw2, mw⟩ :=
    vf_join_top_spec v a u ha2 vpc v5 ((rv .x20 (by decide)).trans h20) ((rv .x21 (by decide)).trans h21) vtop hu
  rw [vsum] at w15 w16 whi
  have wa : NodeRegs w .x12 .x13 .x14 a := ⟨(rw2 .x12 (by decide)).trans va.1, (rw2 .x13 (by decide)).trans va.2.1, (rw2 .x14 (by decide)).trans va.2.2⟩
  obtain ⟨t, n3, hn3, st3, tpc, o1, o2, rt, mt⟩ :=
    FtsVerP.vf_sib_ord_done_spec w wpc idx hi a b ((rw2 .x25 (by decide)).trans ((rv .x25 (by decide)).trans h25)) wa w15 w16 whi
  refine ⟨t, 5 + 29 + n3, 5 + 50 + n3, by omega, by omega, (st1.trans st2).trans st3,
    by rw [tpc, rw2 .x29 (by decide), rv .x29 (by decide)], o1, o2,
    (rv.trans (c := [.x1,.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,.x28]) rw2 (by decide) (by decide)).trans rt (by decide) (by decide),
    fun x => (mt x).trans ((mw x).trans (mv x))⟩

end ShrincsGolfCandidate.S2769.Machine.Pk
