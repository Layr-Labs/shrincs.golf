import ShrincsGolfCandidate.S2795.Machine.SignTopLoop
import ShrincsGolfCandidate.S2795.Machine.Rod

/-! # Lane S0: the start of sign, up to the loop -/

namespace ShrincsGolfCandidate.S2795.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block t0 := symRun {} (mC 0 8) (mP 0) 60
shrincs_block t8 := symRun {} (mC 8 10) (mP 8) 60
shrincs_block t18 := symRun {} (mC 18 3) (mP 18) 60
shrincs_block t21 := symRun {} (mC 21 4) (mP 21) 60
shrincs_block t25 := symRun {} (mC 25 8) (mP 25) 60
shrincs_block t33 := symRun {} (mC 33 5) (mP 33) 60
shrincs_block t38 := symRun {} (mC 38 20) (mP 38) 60
shrincs_block t59 := symRun {} (mC 59 11) (mP 59) 60
shrincs_block dmPre := symRun {} ((CODE_sg_divmod_shr1.drop 0).take 2) SG_PC_sg_divmod_shr1 20
shrincs_block dmPost := symRun {} ((CODE_sg_divmod_shr1.drop 2).take 5) (SG_PC_sg_divmod_shr1 + 8#64) 20

theorem nodeVal {nd : Node} (h : nd.toNat < CARRY_RADIX) : (nodeLo0 nd).toNat + (nodeLo1 nd).toNat * 2 ^ 64 = nd.toNat := by
  simp only [nodeLo0, nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  simp only [CARRY_RADIX, HI_A, LO_A] at h
  omega

/-- Division of a top node by `HMSG_T`, followed by right-shift of the quotient by 1 (`k_top = 2`). -/
theorem div_run (s : MachineState) (hpc : s.pc = SG_PC_sg_divmod_shr1) {nd : Node} (hn : nd.toNat < CARRY_RADIX) (h0 : s.getReg .x10 = nodeLo0 nd) (h1 : s.getReg .x11 = nodeLo1 nd)
    (h2 : s.getReg .x12 = BitVec.ofNat 64 HMSG_T) :
    ∃ t k cyc, k ≤ 655 ∧ cyc ≤ 661 ∧ Steps signImage s k cyc t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (nd.toNat / (2 * HMSG_T)) ∧
      t.getReg .x11 = BitVec.ofNat 64 (nd.toNat / (2 * HMSG_T) / 2 ^ 64) ∧ t.getReg .x12 = BitVec.ofNat 64 (nd.toNat % HMSG_T) ∧ RegsPreserved (.x1 :: .x20 :: leafClob) s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have s1 : Steps signImage s 2 2 (dmPre.res.toState s) :=
    symRun_sound dmPre (CodeAt.sub codeAt_SG_sg_divmod_shr1 0 2 (by decide)) s hpc trivial
  have r1 : RegsPreserved [.x1, .x20] s (dmPre.res.toState s) := SymState.regsPreserved rfl s _
  have hx20 : (dmPre.res.toState s).getReg .x20 = s.getReg .x1 := rfl
  obtain ⟨u, k, cyc, hk, hc, s2, p2, q0, q1, q2, r2, m2⟩ :=
    LeafMathSpecs.divmod128_64_spec codeAt_SG_divmod_128_64 (dmPre.res.toState s) rfl _ _ HMSG_T (by decide) (by decide) h0 h1 h2
  rw [nodeVal hn] at q0 q1 q2
  have p2' : u.pc = SG_PC_sg_divmod_shr1 + 8#64 := p2.trans (by change (SG_PC_sg_divmod_shr1 + 8#64) &&& ~~~1#64 = _; decide)
  have s3 : Steps signImage u 5 5 (dmPost.res.toState u) :=
    symRun_sound dmPost (CodeAt.sub codeAt_SG_sg_divmod_shr1 2 5 (by decide)) u p2' trivial
  have r3 : RegsPreserved [.x5, .x10, .x11] u (dmPost.res.toState u) := SymState.regsPreserved rfl u _
  have hQ : nd.toNat / (2 * HMSG_T) = nd.toNat / HMSG_T / 2 := by rw [Nat.mul_comm, ← Nat.div_div_eq_div_mul]
  have hnd : nd.toNat < 2 ^ 128 := lt_trans hn (by decide)
  have hQlt : nd.toNat / HMSG_T < 2 ^ 128 := lt_of_le_of_lt (Nat.div_le_self _ _) hnd
  refine ⟨dmPost.res.toState u, 2 + k + 5, 2 + cyc + 5, by omega, by omega, (s1.trans s2).trans s3, ?_, ?_, ?_, ?_, ?_, fun a => m2 a⟩
  · change u.getReg .x20 &&& ~~~1#64 = _
    rw [r2 .x20 (by decide), hx20]
  · change (u.getReg .x10 >>> 1) ||| (u.getReg .x11 <<< 63) = _
    rw [q0, q1, hQ]
    generalize nd.toNat / HMSG_T = Q at hQlt ⊢
    apply BitVec.eq_of_getLsbD_eq; intro i h64
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      show Q / 2 = Q / 2 ^ 1 from rfl, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < 63
    · simp only [h64, hi, show 1 + i < 64 by omega, decide_true, Bool.not_true, Bool.true_and, Bool.false_and, Bool.or_false]
      congr 1; omega
    · have hi' : i = 63 := by omega
      subst hi'
      simp only [show ¬ (1 + 63 < 64) by decide, show ¬ (63 < 63) by decide, show (0 : Nat) < 64 by decide,
        show (63 : Nat) < 64 by decide, decide_true, decide_false, Bool.not_false,
        Bool.false_and, Bool.true_and, Bool.false_or, Nat.sub_self]
  · change u.getReg .x11 >>> 1 = _
    rw [q1, hQ]
    generalize nd.toNat / HMSG_T = Q at hQlt ⊢
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · exact q2
  · exact (r1.trans (r2.mono (c₂ := .x1 :: .x20 :: leafClob) (by decide)) (c := .x1 :: .x20 :: leafClob) (by decide) (fun _ h => h)).trans r3 (fun _ h => h) (by decide)

/-- Everything between the top tree and the salt. -/
theorem mid_run (s : MachineState) (hpc : s.pc = mP 8) {seed prf : BitVec 128} {msg : Message} {lv3 : List (List Node)} (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf)
    (hms : MsgInMem s msg) (hro : RodataAt s) (hlv : HeapAt s ADDR_L3_HEAP 3 lv3) (hz : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s.getMem a = 0) :
    ∃ t k cyc, k ≤ 47500 ∧ cyc ≤ 47500 ∧ Steps signImage s k cyc t ∧ t.pc = mP 58 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧
      t.getReg .x12 = 0x1040#64 ∧ t.getReg .x2 = s.getReg .x2 ∧ hashInput t = wirePrfMsg prf msg ∧ Fixed t seed msg lv3 ∧
      ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 0xfffb20 := rfl
  have l8 : (lv3.getD 8 []).length = 2 := hlv.len 8 (by decide) (by decide)
  have n0 : NodeAt s 0x50040#64 (TA lv3 0) := hlv.mem 8 (by decide) 0 (by omega)
  have n1 : NodeAt s 0x50060#64 (TA lv3 1) := hlv.mem 8 (by decide) 1 (by omega)
  have b0 : (TA lv3 0).toNat < CARRY_RADIX := hlv.lt 8 (by decide) _ (by
    have hi : 0 < (lv3.getD 8 []).length := by rw [l8]; decide
    rw [TA, ← List.getElem_eq_getD (h := hi)]; exact List.getElem_mem _)
  have b1 : (TA lv3 1).toNat < CARRY_RADIX := hlv.lt 8 (by decide) _ (by
    have hi : 1 < (lv3.getD 8 []).length := by rw [l8]; decide
    rw [TA, ← List.getElem_eq_getD (h := hi)]; exact List.getElem_mem _)
  -- first division
  have s1 : Steps signImage s 10 10 (t8.res.toState s) := m_steps 8 10 t8 (by decide) s hpc trivial
  have hH : s.getMem 16776528#64 = BitVec.ofNat 64 HMSG_T := (hro 70 (by decide)).trans (by decide)
  obtain ⟨u1, k1, y1, hk1, hy1, g1, p1, a1, a2, a3, r1, m1⟩ := div_run (t8.res.toState s) rfl b0 n0.1 n0.2.1 hH
  have x18 : u1.getReg .x18 = BitVec.ofNat 64 HMSG_T := (r1 _ (by decide)).trans hH
  have x19 : u1.getReg .x19 = 0x1380#64 := r1 _ (by decide)
  have x8 : u1.getReg .x8 = 0x50000#64 := r1 _ (by decide)
  have x2 : u1.getReg .x2 = s.getReg .x2 := r1 _ (by decide)
  replace m1 : ∀ a, u1.getMem a = s.getMem a := m1
  replace p1 : u1.pc = mP 18 := p1.trans (by change 4168#64 &&& ~~~1#64 = _; decide)
  generalize t8.res.toState s = v1 at *
  -- its results
  have s2 : Steps signImage u1 3 3 (t18.res.toState u1) := m_steps 18 3 t18 (by decide) u1 p1 (by
    simp only [Result.obligs, t18.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x19]; decide)
  have m2 : ∀ a, (t18.res.toState u1).getMem a = if a = u1.getReg .x19 + 24#64 then u1.getReg .x11 else if a = u1.getReg .x19 + 16#64 then u1.getReg .x10 else
      if a = u1.getReg .x19 + 0#64 then u1.getReg .x12 else u1.getMem a := fun a => rfl
  have r2 : RegsPreserved [] u1 (t18.res.toState u1) := SymState.regsPreserved rfl u1 _
  have p2 : (t18.res.toState u1).pc = mP 21 := rfl
  rw [x19] at m2
  generalize t18.res.toState u1 = u2 at *
  have o2 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat → u2.getMem a = s.getMem a := fun a ha => by
    rw [m2, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m1]
  -- second division
  have s3 : Steps signImage u2 4 4 (t21.res.toState u2) := m_steps 21 4 t21 (by decide) u2 p2 (by
    simp only [Result.obligs, t21.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r2 .x8 (by decide), x8]; decide)
  have c0 : (t21.res.toState u2).getReg .x10 = nodeLo0 (TA lv3 1) := by
    change u2.getMem (u2.getReg .x8 + 96#64) = _
    rw [r2 _ (by decide), x8, o2 _ (by decide)]; exact n1.1
  have c1 : (t21.res.toState u2).getReg .x11 = nodeLo1 (TA lv3 1) := by
    change u2.getMem (u2.getReg .x8 + 104#64) = _
    rw [r2 _ (by decide), x8, o2 _ (by decide)]; exact n1.2.1
  have c2 : (t21.res.toState u2).getReg .x12 = BitVec.ofNat 64 HMSG_T := by
    change u2.getReg .x18 = _
    rw [r2 _ (by decide), x18]
  obtain ⟨u3, k3, y3, hk3, hy3, g3, p3, d1, d2, d3, r3, m3⟩ := div_run (t21.res.toState u2) rfl b1 c0 c1 c2
  have z19 : u3.getReg .x19 = 0x1380#64 := (r3 _ (by decide)).trans ((r2 .x19 (by decide)).trans x19)
  have z2 : u3.getReg .x2 = s.getReg .x2 := (r3 _ (by decide)).trans ((r2 .x2 (by decide)).trans x2)
  replace m3 : ∀ a, u3.getMem a = u2.getMem a := m3
  replace p3 : u3.pc = mP 25 := p3.trans (by change 4196#64 &&& ~~~1#64 = _; decide)
  generalize t21.res.toState u2 = v3 at *
  -- its results, first table
  have s4 : Steps signImage u3 8 8 (t25.res.toState u3) := m_steps 25 8 t25 (by decide) u3 p3 (by
    simp only [Result.obligs, t25.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, z19]; decide)
  have m4 : ∀ a, (t25.res.toState u3).getMem a = if a = u3.getReg .x19 + 40#64 then u3.getReg .x11 else if a = u3.getReg .x19 + 32#64 then u3.getReg .x10 else
      if a = u3.getReg .x19 + 8#64 then u3.getReg .x12 else u3.getMem a := fun a => rfl
  rw [z19] at m4
  have e4 : (t25.res.toState u3).getReg .x2 = s.getReg .x2 := z2
  have o4 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat → (t25.res.toState u3).getMem a = s.getMem a := fun a ha => by
    rw [m4, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m3, o2 a ha]
  have top4 : TopAt (t25.res.toState u3) lv3 := by
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [m4]
    · exact (m3 _).trans ((m2 _).trans a3)
    · exact d3
    · exact (m3 _).trans ((m2 _).trans a1)
    · exact (m3 _).trans ((m2 _).trans a2)
    · exact d1
    · exact d2
  obtain ⟨u5, k5, y5, hk5, hy5, g5, ⟨p5, r5, m5⟩, dp1⟩ := buildDp_spec codeAt_SG_build_dp0_only (t25.res.toState u3) rfl 1 (by decide)
    (fun a h1 h2 => by rw [show dpA 1 = 0x10000 from rfl] at h1 h2; rw [o4 a (by omega), hz a (by omega) (by omega)]) rfl rfl rfl rfl
  replace p5 : u5.pc = mP 33 := p5.trans (by change 4228#64 &&& ~~~1#64 = _; decide)
  generalize t25.res.toState u3 = v4 at *
  simp only [MemEqOutside, show dpA 1 = 0x10000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m5
  -- second table
  have s6 : Steps signImage u5 5 5 (t33.res.toState u5) := m_steps 33 5 t33 (by decide) u5 p5 trivial
  have m6 : ∀ a, (t33.res.toState u5).getMem a = u5.getMem a := fun a => rfl
  have e6 : (t33.res.toState u5).getReg .x2 = s.getReg .x2 := (r5 .x2 (by decide)).trans e4
  obtain ⟨u7, k7, y7, hk7, hy7, g7, ⟨p7, r7, m7⟩, dp0⟩ := buildDp_spec codeAt_SG_build_dp0_only (t33.res.toState u5) rfl 0 (by decide)
    (fun a h1 h2 => by rw [show dpA 0 = 0x28000 from rfl] at h1 h2; rw [m6, m5 a (by omega), o4 a (by omega), hz a (by omega) (by omega)]) rfl rfl rfl rfl
  replace p7 : u7.pc = mP 38 := p7.trans (by change 4248#64 &&& ~~~1#64 = _; decide)
  have e7 : u7.getReg .x2 = s.getReg .x2 := (r7 .x2 (by decide)).trans e6
  generalize t33.res.toState u5 = v6 at *
  simp only [MemEqOutside, show dpA 0 = 0x28000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m7
  have o7 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat ∧ a.toNat < 0x10000 ∨ 0x40000 ≤ a.toNat → u7.getMem a = s.getMem a := fun a ha => by
    rw [m7 a (by omega), m6, m5 a (by omega), o4 a (by omega)]
  have q7 : ∀ a : Word, a.toNat < 0x10000 → u7.getMem a = v4.getMem a := fun a ha => by rw [m7 a (by omega), m6, m5 a (by omega)]
  have fx7 : Fixed u7 seed msg lv3 := by
    refine ⟨⟨(o7 _ (by decide)).trans hsd.1, (o7 _ (by decide)).trans hsd.2⟩, fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi),
      fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi), ⟨hlv.deep, hlv.len, hlv.lt, fun k hk i hi => ?_⟩, fun l hl => ?_, ?_⟩
    · have hi' : i < 2 ^ 12 := by
        rcases Nat.eq_zero_or_pos k with rfl | h0
        · have := hlv.deep; have e : htDeep 3 ≤ 2 ^ 12 := by decide
          omega
        · have := hlv.len k h0 hk; have : 2 ^ (htHeight 3 - k) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by rw [show htHeight 3 = 9 from rfl]; omega)
          omega
      have h9 : 2 ^ (htHeight 3 - k) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by rw [show htHeight 3 = 9 from rfl]; omega)
      have := hlv.mem k hk i hi
      rw [show ADDR_L3_HEAP = BitVec.ofNat 64 0x50000 from rfl, bv_ofNat_add] at this ⊢
      exact node_keep (by omega) this fun a ha => o7 a (by omega)
    · have dp1' : DpInMem u7 (dpA 1) (htW 1) (htV 1) := fun k hk x hx => by
        have hx' : x ≤ 387 := hx
        rw [m7 _ (by rw [show dpA 1 = 0x10000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega), m6]; exact dp1 k hk x hx
      interval_cases l
      exacts [dp0, dp1', dp0, dp1']
    · exact ⟨(q7 _ (by decide)).trans top4.1, (q7 _ (by decide)).trans top4.2.1, ⟨(q7 _ (by decide)).trans top4.2.2.1.1, (q7 _ (by decide)).trans top4.2.2.1.2⟩,
        ⟨(q7 _ (by decide)).trans top4.2.2.2.1, (q7 _ (by decide)).trans top4.2.2.2.2⟩⟩
  have pr7 : SkPrfInMem u7 prf := ⟨(o7 _ (by decide)).trans hpr.1, (o7 _ (by decide)).trans hpr.2⟩
  -- the salt query
  have s8 : Steps signImage u7 20 20 (t38.res.toState u7) := m_steps 38 20 t38 (by decide) u7 p7 trivial
  have m8 : MemEqOutside [(0x1000, 0x1040)] u7 (t38.res.toState u7) := SymState.memEqOutside u7 _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [t38.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0
  refine ⟨t38.res.toState u7, _, _, ?_, ?_, ((((((((s1.trans g1).trans s2).trans s3).trans g3).trans s4).trans g5).trans s6).trans g7).trans s8, rfl, rfl, rfl, rfl, rfl, e7, ?_,
    fx7.frame fun a ha => m8 a ?_, fun a h1 h2 => (m8 a ?_).trans (o7 a (by omega))⟩
  · omega
  · omega
  · unfold wirePrfMsg
    apply hashInput_eq_mkQuery _ 0x1000 1 le_rfl _ rfl rfl (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, pr7.1, pr7.2, fx7.ms 0 (by decide), fx7.ms 1 (by decide), fx7.ms 2 (by decide), fx7.ms 3 (by decide), rfl]
  · unfold Prot at ha; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

/-- **Salt**: from the hash call to the first digest. -/
theorem salt0_run (s : MachineState) (hpc : s.pc = mP 58) {seed prf : BitVec 128} {msg : Message} {lv3 : List (List Node)} (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = 0x1000#64)
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = 0x1040#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 RODATA_LO) (hq : hashInput s = wirePrfMsg prf msg)
    (hf : Fixed s seed msg lv3) (hz : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → s.getMem a = 0) :
    SimRun signImage s (hQuery (wirePrfMsg prf msg)) 24 (fun t a c => c.cycles ≤ 153 ∧ Head t seed msg lv3 (rOfAns a) M_FTS 0 0 [] []) := by
  have hR : RODATA_LO = 0xfffb20 := rfl
  have he : fetch signImage s = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_sg_start 58 0x00000073#32 rfl s hpc, decode_ecall]
  refine (SimRun.of_hash he h5 (hashArgumentsValid_of s _ _ 1 h10 h11 h12 le_rfl (by decide) (by decide) (by decide) (by decide)) hq).then_steps_var (M := 23) ?_
  rintro _ ans _ ⟨rfl, rfl⟩ _
  have hw := writeHash_getMem_words s ans
  rw [h12] at hw
  have hwo : MemEqOutside [(0x1040, 0x1060)] s (writeHash s ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [h12] <;> rintro rfl <;> revert hx <;> decide
  have hzp : (writeHash s ans).pc = mP 59 := by rw [writeHash_pc, hpc]; decide
  have z12 : (writeHash s ans).getReg .x12 = 0x1040#64 := (writeHash_getReg s ans _).trans h12
  have z2 : (writeHash s ans).getReg .x2 = BitVec.ofNat 64 RODATA_LO := (writeHash_getReg s ans _).trans h2
  generalize writeHash s ans = z at *
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hwo
  have fz := hf.frame (t := z) fun a ha => hwo a (by unfold Prot at ha; omega)
  have s1 : Steps signImage z 11 11 (t59.res.toState z) := m_steps 59 11 t59 (by decide) z hzp (by
    simp only [Result.obligs, t59.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, z12]; decide)
  have e0 : (rOfAns ans).toNat = ans.toNat % 2 ^ 96 := by simp [rOfAns, R_BITS, BitVec.extractLsb'_toNat]
  have g8 : (t59.res.toState z).getReg .x8 = BitVec.ofNat 64 ((rOfAns ans).toNat % 2 ^ 64) := by
    change z.getMem (z.getReg .x12) = _
    rw [z12]; refine hw.1.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]; omega
  have g9 : (t59.res.toState z).getReg .x9 = BitVec.ofNat 64 ((rOfAns ans).toNat / 2 ^ 64) := by
    change (z.getMem (z.getReg .x12 + 8#64) <<< 32) >>> 32 = _
    rw [z12, hw.2.1]; refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  have rg1 : ∀ t, (∀ r, r ∉ [Reg.x5, Reg.x6, Reg.x10] → t.getReg r = (t59.res.toState z).getReg r) → Regs t lv3 (rOfAns ans) 0 0 := fun t ht =>
    ⟨(ht _ (by decide)).trans z2, (ht _ (by decide)).trans g8, (ht _ (by decide)).trans g9, ht _ (by decide), ht _ (by decide), ht _ (by decide), ht _ (by decide),
      (ht _ (by decide)).trans fz.top.1, (ht _ (by decide)).trans fz.top.2.1⟩
  obtain ⟨t, s2, p2, b2, r2, m2⟩ := prep_run (t59.res.toState z) rfl msg fz.ms
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  have m2' : ∀ a : Word, a.toNat < 0x1000 ∨ 0x1040 ≤ a.toNat → t.getMem a = z.getMem a := m2
  have hz' : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = 0 := fun a h1 h2 => by rw [m2' a (by omega), hwo a (by omega), hz a h1 h2]
  refine ⟨_, _, t, ?_, s1.trans s2, ?_, ?_⟩
  · decide
  · change ORACLE_QUERY_RISCV_CYCLES * (wirePrfMsg prf msg).blocks + (11 + 12) ≤ 153
    rw [blocks_wirePrfMsg]; decide
  · rw [Head, if_neg (by decide)]
    refine ⟨p2, ⟨fz.frame fun a ha => m2' a (by unfold Prot at ha; omega), fun i hi => ?_, fun i hi => ?_, rg1 t r2⟩, b2⟩
    · rw [hz' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; simp [f3]
    · rw [hz' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; simp [f2]

end ShrincsGolfCandidate.S2795.Machine.SgTop
