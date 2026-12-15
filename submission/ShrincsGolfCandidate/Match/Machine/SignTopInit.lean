import ShrincsGolfCandidate.Match.Machine.SignTopStrip
import ShrincsGolfCandidate.Match.Machine.SignTopLoop
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.WotsDp

/-! # Lane S0: the start of sign, up to the loop -/

namespace ShrincsGolfCandidate.S2769.Machine.SgTop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block t0 := symRun {} (mC 1 9) (mP 1) 60
shrincs_block t10 := symRun {} (mC 10 1) (mP 10) 60
shrincs_block t11 := symRun {} (mC 11 14) (mP 11) 60
shrincs_block t25 := symRun {} (mC 25 3) (mP 25) 60
shrincs_block t28 := symRun {} (mC 28 8) (mP 28) 60
shrincs_block t36 := symRun {} (mC 36 8) (mP 36) 60
shrincs_block t44 := symRun {} (mC 44 5) (mP 44) 60
shrincs_block t49 := symRun {} (mC 49 20) (mP 49) 60
shrincs_block t70 := symRun {} (mC 70 4) (mP 70) 60
shrincs_block t74 := symRun {} [0x15c0006f#32] (mP 74) 60
shrincs_block t161 := symRun {} countCode (mP 161) 60
shrincs_block t79 := symRun {} (mC 79 2) (mP 79) 60

/-- A node without its 19 low bits, in two registers. -/
theorem shr19 {nd : Node} (h : InMerkle nd) : nodeLo0 nd >>> 19 ||| nodeLo1 nd <<< 45 = BitVec.ofNat 64 (nd.toNat / 2 ^ 19) ∧
    nodeLo1 nd >>> 19 = BitVec.ofNat 64 (nd.toNat / 2 ^ 19 / 2 ^ 64) := by
  have h : nd.toNat < 135 * 2 ^ 120 := h
  have e0 : (nodeLo0 nd).toNat = nd.toNat % 2 ^ 64 := by simp [nodeLo0, BitVec.extractLsb'_toNat]
  have e1 : (nodeLo1 nd).toNat = nd.toNat / 2 ^ 64 := by
    simp only [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, e0, e1, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      show nd.toNat / 2 ^ 64 * 2 ^ 45 % 2 ^ 64 = 2 ^ 45 * (nd.toNat / 2 ^ 64 % 2 ^ 19) by omega, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  · rw [BitVec.toNat_ushiftRight, e1, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega

/-- Division by `HMSG_T`. -/
theorem div_run (s : MachineState) (hpc : s.pc = SG_PC_divmod_128_64) {x : Nat} (hx : x < 2 ^ 128) (h0 : s.getReg .x10 = BitVec.ofNat 64 x)
    (h1 : s.getReg .x11 = BitVec.ofNat 64 (x / 2 ^ 64)) (h2 : s.getReg .x12 = BitVec.ofNat 64 HMSG_T) :
    ∃ t k cyc, k ≤ 648 ∧ cyc ≤ 654 ∧ Steps signImage s k cyc t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧ t.getReg .x10 = BitVec.ofNat 64 (x / HMSG_T) ∧
      t.getReg .x11 = BitVec.ofNat 64 (x / HMSG_T / 2 ^ 64) ∧ t.getReg .x12 = BitVec.ofNat 64 (x % HMSG_T) ∧ RegsPreserved leafClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, k, cyc, hk, hc, st, p, q0, q1, q2, r, m⟩ := S2795.Machine.LeafMathSpecs.divmod128_64_spec codeAt_SG_divmod_128_64 s hpc _ _ HMSG_T (by decide) (by decide) h0 h1 h2
  rw [show (BitVec.ofNat 64 x).toNat + (BitVec.ofNat 64 (x / 2 ^ 64)).toNat * 2 ^ 64 = x by simp only [BitVec.toNat_ofNat]; omega] at q0 q1 q2
  exact ⟨t, k, cyc, hk, hc, st, p, q0.trans (BitVec.eq_of_toNat_eq (by simp)), q1, q2, r.mono (by decide), m⟩

theorem VTAt.val {s : MachineState} {heap : Word} {x : VT} {i : Nat} (h : VTAt s heap x i) : NodeAt s (heap + BitVec.ofNat 64 (32 * i)) x.val := by
  cases x <;> exact h.1
theorem pair_val {t : Tr} {p : VT × VT} (h : FitPair t p) : InMerkle p.1.val ∧ InMerkle p.2.val := by
  have vl : ∀ (t : Tr) (x : VT), Fit t x → InMerkle x.val := fun t x h => by cases t <;> cases x <;> first | exact h.1 | exact h.elim
  cases t with
  | tip r => exact h.elim
  | join b n t1 t2 => exact ⟨vl _ _ h.1, vl _ _ h.2⟩
def rawTop (t3 : Scheme.Top) (i : Nat) : Nat :=
  (if i = 0 then t3.pair.1 else t3.pair.2).val.toNat / 2 ^ mBit 3 1

theorem rawTop_lt {t3 : Scheme.Top} {i : Nat} (h : FitPair (htShape 3) t3.pair) : rawTop t3 i < 2 ^ 128 := by
  have hb : ∀ x : Node, InMerkle x → x.toNat / 2 ^ mBit 3 1 < 2 ^ 128 := fun x hx => lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hx (by decide))
  unfold rawTop; split
  exacts [hb _ (pair_val h).1, hb _ (pair_val h).2]

theorem TA_lt {t3 : Scheme.Top} {i : Nat} (h : FitPair (htShape 3) t3.pair) : TA t3 i < 2 ^ 128 :=
  lt_of_le_of_lt (Nat.div_le_self (rawTop t3 i) PK_R) (rawTop_lt h)

/-- Everything between the top tree and the salt. -/
theorem mid_run (s : MachineState) (hpc : s.pc = mP 11) {seed prf : BitVec 128} {msg : Message} {t3 : Scheme.Top} (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf)
    (hms : MsgInMem s msg) (hro : RodataAt s) (htb : MsTabs s) (hlv : TopTreeAt s t3) (cache : SparseCacheAt s t3) (hmt : CodeW.Dig.M.MidTabAt s) (hz : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s.getMem a = 0) :
    ∃ t k cyc, k ≤ 43500 ∧ cyc ≤ 43500 ∧ Steps signImage s k cyc t ∧ t.pc = mP 69 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧
      t.getReg .x12 = 0x1040#64 ∧ t.getReg .x2 = s.getReg .x2 ∧ hashInput t = wirePrfMsg prf msg ∧ Fixed t seed msg t3 ∧
      ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have n0 : NodeAt s 0x50040#64 t3.pair.1.val := VTAt.val hlv.pair.left
  have n1 : NodeAt s 0x50060#64 t3.pair.2.val := VTAt.val hlv.pair.right
  obtain ⟨b0, b1⟩ := pair_val hlv.pair.fit
  -- first division
  have s1 : Steps signImage s 14 14 (t11.res.toState s) := m_steps 11 14 t11 (by decide) s hpc trivial
  have hH : s.getMem 16776352#64 = BitVec.ofNat 64 HMSG_T := (hro 70 (by decide)).trans (by decide)
  have g0 : (t11.res.toState s).getReg .x10 = BitVec.ofNat 64 (rawTop t3 0) := by
    change s.getMem 0x50040#64 >>> 19 ||| s.getMem (0x50040#64 + 8#64) <<< 45 = _
    rw [n0.1, n0.2.1]; exact (shr19 b0).1
  have g1' : (t11.res.toState s).getReg .x11 = BitVec.ofNat 64 (rawTop t3 0 / 2 ^ 64) := by
    change s.getMem (0x50040#64 + 8#64) >>> 19 = _
    rw [n0.2.1]; exact (shr19 b0).2
  obtain ⟨u1, k1, y1, hk1, hy1, g1, p1, a1, a2, a3, r1, m1⟩ := strip_run (t11.res.toState s) rfl (x := rawTop t3 0) (rawTop_lt hlv.pair.fit) g0 g1' hH
  have x18 : u1.getReg .x18 = BitVec.ofNat 64 HMSG_T := (r1 _ (by decide)).trans hH
  have x19 : u1.getReg .x19 = 0x1380#64 := r1 _ (by decide)
  have x8 : u1.getReg .x8 = 0x50000#64 := r1 _ (by decide)
  have x2 : u1.getReg .x2 = s.getReg .x2 := r1 _ (by decide)
  replace m1 : ∀ a, u1.getMem a = s.getMem a := m1
  replace p1 : u1.pc = mP 25 := p1.trans (by change 4196#64 &&& ~~~1#64 = _; decide)
  generalize t11.res.toState s = v1 at *
  -- its results
  have s2 : Steps signImage u1 3 3 (t25.res.toState u1) := m_steps 25 3 t25 (by decide) u1 p1 (by
    simp only [Result.obligs, t25.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x19]; decide)
  have m2 : ∀ a, (t25.res.toState u1).getMem a = if a = u1.getReg .x19 + 24#64 then u1.getReg .x11 else if a = u1.getReg .x19 + 16#64 then u1.getReg .x10 else
      if a = u1.getReg .x19 + 0#64 then u1.getReg .x12 else u1.getMem a := fun a => rfl
  have r2 : RegsPreserved [] u1 (t25.res.toState u1) := SymState.regsPreserved rfl u1 _
  have p2 : (t25.res.toState u1).pc = mP 28 := rfl
  rw [x19] at m2
  generalize t25.res.toState u1 = u2 at *
  have o2 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat → u2.getMem a = s.getMem a := fun a ha => by
    rw [m2, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m1]
  -- second division
  have s3 : Steps signImage u2 8 8 (t28.res.toState u2) := m_steps 28 8 t28 (by decide) u2 p2 (by
    simp only [Result.obligs, t28.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r2 .x8 (by decide), x8]; decide)
  have c0 : (t28.res.toState u2).getReg .x10 = BitVec.ofNat 64 (rawTop t3 1) := by
    change u2.getMem (u2.getReg .x8 + 96#64) >>> 19 ||| u2.getMem (u2.getReg .x8 + 104#64) <<< 45 = _
    rw [r2 _ (by decide), x8, o2 _ (by decide), o2 _ (by decide), show s.getMem (0x50000#64 + 96#64) = _ from n1.1, show s.getMem (0x50000#64 + 104#64) = _ from n1.2.1]
    exact (shr19 b1).1
  have c1 : (t28.res.toState u2).getReg .x11 = BitVec.ofNat 64 (rawTop t3 1 / 2 ^ 64) := by
    change u2.getMem (u2.getReg .x8 + 104#64) >>> 19 = _
    rw [r2 _ (by decide), x8, o2 _ (by decide), show s.getMem (0x50000#64 + 104#64) = _ from n1.2.1]
    exact (shr19 b1).2
  have c2 : (t28.res.toState u2).getReg .x12 = BitVec.ofNat 64 HMSG_T := by
    change u2.getReg .x18 = _
    rw [r2 _ (by decide), x18]
  obtain ⟨u3, k3, y3, hk3, hy3, g3, p3, d1, d2, d3, r3, m3⟩ := strip_run (t28.res.toState u2) rfl (x := rawTop t3 1) (rawTop_lt hlv.pair.fit) c0 c1 c2
  have z19 : u3.getReg .x19 = 0x1380#64 := (r3 _ (by decide)).trans ((r2 .x19 (by decide)).trans x19)
  have z2 : u3.getReg .x2 = s.getReg .x2 := (r3 _ (by decide)).trans ((r2 .x2 (by decide)).trans x2)
  replace m3 : ∀ a, u3.getMem a = u2.getMem a := m3
  replace p3 : u3.pc = mP 36 := p3.trans (by change 4240#64 &&& ~~~1#64 = _; decide)
  generalize t28.res.toState u2 = v3 at *
  -- its results, first table
  have s4 : Steps signImage u3 8 8 (t36.res.toState u3) := m_steps 36 8 t36 (by decide) u3 p3 (by
    simp only [Result.obligs, t36.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, z19]; decide)
  have m4 : ∀ a, (t36.res.toState u3).getMem a = if a = u3.getReg .x19 + 40#64 then u3.getReg .x11 else if a = u3.getReg .x19 + 32#64 then u3.getReg .x10 else
      if a = u3.getReg .x19 + 8#64 then u3.getReg .x12 else u3.getMem a := fun a => rfl
  rw [z19] at m4
  have e4 : (t36.res.toState u3).getReg .x2 = s.getReg .x2 := z2
  have o4 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat → (t36.res.toState u3).getMem a = s.getMem a := fun a ha => by
    rw [m4, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m3, o2 a ha]
  have top4 : TopAt (t36.res.toState u3) t3 := by
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [m4]
    · exact (m3 _).trans ((m2 _).trans a3)
    · exact d3
    · exact (m3 _).trans ((m2 _).trans a1)
    · exact (m3 _).trans ((m2 _).trans a2)
    · exact d1
    · exact d2
  obtain ⟨u5, k5, y5, hk5, hy5, g5, ⟨p5, r5, m5⟩, dp1⟩ := buildDp_spec codeAt_SG_build_dp0_only (t36.res.toState u3) rfl 1 (by decide)
    (fun a h1 h2 => by rw [show dpA 1 = 0x10000 from rfl] at h1 h2; rw [o4 a (by omega), hz a (by omega) (by omega)]) rfl rfl rfl rfl
  replace p5 : u5.pc = mP 44 := p5.trans (by change 4272#64 &&& ~~~1#64 = _; decide)
  generalize t36.res.toState u3 = v4 at *
  simp only [MemEqOutside, show dpA 1 = 0x10000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m5
  -- second table
  have s6 : Steps signImage u5 5 5 (t44.res.toState u5) := m_steps 44 5 t44 (by decide) u5 p5 trivial
  have m6 : ∀ a, (t44.res.toState u5).getMem a = u5.getMem a := fun a => rfl
  have e6 : (t44.res.toState u5).getReg .x2 = s.getReg .x2 := (r5 .x2 (by decide)).trans e4
  obtain ⟨u7, k7, y7, hk7, hy7, g7, ⟨p7, r7, m7⟩, dp0⟩ := buildDp_spec codeAt_SG_build_dp0_only (t44.res.toState u5) rfl 0 (by decide)
    (fun a h1 h2 => by rw [show dpA 0 = 0x28000 from rfl] at h1 h2; rw [m6, m5 a (by omega), o4 a (by omega), hz a (by omega) (by omega)]) rfl rfl rfl rfl
  replace p7 : u7.pc = mP 49 := p7.trans (by change 4292#64 &&& ~~~1#64 = _; decide)
  have e7 : u7.getReg .x2 = s.getReg .x2 := (r7 .x2 (by decide)).trans e6
  generalize t44.res.toState u5 = v6 at *
  simp only [MemEqOutside, show dpA 0 = 0x28000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m7
  have o7 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat ∧ a.toNat < 0x10000 ∨ 0x40000 ≤ a.toNat → u7.getMem a = s.getMem a := fun a ha => by
    rw [m7 a (by omega), m6, m5 a (by omega), o4 a (by omega)]
  have q7 : ∀ a : Word, a.toNat < 0x10000 → u7.getMem a = v4.getMem a := fun a ha => by rw [m7 a (by omega), m6, m5 a (by omega)]
  have fx7 : Fixed u7 seed msg t3 := by
    refine ⟨⟨(o7 _ (by decide)).trans hsd.1, (o7 _ (by decide)).trans hsd.2⟩, fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi),
      fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi), fun k hk i hi => ?_, hlv.frame fun a ha => o7 a (by omega), cache.frame fun a ha => o7 a (by omega), fun l hl => ?_, ?_,
      ⟨fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r0 i hi),
       fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r1 i hi),
       fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r14 i hi),
       fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.mid i hi)⟩⟩
    · have upper := (ms_room.1 k hk).1
      have := htb k hk i hi
      rw [bv_ofNat_add] at this ⊢
      exact (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans this
    · have dp1' : DpInMem u7 (dpA 1) (htW 1) (htV 1) := fun k hk x hx => by
        have hx' : x ≤ 399 := hx
        rw [m7 _ (by rw [show dpA 1 = 0x10000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega), m6]; exact dp1 k hk x hx
      interval_cases l
      exacts [dp0, dp1', dp0, dpInMem_mono dp1' (by decide)]
    · exact ⟨(q7 _ (by decide)).trans top4.1, (q7 _ (by decide)).trans top4.2.1, ⟨(q7 _ (by decide)).trans top4.2.2.1.1, (q7 _ (by decide)).trans top4.2.2.1.2⟩,
        ⟨(q7 _ (by decide)).trans top4.2.2.2.1, (q7 _ (by decide)).trans top4.2.2.2.2⟩⟩
  have pr7 : SkPrfInMem u7 prf := ⟨(o7 _ (by decide)).trans hpr.1, (o7 _ (by decide)).trans hpr.2⟩
  -- the salt query
  have s8 : Steps signImage u7 20 20 (t49.res.toState u7) := m_steps 49 20 t49 (by decide) u7 p7 trivial
  have m8 : MemEqOutside [(0x1000, 0x1040)] u7 (t49.res.toState u7) := SymState.memEqOutside u7 _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [t49.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0
  refine ⟨t49.res.toState u7, _, _, ?_, ?_, ((((((((s1.trans g1).trans s2).trans s3).trans g3).trans s4).trans g5).trans s6).trans g7).trans s8, rfl, rfl, rfl, rfl, rfl, e7, ?_,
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
theorem salt0_run (img : MainCode) (s : MachineState) (hpc : s.pc = mP 69) {seed prf : BitVec 128} {msg : Message} {t3 : Scheme.Top} (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = 0x1000#64)
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = 0x1040#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (hq : hashInput s = wirePrfMsg prf msg)
    (hf : Fixed s seed msg t3) (hz : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → s.getMem a = 0) :
    SimRun signImage s (hQuery (wirePrfMsg prf msg)) 32 (fun t a c => c.cycles ≤ 161 ∧ Head t seed msg t3 (rOfAnsM a) M_FTS 0 0 {}) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have he : fetch signImage s = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_sg_start 69 0x00000073#32 rfl s hpc, decode_ecall]
  refine (SimRun.of_hash he h5 (hashArgumentsValid_of s _ _ 1 h10 h11 h12 le_rfl (by decide) (by decide) (by decide) (by decide)) hq).then_steps_var (M := 31) ?_
  rintro _ ans _ ⟨rfl, rfl⟩ _
  have hw := writeHash_getMem_words s ans
  rw [h12] at hw
  have hwo : MemEqOutside [(0x1040, 0x1060)] s (writeHash s ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [h12] <;> rintro rfl <;> revert hx <;> decide
  have hzp : (writeHash s ans).pc = mP 70 := by rw [writeHash_pc, hpc]; decide
  have z12 : (writeHash s ans).getReg .x12 = 0x1040#64 := (writeHash_getReg s ans _).trans h12
  have z2 : (writeHash s ans).getReg .x2 = BitVec.ofNat 64 RO_R0 := (writeHash_getReg s ans _).trans h2
  generalize writeHash s ans = z at *
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hwo
  have fz := hf.frame (t := z) fun a ha => hwo a (by unfold Prot at ha; omega)
  have s1 : Steps signImage z 4 4 (t70.res.toState z) := m_steps 70 4 t70 (by decide) z hzp (by
    simp only [Result.obligs, t70.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, z12]; decide)
  have e0 : (rOfAnsM ans).toNat = ans.toNat % 2 ^ SALT_BITS := by simp [rOfAnsM, SALT_BITS, BitVec.extractLsb'_toNat]
  have g8 : (t70.res.toState z).getReg .x8 = BitVec.ofNat 64 ((rOfAnsM ans).toNat % 2 ^ 64) := by
    change z.getMem (z.getReg .x12) = _
    rw [z12]; refine hw.1.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]; simp only [SALT_BITS] at *; omega
  have g9 : (t70.res.toState z).getReg .x9 = BitVec.ofNat 64 ((rOfAnsM ans).toNat / 2 ^ 64) := by
    change (z.getMem (z.getReg .x12 + 8#64) <<< SALT_SH) >>> SALT_SH = _
    rw [z12, hw.2.1]; refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; simp only [SALT_BITS, SALT_SH] at *; omega
  have sj : Steps signImage (t70.res.toState z) 1 1 (t74.res.toState (t70.res.toState z)) :=
    symRun_sound t74 img.jump _ rfl trivial
  have si : Steps signImage (t74.res.toState (t70.res.toState z)) 12 12
      (t161.res.toState (t74.res.toState (t70.res.toState z))) :=
    symRun_sound t161 img.init _ rfl (by simp only [Result.obligs, t161.res, Oblig.all, Oblig.holds, Addr.eval, E.eval])
  let v := t161.res.toState (t74.res.toState (t70.res.toState z))
  have vm : MemEqOutside [(0x740000, 0x740028)] z v := by
    change MemEqOutside _ (t74.res.toState (t70.res.toState z)) v
    exact SymState.memEqOutside _ _ fun kv hkv x hx => by
      have h0 := hx _ (List.mem_singleton.2 rfl)
      simp only [t161.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0
  have counts : ∀ i < 5, Retry.cell v (0x740000 + 8 * i) = 0#64 := by
    intro i hi; interval_cases i <;> rfl
  have x21 : v.getReg .x21 = 0x1380#64 := by
    change z.getReg .x12 + 0x340#64 = _
    rw [z12]; decide
  have sl : Steps signImage v 2 2 (t79.res.toState v) := m_steps 79 2 t79 (by decide) v rfl (by
    simp only [Result.obligs, t79.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x21]; decide)
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at vm
  have fv := fz.frame (t := v) fun a ha => vm a (by unfold Prot at ha; omega)
  have x22 : (t79.res.toState v).getReg .x22 = BitVec.ofNat 64 (TA t3 0 % HMSG_T) := by
    change v.getMem (v.getReg .x21) = _
    rw [x21]; exact fv.top.1
  have x23 : (t79.res.toState v).getReg .x23 = BitVec.ofNat 64 (TA t3 1 % HMSG_T) := by
    change v.getMem (v.getReg .x21 + 8#64) = _
    rw [x21]; exact fv.top.2.1
  have rg1 : ∀ t, (∀ r, r ∉ [Reg.x5, Reg.x6, Reg.x10] → t.getReg r = (t79.res.toState v).getReg r) → Regs t t3 (rOfAnsM ans) 0 0 := fun t ht =>
    ⟨(ht _ (by decide)).trans z2, (ht _ (by decide)).trans g8, (ht _ (by decide)).trans g9, ht _ (by decide), ht _ (by decide), ht _ (by decide), (ht _ (by decide)).trans x21,
      (ht _ (by decide)).trans x22, (ht _ (by decide)).trans x23⟩
  obtain ⟨t, s2, p2, b2, r2, m2⟩ := prep_run (t79.res.toState v) rfl msg fv.ms
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  have m2' : ∀ a : Word, a.toNat < 0x1000 ∨ 0x1040 ≤ a.toNat → t.getMem a = v.getMem a := m2
  have hz' : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = 0 := fun a h1 h2 => by rw [m2' a (by omega), vm a (by omega), hwo a (by omega), hz a h1 h2]
  refine ⟨_, _, t, ?_, (((s1.trans sj).trans si).trans sl).trans s2, ?_, ?_⟩
  · decide
  · change ORACLE_QUERY_RISCV_CYCLES * (wirePrfMsg prf msg).blocks + (19 + 12) ≤ 161
    rw [blocks_wirePrfMsg]; decide
  · rw [Head, if_neg (by decide)]
    have hb : ∀ (base n : Nat), 0x60000 ≤ base → base + n / 8 + 8 ≤ 0x70000 →
        ∀ i < n, Retry.bit t base i = false := by
      intro base n h1 h2 i hi
      unfold Retry.bit Retry.cell
      rw [hz' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; simp
    have h3 := hb 0x60000 512 (by decide) (by decide)
    have h2 := hb 0x61000 (2^18) (by decide) (by decide)
    refine ⟨p2, ⟨fv.frame fun a ha => m2' a (by unfold Prot at ha; omega), h3, h2, rg1 t r2⟩, b2,
      Retry.PrefixAt.empty h3 h2 fun i hi => ?_⟩
    unfold Retry.cell
    rw [m2' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact counts i hi

/-! ### Hybrid Cold + `HybRun` Init Wrappers (`mid_run_cold`, `salt0_run_hyb`) -/

section HybridInit

open ShrincsGolfCandidate.S2769.Machine.VmSafe
open ShrincsGolfCandidate.S2769.Machine.SgVm
open ShrincsGolfCandidate.S2769.Machine.HybridSafe
open ShrincsGolfCandidate.S2769.Machine.SgColdLib

theorem mid_run_cold (s : MachineState) (hpc : s.pc = mP 11) {seed prf : BitVec 128} {msg : Message} {t3 : Scheme.Top}
    (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf) (hms : MsgInMem s msg) (hro : RodataAt s) (htb : MsTabs s)
    (hlv : TopTreeAt s t3) (cache : SparseCacheAt s t3) (hmt : CodeW.Dig.M.MidTabAt s)
    (hz : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s.getMem a = 0) :
    ∃ t k cyc, k ≤ 43500 ∧ cyc ≤ 43500 ∧ ColdSteps s k cyc t ∧ t.pc = mP 69 ∧ t.getReg .x5 = 0#64 ∧
      t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧ t.getReg .x12 = 0x1040#64 ∧
      t.getReg .x2 = s.getReg .x2 ∧ hashInput t = wirePrfMsg prf msg ∧ Fixed t seed msg t3 ∧
      ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have n0 : NodeAt s 0x50040#64 t3.pair.1.val := VTAt.val hlv.pair.left
  have n1 : NodeAt s 0x50060#64 t3.pair.2.val := VTAt.val hlv.pair.right
  obtain ⟨b0, b1⟩ := pair_val hlv.pair.fit
  have s1 : ColdSteps s 14 14 (t11.res.toState s) := m_steps_cold 11 14 t11 (by decide) s hpc
    (by simp [Result.obligsSafe, t11.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  have hH : s.getMem 16776352#64 = BitVec.ofNat 64 HMSG_T := (hro 70 (by decide)).trans (by decide)
  have g0 : (t11.res.toState s).getReg .x10 = BitVec.ofNat 64 (rawTop t3 0) := by
    change s.getMem 0x50040#64 >>> 19 ||| s.getMem (0x50040#64 + 8#64) <<< 45 = _
    rw [n0.1, n0.2.1]; exact (shr19 b0).1
  have g1' : (t11.res.toState s).getReg .x11 = BitVec.ofNat 64 (rawTop t3 0 / 2 ^ 64) := by
    change s.getMem (0x50040#64 + 8#64) >>> 19 = _
    rw [n0.2.1]; exact (shr19 b0).2
  obtain ⟨u1, k1, y1, hk1, hy1, g1, p1, a1, a2, a3, r1, m1⟩ :=
    strip_run_cold (t11.res.toState s) rfl (x := rawTop t3 0) (rawTop_lt hlv.pair.fit) g0 g1' hH
  have x18 : u1.getReg .x18 = BitVec.ofNat 64 HMSG_T := (r1 _ (by decide)).trans hH
  have x19 : u1.getReg .x19 = 0x1380#64 := r1 _ (by decide)
  have x8 : u1.getReg .x8 = 0x50000#64 := r1 _ (by decide)
  have x2 : u1.getReg .x2 = s.getReg .x2 := r1 _ (by decide)
  replace m1 : ∀ a, u1.getMem a = s.getMem a := m1
  replace p1 : u1.pc = mP 25 := p1.trans (by change 4196#64 &&& ~~~1#64 = _; decide)
  generalize t11.res.toState s = v1 at *
  have s2 : ColdSteps u1 3 3 (t25.res.toState u1) := m_steps_cold 25 3 t25 (by decide) u1 p1 (by
    simp only [Result.obligsSafe, t25.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, x19]; decide)
  have m2 : ∀ a, (t25.res.toState u1).getMem a = if a = u1.getReg .x19 + 24#64 then u1.getReg .x11 else if a = u1.getReg .x19 + 16#64 then u1.getReg .x10 else
      if a = u1.getReg .x19 + 0#64 then u1.getReg .x12 else u1.getMem a := fun a => rfl
  have r2 : RegsPreserved [] u1 (t25.res.toState u1) := SymState.regsPreserved rfl u1 _
  have p2 : (t25.res.toState u1).pc = mP 28 := rfl
  rw [x19] at m2
  generalize t25.res.toState u1 = u2 at *
  have o2 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat → u2.getMem a = s.getMem a := fun a ha => by
    rw [m2, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m1]
  have s3 : ColdSteps u2 8 8 (t28.res.toState u2) := m_steps_cold 28 8 t28 (by decide) u2 p2 (by
    simp only [Result.obligsSafe, t28.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, r2 .x8 (by decide), x8]; decide)
  have c0 : (t28.res.toState u2).getReg .x10 = BitVec.ofNat 64 (rawTop t3 1) := by
    change u2.getMem (u2.getReg .x8 + 96#64) >>> 19 ||| u2.getMem (u2.getReg .x8 + 104#64) <<< 45 = _
    rw [r2 _ (by decide), x8, o2 _ (by decide), o2 _ (by decide), show s.getMem (0x50000#64 + 96#64) = _ from n1.1, show s.getMem (0x50000#64 + 104#64) = _ from n1.2.1]
    exact (shr19 b1).1
  have c1 : (t28.res.toState u2).getReg .x11 = BitVec.ofNat 64 (rawTop t3 1 / 2 ^ 64) := by
    change u2.getMem (u2.getReg .x8 + 104#64) >>> 19 = _
    rw [r2 _ (by decide), x8, o2 _ (by decide), show s.getMem (0x50000#64 + 104#64) = _ from n1.2.1]
    exact (shr19 b1).2
  have c2 : (t28.res.toState u2).getReg .x12 = BitVec.ofNat 64 HMSG_T := by
    change u2.getReg .x18 = _
    rw [r2 _ (by decide), x18]
  obtain ⟨u3, k3, y3, hk3, hy3, g3, p3, d1, d2, d3, r3, m3⟩ :=
    strip_run_cold (t28.res.toState u2) rfl (x := rawTop t3 1) (rawTop_lt hlv.pair.fit) c0 c1 c2
  have z19 : u3.getReg .x19 = 0x1380#64 := (r3 _ (by decide)).trans ((r2 .x19 (by decide)).trans x19)
  have z2 : u3.getReg .x2 = s.getReg .x2 := (r3 _ (by decide)).trans ((r2 .x2 (by decide)).trans x2)
  replace m3 : ∀ a, u3.getMem a = u2.getMem a := m3
  replace p3 : u3.pc = mP 36 := p3.trans (by change 4240#64 &&& ~~~1#64 = _; decide)
  generalize t28.res.toState u2 = v3 at *
  have s4 : ColdSteps u3 8 8 (t36.res.toState u3) := m_steps_cold 36 8 t36 (by decide) u3 p3 (by
    simp only [Result.obligsSafe, t36.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, z19]; decide)
  have m4 : ∀ a, (t36.res.toState u3).getMem a = if a = u3.getReg .x19 + 40#64 then u3.getReg .x11 else if a = u3.getReg .x19 + 32#64 then u3.getReg .x10 else
      if a = u3.getReg .x19 + 8#64 then u3.getReg .x12 else u3.getMem a := fun a => rfl
  rw [z19] at m4
  have e4 : (t36.res.toState u3).getReg .x2 = s.getReg .x2 := z2
  have o4 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat → (t36.res.toState u3).getMem a = s.getMem a := fun a ha => by
    rw [m4, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m3, o2 a ha]
  have top4 : TopAt (t36.res.toState u3) t3 := by
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [m4]
    · exact (m3 _).trans ((m2 _).trans a3)
    · exact d3
    · exact (m3 _).trans ((m2 _).trans a1)
    · exact (m3 _).trans ((m2 _).trans a2)
    · exact d1
    · exact d2
  obtain ⟨u5, k5, y5, hk5, hy5, g5, ⟨p5, r5, m5⟩, dp1⟩ := buildDp_cold (t36.res.toState u3) rfl 1 (by decide)
    (fun a h1 h2 => by rw [show dpA 1 = 0x10000 from rfl] at h1 h2; rw [o4 a (by omega), hz a (by omega) (by omega)]) rfl rfl rfl rfl
  replace p5 : u5.pc = mP 44 := p5.trans (by change 4272#64 &&& ~~~1#64 = _; decide)
  generalize t36.res.toState u3 = v4 at *
  simp only [MemEqOutside, show dpA 1 = 0x10000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m5
  have s6 : ColdSteps u5 5 5 (t44.res.toState u5) := m_steps_cold 44 5 t44 (by decide) u5 p5
    (by simp [Result.obligsSafe, t44.res, Oblig.allSafe])
  have m6 : ∀ a, (t44.res.toState u5).getMem a = u5.getMem a := fun a => rfl
  have e6 : (t44.res.toState u5).getReg .x2 = s.getReg .x2 := (r5 .x2 (by decide)).trans e4
  obtain ⟨u7, k7, y7, hk7, hy7, g7, ⟨p7, r7, m7⟩, dp0⟩ := buildDp_cold (t44.res.toState u5) rfl 0 (by decide)
    (fun a h1 h2 => by rw [show dpA 0 = 0x28000 from rfl] at h1 h2; rw [m6, m5 a (by omega), o4 a (by omega), hz a (by omega) (by omega)]) rfl rfl rfl rfl
  replace p7 : u7.pc = mP 49 := p7.trans (by change 4292#64 &&& ~~~1#64 = _; decide)
  have e7 : u7.getReg .x2 = s.getReg .x2 := (r7 .x2 (by decide)).trans e6
  generalize t44.res.toState u5 = v6 at *
  simp only [MemEqOutside, show dpA 0 = 0x28000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m7
  have o7 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat ∧ a.toNat < 0x10000 ∨ 0x40000 ≤ a.toNat → u7.getMem a = s.getMem a := fun a ha => by
    rw [m7 a (by omega), m6, m5 a (by omega), o4 a (by omega)]
  have q7 : ∀ a : Word, a.toNat < 0x10000 → u7.getMem a = v4.getMem a := fun a ha => by rw [m7 a (by omega), m6, m5 a (by omega)]
  have fx7 : Fixed u7 seed msg t3 := by
    refine ⟨⟨(o7 _ (by decide)).trans hsd.1, (o7 _ (by decide)).trans hsd.2⟩, fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi),
      fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi), fun k hk i hi => ?_, hlv.frame fun a ha => o7 a (by omega), cache.frame fun a ha => o7 a (by omega), fun l hl => ?_, ?_,
      ⟨fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r0 i hi),
       fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r1 i hi),
       fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r14 i hi),
       fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.mid i hi)⟩⟩
    · have upper := (ms_room.1 k hk).1
      have := htb k hk i hi
      rw [bv_ofNat_add] at this ⊢
      exact (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans this
    · have dp1' : DpInMem u7 (dpA 1) (htW 1) (htV 1) := fun k hk x hx => by
        have hx' : x ≤ 399 := hx
        rw [m7 _ (by rw [show dpA 1 = 0x10000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega), m6]; exact dp1 k hk x hx
      interval_cases l
      exacts [dp0, dp1', dp0, dpInMem_mono dp1' (by decide)]
    · exact ⟨(q7 _ (by decide)).trans top4.1, (q7 _ (by decide)).trans top4.2.1, ⟨(q7 _ (by decide)).trans top4.2.2.1.1, (q7 _ (by decide)).trans top4.2.2.1.2⟩,
        ⟨(q7 _ (by decide)).trans top4.2.2.2.1, (q7 _ (by decide)).trans top4.2.2.2.2⟩⟩
  have pr7 : SkPrfInMem u7 prf := ⟨(o7 _ (by decide)).trans hpr.1, (o7 _ (by decide)).trans hpr.2⟩
  have s8 : ColdSteps u7 20 20 (t49.res.toState u7) := m_steps_cold 49 20 t49 (by decide) u7 p7
    (by simp [Result.obligsSafe, t49.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  have m8 : MemEqOutside [(0x1000, 0x1040)] u7 (t49.res.toState u7) := SymState.memEqOutside u7 _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [t49.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0
  refine ⟨t49.res.toState u7, _, _, ?_, ?_, ((((((((s1.trans g1).trans s2).trans s3).trans g3).trans s4).trans g5).trans s6).trans g7).trans s8, rfl, rfl, rfl, rfl, rfl, e7, ?_,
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

/-- **Salt** (cold VM): from the hash call at `mP 69` to the first digest at `mP 93`. -/
theorem salt0_run_hyb (img : MainCode) (s : MachineState) (hpc : s.pc = mP 69) {seed prf : BitVec 128} {msg : Message} {t3 : Scheme.Top}
    (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = 0x1000#64) (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = 0x1040#64)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (hq : hashInput s = wirePrfMsg prf msg) (hf : Fixed s seed msg t3)
    (hz : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → s.getMem a = 0) :
    HybRun s (hQuery (wirePrfMsg prf msg)) 700 (fun t a c => c.cycles ≤ 900 ∧ Head t seed msg t3 (rOfAnsM a) M_FTS 0 0 {}) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have he : fetch signImage s = some (.base .ECALL) := by
    rw [CodeAt.fetch_at codeAt_SG_sg_start 69 0x00000073#32 rfl s hpc, decode_ecall]
  have hcold : ColdPC s.pc := by rw [hpc]; unfold ColdPC; decide
  have hsafe : SafeHash s := by
    refine ⟨?_, ?_⟩
    · rw [h10, h11]; left; unfold VM_LO; decide
    · rw [h12]; left; unfold VM_LO; decide
  have h1 := HybRun.of_hash he h5
    (hashArgumentsValid_of s _ _ 1 h10 h11 h12 le_rfl (by decide) (by decide) (by decide) (by decide)) hsafe hcold hq
  refine (HybRun.then_steps_var h1 (M := 31) (Q := fun t a c => c.cycles ≤ 900 ∧ Head t seed msg t3 (rOfAnsM a) M_FTS 0 0 {}) ?_).conseq (by decide) (fun _ _ _ h _ => h)
  rintro _ ans c ⟨rfl, _, hc_c, _, _⟩ _
  have hw := writeHash_getMem_words s ans
  rw [h12] at hw
  have hwo : MemEqOutside [(0x1040, 0x1060)] s (writeHash s ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [h12] <;> rintro rfl <;> revert hx <;> decide
  have hzp : (writeHash s ans).pc = mP 70 := by rw [writeHash_pc, hpc]; decide
  have z12 : (writeHash s ans).getReg .x12 = 0x1040#64 := (writeHash_getReg s ans _).trans h12
  have z2 : (writeHash s ans).getReg .x2 = BitVec.ofNat 64 RO_R0 := (writeHash_getReg s ans _).trans h2
  generalize writeHash s ans = z at *
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hwo
  have fz := hf.frame (t := z) fun a ha => hwo a (by unfold Prot at ha; omega)
  have s1 : ColdSteps z 4 4 (t70.res.toState z) := m_steps_cold 70 4 t70 (by decide) z hzp (by
    simp only [Result.obligsSafe, t70.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, z12]; decide)
  have e0 : (rOfAnsM ans).toNat = ans.toNat % 2 ^ SALT_BITS := by simp [rOfAnsM, SALT_BITS, BitVec.extractLsb'_toNat]
  have g8 : (t70.res.toState z).getReg .x8 = BitVec.ofNat 64 ((rOfAnsM ans).toNat % 2 ^ 64) := by
    change z.getMem (z.getReg .x12) = _
    rw [z12]; refine hw.1.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]; simp only [SALT_BITS] at *; omega
  have g9 : (t70.res.toState z).getReg .x9 = BitVec.ofNat 64 ((rOfAnsM ans).toNat / 2 ^ 64) := by
    change (z.getMem (z.getReg .x12 + 8#64) <<< SALT_SH) >>> SALT_SH = _
    rw [z12, hw.2.1]; refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; simp only [SALT_BITS, SALT_SH] at *; omega
  have sj : ColdSteps (t70.res.toState z) 1 1 (t74.res.toState (t70.res.toState z)) :=
    symRun_cold_sound t74 img.jump _ rfl (by simp [Result.obligsSafe, t74.res, Oblig.allSafe])
  have si : ColdSteps (t74.res.toState (t70.res.toState z)) 12 12
      (t161.res.toState (t74.res.toState (t70.res.toState z))) :=
    symRun_cold_sound t161 img.init _ rfl (by simp [Result.obligsSafe, t161.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval])
  let v := t161.res.toState (t74.res.toState (t70.res.toState z))
  have vm : MemEqOutside [(0x740000, 0x740028)] z v := by
    change MemEqOutside _ (t74.res.toState (t70.res.toState z)) v
    exact SymState.memEqOutside _ _ fun kv hkv x hx => by
      have h0 := hx _ (List.mem_singleton.2 rfl)
      simp only [t161.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0
  have counts : ∀ i < 5, Retry.cell v (0x740000 + 8 * i) = 0#64 := by
    intro i hi; interval_cases i <;> rfl
  have x21 : v.getReg .x21 = 0x1380#64 := by
    change z.getReg .x12 + 0x340#64 = _
    rw [z12]; decide
  have sl : ColdSteps v 2 2 (t79.res.toState v) := m_steps_cold 79 2 t79 (by decide) v rfl (by
    simp only [Result.obligsSafe, t79.res, Oblig.allSafe, Oblig.holdsSafe, Addr.eval, E.eval, x21]; decide)
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at vm
  have fv := fz.frame (t := v) fun a ha => vm a (by unfold Prot at ha; omega)
  have x22 : (t79.res.toState v).getReg .x22 = BitVec.ofNat 64 (TA t3 0 % HMSG_T) := by
    change v.getMem (v.getReg .x21) = _
    rw [x21]; exact fv.top.1
  have x23 : (t79.res.toState v).getReg .x23 = BitVec.ofNat 64 (TA t3 1 % HMSG_T) := by
    change v.getMem (v.getReg .x21 + 8#64) = _
    rw [x21]; exact fv.top.2.1
  have rg1 : ∀ t, (∀ r, r ∉ [Reg.x5, Reg.x6, Reg.x10] → t.getReg r = (t79.res.toState v).getReg r) → Regs t t3 (rOfAnsM ans) 0 0 := fun t ht =>
    ⟨(ht _ (by decide)).trans z2, (ht _ (by decide)).trans g8, (ht _ (by decide)).trans g9, ht _ (by decide), ht _ (by decide), ht _ (by decide), (ht _ (by decide)).trans x21,
      (ht _ (by decide)).trans x22, (ht _ (by decide)).trans x23⟩
  obtain ⟨t, s2, p2, b2, r2, m2⟩ := prep_run_cold (t79.res.toState v) rfl msg fv.ms
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  have m2' : ∀ a : Word, a.toNat < 0x1000 ∨ 0x1040 ≤ a.toNat → t.getMem a = v.getMem a := m2
  have hz' : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = 0 := fun a h1 h2 => by rw [m2' a (by omega), vm a (by omega), hwo a (by omega), hz a h1 h2]
  refine ⟨_, _, t, by decide, (((s1.trans sj).trans si).trans sl).trans s2, fun hk' hc' _ hhc' => ⟨?_, ?_⟩⟩
  · rw [blocks_wirePrfMsg] at hc_c
    simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hc_c ⊢; omega
  · rw [Head, if_neg (by decide)]
    have hb : ∀ (base n : Nat), 0x60000 ≤ base → base + n / 8 + 8 ≤ 0x70000 →
        ∀ i < n, Retry.bit t base i = false := by
      intro base n h1 h2 i hi
      unfold Retry.bit Retry.cell
      rw [hz' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; simp
    have h3 := hb 0x60000 512 (by decide) (by decide)
    have h2 := hb 0x61000 (2^18) (by decide) (by decide)
    refine ⟨p2, ⟨fv.frame fun a ha => m2' a (by unfold Prot at ha; omega), h3, h2, rg1 t r2⟩, b2,
      Retry.PrefixAt.empty h3 h2 fun i hi => ?_⟩
    unfold Retry.cell
    rw [m2' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact counts i hi

end HybridInit

end ShrincsGolfCandidate.S2769.Machine.SgTop
