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
open ShrincsGolfCandidate.S2769.Machine.GpRun

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

shrincs_block t0 := symRun {} (mC 1 11) (mP 1) 60
shrincs_block t10 := symRun {} (mC 12 1) (mP 12) 60
shrincs_block t11 := symRunGP3 {} GpRun.GP3 (mC 13 12) (mP 13) 60

theorem m_stepsGP3 {cfg : Config} (i n : Nat) {r : Result} (h : symRunGP3 cfg GpRun.GP3 (mC i n) (mP i) 60 = some r) (hin : i + n ≤ CODE_sg_start.length) (s : MachineState)
    (hpc : s.pc = mP i) (hgp : GpRun.Gp3Ok GpRun.GP3 s) (ho : r.obligs s) : Steps signImage s r.steps r.cycles (r.toState s) :=
  symRunGP3_sound h (CodeAt.sub codeAt_SG_sg_start i n hin) s hpc hgp ho
shrincs_block tLoop := symRun {} (mC 25 7) (mP 25) 60
shrincs_block tIter1 := symRun {} (mC 17 8) (mP 17) 60
shrincs_block tDp1 := symRun {} (mC 32 5) (mP 32) 60
shrincs_block t44 := symRun {} (mC 37 4) (mP 37) 60
shrincs_block tSalt0A := symRun {} (mC 41 2) (mP 41) 60
shrincs_block tSalt0B := symRun {} (mC 43 3) (mP 43) 60
shrincs_block t70 := symRun {} (mC 46 9) (mP 46) 60

/-- A node without its 19 low bits, in two registers. -/
theorem shr19 {nd : Node} (h : InMerkle nd) : nodeLo0 nd >>> 19 ||| nodeLo1 nd <<< 45 = BitVec.ofNat 64 (nd.toNat / 2 ^ 19) ∧
    nodeLo1 nd >>> 19 = BitVec.ofNat 64 (nd.toNat / 2 ^ 19 / 2 ^ 64) := by
  have h : nd.toNat < 136 * 2 ^ 120 := h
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
theorem TA_lt {t3 : Scheme.Top} {i : Nat} (h : FitPair (htShape 3) t3.pair) : TA t3 i < 2 ^ 128 := by
  have hb : ∀ x : Node, InMerkle x → x.toNat / 2 ^ mBit 3 1 < 2 ^ 128 := fun x hx => lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hx (by decide))
  unfold TA; split
  exacts [hb _ (pair_val h).1, hb _ (pair_val h).2]

/-- Everything between the top tree and the salt. -/
theorem mid_run (s : MachineState) (hpc : s.pc = mP 13) (hgp : GpRun.GpOk GpRun.GP3 GpRun.GP4 s) {seed prf : BitVec 128} {msg : Message} {t3 : Scheme.Top} (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf)
    (hms : MsgInMem s msg) (hro : RodataAt s) (htb : MsTabs s) (hlv : TopTreeAt s t3) (hmt : CodeW.Dig.M.MidTabAt s) (hz : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s.getMem a = 0) :
    ∃ t k cyc, k ≤ 43900 ∧ cyc ≤ 43900 ∧ Steps signImage s k cyc t ∧ t.pc = mP 143 ∧ t.getReg .x1 = mP 46 ∧ t.getReg .x21 = 0x13b0#64 ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧
      t.getReg .x12 = 0x1040#64 ∧ t.getReg .x2 = s.getReg .x2 ∧ GpRun.GpOk GpRun.GP3 GpRun.GP4 t ∧ hashInput t = wirePrfMsg prf msg ∧ Fixed t seed msg t3 ∧
      ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have n0 : NodeAt s 0x50040#64 t3.pair.1.val := VTAt.val hlv.pair.left
  have n1 : NodeAt s 0x50060#64 t3.pair.2.val := VTAt.val hlv.pair.right
  obtain ⟨b0, b1⟩ := pair_val hlv.pair.fit
  -- first division
  have s1 : Steps signImage s 12 12 (t11.res.toState s) := m_stepsGP3 13 12 t11 (by decide) s hpc hgp.1 trivial
  have r11_3 : (t11.res.toState s).getReg .x3 = GpRun.GP3 := rfl
  have r11_4 : (t11.res.toState s).getReg .x4 = GpRun.GP4 := by change s.getReg .x4 = _; exact hgp.2
  have hH : s.getMem 16776352#64 = BitVec.ofNat 64 HMSG_T := (hro 70 (by decide)).trans (by decide)
  have g0 : (t11.res.toState s).getReg .x10 = BitVec.ofNat 64 (TA t3 0) := by
    change s.getMem 0x50040#64 >>> 19 ||| s.getMem (0x50040#64 + 8#64) <<< 45 = _
    rw [n0.1, n0.2.1]; exact (shr19 b0).1
  have g1' : (t11.res.toState s).getReg .x11 = BitVec.ofNat 64 (TA t3 0 / 2 ^ 64) := by
    change s.getMem (0x50040#64 + 8#64) >>> 19 = _
    rw [n0.2.1]; exact (shr19 b0).2
  obtain ⟨u1, k1, y1, hk1, hy1, g1, p1, a1, a2, a3, r1, m1⟩ := div_run (t11.res.toState s) rfl (x := TA t3 0) (TA_lt hlv.pair.fit) g0 g1' hH
  have x18 : u1.getReg .x18 = BitVec.ofNat 64 HMSG_T := (r1 _ (by decide)).trans hH
  have x21 : u1.getReg .x21 = 0x1380#64 := r1 _ (by decide)
  have x8 : u1.getReg .x8 = 0x50000#64 := r1 _ (by decide)
  have x2 : u1.getReg .x2 = s.getReg .x2 := r1 _ (by decide)
  replace m1 : ∀ a, u1.getMem a = s.getMem a := m1
  replace p1 : u1.pc = mP 25 := p1.trans (by change mP 25 &&& ~~~1#64 = _; decide)
  generalize t11.res.toState s = v1 at *
  -- iter 0 store & loop back to mP 17
  have s2 : Steps signImage u1 7 7 (tLoop.res.toState u1) := m_steps 25 7 tLoop (by decide) u1 p1 (by
    simp only [Result.obligs, tLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x21]; decide)
  have m2 : ∀ a, (tLoop.res.toState u1).getMem a = if a = u1.getReg .x21 + 16#64 then u1.getReg .x11 else if a = u1.getReg .x21 + 8#64 then u1.getReg .x10 else
      if a = u1.getReg .x21 + 0#64 then u1.getReg .x12 else u1.getMem a := fun a => rfl
  have r2 : RegsPreserved [.x5, .x8, .x21] u1 (tLoop.res.toState u1) := SymState.regsPreserved rfl u1 _
  have p2 : (tLoop.res.toState u1).pc = mP 17 := by
    change (if ((u1.getReg .x21 + 24#64) &&& 8#64) != 0#64 then mP 17 else mP 32) = _
    rw [x21]; decide
  have u2x8 : (tLoop.res.toState u1).getReg .x8 = 0x50020#64 := by
    change u1.getReg .x8 + 32#64 = _; rw [x8]; decide
  have u2x21 : (tLoop.res.toState u1).getReg .x21 = 0x1398#64 := by
    change u1.getReg .x21 + 24#64 = _; rw [x21]; decide
  rw [x21] at m2
  generalize tLoop.res.toState u1 = u2 at *
  have o2 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat → u2.getMem a = s.getMem a := fun a ha => by
    rw [m2, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m1]
  -- second division
  have s3 : Steps signImage u2 8 8 (tIter1.res.toState u2) := m_steps 17 8 tIter1 (by decide) u2 p2 (by
    simp only [Result.obligs, tIter1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u2x8]; decide)
  have c0 : (tIter1.res.toState u2).getReg .x10 = BitVec.ofNat 64 (TA t3 1) := by
    change u2.getMem (u2.getReg .x8 + 64#64) >>> 19 ||| u2.getMem (u2.getReg .x8 + 72#64) <<< 45 = _
    rw [u2x8, o2 _ (by decide), o2 _ (by decide),
      show s.getMem (0x50020#64 + 64#64) = _ from n1.1, show s.getMem (0x50020#64 + 72#64) = _ from n1.2.1]
    exact (shr19 b1).1
  have c1 : (tIter1.res.toState u2).getReg .x11 = BitVec.ofNat 64 (TA t3 1 / 2 ^ 64) := by
    change u2.getMem (u2.getReg .x8 + 72#64) >>> 19 = _
    rw [u2x8, o2 _ (by decide), show s.getMem (0x50020#64 + 72#64) = _ from n1.2.1]
    exact (shr19 b1).2
  have c2 : (tIter1.res.toState u2).getReg .x12 = BitVec.ofNat 64 HMSG_T := by
    change u2.getReg .x18 = _
    rw [r2 _ (by decide), x18]
  obtain ⟨u3, k3, y3, hk3, hy3, g3, p3, d1, d2, d3, r3, m3⟩ := div_run (tIter1.res.toState u2) rfl (x := TA t3 1) (TA_lt hlv.pair.fit) c0 c1 c2
  have z21 : u3.getReg .x21 = 0x1398#64 := (r3 _ (by decide)).trans u2x21
  have z2 : u3.getReg .x2 = s.getReg .x2 := (r3 _ (by decide)).trans ((r2 .x2 (by decide)).trans x2)
  have z3 : u3.getReg .x3 = GpRun.GP3 := (r3 _ (by decide)).trans ((r2 .x3 (by decide)).trans ((r1 _ (by decide)).trans r11_3))
  have z4 : u3.getReg .x4 = GpRun.GP4 := (r3 _ (by decide)).trans ((r2 .x4 (by decide)).trans ((r1 _ (by decide)).trans r11_4))
  replace m3 : ∀ a, u3.getMem a = u2.getMem a := m3
  replace p3 : u3.pc = mP 25 := p3.trans (by change mP 25 &&& ~~~1#64 = _; decide)
  generalize tIter1.res.toState u2 = v3 at *
  -- iter 1 store & exit loop to mP 32 (with s5 = 0x13b0)
  have s4a : Steps signImage u3 7 7 (tLoop.res.toState u3) := m_steps 25 7 tLoop (by decide) u3 p3 (by
    simp only [Result.obligs, tLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, z21]; decide)
  have m4a : ∀ a, (tLoop.res.toState u3).getMem a = if a = u3.getReg .x21 + 16#64 then u3.getReg .x11 else if a = u3.getReg .x21 + 8#64 then u3.getReg .x10 else
      if a = u3.getReg .x21 + 0#64 then u3.getReg .x12 else u3.getMem a := fun a => rfl
  rw [z21] at m4a
  have p4a : (tLoop.res.toState u3).pc = mP 32 := by
    change (if ((u3.getReg .x21 + 24#64) &&& 8#64) != 0#64 then mP 17 else mP 32) = _
    rw [z21]; decide
  have e4a21 : (tLoop.res.toState u3).getReg .x21 = 0x13b0#64 := by
    change u3.getReg .x21 + 24#64 = _; rw [z21]; decide
  have e4a2 : (tLoop.res.toState u3).getReg .x2 = s.getReg .x2 := z2
  -- first build_dp0_only call
  have s4b : Steps signImage (tLoop.res.toState u3) 5 5 (tDp1.res.toState (tLoop.res.toState u3)) := m_steps 32 5 tDp1 (by decide) _ p4a trivial
  have s4 := s4a.trans s4b
  have m4 : ∀ a, (tDp1.res.toState (tLoop.res.toState u3)).getMem a = (tLoop.res.toState u3).getMem a := fun _ => rfl
  have e4 : (tDp1.res.toState (tLoop.res.toState u3)).getReg .x2 = s.getReg .x2 := e4a2
  have e4_21 : (tDp1.res.toState (tLoop.res.toState u3)).getReg .x21 = 0x13b0#64 := e4a21
  have e4_3 : (tDp1.res.toState (tLoop.res.toState u3)).getReg .x3 = GpRun.GP3 := z3
  have e4_4 : (tDp1.res.toState (tLoop.res.toState u3)).getReg .x4 = GpRun.GP4 := z4
  have o4 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat → (tDp1.res.toState (tLoop.res.toState u3)).getMem a = s.getMem a := fun a ha => by
    change (tLoop.res.toState u3).getMem a = _
    rw [m4a, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m3, o2 a ha]
  have top4 : TopAt (tDp1.res.toState (tLoop.res.toState u3)) t3 := by
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> (change (tLoop.res.toState u3).getMem _ = _; rw [m4a])
    · exact (m3 _).trans ((m2 _).trans a3)
    · exact d3
    · exact (m3 _).trans ((m2 _).trans a1)
    · exact (m3 _).trans ((m2 _).trans a2)
    · exact d1
    · exact d2
  obtain ⟨u5, k5, y5, hk5, hy5, g5, ⟨p5, r5, m5⟩, dp1, a5⟩ := buildDp_spec11 codeAt_SG_build_dp0_only (tDp1.res.toState (tLoop.res.toState u3)) rfl 1 (by decide)
    (fun a h1 h2 => by rw [show dpA 1 = 0x10000 from rfl] at h1 h2; rw [o4 a (by omega), hz a (by omega) (by omega)]) rfl rfl rfl rfl
  rw [show WDp.dpCost 1 = 19250 from rfl] at hk5 hy5
  replace p5 : u5.pc = mP 37 := p5.trans (by change mP 37 &&& ~~~1#64 = _; decide)
  have e5_21 : u5.getReg .x21 = 0x13b0#64 := (r5 .x21 (by decide)).trans e4_21
  generalize tDp1.res.toState (tLoop.res.toState u3) = v4 at *
  simp only [MemEqOutside, show dpA 1 = 0x10000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m5
  -- second table
  have s6 : Steps signImage u5 4 4 (t44.res.toState u5) := m_steps 37 4 t44 (by decide) u5 p5 trivial
  have m6 : ∀ a, (t44.res.toState u5).getMem a = u5.getMem a := fun a => rfl
  have e6 : (t44.res.toState u5).getReg .x2 = s.getReg .x2 := (r5 .x2 (by decide)).trans e4
  have e6_3 : (t44.res.toState u5).getReg .x3 = GpRun.GP3 := (r5 .x3 (by decide)).trans e4_3
  have e6_4 : (t44.res.toState u5).getReg .x4 = GpRun.GP4 := (r5 .x4 (by decide)).trans e4_4
  have e6_21 : (t44.res.toState u5).getReg .x21 = 0x13b0#64 := e5_21
  obtain ⟨u7, k7, y7, hk7, hy7, g7, ⟨p7, r7, m7⟩, dp0⟩ := buildDp_spec codeAt_SG_build_dp0_only (t44.res.toState u5) rfl 0 (by decide)
    (fun a h1 h2 => by rw [show dpA 0 = 0x28000 from rfl] at h1 h2; rw [m6, m5 a (by omega), o4 a (by omega), hz a (by omega) (by omega)]) rfl a5 rfl rfl
  rw [show WDp.dpCost 0 = 23100 from rfl] at hk7 hy7
  replace p7 : u7.pc = mP 41 := p7.trans (by change mP 41 &&& ~~~1#64 = _; decide)
  have e7 : u7.getReg .x2 = s.getReg .x2 := (r7 .x2 (by decide)).trans e6
  have e7_3 : u7.getReg .x3 = GpRun.GP3 := (r7 .x3 (by decide)).trans e6_3
  have e7_4 : u7.getReg .x4 = GpRun.GP4 := (r7 .x4 (by decide)).trans e6_4
  have e7_21 : u7.getReg .x21 = 0x13b0#64 := (r7 .x21 (by decide)).trans e6_21
  generalize t44.res.toState u5 = v6 at *
  simp only [MemEqOutside, show dpA 0 = 0x28000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m7
  have o7 : ∀ a : Word, a.toNat < 0x1380 ∨ 0x13b0 ≤ a.toNat ∧ a.toNat < 0x10000 ∨ 0x40000 ≤ a.toNat → u7.getMem a = s.getMem a := fun a ha => by
    rw [m7 a (by omega), m6, m5 a (by omega), o4 a (by omega)]
  have q7 : ∀ a : Word, a.toNat < 0x10000 → u7.getMem a = v4.getMem a := fun a ha => by rw [m7 a (by omega), m6, m5 a (by omega)]
  have fx7 : Fixed u7 seed msg t3 := by
    refine ⟨⟨(o7 _ (by decide)).trans hsd.1, (o7 _ (by decide)).trans hsd.2⟩, fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi),
      fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi), fun k hk i hi => ?_, hlv.frame fun a ha => o7 a (by omega), fun l hl => ?_, ?_,
      ⟨fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r0 i hi),
       fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r1 i hi),
       fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.r14 i hi),
       fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hmt.mid i hi)⟩⟩
    · have := htb k hk i hi
      rw [bv_ofNat_add] at this ⊢
      exact (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans this
    · have dp1' : DpInMem u7 (dpA 1) (htW 1) (htV 1) := fun k hk x hx => by
        have hx' : x ≤ 399 := hx
        rw [m7 _ (by rw [show dpA 1 = 0x10000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega), m6]; exact dp1 k hk x hx
      interval_cases l
      exacts [dp0, dp1', dpInMem_mono dp0 (by decide), dp1']
    · exact ⟨(q7 _ (by decide)).trans top4.1, (q7 _ (by decide)).trans top4.2.1, ⟨(q7 _ (by decide)).trans top4.2.2.1.1, (q7 _ (by decide)).trans top4.2.2.1.2⟩,
        ⟨(q7 _ (by decide)).trans top4.2.2.2.1, (q7 _ (by decide)).trans top4.2.2.2.2⟩⟩
  have pr7 : SkPrfInMem u7 prf := ⟨(o7 _ (by decide)).trans hpr.1, (o7 _ (by decide)).trans hpr.2⟩
  -- the salt query via sg_prep_msg and sg_hash_r
  have s8a : Steps signImage u7 2 2 (tSalt0A.res.toState u7) := m_steps 41 2 tSalt0A (by decide) u7 p7 trivial
  have r8a : RegsPreserved [.x1, .x5] u7 (tSalt0A.res.toState u7) := SymState.regsPreserved rfl u7 _
  obtain ⟨u8, s8b, p8b, _, b0, bm, b7, r8b, m8b⟩ := prep_msg_run (tSalt0A.res.toState u7) rfl 2#64 rfl msg fx7.ms
  have s8c : Steps signImage u8 3 3 (tSalt0B.res.toState u8) := m_steps 43 3 tSalt0B (by decide) u8 (p8b.trans (by change mP 43 &&& ~~~1#64 = _; decide)) trivial
  have r8c : RegsPreserved [.x1, .x6, .x7] u8 (tSalt0B.res.toState u8) := SymState.regsPreserved rfl u8 _
  have g6 : (tSalt0B.res.toState u8).getReg .x6 = prf.extractLsb' 0 64 := by
    change u8.getMem 0#64 = _; exact (m8b 0#64 (by decide)).trans pr7.1
  have g7' : (tSalt0B.res.toState u8).getReg .x7 = prf.extractLsb' 64 64 := by
    change u8.getMem 8#64 = _; exact (m8b 8#64 (by decide)).trans pr7.2
  obtain ⟨u9, s8d, p8d, v5, v10, v11, v12, r8d, w1, w2, m8d⟩ := hash_r_run (tSalt0B.res.toState u8) rfl _ _ g6 g7'
  have m8 : MemEqOutside [(0x1000, 0x1040)] u7 u9 := fun a ha => by
    have h0 := ha _ (List.mem_singleton.2 rfl)
    rw [m8d a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)]
    exact m8b a (by simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  have e9_2 : u9.getReg .x2 = s.getReg .x2 :=
    (r8d .x2 (by decide)).trans ((r8c .x2 (by decide)).trans ((r8b .x2 (by decide)).trans ((r8a .x2 (by decide)).trans e7)))
  have e9_gp : GpRun.GpOk GpRun.GP3 GpRun.GP4 u9 :=
    ⟨(r8d .x3 (by decide)).trans ((r8c .x3 (by decide)).trans ((r8b .x3 (by decide)).trans ((r8a .x3 (by decide)).trans e7_3))),
     (r8d .x4 (by decide)).trans ((r8c .x4 (by decide)).trans ((r8b .x4 (by decide)).trans ((r8a .x4 (by decide)).trans e7_4)))⟩
  have e9_21 : u9.getReg .x21 = 0x13b0#64 :=
    (r8d .x21 (by decide)).trans ((r8c .x21 (by decide)).trans ((r8b .x21 (by decide)).trans ((r8a .x21 (by decide)).trans e7_21)))
  refine ⟨u9, _, _, ?_, ?_, (((((((((((s1.trans g1).trans s2).trans s3).trans g3).trans s4).trans g5).trans s6).trans g7).trans s8a).trans s8b).trans s8c).trans s8d,
    p8d, r8d .x1 (by decide), e9_21, v5, v10, v11, v12, e9_2, e9_gp, ?_, fx7.frame fun a ha => m8 a ?_, fun a h1 h2 => (m8 a ?_).trans (o7 a (by omega))⟩
  · omega
  · omega
  · unfold wirePrfMsg
    apply hashInput_eq_mkQuery _ 0x1000 1 le_rfl _ v10 v11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (m8d _ (by decide)).trans b0
    · exact w1
    · exact w2
    · exact (m8d _ (by decide)).trans (bm 0 (by decide))
    · exact (m8d _ (by decide)).trans (bm 1 (by decide))
    · exact (m8d _ (by decide)).trans (bm 2 (by decide))
    · exact (m8d _ (by decide)).trans (bm 3 (by decide))
    · exact (m8d _ (by decide)).trans b7
  · unfold Prot at ha; simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega

/-- **Salt**: from the hash call to the first digest. -/
theorem salt0_run (s : MachineState) (hpc : s.pc = mP 143) (hgp : GpRun.GpOk GpRun.GP3 GpRun.GP4 s) {seed prf : BitVec 128} {msg : Message} {t3 : Scheme.Top}
    (h1 : s.getReg .x1 = mP 46) (h21 : s.getReg .x21 = 0x13b0#64) (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = 0x1000#64)
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = 0x1040#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_R0) (hq : hashInput s = wirePrfMsg prf msg)
    (hf : Fixed s seed msg t3) (hz : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → s.getMem a = 0) :
    SimRun signImage s (hQuery (wirePrfMsg prf msg)) 26 (fun t a c => c.cycles ≤ 156 ∧ Head t seed msg t3 (rOfAns a) M_FTS 0 0 [] []) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe7f0 := rfl
  have h0 : RO_R0 = 0xffe4f0 := rfl
  have he : fetch signImage s = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_sg_start 143 0x00000073#32 rfl s hpc, decode_ecall]
  refine (SimRun.of_hash he h5 (hashArgumentsValid_of s _ _ 1 h10 h11 h12 le_rfl (by decide) (by decide) (by decide) (by decide)) hq).then_steps_var (M := 25) ?_
  rintro _ ans _ ⟨rfl, rfl⟩ _
  have hw := writeHash_getMem_words s ans
  rw [h12] at hw
  have hwo : MemEqOutside [(0x1040, 0x1060)] s (writeHash s ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [h12] <;> rintro rfl <;> revert hx <;> decide
  have hzp : (writeHash s ans).pc = mP 144 := by rw [writeHash_pc, hpc]; decide
  have z1 : (writeHash s ans).getReg .x1 = mP 46 := (writeHash_getReg s ans _).trans h1
  have z21 : (writeHash s ans).getReg .x21 = 0x13b0#64 := (writeHash_getReg s ans _).trans h21
  have z12 : (writeHash s ans).getReg .x12 = 0x1040#64 := (writeHash_getReg s ans _).trans h12
  have z2 : (writeHash s ans).getReg .x2 = BitVec.ofNat 64 RO_R0 := (writeHash_getReg s ans _).trans h2
  have z3 : (writeHash s ans).getReg .x3 = GpRun.GP3 := (writeHash_getReg s ans .x3).trans hgp.1
  have z4 : (writeHash s ans).getReg .x4 = GpRun.GP4 := (writeHash_getReg s ans .x4).trans hgp.2
  generalize writeHash s ans = z at *
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hwo
  have fz := hf.frame (t := z) fun a ha => hwo a (by unfold Prot at ha; omega)
  obtain ⟨z', sRet, pRet, rRet, mRet⟩ := hash_r_ret z hzp
  have pRet' : z'.pc = mP 46 := pRet.trans (by rw [z1]; decide)
  have z'12 : z'.getReg .x12 = 0x1040#64 := (rRet .x12 (by decide)).trans z12
  have z'21 : z'.getReg .x21 = 0x13b0#64 := (rRet .x21 (by decide)).trans z21
  have z'2 : z'.getReg .x2 = BitVec.ofNat 64 RO_R0 := (rRet .x2 (by decide)).trans z2
  have z'3 : z'.getReg .x3 = GpRun.GP3 := (rRet .x3 (by decide)).trans z3
  have z'4 : z'.getReg .x4 = GpRun.GP4 := (rRet .x4 (by decide)).trans z4
  have s1 : Steps signImage z' 9 9 (t70.res.toState z') := m_steps 46 9 t70 (by decide) z' pRet' (by
    simp only [Result.obligs, t70.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, z'12, z'21]; decide)
  have e0 : (rOfAns ans).toNat = ans.toNat % 2 ^ 97 := by simp [rOfAns, R_BITS, BitVec.extractLsb'_toNat]
  have g8 : (t70.res.toState z').getReg .x8 = BitVec.ofNat 64 ((rOfAns ans).toNat % 2 ^ 64) := by
    change z'.getMem (z'.getReg .x12) = _
    rw [z'12, mRet]; refine hw.1.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]; omega
  have g9 : (t70.res.toState z').getReg .x9 = BitVec.ofNat 64 ((rOfAns ans).toNat / 2 ^ 64) := by
    change (z'.getMem (z'.getReg .x12 + 8#64) <<< 31) >>> 31 = _
    rw [z'12, mRet, hw.2.1]; refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  have g22 : (t70.res.toState z').getReg .x22 = z.getMem 0x1380#64 := by
    change z'.getMem (z'.getReg .x21 + 0xffffffffffffffd0#64) = _
    rw [z'21, mRet]; rfl
  have g23 : (t70.res.toState z').getReg .x23 = z.getMem 0x1398#64 := by
    change z'.getMem (z'.getReg .x21 + 0xffffffffffffffe8#64) = _
    rw [z'21, mRet]; rfl
  have rg1 : ∀ t, (∀ r, r ∉ [Reg.x1, .x5, .x6, .x10] → t.getReg r = (t70.res.toState z').getReg r) → Regs t t3 (rOfAns ans) 0 0 := fun t ht =>
    ⟨(ht _ (by decide)).trans z'2, (ht _ (by decide)).trans g8, (ht _ (by decide)).trans g9, ht _ (by decide), ht _ (by decide), ht _ (by decide), (ht _ (by decide)).trans z'21,
      ((ht _ (by decide)).trans g22).trans fz.top.1, ((ht _ (by decide)).trans g23).trans fz.top.2.1, (ht _ (by decide)).trans z'3, (ht _ (by decide)).trans z'4⟩
  obtain ⟨t, s2, p2, b2, r2, m2⟩ := prep_run (t70.res.toState z') rfl msg (fun i hi => (mRet _).trans (fz.ms i hi))
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  have m2' : ∀ a : Word, a.toNat < 0x1000 ∨ 0x1040 ≤ a.toNat → t.getMem a = z.getMem a := fun a ha => (m2 a ha).trans (mRet a)
  have hz' : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = 0 := fun a h1 h2 => by rw [m2' a (by omega), hwo a (by omega), hz a h1 h2]
  refine ⟨_, _, t, ?_, (sRet.trans s1).trans s2, ?_, ?_⟩
  · decide
  · change ORACLE_QUERY_RISCV_CYCLES * (wirePrfMsg prf msg).blocks + (1 + 9 + 14) ≤ 156
    rw [blocks_wirePrfMsg]; decide
  · rw [Head, if_neg (by decide)]
    refine ⟨p2, ⟨fz.frame fun a ha => m2' a (by unfold Prot at ha; omega), fun i hi => ?_, fun i hi => ?_, rg1 t r2⟩, b2⟩
    · rw [hz' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; simp [f3]
    · rw [hz' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; simp [f2]

end ShrincsGolfCandidate.S2769.Machine.SgTop
