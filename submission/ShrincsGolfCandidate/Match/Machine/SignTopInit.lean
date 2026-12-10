import ShrincsGolfCandidate.Match.Machine.SignTopLoop
import ShrincsGolfCandidate.Match.Machine.Rod
import ShrincsGolfCandidate.Match.Machine.WotsDp
import ShrincsGolfCandidate.Match.Machine.WotsDp1x
import ShrincsGolfCandidate.S2795.Machine.LeafMathSpecs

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

-- The jump to the table decoder, which does the first instruction of the program at its end and comes back to the second.
shrincs_block tE := symRun {} (mC 0 1) (mP 0) 60
shrincs_block t0 := symRun {} (mC 1 9) (mP 1) 60
shrincs_block t10 := symRun {} (mC 10 1) (mP 10) 60
shrincs_block t11 := symRun {} (mC 11 13) (mP 11) 60
shrincs_block t24 := symRun {} (mC 24 3) (mP 24) 60
shrincs_block t27 := symRun {} (mC 27 8) (mP 27) 60
shrincs_block t35 := symRun {} (mC 35 8) (mP 35) 60
shrincs_block t43 := symRun {} (mC 43 5) (mP 43) 60
shrincs_block t48 := symRun {} (mC 48 19) (mP 48) 60
shrincs_block t68 := symRun {} (mC 68 10) (mP 68) 60

abbrev tdP (i : Nat) : Word := SG_PC_top3_div + BitVec.ofNat 64 (4 * i)
abbrev tdC (i n : Nat) : List (BitVec 32) := (CODE_top3_div.drop i).take n

shrincs_block td0 := symRun {} (tdC 0 3) (tdP 0) 40
shrincs_block td1 := symRun {} (tdC 3 3) (tdP 3) 40
shrincs_block td2 := symRun {} (tdC 6 4) (tdP 6) 40

/-- A node without its 19 low bits, in two registers. -/
theorem shr19 {nd : Node} (h : InMerkle nd) : nodeLo0 nd >>> 19 ||| nodeLo1 nd <<< 45 = BitVec.ofNat 64 (nd.toNat / 2 ^ 19) ∧
    nodeLo1 nd >>> 19 = BitVec.ofNat 64 (nd.toNat / 2 ^ 19 / 2 ^ 64) := by
  have h : nd.toNat < 140 * 2 ^ 120 := h
  have e0 : (nodeLo0 nd).toNat = nd.toNat % 2 ^ 64 := by simp [nodeLo0, BitVec.extractLsb'_toNat]
  have e1 : (nodeLo1 nd).toNat = nd.toNat / 2 ^ 64 := by
    simp only [nodeLo1, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  constructor <;> apply BitVec.eq_of_toNat_eq
  · rw [BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, e0, e1, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
      show nd.toNat / 2 ^ 64 * 2 ^ 45 % 2 ^ 64 = 2 ^ 45 * (nd.toNat / 2 ^ 64 % 2 ^ 19) by omega, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  · rw [BitVec.toNat_ushiftRight, e1, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega

/-- `top3_div`: divides `x` by `HMSG_T` to keep `x % HMSG_T` in `a2`, then divides the quotient by `K_TOP = 3`. -/
theorem top3_div_run (s : MachineState) (hpc : s.pc = SG_PC_top3_div) {x : Nat} (hx : x < 2 ^ 128)
    (hsp : s.getReg .x2 = BitVec.ofNat 64 RO_MS) (h0 : s.getReg .x10 = BitVec.ofNat 64 x)
    (h1 : s.getReg .x11 = BitVec.ofNat 64 (x / 2 ^ 64)) (h2 : s.getReg .x12 = BitVec.ofNat 64 HMSG_T) :
    ∃ t k cyc, k ≤ 1306 ∧ cyc ≤ 1318 ∧ Steps signImage s k cyc t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (x / (K_TOP * HMSG_T)) ∧ t.getReg .x11 = BitVec.ofNat 64 (x / (K_TOP * HMSG_T) / 2 ^ 64) ∧
      t.getReg .x12 = BitVec.ofNat 64 (x % HMSG_T) ∧ RegsPreserved callerClob s t ∧
      MemEqOutside [(RO_MS - 16, RO_MS)] s t := by
  have hM : RO_MS = 0xffe8f0 := rfl
  have s0 : Steps signImage s 3 3 (td0.res.toState s) :=
    symRun_sound td0 (CodeAt.sub codeAt_SG_top3_div 0 3 (by decide)) s hpc (by
      simp only [Result.obligs, td0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp, hM]; decide)
  have p0 : (td0.res.toState s).pc = SG_PC_divmod_128_64 := rfl
  have r0 : RegsPreserved [.x1, .x2] s (td0.res.toState s) := SymState.regsPreserved rfl s _
  have x1_0 : (td0.res.toState s).getReg .x1 = tdP 3 := rfl
  have x2_0 : (td0.res.toState s).getReg .x2 = 0xffe8e0#64 := by
    change s.getReg .x2 + 18446744073709551600#64 = _; rw [hsp, hM]; decide
  have m0 : ∀ a, (td0.res.toState s).getMem a = if a = 0xffe8e0#64 then s.getReg .x1 else s.getMem a := fun a => by
    change (if a = s.getReg .x2 + 18446744073709551600#64 then s.getReg .x1 else s.getMem a) = _
    rw [hsp, hM]; rfl
  generalize td0.res.toState s = t0 at *
  obtain ⟨t1, k1, y1, hk1, hy1, s1, p1, q10, q11, q12, r1, m1⟩ :=
    S2795.Machine.LeafMathSpecs.divmod128_64_spec codeAt_SG_divmod_128_64 t0 p0 _ _ HMSG_T (by decide) (by decide)
      ((r0 _ (by decide)).trans h0) ((r0 _ (by decide)).trans h1) ((r0 _ (by decide)).trans h2)
  rw [show (BitVec.ofNat 64 x).toNat + (BitVec.ofNat 64 (x / 2 ^ 64)).toNat * 2 ^ 64 = x by simp only [BitVec.toNat_ofNat]; omega] at q10 q11 q12
  rw [x1_0, show tdP 3 &&& ~~~1#64 = tdP 3 by decide] at p1
  have x2_1 : t1.getReg .x2 = 0xffe8e0#64 := (r1 _ (by decide)).trans x2_0
  have s2 : Steps signImage t1 3 3 (td1.res.toState t1) :=
    symRun_sound td1 (CodeAt.sub codeAt_SG_top3_div 3 3 (by decide)) t1 p1 (by
      simp only [Result.obligs, td1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x2_1]; decide)
  have p2 : (td1.res.toState t1).pc = SG_PC_divmod_128_64 := rfl
  have r2 : RegsPreserved [.x1, .x12] t1 (td1.res.toState t1) := SymState.regsPreserved rfl t1 _
  have x1_2 : (td1.res.toState t1).getReg .x1 = tdP 6 := rfl
  have x12_2 : (td1.res.toState t1).getReg .x12 = BitVec.ofNat 64 K_TOP := rfl
  have m2 : ∀ a, (td1.res.toState t1).getMem a = if a = 0xffe8e8#64 then t1.getReg .x12 else t1.getMem a := fun a => by
    change (if a = t1.getReg .x2 + 8#64 then t1.getReg .x12 else t1.getMem a) = _
    rw [x2_1]; rfl
  generalize td1.res.toState t1 = t2 at *
  obtain ⟨t3, k2, y2, hk2, hy2, s3, p3, q20, q21, _, r3, m3⟩ :=
    S2795.Machine.LeafMathSpecs.divmod128_64_spec codeAt_SG_divmod_128_64 t2 p2 _ _ K_TOP (by decide) (by decide)
      ((r2 _ (by decide)).trans q10) ((r2 _ (by decide)).trans q11) x12_2
  have hV : (BitVec.ofNat 64 ((x / HMSG_T) % 2 ^ 64)).toNat + (BitVec.ofNat 64 ((x / HMSG_T) / 2 ^ 64)).toNat * 2 ^ 64 = x / HMSG_T := by
    have hlt : x / HMSG_T < 2 ^ 128 := lt_of_le_of_lt (Nat.div_le_self _ _) hx
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
      Nat.mod_eq_of_lt (by omega : x / HMSG_T / 2 ^ 64 < 2 ^ 64)]
    exact Nat.mod_add_div' (x / HMSG_T) (2 ^ 64)
  rw [hV] at q20 q21
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm HMSG_T K_TOP] at q20
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, show HMSG_T * (K_TOP * 2 ^ 64) = K_TOP * HMSG_T * 2 ^ 64 by ring, ← Nat.div_div_eq_div_mul] at q21
  rw [x1_2, show tdP 6 &&& ~~~1#64 = tdP 6 by decide] at p3
  have x2_3 : t3.getReg .x2 = 0xffe8e0#64 := (r3 _ (by decide)).trans ((r2 _ (by decide)).trans x2_1)
  have s4 : Steps signImage t3 4 4 (td2.res.toState t3) :=
    symRun_sound td2 (CodeAt.sub codeAt_SG_top3_div 6 4 (by decide)) t3 p3 (by
      simp only [Result.obligs, td2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x2_3]; decide)
  have r4 : RegsPreserved [.x1, .x2, .x12] t3 (td2.res.toState t3) := SymState.regsPreserved rfl t3 _
  have m4 : ∀ a, (td2.res.toState t3).getMem a = t3.getMem a := fun _ => rfl
  have ld1 : t3.getMem (t3.getReg .x2) = s.getReg .x1 := by
    rw [x2_3, m3, m2, if_neg (by decide), m1, m0, if_pos rfl]
  have ld12 : t3.getMem (t3.getReg .x2 + 8#64) = BitVec.ofNat 64 (x % HMSG_T) := by
    rw [x2_3, m3, m2, if_pos (by decide), q12]
  have R03 : RegsPreserved (.x2 :: callerClob) s t3 :=
    (((r0.mono (by decide)).trans (r1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans (r2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (r3.mono (by decide)) (fun _ h => h) (fun _ h => h)
  refine ⟨td2.res.toState t3, _, _, by omega, by omega, (((s0.trans s1).trans s2).trans s3).trans s4, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_⟩
  · change t3.getMem (t3.getReg .x2) &&& ~~~1#64 = _; rw [ld1]
  · exact (r4 _ (by decide)).trans (q20.trans (BitVec.eq_of_toNat_eq (by simp)))
  · exact (r4 _ (by decide)).trans q21
  · exact ld12
  · intro r hr
    by_cases h2r : r = .x2
    · subst h2r; change t3.getReg .x2 + 16#64 = _; rw [x2_3, hsp, hM]; decide
    · rw [r4 r (by intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl; exact hr (by decide); exact h2r rfl; exact hr (by decide))]
      exact R03 r (by intro hm; rcases List.mem_cons.1 hm with rfl | hm; exact h2r rfl; exact hr hm)
  · have ha := ha _ List.mem_cons_self
    simp only [hM] at ha
    rw [m4, m3, m2, if_neg (by rintro rfl; revert ha; decide), m1, m0, if_neg (by rintro rfl; revert ha; decide)]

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
theorem mid_run (s : MachineState) (hpc : s.pc = mP 11) (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_MS) (h3 : s.getReg .x3 = 0x1000#64) (h4 : s.getReg .x4 = 0x4000#64)
    {seed prf : BitVec 128} {msg : Message} {t3 : Scheme.Top} (hsd : SkSeedInMem s seed) (hpr : SkPrfInMem s prf)
    (hms : MsgInMem s msg) (hro : RodataAt s) (htb : MsTabs s) (hlv : TopTreeAt s t3) (hz : ∀ a : Word, 0x10000 ≤ a.toNat → a.toNat < 0x40000 → s.getMem a = 0) :
    ∃ t k cyc, k ≤ 66000 ∧ cyc ≤ 66000 ∧ Steps signImage s k cyc t ∧ t.pc = mP 67 ∧ t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧ t.getReg .x11 = 64#64 ∧
      t.getReg .x12 = 0x1040#64 ∧ t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x3 = 0x1000#64 ∧ t.getReg .x4 = 0x4000#64 ∧ hashInput t = wirePrfMsg prf msg ∧ Fixed t seed msg t3 ∧
      ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = s.getMem a := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe8f0 := rfl
  have n0 : NodeAt s 0x50040#64 t3.pair.1.val := VTAt.val hlv.pair.left
  have n1 : NodeAt s 0x50060#64 t3.pair.2.val := VTAt.val hlv.pair.right
  obtain ⟨b0, b1⟩ := pair_val hlv.pair.fit
  -- first division (`top3_div`)
  have s1 : Steps signImage s 13 13 (t11.res.toState s) := m_steps 11 13 t11 (by decide) s hpc trivial
  have hH : s.getMem 16776352#64 = BitVec.ofNat 64 HMSG_T := (hro 70 (by decide)).trans (by decide)
  have g0 : (t11.res.toState s).getReg .x10 = BitVec.ofNat 64 (TA t3 0) := by
    change s.getMem 0x50040#64 >>> 19 ||| s.getMem (0x50040#64 + 8#64) <<< 45 = _
    rw [n0.1, n0.2.1]; exact (shr19 b0).1
  have g1' : (t11.res.toState s).getReg .x11 = BitVec.ofNat 64 (TA t3 0 / 2 ^ 64) := by
    change s.getMem (0x50040#64 + 8#64) >>> 19 = _
    rw [n0.2.1]; exact (shr19 b0).2
  have x19_0 : (t11.res.toState s).getReg .x19 = 0x1380#64 := by
    simp [Result.toState_getReg, RegFile.get, t11.res, E.eval, BinOp.eval, h3]
  obtain ⟨u1, k1, y1, hk1, hy1, g1, p1, a1, a2, a3, r1, m1⟩ := top3_div_run (t11.res.toState s) rfl (x := TA t3 0) (TA_lt hlv.pair.fit) h2 g0 g1' hH
  have x18 : u1.getReg .x18 = BitVec.ofNat 64 HMSG_T := (r1 _ (by decide)).trans hH
  have x19 : u1.getReg .x19 = 0x1380#64 := (r1 _ (by decide)).trans x19_0
  have x8 : u1.getReg .x8 = 0x50000#64 := r1 _ (by decide)
  have x2 : u1.getReg .x2 = s.getReg .x2 := r1 _ (by decide)
  have x3_1 : u1.getReg .x3 = 0x1000#64 := (r1 _ (by decide)).trans h3
  have x4_1 : u1.getReg .x4 = 0x4000#64 := (r1 _ (by decide)).trans h4
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, hM] at m1
  replace p1 : u1.pc = mP 24 := p1.trans (by change (mP 24) &&& ~~~1#64 = _; decide)
  have mv1 : ∀ a, (t11.res.toState s).getMem a = s.getMem a := fun _ => rfl
  generalize t11.res.toState s = v1 at *
  -- its results
  have s2 : Steps signImage u1 3 3 (t24.res.toState u1) := m_steps 24 3 t24 (by decide) u1 p1 (by
    simp only [Result.obligs, t24.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, x19]; decide)
  have m2 : ∀ a, (t24.res.toState u1).getMem a = if a = u1.getReg .x19 + 24#64 then u1.getReg .x11 else if a = u1.getReg .x19 + 16#64 then u1.getReg .x10 else
      if a = u1.getReg .x19 + 0#64 then u1.getReg .x12 else u1.getMem a := fun a => rfl
  have r2 : RegsPreserved [] u1 (t24.res.toState u1) := SymState.regsPreserved rfl u1 _
  have p2 : (t24.res.toState u1).pc = mP 27 := rfl
  rw [x19] at m2
  generalize t24.res.toState u1 = u2 at *
  have o2 : ∀ a : Word, a.toNat < 0x1380 ∨ (0x13b0 ≤ a.toNat ∧ a.toNat < RO_MS - 16) ∨ RO_MS ≤ a.toNat → u2.getMem a = s.getMem a := fun a ha => by
    rw [m2, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m1 a (by omega), mv1]
  -- second division (`top3_div`)
  have s3 : Steps signImage u2 8 8 (t27.res.toState u2) := m_steps 27 8 t27 (by decide) u2 p2 (by
    simp only [Result.obligs, t27.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, r2 .x8 (by decide), x8]; decide)
  have c0 : (t27.res.toState u2).getReg .x10 = BitVec.ofNat 64 (TA t3 1) := by
    change u2.getMem (u2.getReg .x8 + 96#64) >>> 19 ||| u2.getMem (u2.getReg .x8 + 104#64) <<< 45 = _
    rw [r2 _ (by decide), x8, o2 _ (by decide), o2 _ (by decide), show s.getMem (0x50000#64 + 96#64) = _ from n1.1, show s.getMem (0x50000#64 + 104#64) = _ from n1.2.1]
    exact (shr19 b1).1
  have c1 : (t27.res.toState u2).getReg .x11 = BitVec.ofNat 64 (TA t3 1 / 2 ^ 64) := by
    change u2.getMem (u2.getReg .x8 + 104#64) >>> 19 = _
    rw [r2 _ (by decide), x8, o2 _ (by decide), show s.getMem (0x50000#64 + 104#64) = _ from n1.2.1]
    exact (shr19 b1).2
  have c2 : (t27.res.toState u2).getReg .x12 = BitVec.ofNat 64 HMSG_T := by
    change u2.getReg .x18 = _
    rw [r2 _ (by decide), x18]
  have c2sp : (t27.res.toState u2).getReg .x2 = BitVec.ofNat 64 RO_MS := ((r2 .x2 (by decide)).trans x2).trans h2
  obtain ⟨u3, k3, y3, hk3, hy3, g3, p3, d1, d2, d3, r3, m3⟩ := top3_div_run (t27.res.toState u2) rfl (x := TA t3 1) (TA_lt hlv.pair.fit) c2sp c0 c1 c2
  have z19 : u3.getReg .x19 = 0x1380#64 := (r3 _ (by decide)).trans ((r2 .x19 (by decide)).trans x19)
  have z2 : u3.getReg .x2 = s.getReg .x2 := (r3 _ (by decide)).trans ((r2 .x2 (by decide)).trans x2)
  have z3 : u3.getReg .x3 = 0x1000#64 := (r3 _ (by decide)).trans ((r2 .x3 (by decide)).trans x3_1)
  have z4 : u3.getReg .x4 = 0x4000#64 := (r3 _ (by decide)).trans ((r2 .x4 (by decide)).trans x4_1)
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, hM] at m3
  replace p3 : u3.pc = mP 35 := p3.trans (by change (mP 35) &&& ~~~1#64 = _; decide)
  have mv3 : ∀ a, (t27.res.toState u2).getMem a = u2.getMem a := fun _ => rfl
  generalize t27.res.toState u2 = v3 at *
  -- its results, first table (layer 1: w = 43, V = 400)
  have s4 : Steps signImage u3 8 8 (t35.res.toState u3) := m_steps 35 8 t35 (by decide) u3 p3 (by
    simp only [Result.obligs, t35.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, z19]; decide)
  have m4 : ∀ a, (t35.res.toState u3).getMem a = if a = u3.getReg .x19 + 40#64 then u3.getReg .x11 else if a = u3.getReg .x19 + 32#64 then u3.getReg .x10 else
      if a = u3.getReg .x19 + 8#64 then u3.getReg .x12 else u3.getMem a := fun a => rfl
  rw [z19] at m4
  have e4 : (t35.res.toState u3).getReg .x2 = s.getReg .x2 := z2
  have e4_3 : (t35.res.toState u3).getReg .x3 = 0x1000#64 := z3
  have e4_4 : (t35.res.toState u3).getReg .x4 = 0x4000#64 := z4
  have o4 : ∀ a : Word, a.toNat < 0x1380 ∨ (0x13b0 ≤ a.toNat ∧ a.toNat < RO_MS - 16) ∨ RO_MS ≤ a.toNat → (t35.res.toState u3).getMem a = s.getMem a := fun a ha => by
    rw [m4, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide), m3 a (by omega), mv3, o2 a ha]
  have top4 : TopAt (t35.res.toState u3) t3 := by
    refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> rw [m4]
    · exact (m3 _ (by decide)).trans ((mv3 _).trans ((m2 _).trans a3))
    · exact d3
    · exact (m3 _ (by decide)).trans ((mv3 _).trans ((m2 _).trans a1))
    · exact (m3 _ (by decide)).trans ((mv3 _).trans ((m2 _).trans a2))
    · exact d1
    · exact d2
  obtain ⟨u5, k5, y5, hk5, hy5, g5, ⟨p5, r5, m5⟩, dp1⟩ := WDp1x.buildDp1x_spec codeAt_SG_build_dp0_only (t35.res.toState u3) rfl 1 (by decide)
    (fun a h1 h2 => by rw [show dpA 1 = 0x10000 from rfl] at h1 h2; rw [o4 a (by omega), hz a (by omega) (by omega)]) rfl rfl rfl rfl
  replace p5 : u5.pc = mP 43 := p5.trans (by change (mP 43) &&& ~~~1#64 = _; decide)
  generalize t35.res.toState u3 = v4 at *
  simp only [MemEqOutside, show dpA 1 = 0x10000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m5
  -- second table (layer 2: w = 54, V = 445; also covers layer 0 with V = 442 ≤ 445)
  have s6 : Steps signImage u5 5 5 (t43.res.toState u5) := m_steps 43 5 t43 (by decide) u5 p5 trivial
  have m6 : ∀ a, (t43.res.toState u5).getMem a = u5.getMem a := fun a => rfl
  have e6 : (t43.res.toState u5).getReg .x2 = s.getReg .x2 := (r5 .x2 (by decide)).trans e4
  have e6_3 : (t43.res.toState u5).getReg .x3 = 0x1000#64 := (r5 .x3 (by decide)).trans e4_3
  have e6_4 : (t43.res.toState u5).getReg .x4 = 0x4000#64 := (r5 .x4 (by decide)).trans e4_4
  obtain ⟨u7, k7, y7, hk7, hy7, g7, ⟨p7, r7, m7⟩, dp2⟩ := WDp1x.buildDp1x_spec codeAt_SG_build_dp0_only (t43.res.toState u5) rfl 2 (by decide)
    (fun a h1 h2 => by rw [show dpA 2 = 0x28000 from rfl] at h1 h2; rw [m6, m5 a (by omega), o4 a (by omega), hz a (by omega) (by omega)]) rfl rfl rfl rfl
  replace p7 : u7.pc = mP 48 := p7.trans (by change (mP 48) &&& ~~~1#64 = _; decide)
  have e7 : u7.getReg .x2 = s.getReg .x2 := (r7 .x2 (by decide)).trans e6
  have e7_3 : u7.getReg .x3 = 0x1000#64 := (r7 .x3 (by decide)).trans e6_3
  have e7_4 : u7.getReg .x4 = 0x4000#64 := (r7 .x4 (by decide)).trans e6_4
  generalize t43.res.toState u5 = v6 at *
  simp only [MemEqOutside, show dpA 2 = 0x28000 from rfl, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m7
  have o7 : ∀ a : Word, a.toNat < 0x1380 ∨ (0x13b0 ≤ a.toNat ∧ a.toNat < 0x10000) ∨ (0x40000 ≤ a.toNat ∧ a.toNat < RO_MS - 16) ∨ RO_MS ≤ a.toNat → u7.getMem a = s.getMem a := fun a ha => by
    rw [m7 a (by omega), m6, m5 a (by omega), o4 a (by omega)]
  have q7 : ∀ a : Word, a.toNat < 0x10000 → u7.getMem a = v4.getMem a := fun a ha => by rw [m7 a (by omega), m6, m5 a (by omega)]
  have fx7 : Fixed u7 seed msg t3 := by
    refine ⟨⟨(o7 _ (by decide)).trans hsd.1, (o7 _ (by decide)).trans hsd.2⟩, fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hms i hi),
      fun i hi => (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans (hro i hi), fun k hk i hi => ?_, hlv.frame fun a ha => o7 a (by omega), fun l hl => ?_, ?_⟩
    · have := htb k hk i hi
      rw [bv_ofNat_add] at this ⊢
      exact (o7 _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)).trans this
    · have dp1' : DpInMem u7 (dpA 1) (htW 1) (htV 1) := fun k hk x hx => by
        have hx' : x ≤ 400 := le_trans hx (by decide)
        rw [m7 _ (by rw [show dpA 1 = 0x10000 from rfl, bv_ofNat_toNat_of_lt (by omega)]; omega), m6]; exact dp1 k hk x hx
      interval_cases l
      exacts [dpInMem_mono dp2 (by decide), dp1', dp2, dp1']
    · exact ⟨(q7 _ (by decide)).trans top4.1, (q7 _ (by decide)).trans top4.2.1, ⟨(q7 _ (by decide)).trans top4.2.2.1.1, (q7 _ (by decide)).trans top4.2.2.1.2⟩,
        ⟨(q7 _ (by decide)).trans top4.2.2.2.1, (q7 _ (by decide)).trans top4.2.2.2.2⟩⟩
  have pr7 : SkPrfInMem u7 prf := ⟨(o7 _ (by decide)).trans hpr.1, (o7 _ (by decide)).trans hpr.2⟩
  -- the salt query
  have s8 : Steps signImage u7 19 19 (t48.res.toState u7) := m_steps 48 19 t48 (by decide) u7 p7 trivial
  have m8 : MemEqOutside [(0x1000, 0x1040)] u7 (t48.res.toState u7) := SymState.memEqOutside u7 _ fun kv hkv x hx => by
    have h0 := hx _ (List.mem_singleton.2 rfl)
    simp only [t48.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at h0
  refine ⟨t48.res.toState u7, _, _, ?_, ?_, ((((((((s1.trans g1).trans s2).trans s3).trans g3).trans s4).trans g5).trans s6).trans g7).trans s8, rfl, rfl, rfl, rfl,
    by simp [Result.toState_getReg, RegFile.get, t48.res, E.eval, BinOp.eval, e7_3], e7, e7_3, e7_4, ?_,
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
theorem salt0_run (s : MachineState) (hpc : s.pc = mP 67) {seed prf : BitVec 128} {msg : Message} {t3 : Scheme.Top} (h5 : s.getReg .x5 = 0#64) (h10 : s.getReg .x10 = 0x1000#64)
    (h11 : s.getReg .x11 = 64#64) (h12 : s.getReg .x12 = 0x1040#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 RO_MS) (h3 : s.getReg .x3 = 0x1000#64) (h4 : s.getReg .x4 = 0x4000#64)
    (hq : hashInput s = wirePrfMsg prf msg)
    (hf : Fixed s seed msg t3) (hz : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → s.getMem a = 0) :
    SimRun signImage s (hQuery (wirePrfMsg prf msg)) 24 (fun t a c => c.cycles ≤ 153 ∧ Head t seed msg t3 (rOfAns a) M_FTS 0 0 [] []) := by
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hM : RO_MS = 0xffe8f0 := rfl
  have he : fetch signImage s = some (.base .ECALL) := by rw [CodeAt.fetch_at codeAt_SG_sg_start 67 0x00000073#32 rfl s hpc, decode_ecall]
  refine (SimRun.of_hash he h5 (hashArgumentsValid_of s _ _ 1 h10 h11 h12 le_rfl (by decide) (by decide) (by decide) (by decide)) hq).then_steps_var (M := 23) ?_
  rintro _ ans _ ⟨rfl, rfl⟩ _
  have hw := writeHash_getMem_words s ans
  rw [h12] at hw
  have hwo : MemEqOutside [(0x1040, 0x1060)] s (writeHash s ans) := fun x hx => by
    have hx := hx (0x1040, 0x1060) (List.mem_cons_self ..)
    apply writeHash_getMem_ne <;> rw [h12] <;> rintro rfl <;> revert hx <;> decide
  have hzp : (writeHash s ans).pc = mP 68 := by rw [writeHash_pc, hpc]; decide
  have z12 : (writeHash s ans).getReg .x12 = 0x1040#64 := (writeHash_getReg s ans _).trans h12
  have z2 : (writeHash s ans).getReg .x2 = BitVec.ofNat 64 RO_MS := (writeHash_getReg s ans _).trans h2
  have z3 : (writeHash s ans).getReg .x3 = 0x1000#64 := (writeHash_getReg s ans _).trans h3
  have z4 : (writeHash s ans).getReg .x4 = 0x4000#64 := (writeHash_getReg s ans _).trans h4
  generalize writeHash s ans = z at *
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hwo
  have fz := hf.frame (t := z) fun a ha => hwo a (by unfold Prot at ha; omega)
  have s1 : Steps signImage z 10 10 (t68.res.toState z) := m_steps 68 10 t68 (by decide) z hzp (by
    simp only [Result.obligs, t68.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, z12, z3]; decide)
  have e0 : (rOfAns ans).toNat = ans.toNat % 2 ^ 97 := by simp [rOfAns, R_BITS, BitVec.extractLsb'_toNat]
  have g8 : (t68.res.toState z).getReg .x8 = BitVec.ofNat 64 ((rOfAns ans).toNat % 2 ^ 64) := by
    change z.getMem (z.getReg .x12) = _
    rw [z12]; refine hw.1.trans (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]; omega
  have g9 : (t68.res.toState z).getReg .x9 = BitVec.ofNat 64 ((rOfAns ans).toNat / 2 ^ 64) := by
    change (z.getMem (z.getReg .x12 + 8#64) <<< 31) >>> 31 = _
    rw [z12, hw.2.1]; refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, e0]
    simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]; omega
  have g21 : (t68.res.toState z).getReg .x21 = 0x1380#64 := by
    simp [Result.toState_getReg, RegFile.get, t68.res, E.eval, BinOp.eval, z3]
  have g22 : (t68.res.toState z).getReg .x22 = BitVec.ofNat 64 (TA t3 0 % HMSG_T) := by
    simp only [Result.toState_getReg, RegFile.get, t68.res, E.eval, BinOp.eval, z3]
    exact fz.top.1
  have g23 : (t68.res.toState z).getReg .x23 = BitVec.ofNat 64 (TA t3 1 % HMSG_T) := by
    simp only [Result.toState_getReg, RegFile.get, t68.res, E.eval, BinOp.eval, z3]
    exact fz.top.2.1
  have rg1 : ∀ t, (∀ r, r ∉ [Reg.x5, Reg.x6, Reg.x10] → t.getReg r = (t68.res.toState z).getReg r) → Regs t t3 (rOfAns ans) 0 0 := fun t ht =>
    ⟨(ht _ (by decide)).trans z2, (ht _ (by decide)).trans z3, (ht _ (by decide)).trans z4, (ht _ (by decide)).trans g8, (ht _ (by decide)).trans g9,
      ht _ (by decide), ht _ (by decide), ht _ (by decide), (ht _ (by decide)).trans g21, (ht _ (by decide)).trans g22, (ht _ (by decide)).trans g23⟩
  obtain ⟨t, s2, p2, b2, r2, m2⟩ := prep_run (t68.res.toState z) rfl msg fz.ms
  simp only [MemEqOutside, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at m2
  have m2' : ∀ a : Word, a.toNat < 0x1000 ∨ 0x1040 ≤ a.toNat → t.getMem a = z.getMem a := m2
  have hz' : ∀ a : Word, 0x60000 ≤ a.toNat → a.toNat < 0x70000 → t.getMem a = 0 := fun a h1 h2 => by rw [m2' a (by omega), hwo a (by omega), hz a h1 h2]
  refine ⟨_, _, t, ?_, s1.trans s2, ?_, ?_⟩
  · decide
  · change ORACLE_QUERY_RISCV_CYCLES * (wirePrfMsg prf msg).blocks + (10 + 12) ≤ 153
    rw [blocks_wirePrfMsg]; decide
  · rw [Head, if_neg (by decide)]
    refine ⟨p2, ⟨fz.frame fun a ha => m2' a (by unfold Prot at ha; omega), fun i hi => ?_, fun i hi => ?_, rg1 t r2⟩, b2⟩
    · rw [hz' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; simp [f3]
    · rw [hz' _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]; simp [f2]

end ShrincsGolfCandidate.S2769.Machine.SgTop
