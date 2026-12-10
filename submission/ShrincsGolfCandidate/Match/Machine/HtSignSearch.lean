import ShrincsGolfCandidate.Match.Machine.HtSignGrind

/-! # the counter search of `ht_sign`, whole loop -/

namespace ShrincsGolfCandidate.S2769.Machine.HtS

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem g3_run (s : MachineState) (hpc : s.pc = hsP 155) (h8 : (s.getReg .x2).toNat % 8 = 0) (hhi : (s.getReg .x2).toNat + 192 ≤ 2 ^ 24) (q lim : Nat)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 q) (hl : s.getMem (s.getReg .x2 + 152#64) = BitVec.ofNat 64 lim) (hq : q < 2 ^ 64) (hll : lim < 2 ^ 64) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = (if q < lim then hsP 157 else hsP 160) ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps 155 2 g3 (by decide) s hpc ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · have a1 := acc8 (k := 152) h8 (by decide) (by omega)
    simp only [Result.obligs, g3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; exact a1
  · simp only [Result.toState_pc, g3.res, E.eval, CmpOp.eval, BinOp.eval, h10, hl, bv_ult_eq, bv_ofNat_toNat_of_lt hq, bv_ofNat_toNat_of_lt hll]
    by_cases h : q < lim
    · rw [if_pos h, if_neg (by simpa using h)]; decide
    · rw [if_neg h, if_pos (by simpa using h)]; decide

theorem g4_run (s : MachineState) (hpc : s.pc = hsP 157) (h8 : (s.getReg .x27).toNat % 8 = 0) (hhi : (s.getReg .x27).toNat + 128 ≤ 2 ^ 24) (q T tgt : Nat)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 q) (hT : s.getMem (s.getReg .x27 + 48#64) = BitVec.ofNat 64 T) (hq : q < 2 ^ 64) (hT0 : 0 < T) (hTl : T < 2 ^ 64)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 tgt) (ht : tgt < 2 ^ 64) :
    ∃ t, Steps signImage s 3 6 t ∧ t.pc = (if q % T = tgt then hsP 164 else hsP 160) ∧ RegsPreserved [.x6, .x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps 157 3 g4 (by decide) s hpc ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · have a1 := acc8 (k := 48) h8 (by decide) (by omega)
    simp only [Result.obligs, g4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; exact a1
  · simp only [Result.toState_pc, g4.res, E.eval, CmpOp.eval, BinOp.eval, h10, hT, hx8, rv64_remu_ofNat q T hq hT0 hTl, beq_iff_eq]
    by_cases h : q % T = tgt
    · rw [if_pos h, if_pos (by rw [h])]; decide
    · rw [if_neg h, if_neg (ofNat_ne (lt_of_le_of_lt (Nat.mod_le _ _) hq) ht h)]; decide

theorem g5_run (s : MachineState) (hpc : s.pc = hsP 160) (c cap : Nat) (h18 : s.getReg .x18 = BitVec.ofNat 64 c) (h19 : s.getReg .x19 = BitVec.ofNat 64 cap)
    (hc : c + 1 < 2 ^ 64) (hcap : cap < 2 ^ 64) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = (if c + 1 < cap then hsP 140 else hsP 162) ∧ t.getReg .x18 = BitVec.ofNat 64 (c + 1) ∧
      RegsPreserved [.x18] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : BitVec.ofNat 64 c + 1#64 = BitVec.ofNat 64 (c + 1) := (BitVec.ofNat_add ..).symm
  refine ⟨_, hs_steps 160 2 g5 (by decide) s hpc (by simp [Result.obligs, g5.res, Oblig.all]), ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [Result.toState_pc, g5.res, E.eval, CmpOp.eval, BinOp.eval, h18, h19, e, bv_ult_eq, bv_ofNat_toNat_of_lt hc, bv_ofNat_toNat_of_lt hcap, decide_eq_true_eq]
    by_cases h : c + 1 < cap
    · rw [if_pos h, if_pos h]; decide
    · rw [if_neg h, if_neg h]; decide
  · change s.getReg .x18 + 1#64 = _; rw [h18, e]

theorem g6_run (s : MachineState) (hpc : s.pc = hsP 162) : ∃ t, Steps signImage s 2 2 t ∧ t.pc = hsP 220 ∧ t.getReg .x10 = s.getReg .x20 ∧
    RegsPreserved [.x10] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps 162 2 g6 (by decide) s hpc (by simp [Result.obligs, g6.res, Oblig.all]), by simp only [Result.toState_pc, g6.res, E.eval]; decide,
    rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem g7_run (s : MachineState) (hpc : s.pc = hsP 164) : ∃ t, Steps signImage s 2 2 t ∧ t.pc = SG_PC_divmod_128_64 + WOTS_unrank_wots ∧ t.getReg .x1 = hsP 166 ∧
    t.getReg .x10 = s.getReg .x27 ∧ RegsPreserved [.x1, .x10] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps 164 2 g7 (by decide) s hpc (by simp [Result.obligs, g7.res, Oblig.all]), by simp only [Result.toState_pc, g7.res, E.eval]; decide, rfl,
    rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem g8a_run (s : MachineState) (hpc : s.pc = hsP 166) (h8 : (s.getReg .x27).toNat % 8 = 0) (hhi : (s.getReg .x27).toNat + 128 ≤ 2 ^ 24) :
    ∃ t, Steps signImage s 2 2 t ∧ t.pc = SG_PC_fold_ok ∧ t.getReg .x1 = hsP 168 ∧ t.getReg .x10 = s.getMem (s.getReg .x27 + 24#64) ∧
      RegsPreserved [.x1, .x10] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps 166 2 g8a (by decide) s hpc ?_, by simp only [Result.toState_pc, g8a.res, E.eval], rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have a1 := acc8 (k := 24) h8 (by decide) (by omega)
  simp only [Result.obligs, g8a.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  simp only [a1, true_and]

theorem g8_run (s : MachineState) (hpc : s.pc = hsP 168) (h8 : (s.getReg .x27).toNat % 8 = 0) (hhi : (s.getReg .x27).toNat + 128 ≤ 2 ^ 24) :
    ∃ t, Steps signImage s 5 5 t ∧ t.pc = hsP 173 ∧ t.getReg .x5 = 0x1000#64 ∧ t.getReg .x6 = s.getMem (s.getReg .x27 + 24#64) ∧
      t.getReg .x7 = s.getMem (s.getReg .x27 + 32#64) + 18446744073709551615#64 ∧ t.getReg .x28 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps 168 5 g8 (by decide) s hpc ?_, by simp only [Result.toState_pc, g8.res, E.eval]; decide, rfl, rfl, rfl, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  have a1 := acc8 (k := 24) h8 (by decide) (by omega)
  have a2 := acc8 (k := 32) h8 (by decide) (by omega)
  simp only [Result.obligs, g8.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  simp only [a1, a2, and_true, true_and]

/-- The decision: fewer digits `w - 1` than `fold_ok` allows (3, or 0 for a forbidden word). -/
theorem g12_run (s : MachineState) (hpc : s.pc = hsP 179) (k : Nat) (hk : k < 2 ^ 64) (P : Prop) [Decidable P] (h28 : s.getReg .x28 = BitVec.ofNat 64 k)
    (h10 : s.getReg .x10 = if P then 3#64 else 0#64) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = (if k < 3 ∧ P then hsP 183 else hsP 180) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps 179 1 g12 (by decide) s hpc (by simp [Result.obligs, g12.res, Oblig.all]), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, g12.res, E.eval, CmpOp.eval, h28, h10, bv_ult_eq, bv_ofNat_toNat_of_lt hk, decide_eq_true_eq]
  by_cases hP : P
  · by_cases h : k < 3
    · rw [if_pos hP, if_pos (show k < (3#64 : Word).toNat from h), if_pos ⟨h, hP⟩]; decide
    · rw [if_pos hP, if_neg (show ¬ k < (3#64 : Word).toNat from h), if_neg (fun q => h q.1)]; decide
  · rw [if_neg hP, if_neg (show ¬ k < (0#64 : Word).toNat from Nat.not_lt_zero k), if_neg (fun q => hP q.2)]; decide

theorem g13_run (s : MachineState) (hpc : s.pc = hsP 180) (k : Nat) (hk : k < 2 ^ 64) (h26 : s.getReg .x26 = BitVec.ofNat 64 k) :
    ∃ t, Steps signImage s 1 1 t ∧ t.pc = (if k = 0 then hsP 162 else hsP 181) ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, hs_steps 180 1 g13 (by decide) s hpc (by simp [Result.obligs, g13.res, Oblig.all]), ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  simp only [Result.toState_pc, g13.res, E.eval, CmpOp.eval, h26, beq_iff_eq]
  by_cases h : k = 0
  · rw [if_pos h, if_pos (by rw [h])]; decide
  · rw [if_neg h, if_neg (ofNat_ne hk (by decide) h)]; decide

theorem g14_run (s : MachineState) (hpc : s.pc = hsP 181) : ∃ t, Steps signImage s 2 2 t ∧ t.pc = hsP 160 ∧
    t.getReg .x26 = s.getReg .x26 + 18446744073709551615#64 ∧ RegsPreserved [.x26] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_, hs_steps 181 2 g14 (by decide) s hpc (by simp [Result.obligs, g14.res, Oblig.all]), by simp only [Result.toState_pc, g14.res, E.eval]; decide, rfl,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

/-- From a hit to the decision about its word. -/
theorem hit_run (s : MachineState) (hpc : s.pc = hsP 164) {l tree lf tgt rk : Nat} {a b : Node} {sp m : Word} (g : Geo l sp m)
    (h : GI s l tree lf tgt a b sp m) (hrk : rk < N_HTX l) (h11 : s.getReg .x11 = BitVec.ofNat 64 rk) (h12 : s.getReg .x12 = BitVec.ofNat 64 (rk / 2 ^ 64)) :
    ∃ t j cyc, j ≤ 13690 ∧ cyc ≤ 13690 ∧ Steps signImage s j cyc t ∧ t.pc = (if skipOK l (unrankWots l rk) = true then hsP 183 else hsP 180) ∧
      WDigs t (unrankWots l rk) (htL l) ∧ RegsPreserved callerClob s t ∧ MemEqOutside (gR sp) s t := by
  have hmm := g.m; have hl := g.l4; have := g.sp8; have := g.lo; have := g.hi
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hn := nums hl
  obtain ⟨t1, s1, p1, v1, v10, r1, m1⟩ := g7_run s hpc
  have k1 : ∀ r, r ∉ callerClob → t1.getReg r = s.getReg r := r1.mono (by decide)
  have g1 : GI t1 l tree lf tgt a b sp m := h.frame g (r1.mono (by decide)) fun x _ => m1 x
  obtain ⟨t2, j2, c2, hj2, hc2, s2, ⟨p2, r2, m2⟩, d2⟩ := unrankWots_spec wotsAt_SG t1 p1 g1.x3 l rk m hl hrk g1.mt (by omega) (by rw [g1.x2]; omega)
    (by unfold MEMORY_BYTES; omega) g1.dp (by unfold StackOK MEMORY_BYTES; rw [g1.x2]; omega) (v10.trans h.x27) ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans h12)
  rw [v1, show hsP 166 &&& ~~~1#64 = hsP 166 by decide] at p2
  have m2' : MemEqOutside (gR sp) t1 t2 := m2.mono fun x hx => by
    simp only [gR, stk, g1.x2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx ⊢; omega
  have g2 : GI t2 l tree lf tgt a b sp m := g1.frame g (r2.mono (by decide)) m2'
  obtain ⟨hlen, hlt, _⟩ := Bud.unrankWots_ok hl hrk
  obtain ⟨ta, sa, pa, va, va10, ra, ma⟩ := g8a_run t2 p2 (by rw [g2.x27]; omega) (by rw [g2.x27]; omega)
  obtain ⟨tb, jb, hjb, sb, vb10, pb, rb, mb⟩ := foldOk_SG ta l (unrankWots l rk) pa ((ra _ (by decide)).trans g2.x3) hl (by rw [va10, g2.x27, (metaV hl g2.mt).L]) (fun c hc => (ma _).trans (d2 c hc))
    (fun c hc => by rw [← List.getElem_eq_getD (h := by omega)]; have := hlt _ (List.getElem_mem (l := unrankWots l rk) (n := c) (by omega)); omega)
  rw [va, show hsP 168 &&& ~~~1#64 = hsP 168 by decide] at pb
  have rab : RegsPreserved callerClob t2 tb := ra.trans rb (by decide) (by decide)
  have mab : ∀ x, tb.getMem x = t2.getMem x := fun x => (mb x).trans (ma x)
  have gb : GI tb l tree lf tgt a b sp m := g2.frame g (rab.mono (by decide)) fun x _ => mab x
  obtain ⟨t3, s3, p3, v5, v6, v7, v28, r3, m3⟩ := g8_run tb pb (by rw [gb.x27]; omega) (by rw [gb.x27]; omega)
  have mv := metaV hl gb.mt
  obtain ⟨L, hL⟩ : ∃ L, htL l = L + 1 := ⟨htL l - 1, by omega⟩
  obtain ⟨W, hW⟩ : ∃ W, htW l = W + 1 := ⟨htW l - 1, by omega⟩
  obtain ⟨t4, j4, hj4, s4, p4, w28, r4, m4⟩ := cnt_loop W (by omega) (unrankWots l rk) (by omega) (fun d hd => by have := hlt d hd; omega) L 0 0 t3 (by omega) le_rfl p3
    (fun c hc => by
      rw [m3, mab]; have := d2 c (by omega)
      rwa [show ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c) = BitVec.ofNat 64 (0x1260 + 8 * c) from (BitVec.ofNat_add ..).symm] at this)
    v5 (by rw [v6, gb.x27, mv.L, hL]) (by rw [v7, gb.x27, mv.w, hW, ofNat_dec (by omega)]) v28
  rw [List.drop_zero, Nat.zero_add] at w28
  obtain ⟨t5, s5, p5, r5, m5⟩ := g12_run t4 p4 _ (lt_of_le_of_lt List.count_le_length (by omega)) (Fold.FoldOK l (unrankWots l rk)) w28
    (by rw [r4 _ (by decide), r3 _ (by decide), vb10])
  refine ⟨t5, _, _, ?_, ?_, ((((s1.trans s2).trans (sa.trans sb)).trans s3).trans s4).trans s5, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · rw [p5]
    have e : skipOK l (unrankWots l rk) = decide ((unrankWots l rk).count W < 3 ∧ Fold.FoldOK l (unrankWots l rk)) := by
      unfold skipOK startsOf START_MAX; rw [hW, Nat.add_sub_cancel]; exact decide_eq_decide.mpr (and_congr_left' Nat.lt_succ_iff.symm)
    simp only [e, decide_eq_true_eq]
  · intro c hc; rw [m5, m4, m3, mab]; exact d2 c hc
  · intro r hr
    rw [r5.mono (c₂ := callerClob) (by decide) r hr, r4.mono (c₂ := callerClob) (by decide) r hr, r3.mono (c₂ := callerClob) (by decide) r hr, rab r hr, r2 r hr, k1 r hr]
  · intro x hx; rw [m5, m4, m3, mab, m2' x hx, m1]

/-! ### The loop -/

/-- End of the search: layer failed (then `ht_sign` returns `l`), or the counter and the digits of its word. -/
def GRes (l : Nat) (t : MachineState) : Option (Nat × List Nat) → Prop
  | none => t.pc = hsP 220 ∧ t.getReg .x10 = BitVec.ofNat 64 l
  | some (c, ds) => t.pc = hsP 183 ∧ c < htMaxCtr l ∧ t.getReg .x18 = BitVec.ofNat 64 c ∧ WDigs t ds (htL l) ∧ WotsOK l ds

def SPost (s : MachineState) (l : Nat) (sp : Word) (K B : Nat) (t : MachineState) (res : Option (Nat × List Nat)) (c : ExecCost) : Prop :=
  RegsPreserved gClob s t ∧ MemEqOutside (gR sp) s t ∧ GRes l t res ∧ Cost c K B

theorem SPost.pre {s u t : MachineState} {l : Nat} {sp : Word} {K B K' B' K1 B1 : Nat} {res : Option (Nat × List Nat)} {c c1 : ExecCost}
    (hr : RegsPreserved gClob s u) (hm : MemEqOutside (gR sp) s u) (h1 : Cost c1 K1 B1) (h : SPost u l sp K B t res c) (hK : K1 + K ≤ K') (hB : B1 + B ≤ B') :
    SPost s l sp K' B' t res (c1.add c) :=
  ⟨hr.trans h.1 (fun _ h => h) (fun _ h => h), hm.trans h.2.1, h.2.2.1, cost_mono (cost_add h1 h.2.2.2) hK hB⟩

theorem cost_st (k cyc : Nat) : Cost ⟨k, cyc, 0, 0⟩ cyc 0 := ⟨by simp, le_rfl⟩

section
variable {l tree lf tgt : Nat} {a b : Node} {sp m : Word}

abbrev srch (l tree lf tgt : Nat) (a b : Node) := searchSkipM (fun ctr => wireHWots l tree lf ctr a b) (decodeHWotsTarget l tgt) (skipOK l)

theorem srch_succ (rem ctr k : Nat) : srch l tree lf tgt a b (rem + 1) ctr k = (hQuery (wireHWots l tree lf ctr a b) >>= fun ans =>
    match decodeHWotsTarget l tgt ans with
    | none => srch l tree lf tgt a b rem (ctr + 1) k
    | some v => if skipOK l v then pure (some (ctr, v)) else match k with
      | 0 => pure none
      | k' + 1 => srch l tree lf tgt a b rem (ctr + 1) k') := by
  refine bind_congr (x := hQuery (wireHWots l tree lf ctr a b)) fun ans => ?_
  cases decodeHWotsTarget l tgt ans with
  | none => rfl
  | some v => cases k <;> rfl

/-- The search from `hs_grind_next`, where counter `ctr` is done. -/
def NextOK (l tree lf tgt : Nat) (a b : Node) (sp m : Word) (rem : Nat) : Prop := ∀ (ctr k : Nat) (s : MachineState), ctr + 1 + rem = htMaxCtr l → k < 2 ^ 64 → s.pc = hsP 160 →
  GI s l tree lf tgt a b sp m → s.getReg .x18 = BitVec.ofNat 64 ctr → s.getReg .x26 = BitVec.ofNat 64 k →
  SimRun signImage s (srch l tree lf tgt a b rem (ctr + 1) k) (rem * 48 + (k + 1) * 13700 + 4) (SPost s l sp (rem * 62 + (k + 1) * 13700 + 4) rem)

/-- The search from `hs_grind_loop`. -/
theorem body_run (g : Geo l sp m) (hlf : lf < 1024) (htg : tgt < 2 ^ 64) {rem : Nat} (ih : NextOK l tree lf tgt a b sp m rem) (ctr k : Nat) (s : MachineState)
    (hc : ctr + 1 + rem = htMaxCtr l) (hk : k < 2 ^ 64) (hpc : s.pc = hsP 140) (h : GI s l tree lf tgt a b sp m) (h18 : s.getReg .x18 = BitVec.ofNat 64 ctr)
    (h26 : s.getReg .x26 = BitVec.ofNat 64 k) :
    SimRun signImage s (srch l tree lf tgt a b (rem + 1) ctr k) (46 + (rem * 48 + (k + 1) * 13700 + 4)) (SPost s l sp (60 + (rem * 62 + (k + 1) * 13700 + 4)) (rem + 1)) := by
  have hn := nums g.l4
  have hmm := g.m; have := g.sp8; have := g.lo; have := g.hi; have := g.l4
  have hR : RODATA_LO = 0xfffa70 := rfl
  have hid : ∀ r ∈ callerClob, r ∈ gClob := by decide
  rw [srch_succ]
  refine (SimRun.bind_flat (m₂ := 5 + (rem * 48 + (k + 1) * 13700 + 4)) (try_run s hpc g hlf h (by omega) h18) ?_).conseq (by omega) (fun _ _ _ h _ => h)
  rintro t ans c ⟨pt, v10, v11, v12, rt, mt, ct⟩ _
  have hX : hWotsX ans < 2 ^ 144 := (ans.extractLsb' 0 144).isLt
  rw [decode_eq g.l4]
  obtain ⟨X, hXd⟩ : ∃ X, hWotsX ans = X := ⟨_, rfl⟩
  rw [hXd] at hX v10 v11 v12 ⊢
  have hN : 0 < N_HTX l := by omega
  have hq : X / N_HTX l < 2 ^ 64 := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hX (le_trans (by norm_num) (Nat.mul_le_mul_right (2 ^ 64) hn.2.2.2.2.2.2.2.2.1)))
  have hrk : X % N_HTX l < N_HTX l := Nat.mod_lt _ hN
  generalize X / N_HTX l = q at *
  generalize X % N_HTX l = rk at *
  have gt : GI t l tree lf tgt a b sp m := h.frame g (rt.mono hid) mt
  obtain ⟨t1, s1, p1, r1, m1⟩ := g3_run t pt (by rw [gt.x2]; omega) (by rw [gt.x2]; omega) q _ v10 (by rw [gt.x2]; exact gt.lim) hq hn.2.2.2.2.2.2.2.1
  have g1 : GI t1 l tree lf tgt a b sp m := gt.frame g (r1.mono (by decide)) fun x _ => m1 x
  have rs1 : RegsPreserved callerClob s t1 := rt.trans r1 (fun _ h => h) (by decide)
  have ms1 : MemEqOutside (gR sp) s t1 := fun x hx => (m1 x).trans (mt x hx)
  -- a miss continues at the next counter
  have miss : ∀ (u : MachineState) (j cyc : Nat), j ≤ 5 → cyc ≤ 8 → Steps signImage t j cyc u → u.pc = hsP 160 → RegsPreserved callerClob s u → MemEqOutside (gR sp) s u →
      SimRun signImage t (srch l tree lf tgt a b rem (ctr + 1) k) (5 + (rem * 48 + (k + 1) * 13700 + 4))
        (fun u' r c₂ => SPost s l sp (60 + (rem * 62 + (k + 1) * 13700 + 4)) (rem + 1) u' r (c.add c₂)) := fun u j cyc hj hcyc su pu ru mu => by
    have gu : GI u l tree lf tgt a b sp m := h.frame g (ru.mono hid) mu
    refine srun su ((ih ctr k u hc hk pu gu ((ru _ (by decide)).trans h18) ((ru _ (by decide)).trans h26)).conseq le_rfl ?_) (by omega)
    intro u' r c₂ hp _
    rw [← ExecCost.add_assoc]
    exact hp.pre (ru.mono hid) mu (cost_add ct (cost_st j cyc)) (by omega) (by omega)
  by_cases hql : q < K_HIT_144 * htCarryT l
  swap
  · rw [if_neg hql] at p1
    rw [if_neg (fun h => hql h.1)]
    exact miss t1 2 2 (by decide) (by decide) s1 p1 rs1 ms1
  rw [if_pos hql] at p1
  obtain ⟨t2, s2, p2, r2, m2⟩ := g4_run t1 p1 (by rw [g1.x27]; omega) (by rw [g1.x27]; omega) q _ tgt ((r1 _ (by decide)).trans v10) (by rw [g1.x27]; exact (metaV g.l4 g1.mt).T)
    hq hn.2.2.2.2.1 (by omega) g1.x8 htg
  have rs2 : RegsPreserved callerClob s t2 := rs1.trans r2 (fun _ h => h) (by decide)
  have ms2 : MemEqOutside (gR sp) s t2 := fun x hx => (m2 x).trans (ms1 x hx)
  by_cases hqt : q % htCarryT l = tgt
  swap
  · rw [if_neg hqt] at p2
    rw [if_neg (fun h => hqt h.2)]
    exact miss t2 5 8 (by decide) (by decide) (s1.trans s2) p2 rs2 ms2
  rw [if_pos hqt] at p2
  rw [if_pos ⟨hql, hqt⟩]
  have g2 : GI t2 l tree lf tgt a b sp m := h.frame g (rs2.mono hid) ms2
  obtain ⟨t3, j3, c3, hj3, hc3, s3, p3, d3, r3, m3⟩ := hit_run t2 p2 g g2 hrk (by rw [r2 _ (by decide), r1 _ (by decide), v11]) (by rw [r2 _ (by decide), r1 _ (by decide), v12])
  have rs3 : RegsPreserved callerClob s t3 := rs2.trans r3 (fun _ h => h) (fun _ h => h)
  have ms3 : MemEqOutside (gR sp) s t3 := ms2.trans m3
  have s13 := (s1.trans s2).trans s3
  by_cases hok : skipOK l (unrankWots l rk) = true
  · rw [if_pos hok] at p3
    simp only [hok, if_true]
    refine sdone s13 ⟨rs3.mono hid, ms3, ⟨p3, by omega, (rs3 _ (by decide)).trans h18, d3, Bud.unrankWots_ok g.l4 hrk⟩, cost_mono (cost_add ct (cost_st _ _)) (by omega) (by omega)⟩ (by omega)
  rw [if_neg hok] at p3
  simp only [hok, if_false]
  obtain ⟨t4, s4, p4, r4, m4⟩ := g13_run t3 p3 k hk ((rs3 _ (by decide)).trans h26)
  have rs4 : RegsPreserved callerClob s t4 := rs3.trans r4 (fun _ h => h) (by decide)
  have ms4 : MemEqOutside (gR sp) s t4 := fun x hx => (m4 x).trans (ms3 x hx)
  cases k with
  | zero =>
    rw [if_pos rfl] at p4
    obtain ⟨t5, s5, p5, v5, r5, m5⟩ := g6_run t4 p4
    refine sdone ((s13.trans s4).trans s5) ⟨(rs4.trans r5 (fun _ h => h) (by decide)).mono hid, fun x hx => (m5 x).trans (ms4 x hx),
      ⟨p5, by rw [v5, rs4 _ (by decide), h.x20]⟩, cost_mono (cost_add ct (cost_st _ _)) (by omega) (by omega)⟩ (by omega)
  | succ k =>
    rw [if_neg (by omega)] at p4
    obtain ⟨t5, s5, p5, v5, r5, m5⟩ := g14_run t4 p4
    have rs5 : RegsPreserved gClob s t5 := (rs4.mono hid).trans r5 (fun _ h => h) (by decide)
    have ms5 : MemEqOutside (gR sp) s t5 := fun x hx => (m5 x).trans (ms4 x hx)
    refine srun ((s13.trans s4).trans s5) ((ih ctr k t5 hc (by omega) p5 (h.frame g rs5 ms5) (by rw [r5 _ (by decide), rs4 _ (by decide), h18])
      (by rw [v5, rs4 _ (by decide), h26, ofNat_dec hk])).conseq le_rfl ?_) (by omega)
    intro u' r c₂ hp _
    rw [← ExecCost.add_assoc]
    exact hp.pre rs5 ms5 (cost_add ct (cost_st _ _)) (by omega) (by omega)

theorem next_run (g : Geo l sp m) (hlf : lf < 1024) (htg : tgt < 2 ^ 64) : ∀ rem, NextOK l tree lf tgt a b sp m rem := by
  intro rem
  induction rem with
  | zero =>
    intro ctr k s hc hk hpc h h18 h26
    have hn := nums g.l4
    obtain ⟨t1, s1, p1, v1, r1, m1⟩ := g5_run s hpc ctr _ h18 h.x19 (by omega) (by omega)
    rw [if_neg (by omega)] at p1
    obtain ⟨t2, s2, p2, v2, r2, m2⟩ := g6_run t1 p1
    rw [srch, searchSkipM]
    exact sdone (s1.trans s2) ⟨(r1.trans r2 (c := gClob) (by decide) (by decide)), fun x _ => (m2 x).trans (m1 x), ⟨p2, by rw [v2, r1 _ (by decide), h.x20]⟩,
      cost_mono (cost_st _ _) (by omega) (by omega)⟩ (by omega)
  | succ rem ih =>
    intro ctr k s hc hk hpc h h18 h26
    have hn := nums g.l4
    obtain ⟨t1, s1, p1, v1, r1, m1⟩ := g5_run s hpc ctr _ h18 h.x19 (by omega) (by omega)
    rw [if_pos (by omega)] at p1
    have g1 := h.frame g (r1.mono (by decide)) fun x _ => m1 x
    refine srun s1 ((body_run g hlf htg ih (ctr + 1) k t1 (by omega) hk p1 g1 v1 ((r1 _ (by decide)).trans h26)).conseq le_rfl ?_) (by omega)
    intro u' r c₂ hp _
    exact hp.pre (r1.mono (by decide)) (fun x _ => m1 x) (cost_st _ _) (by omega) (by omega)

/-- The whole search of layer `l`. -/
theorem search_run (g : Geo l sp m) (hlf : lf < 1024) (htg : tgt < 2 ^ 64) (s : MachineState) (hpc : s.pc = hsP 140) (h : GI s l tree lf tgt a b sp m)
    (h18 : s.getReg .x18 = 0#64) (h26 : s.getReg .x26 = 13#64) :
    SimRun signImage s (srch l tree lf tgt a b (htMaxCtr l) 0 SKIP_K) (htMaxCtr l * 48 + 192000) (SPost s l sp (htMaxCtr l * 62 + 192000) (htMaxCtr l)) := by
  obtain ⟨rem, hr⟩ : ∃ rem, htMaxCtr l = rem + 1 := ⟨htMaxCtr l - 1, by have := g.l4; interval_cases l <;> rfl⟩
  rw [hr]
  exact (body_run g hlf htg (next_run g hlf htg rem) 0 13 s (by omega) (by decide) hpc h h18 h26).conseq (by omega)
    fun t r c hp _ => ⟨hp.1, hp.2.1, hp.2.2.1, cost_mono hp.2.2.2 (by omega) le_rfl⟩
end

end ShrincsGolfCandidate.S2769.Machine.HtS
