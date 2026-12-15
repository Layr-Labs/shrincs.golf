import ShrincsGolfCandidate.Match.Machine.SrLazyTree
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.Machine.SrRead

section E1SrLazyPut

/-! # Tree search, part 4: `PutS` and `PairS`, the two pieces of the lazy phase without control flow

`NextQ` is `NextSpec` with the bound only for the pair that is taken: `PairS` says nothing about the indices of the other waiting pairs. -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

shrincs_block lpA := symRun {} ((CODE_ms_search.drop 57).take 2) 0x1000#64 2
shrincs_block lpB := symRun {} ((CODE_ms_search.drop 60).take 1) 0x1000#64 1
shrincs_block lpC := symRun {} ((CODE_ms_search.drop 64).take 1) 0x1000#64 1
shrincs_block lpD := symRun {} ((CODE_ms_search.drop 66).take 1) 0x1000#64 1

variable {M : MemPred} {image : Image} {b : Word} {T : Tab} {c : Ctx}

/-! ### Frames -/

/-- A word outside the ranges `rs`, by its number. -/
theorem outN {rs : List (Nat × Nat)} {s t : MachineState} (h : MemEqOutside rs s t) {a : Nat} (ha : a < MEMORY_BYTES) (hr : ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := h _ fun r hm => by rw [tn ha.le]; exact hr r hm

theorem Env.frameP (hT : TabOK T) {s t : MachineState} (h : Env T s) (hr : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r)
    (hm : ∀ a < MEMORY_BYTES, ¬ Scr T a → (a < 0x110000 ∨ srTabHi ≤ a) → t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) : Env T t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  refine ⟨(hr _ (by decide)).trans h.sp, (hr _ (by decide)).trans h.s2, (hr _ (by decide)).trans h.s3, (hr _ (by decide)).trans h.s4, (hr _ (by decide)).trans h.s5,
    (hr _ (by decide)).trans h.s6, (hr _ (by decide)).trans h.s7, fun d hd k hk => ?_, ?_⟩
  · have h0 := hT.tb
    have h3 := hT.tbo (T.tb + 64 * d + 8 * k) (by omega) (by omega)
    exact (hm _ (by omega) h3.1 h3.2).trans (h.tab d hd k hk)
  · exact h.inp.frame hT (fun a lo up => hm a (by omega) (by unfold Scr; have := hT.F; omega) (Or.inl (by omega)))


theorem Same.env (hT : TabOK T) {A : Nat → Prop} {s t : MachineState} (hm : Same T A s t) (hA : ∀ a, A a → 0x110000 ≤ a ∧ a < srTabHi) (h : Env T s)
    (hr : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], t.getReg r = s.getReg r) : Env T t :=
  Env.frameP hT h hr fun a ha h1 h2 => hm a ha h1 fun h => by have := hA a h; omega

theorem WaitAt.same {u v : MachineState} {i st : Nat} {q : List (Nat × Nat)} (h : ∀ a, v.getMem a = u.getMem a) : WaitAt T u i st q → WaitAt T v i st q := fun ⟨y, ps, w1, w2, w3, w4⟩ =>
  ⟨y, ps, w1, (h _).trans w2, (h _).trans w3, Chain.frameZ (n := ps.sum + 1) (fun j _ => h _) ps (fun j hj => Nat.lt_succ_of_le (List.single_le_sum (by simp) j hj)) w4⟩

/-! ### Blocks of the main program -/

theorem callMM {dead : Prop} (hb : LazyCode1 image b dead) (i k : Nat) (w : BitVec 32) (off : BitVec 21) (hw : (CODE_ms_search.take 101)[i]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (ho : BitVec.ofNat 64 (4 * i) + signExtend21 off = BitVec.ofNat 64 (4 * k)) (s : MachineState) (hpc : s.pc = ad b i) (hi : 1 ≤ i := by decide) :
    ∃ t, MSteps M image s 1 1 t ∧ t.pc = ad b k ∧ t.getReg .x1 = ad b (i + 1) ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h1, h2, h3⟩ := callSM1 (M := M) hb.search hi hw hd s hpc
  exact ⟨t, h1, by rw [h2, ad, BitVec.add_assoc, ho], h3⟩

theorem callM (hb : LazyCode image b) (i k : Nat) (w : BitVec 32) (off : BitVec 21) (hw : (CODE_ms_search.take 101)[i]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (ho : BitVec.ofNat 64 (4 * i) + signExtend21 off = BitVec.ofNat 64 (4 * k)) (s : MachineState) (hpc : s.pc = ad b i) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = ad b k ∧ t.getReg .x1 = ad b (i + 1) ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h1, h2, h3⟩ := callSM (M := M_any) hb.search hw hd s hpc
  exact ⟨t, h1.toSteps, by rw [h2, ad, BitVec.add_assoc, ho], h3⟩

/-! ### `m1_put` -/

theorem putS_specM {dead : Prop} (hb : LazyCode1 image b dead) (hT : TabOK T) (hA : AppendSpecM image b T M) (hR : ReadSpecM image b T M) : PutSM M image b T := by
  intro s p st n e es ds hpc hE h1 h2 hat he hroom hes hds hN hD hn hst
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := he
  obtain ⟨F8, F0, F1⟩ := hT.F
  have t2 := hT.tip0.2
  have hm2 : st % 2 < 2 := Nat.mod_lt _ (by decide)
  have hm2' : (st + 1) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hne : 2 * p + st % 2 ≠ 2 * p + (st + 1) % 2 := by omega
  generalize hc : 2 * p + st % 2 = ch at *
  generalize hd : 2 * p + (st + 1) % 2 = dd at *
  have hcN : T.Nd ch := ⟨by omega, by omega⟩
  have hdN : T.Nd dd := ⟨by omega, by omega⟩
  have rg : ∀ a, Own T ch a → 0x110000 ≤ a ∧ a < srTabHi := fun a h => Own.rangeZ hT hcN.2 h
  have far : ∀ j, 1 ≤ j → j < 2 * T.tip0 → j ≠ ch → ∀ a, Own T j a → ¬ Own T ch a := fun j j1 j2 j3 a h h' => j3 (hT.sep j ch a j1 j2 (by omega) hcN.2 h h')
  -- ms_append
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := callMM (M := M) hb 63 420 0x594000ef#32 _ rfl rfl (by decide) s hpc
  have E1 : Env T s1 := Env.frameP hT hE (fun r hr => g1 r (by intro h; rw [List.mem_singleton.mp h] at hr; exact absurd hr (by decide))) fun a _ _ _ => m1 _
  have N1 : ∀ {i rd : Nat} {l : List PEnt}, T.Nd i → NodeL T s i rd l → NodeL T s1 i rd l := fun hi h => h.frameZ hi fun a _ => m1 _
  obtain ⟨s2, ⟨k2, y2, l2, l2', r2⟩, at2, _, N2, q2, g2, m2⟩ := hA s1 ch es.length es e q1 E1 hcN
    ⟨⟨(g1 _ (by decide)).trans hat.1.1, (g1 _ (by decide)).trans hat.1.2⟩, (g1 _ (by decide)).trans hat.2.1, (g1 _ (by decide)).trans hat.2.2⟩ (N1 hcN hN) hroom
    ((g1 _ (by decide)).trans v0) ((g1 _ (by decide)).trans v1) v2 ((g1 _ (by decide)).trans v3) v4 v5
  rw [ra1, adEven1 hb.search] at q2
  have S2 : ∀ a < MEMORY_BYTES, ¬ Own T ch a → s2.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => (outN m2 ha (by
    have o1 : ¬ (T.eb ch + 24 * es.length ≤ a ∧ a < T.eb ch + 24 * es.length + 24) := fun x => h (Or.inr ⟨hcN, Or.inl ⟨by omega, by omega⟩⟩)
    have o2 : ¬ (Tab.sa ch ≤ a ∧ a < Tab.sa ch + 8) := fun x => h (Or.inl ⟨by omega, by omega⟩)
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans (m1 _)
  have E2 : Env T s2 := Env.frameP hT E1 (fun r hr => g2 r (by revert r; decide)) fun a ha _ h => by
    rw [S2 a ha (fun h' => by have := rg a h'; omega), ← m1]
  -- a0 = s9 - 1
  have r3 := symRun_msteps_reloc (M := M) lpC rfl (hb.search.sub 64 1 (by decide) (by decide)) s2 q2 trivial
  have p3 : lpC.res.pc.eval s2 + (b + BitVec.ofNat 64 (4 * 64) - 0x1000#64) = ad b 65 := by dsimp only [lpC.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p3] at r3
  have g3 : RegsPreserved [.x10] s2 (lpC.res.st.toState s2 (ad b 65)) := SymState.regsPreserved rfl s2 _
  have m3 : ∀ a, (lpC.res.st.toState s2 (ad b 65)).getMem a = s2.getMem a := fun a => rfl
  have q3 : (lpC.res.st.toState s2 (ad b 65)).pc = ad b 65 := rfl
  have x10 : (lpC.res.st.toState s2 (ad b 65)).getReg .x10 = BitVec.ofNat 64 es.length := by
    change s2.getReg .x25 + 18446744073709551615#64 = _
    rw [at2.2.2, ← ad8 _ 1, BitVec.add_assoc, show (BitVec.ofNat 64 1 + 18446744073709551615#64 : Word) = 0#64 by decide, BitVec.add_zero]
  generalize lpC.res.st.toState s2 (ad b 65) = s3 at *
  -- ms_read
  obtain ⟨s4, r4, q4, ra4, g4, m4⟩ := callMM (M := M) hb 65 601 0x061000ef#32 _ rfl rfl (by decide) s3 q3
  have G4 : RegsPreserved [.x1, .x10] s2 s4 := g3.trans g4 (by decide) (by decide)
  have M4 : ∀ a, s4.getMem a = s2.getMem a := fun a => (m4 a).trans (m3 a)
  have E4 : Env T s4 := Env.frameP hT E2 (fun r hr => G4 r (by revert r; decide)) fun a _ _ _ => M4 _
  have hsa : ∀ x < 32, ¬ Own T ch (Tab.sa p + x) := fun x hx => far p h1 (by omega) (by omega) _ (Or.inl ⟨by omega, by omega⟩)
  have saM : ∀ x < 32, Tab.sa p + x < MEMORY_BYTES := fun x hx => by unfold Tab.sa; omega
  have ll : (es ++ [e]).length = es.length + 1 := by simp
  obtain ⟨s5, ⟨k5, y5, l5, l5', r5⟩, at5, N5, D5, n5, st5, W5, q5, g5, m5⟩ := hR s4 p ch dd st es.length ds.length n (es ++ [e]) ds q4 E4 h1 h2 hc.symm hd.symm
    ⟨(G4 _ (by decide)).trans at2.1.1, (G4 _ (by decide)).trans at2.1.2⟩ ((g4 _ (by decide)).trans x10) ((M4 _).trans ((S2 _ (saM 0 (by decide)) (hsa 0 (by decide))).trans hn))
    ((M4 _).trans ((S2 _ (saM 8 (by decide)) (hsa 8 (by decide))).trans hst)) (N2.frameZ hcN fun a _ => M4 _) (by omega)
    (hD.frameZ hdN fun a ha => (M4 _).trans (S2 a (own_scrZ hT hdN.2 ha).2 (far dd (by omega) hdN.2 hne.symm a ha)))
  rw [ra4, adEven1 hb.search] at q5
  have S5 : Same T (fun a => Own T ch a ∧ ¬ (Tab.sa ch + 8 ≤ a ∧ a < Tab.sa ch + 32) ∨ (Tab.sa p + 8 ≤ a ∧ a < Tab.sa p + 32)) s s5 := fun a ha hs h => by
    have h' := not_or.mp h
    have hsc : Tab.sa ch + 32 ≤ 0x190000 := by unfold Tab.sa; omega
    have el := hT.eb ch hcN
    have ll' := hT.lb ch hcN
    have nin : ∀ {P : Prop}, (P → Own T ch a) → (P → ¬ (Tab.sa ch + 8 ≤ a ∧ a < Tab.sa ch + 32)) → ¬ P := fun h1 h2 x => h'.1 ⟨h1 x, h2 x⟩
    refine (outN m5 ha ?_).trans ((M4 _).trans ((outN m2 ha ?_).trans (m1 _)))
    rotate_left
    · have o1 : ¬ (T.eb ch + 24 * es.length ≤ a ∧ a < T.eb ch + 24 * es.length + 24) := nin (fun x => Or.inr ⟨hcN, Or.inl ⟨by omega, by omega⟩⟩) fun x => by omega
      have o2 : ¬ (Tab.sa ch ≤ a ∧ a < Tab.sa ch + 8) := nin (fun x => Or.inl ⟨by omega, by omega⟩) fun x => by omega
      simp only [List.forall_mem_cons]
      exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩
    have hr := N5.room
    have o1 : ¬ (T.eb ch ≤ a ∧ a < T.eb ch + 24 * (es ++ [e]).length) := nin (fun x => Or.inr ⟨hcN, Or.inl ⟨by omega, by omega⟩⟩) fun x => by omega
    have o2 : ¬ (T.lb ch ≤ a ∧ a < T.lb ch + 8 * 2 ^ T.bt ch) := nin (fun x => Or.inr ⟨hcN, Or.inr (Or.inl x)⟩) fun x => by omega
    unfold Scr at hs
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩
  have E5 : Env T s5 := by
    refine S5.env hT (fun a h => h.elim (fun h => rg a h.1) fun h => by unfold Tab.sa at h; omega) hE fun r hr => ?_
    rw [g5 r (by revert r; decide), G4 r (by revert r; decide), g2 r (by revert r; decide), g1 r (by revert r; decide)]
  -- back to m1_look
  have r6 := symRun_msteps_reloc (M := M) lpD rfl (hb.search.sub 66 1 (by decide) (by decide)) s5 q5 trivial
  have p6 : lpD.res.pc.eval s5 + (b + BitVec.ofNat 64 (4 * 66) - 0x1000#64) = ad b 48 := by dsimp only [lpD.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p6] at r6
  have g6 : ∀ r, (lpD.res.st.toState s5 (ad b 48)).getReg r = s5.getReg r := fun r => SymState.regsPreserved (st := lpD.res.st) (clob := []) rfl s5 _ r (by simp)
  have m6 : ∀ a, (lpD.res.st.toState s5 (ad b 48)).getMem a = s5.getMem a := fun a => rfl
  have q6 : (lpD.res.st.toState s5 (ad b 48)).pc = ad b 48 := rfl
  generalize lpD.res.st.toState s5 (ad b 48) = s6 at *
  refine ⟨s6, _, _, ?_, ?_, ((((r1.trans r2).trans r3).trans r4).trans r5).trans r6, q6, Env.frameP hT E5 (fun r _ => g6 r) fun a _ _ _ => m6 _,
    ⟨⟨(g6 _).trans at5.1.1, (g6 _).trans at5.1.2⟩, (g6 _).trans at5.2.1, (g6 _).trans at5.2.2⟩, N5.frameZ hcN fun a _ => m6 _, (m6 _).trans st5, ?_,
    (fun a ha hs h => (m6 _).trans (S5 a ha hs h)), ?_, fun a ha => ?_⟩
  · simp only [lpC.res, lpD.res]; omega
  · simp only [lpC.res, lpD.res]; omega
  rotate_left
  · exact (((g1.trans g2 (by decide) (by decide) : RegsPreserved allClob s s2).trans G4 (fun _ h => h) (by decide)).trans g5 (fun _ h => h) (by decide)).trans
      (fun r _ => g6 r : RegsPreserved allClob s5 s6) (fun _ h => h) (fun _ h => h)
  · have a1 := ha (0x110000, srTabHi) (by simp)
    have a2 := ha (T.F + 112, T.F + 144) (by simp)
    have o1 := hT.eb ch hcN
    have o2 := hT.lb ch hcN
    have o3 := N5.room
    have o4 : 0x110000 ≤ Tab.sa ch ∧ Tab.sa ch + 8 ≤ srTabHi ∧ 0x110000 ≤ Tab.sa p ∧ Tab.sa p + 32 ≤ srTabHi := by unfold Tab.sa; omega
    dsimp only at a1 a2
    rw [m6, m5 a, M4, m2 a, m1]
    · simp only [List.forall_mem_cons]
      exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩
    · simp only [List.forall_mem_cons]
      exact ⟨by omega, by omega, by omega, by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩
  · have eb : T.bt ch = T.bt (2 * p) := by
      rcases Nat.mod_two_eq_zero_or_one st with h | h
      · rw [← hc, h, Nat.add_zero]
      · have := (hT.bt ch hcN).2.1
        rw [← this, ← hc, h]; congr 1
        have a : ((2 * p + 1) ^^^ 1) / 2 = p := by rw [Nat.xor_div_two]; simp; omega
        have d : ((2 * p + 1) ^^^ 1) % 2 = 0 := by rw [Nat.xor_mod_two_eq]; omega
        omega
    have W6 := WaitAt.same m6 W5
    rw [eb] at W6
    rcases Nat.mod_two_eq_zero_or_one st with h | h
    · rw [if_pos h, newP_eq _ _ _ _ (by rw [if_pos h]; omega)]
      simp only [h, if_true] at W6 ⊢
      rw [show min (st / 2) ds.length = ds.length by omega, ← hes]; exact W6
    · rw [if_neg (by omega), newP_eq _ _ _ _ (by rw [if_neg (by omega)]; omega)]
      simp only [h, Nat.one_ne_zero, if_false] at W6 ⊢
      rw [show min (st / 2 + 1) ds.length = ds.length by omega, ← hes]; exact W6

theorem putS_spec (hb : LazyCode image b) (hT : TabOK T) (hA : AppendSpec image b T) (hR : ReadSpec image b T) : PutS image b T :=
  (putS_specM (M := M_any) hb.to1 hT
    (fun s i rd es e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      let ⟨t, ⟨k, y, lk, ly, r⟩, rest⟩ := hA s i rd es e h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
      ⟨t, ⟨k, y, lk, ly, Steps.toMSteps_any r⟩, rest⟩)
    (fun s i c d st j rd n es es' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
      let ⟨t, ⟨k, y, lk, ly, r⟩, rest⟩ := hR s i c d st j rd n es es' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
      ⟨t, ⟨k, y, lk, ly, Steps.toMSteps_any r⟩, rest⟩)).toPutS

/-! ### `m1_pair` -/

/-- `NextSpec`, with the bound for the first pair only. -/
def NextQ (image : Image) (b : Word) (T : Tab) : Prop := ∀ (s : MachineState) (i st : Nat) (p : Nat × Nat) (q : List (Nat × Nat)), s.pc = ad b 583 → Env T s → 1 ≤ i →
  i < T.tip0 → AtN T s i → s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st (p :: q) →
  p.1 < T.room (2 * i) → p.2 < T.room (2 * i + 1) → s.getReg .x10 = BitVec.ofNat 64 p.1 → s.getReg .x11 = BitVec.ofNat 64 p.2 →
  ∃ t, Run image s t 33 ∧ t.pc = ad b 381 ∧ t.getReg .x1 = ad b 598 ∧ t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * p.1) ∧
    t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * p.2) ∧ WaitAt T t i st q ∧ t.getMem (BitVec.ofNat 64 (T.F + 128)) = BitVec.ofNat 64 (p.1 + 2 ^ 16 * p.2) ∧
    t.getMem (BitVec.ofNat 64 (T.F + 136)) = s.getReg .x1 ∧ RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x28, .x29] s t ∧
    MemEqOutside [(T.F + 128, T.F + 144), (Tab.sa i + 24, Tab.sa i + 32)] s t

/-- Memory-predicated `NextQ`. -/
def NextQM (M : MemPred) (image : Image) (b : Word) (T : Tab) : Prop := ∀ (s : MachineState) (i st : Nat) (p : Nat × Nat) (q : List (Nat × Nat)), s.pc = ad b 583 → Env T s → 1 ≤ i →
  i < T.tip0 → AtN T s i → s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st (p :: q) →
  p.1 < T.room (2 * i) → p.2 < T.room (2 * i + 1) → s.getReg .x10 = BitVec.ofNat 64 p.1 → s.getReg .x11 = BitVec.ofNat 64 p.2 →
  ∃ t, RunM M image s t 33 ∧ t.pc = ad b 381 ∧ t.getReg .x1 = ad b 598 ∧ t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * p.1) ∧
    t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * p.2) ∧ WaitAt T t i st q ∧ t.getMem (BitVec.ofNat 64 (T.F + 128)) = BitVec.ofNat 64 (p.1 + 2 ^ 16 * p.2) ∧
    t.getMem (BitVec.ofNat 64 (T.F + 136)) = s.getReg .x1 ∧ RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x28, .x29] s t ∧
    MemEqOutside [(T.F + 128, T.F + 144), (Tab.sa i + 24, Tab.sa i + 32)] s t

/-- What a 16-bit field can name. -/
theorem chain_lt {f : Nat} {s : MachineState} {eb : Nat} : ∀ {l : List Nat} {j : Nat}, Chain f s eb (j :: l) → ∀ k ∈ l, k < 2 ^ 16
  | [], _, _, k, hk => absurd hk List.not_mem_nil
  | x :: l, j, ⟨h1, h2⟩, k, hk => by
    rcases List.mem_cons.mp hk with rfl | hk
    · have : fld f s eb j < 2 ^ 16 := Nat.mod_lt _ (by decide)
      rw [h1] at this; simp only [hd1] at this; omega
    · exact chain_lt h2 k hk

theorem wait_lt {s : MachineState} {i st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)} (h : WaitAt T s i st (p :: q)) (h1 : p.1 < 2 ^ 16) (h2 : p.2 < 2 ^ 16) :
    ∀ r ∈ q, r.1 < 2 ^ 16 ∧ r.2 < 2 ^ 16 := by
  obtain ⟨e, ps, hq, _, _, hc⟩ := h
  cases ps with
  | nil => cases hq
  | cons j ps =>
    rw [List.map_cons, List.cons.injEq] at hq
    obtain ⟨rfl, rfl⟩ := hq
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    have := chain_lt hc k hk
    split_ifs at h1 h2 ⊢
    · exact ⟨h1, this⟩
    · exact ⟨this, h2⟩

/-- `next_spec` (`SrChain.lean`) with the weaker bound (`MSteps`). -/
theorem next_qM {dead : Prop} (hc : SrCold image b dead) (h : TabOK T) (hM : TabM M T) : NextQM M image b T := by
  intro s i st p q hpc hE h1 h2 hA r24 c1 hW hp1 hp2 r10 r11
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have t2 := h.tip0.2
  have hs : Tab.sa i = 0x110000 + 32 * i := rfl
  obtain ⟨F8, F0, F1⟩ := h.F
  have hN := kidNd h1 h2 0 (by omega)
  have hN' := kidNd h1 h2 1 (by omega)
  rw [Nat.add_zero] at hN
  have hb := h.eb _ hN
  have hb' := h.eb _ hN'
  have c2 := (h.cap _ hN).2.2
  have c2' := (h.cap _ hN').2.2
  obtain ⟨e, j, ps, hp, hq', w16, w24, fj, cj⟩ := hW.cons
  -- save the return address and the indices
  obtain ⟨s1, t1, m1⟩ : ∃ u, StpM M image (ad b 583) 4 4 [.x6] s u ∧ ∀ a, u.getMem a = if a = BitVec.ofNat 64 (T.F + 128) then BitVec.ofNat 64 (p.1 + 2 ^ 16 * p.2) else
      if a = BitVec.ofNat 64 (T.F + 136) then s.getReg .x1 else s.getMem a := by
    have v1 : OkM M (s.getReg .x2 + 128#64) := by rw [hE.sp, ad8]; exact hM.okF h (o := 128) (by omega) (by decide)
    have v2 : OkM M (s.getReg .x2 + 136#64) := by rw [hE.sp, ad8]; exact hM.okF h (o := 136) (by omega) (by decide)
    refine ⟨_, ⟨symRun_msteps_reloc (M := M) nx1 rfl (CodeAt.sub hc.next 0 4 (by decide)) s (codeA hpc hc.next)
      (by simp only [Result.obligsM, nx1.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact ⟨v1, v2⟩), by rw [SymState.toState_pc]; dsimp only [nx1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl,
      SymState.regsPreserved rfl s _⟩, fun a => ?_⟩
    have eo : s.getReg .x10 ||| s.getReg .x11 <<< 16 = BitVec.ofNat 64 (p.1 + 2 ^ 16 * p.2) := by
      rw [r10, r11]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega),
        Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega : p.1 < 2 ^ 16)]; omega
    rw [← eo, ← ad8 T.F 128, ← ad8 T.F 136, ← hE.sp]
    simp only [SymState.toState_getMem, nx1.res, memEval, Addr.eval, E.eval, BinOp.eval, show (16#64 : Word).toNat % 64 = 16 from rfl]; rfl
  have o1 : MemEqOutside [(T.F + 128, T.F + 144)] s s1 := fun a ha => by
    have := ha _ List.mem_cons_self
    dsimp only at this
    rw [m1, if_neg, if_neg] <;> rintro rfl <;> rw [tn (by omega)] at this <;> omega
  -- the addresses
  obtain ⟨s2, t2', q2, ra2, g2, m2⟩ := callSM (M := M) (i := 4) hc.next rfl rfl s1 t1.pc
  have q2' : s2.pc = ad b 366 := by rw [q2]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have k2 : ∀ r ∉ [Reg.x1, .x6], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g2 r (by simp [hr])).trans (t1.regs r (by simp [hr]))
  have om : ∀ a, (∀ x ∈ [(T.F + 128, T.F + 144)], a.toNat < x.1 ∨ x.2 ≤ a.toNat) → s2.getMem a = s.getMem a := fun a ha => (m2 a).trans (o1 a ha)
  have tabW : ∀ k < 8, s2.getMem (BitVec.ofNat 64 (T.row (2 * i + 0) + 8 * k)) = T.w (2 * i + 0).log2 k := fun k hk => by
    have h0 := log2_lt h (kidNd h1 h2 0 (by omega))
    have h2 := h.tb
    have h3 := (h.tbo (T.row (2 * i + 0) + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
    unfold Scr at h3
    rw [om _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by unfold Tab.row; omega)]; dsimp only; omega)]
    exact hE.tab _ h0 k hk
  obtain ⟨s3, ⟨n3, k3, hn3, hk3, t3⟩, x10, x11, q3, g3, m3⟩ := shared_kids_coreM hc h hM q2' h1 h2 (tabW 0 (by omega)) (tabW 1 (by omega)) ⟨(k2 _ (by decide)).trans hA.1, (k2 _ (by decide)).trans hA.2⟩
    ((k2 _ (by decide)).trans r10) ((k2 _ (by decide)).trans r11)
  rw [ra2, adEven hc.next] at q3
  have o3 : MemEqOutside [(T.F + 128, T.F + 144)] s s3 := fun a ha => (m3 a).trans (om a ha)
  have k3' : ∀ r ∉ [Reg.x1, .x6, .x10, .x11, .x28, .x29], s3.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g3 r (by simp [hr])).trans (k2 r (by simp [hr]))
  -- the address of the partner
  have x24 := (k3' .x24 (by decide)).trans r24
  have c3 : s3.getMem (s3.getReg .x24 + 8#64) = BitVec.ofNat 64 st := by
    rw [x24, ad8, o3 _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by omega)]; dsimp only; omega)]; exact c1
  have v8 : OkM M (s3.getReg .x24 + 8#64) := by rw [x24, ad8]; exact hM.okLo (by omega) (by omega)
  have hj : j < T.room (2 * i + st % 2) := by
    rcases Nat.mod_two_eq_zero_or_one st with c | c <;> rw [c] at hp ⊢ <;> simp at hp <;> rw [hp] at hp1 hp2
    · exact hp1
    · exact hp2
  have hbj := h.eb _ (kidNd h1 h2 (st % 2) (Nat.mod_lt _ (by omega)))
  obtain ⟨s4, n4, hn4, t4, x6, m4⟩ : ∃ u n, n ≤ 5 ∧ StpM M image (ad b 583) n 10 [.x5, .x6] s3 u ∧ u.getReg .x6 = BitVec.ofNat 64 (T.eb (2 * i + st % 2) + 24 * j) ∧ ∀ a, u.getMem a = s3.getMem a := by
    obtain ⟨u, hu, u6, mu⟩ : ∃ u, StpM M image (ad b 583) 4 (if st % 2 = 1 then 10 else 9) [.x5, .x6] s3 u ∧ u.getReg .x6 = s3.getReg .x11 ∧ ∀ a, u.getMem a = s3.getMem a := by
      refine ⟨_, ⟨symRun_msteps_reloc (M := M) nx2 rfl (CodeAt.sub hc.next 5 4 (by decide)) s3 q3 (by simp only [Result.obligsM, nx2.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact v8), ?_,
        SymState.regsPreserved rfl s3 _⟩, rfl, fun a => rfl⟩
      rw [SymState.toState_pc]; dsimp only [nx2.res, E.eval]
      exact pcT (c := CmpOp.ne.eval (s3.getMem (s3.getReg .x24 + 8#64) &&& 1#64) 0#64) (by rw [c3, and1]; exact odd_ne st) rfl rfl
    by_cases c : st % 2 = 1
    · rw [if_pos c] at hu hp
      exact ⟨u, 4, by omega, hu, by rw [u6, x11, hp, c], mu⟩
    · rw [if_neg c] at hu hp
      obtain ⟨w, hw, w6, mw⟩ : ∃ w, StpM M image (ad b 583) 1 10 [.x6] u w ∧ w.getReg .x6 = u.getReg .x10 ∧ ∀ a, w.getMem a = u.getMem a :=
        ⟨_, ⟨symRun_msteps_reloc (M := M) nx3 rfl (CodeAt.sub hc.next 9 1 (by decide)) u hu.pc (by trivial), by rw [SymState.toState_pc]; dsimp only [nx3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl,
          SymState.regsPreserved rfl u _⟩, rfl, fun a => rfl⟩
      exact ⟨w, 5, le_rfl, hu.trans hw [.x5, .x6], by rw [w6, hu.keep .x10, x10, hp, show st % 2 = 0 by omega]; rfl, fun a => (mw a).trans (mu a)⟩
  have hlw : s4.getMem (s4.getReg .x6 + 16#64) = s.getMem (BitVec.ofNat 64 (T.eb (2 * i + st % 2) + 24 * j + 16)) := by
    rw [x6, ad8, m4, o3 _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by omega)]; dsimp only; omega)]
  have y24 := (t4.keep .x24).trans x24
  -- the queue moves on
  obtain ⟨s5, t5, m5⟩ : ∃ u, StpM M image (ad b 583) 4 14 [.x6] s4 u ∧ ∀ a, u.getMem a = if a = BitVec.ofNat 64 (Tab.sa i + 24) then BitVec.ofNat 64 (hd1 ps) else s4.getMem a := by
    have v1 : OkM M (s4.getReg .x24 + 24#64) := by rw [y24, ad8]; exact hM.okLo (by omega) (by omega)
    have v2 : OkM M (s4.getReg .x6 + 16#64) := by rw [x6, ad8]; exact hM.okLo (by omega) (by omega)
    refine ⟨_, ⟨symRun_msteps_reloc (M := M) nx4 rfl (CodeAt.sub hc.next 10 4 (by decide)) s4 t4.pc (by simp only [Result.obligsM, nx4.res, Oblig.allM, Oblig.holdsM, Addr.eval, E.eval]; exact ⟨v1, v2⟩),
      by rw [SymState.toState_pc]; dsimp only [nx4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl s4 _⟩, fun a => ?_⟩
    have ev : (s4.getMem (s4.getReg .x6 + 16#64) <<< 16) >>> 48 = BitVec.ofNat 64 (hd1 ps) := by rw [hlw, fld32, ← fj]; rfl
    rw [← ev, ← ad8 (Tab.sa i) 24, ← y24]
    simp only [SymState.toState_getMem, nx4.res, memEval, Addr.eval, E.eval, BinOp.eval, show (16#64 : Word).toNat % 64 = 16 from rfl, show (48#64 : Word).toNat % 64 = 48 from rfl]
  obtain ⟨s6, t6, q6, ra6, g6, m6⟩ := callSM (M := M) (i := 14) hc.next rfl rfl s5 t5.pc
  have q6' : s6.pc = ad b 381 := by rw [q6]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  have k6 : ∀ r ∉ [Reg.x1, .x5, .x6], s6.getReg r = s3.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g6 r (by simp [hr])).trans ((t5.regs r (by simp [hr])).trans (t4.regs r (by simp [hr])))
  have far : ∀ a, a ≤ MEMORY_BYTES → a ≠ Tab.sa i + 24 → s6.getMem (BitVec.ofNat 64 a) = s3.getMem (BitVec.ofNat 64 a) := fun a ha hne => by
    rw [m6, m5, if_neg (ne' ha (by omega) hne), m4]
  have low : ∀ a, a < T.F + 128 → a ≠ Tab.sa i + 24 → s6.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha hne => by
    rw [far a (by omega) hne, o3 _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by omega)]; exact Or.inl ha)]
  refine ⟨s6, ⟨_, _, ?_, ?_, ((((t1.run.trans t2').trans t3).trans t4.run).trans t5.run).trans t6⟩, q6', by rw [ra6, adAdd], (k6 _ (by decide)).trans x10, (k6 _ (by decide)).trans x11, ?_, ?_, ?_,
    fun r hr => ?_, fun a ha => ?_⟩
  · omega
  · omega
  · refine ⟨e, ps, hq', by rw [low _ (by omega) (by omega)]; exact w16, by rw [m6, m5, if_pos rfl], cj.congr fun k hk => ?_⟩
    have hk' : k < 2 ^ 16 := chain_lt (j := j) ⟨fj, cj⟩ k hk
    unfold fld lw; rw [low _ (by omega) (by omega)]
  · rw [far _ (by omega) (by omega), m3, m2, m1, if_pos rfl]
  · rw [far _ (by omega) (by omega), m3, m2, m1, if_neg (ne' (by omega) (by omega) (by omega)), if_pos rfl]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (k6 r (by simp [hr])).trans (k3' r (by simp [hr]))
  · have a1 := ha _ List.mem_cons_self
    have a2 := ha (Tab.sa i + 24, Tab.sa i + 32) (by simp)
    dsimp only at a1 a2
    rw [m6, m5, if_neg, m4, o3 a (fun x hx => by rw [List.mem_singleton.mp hx]; exact a1)]
    rintro rfl; rw [tn (by omega)] at a2; omega

/-- `next_spec` (`SrChain.lean`) with the weaker bound: the other partners come from 16-bit fields. -/
theorem next_q (hc : SrShared image b) (h : TabOK T) : NextQ image b T := by
  intro s i st p q hpc hE h1 h2 hA r24 c1 hW hp1 hp2 r10 r11
  obtain ⟨t, hr, rest⟩ := next_qM hc.toSrCold h (tabM_any T) s i st p q hpc hE h1 h2 hA r24 c1 hW hp1 hp2 r10 r11
  exact ⟨t, hr.toRun, rest⟩

/-- Resolve the next queued pair and enter the join hash (`MSteps`). -/
theorem pairEnterM {dead : Prop} (hb : LazyCode1 image b dead) (hT : TabOK T)
    (hP : PairSpecM image b T M) (hN : NextQM M image b T)
    {s : MachineState} {i st n : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (hpc : s.pc = ad b 56) (hE : Env T s) (hi : T.Nd i) (h2 : i < T.tip0) (hat : AtS T s i n)
    (hst : s.getMem (BitVec.ofNat 64 (Tab.sa i+8)) = BitVec.ofNat 64 st)
    (hw : WaitAt T s i st (p :: q)) (p1 : p.1 < T.room (2*i)) (p2 : p.2 < T.room (2*i+1)) :
    ∃ t m k, m ≤ 47 ∧ k ≤ 47 ∧ MSteps M image s m k t ∧ t.pc = ad b 381 ∧ t.getReg .x1 = ad b 598 ∧
      t.getReg .x10 = BitVec.ofNat 64 (T.eb (2*i)+24*p.1) ∧
      t.getReg .x11 = BitVec.ofNat 64 (T.eb (2*i+1)+24*p.2) ∧ WaitAt T t i st q ∧
      t.getMem (BitVec.ofNat 64 (T.F+128)) = BitVec.ofNat 64 (p.1+2^16*p.2) ∧
      t.getMem (BitVec.ofNat 64 (T.F+136)) = ad b 60 ∧
      RegsPreserved [.x1,.x5,.x6,.x10,.x11,.x28,.x29] s t ∧
      MemEqOutside [(T.F+128,T.F+144),(Tab.sa i+24,Tab.sa i+32)] s t ∧
      Same T (fun a => Tab.sa i+24 ≤ a ∧ a < Tab.sa i+32) s t ∧ Env T t := by
  have t2 := hT.tip0.2
  have i2 := hi.1
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hsa : Tab.sa i + 32 ≤ 0x190000 ∧ 0x110000 ≤ Tab.sa i := by unfold Tab.sa; omega
  -- ms_pair
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := callMM (M := M) hb 56 573 0x015000ef#32 _ rfl rfl (by decide) s hpc
  obtain ⟨s2, ⟨k2, y2, l2, l2', r2⟩, x10, x11, q2, g2, m2⟩ := hP s1 i st p q q1 (by omega) h2 ((g1 _ (by decide)).trans hat.2.1) ((m1 _).trans hst) (WaitAt.same m1 hw)
  rw [ra1, adEven1 hb.search] at q2
  -- not the root
  have G2 : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s s2 := g1.trans g2 (by decide) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have r3 := symRun_msteps_reloc (M := M) lpA rfl (hb.search.sub 57 2 (by decide) (by decide)) s2 q2 trivial
  have p3 : lpA.res.pc.eval s2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64) = ad b 59 := by
    have hne : lpA.res.pc.eval s2 = 0x1008#64 := if_neg (by
      change ¬ (s2.getReg .x8 == BitVec.ofNat 64 1) = true
      rw [G2 _ (by decide), hat.1.1, beq_iff_eq]
      exact ne' (by omega) (by omega) (by omega))
    rw [hne]; exact bv_reloc_off _ _ _ _ rfl
  rw [p3] at r3
  have g3 : RegsPreserved [.x6] s2 (lpA.res.st.toState s2 (ad b 59)) := SymState.regsPreserved rfl s2 _
  have m3 : ∀ a, (lpA.res.st.toState s2 (ad b 59)).getMem a = s2.getMem a := fun a => rfl
  have q3 : (lpA.res.st.toState s2 (ad b 59)).pc = ad b 59 := rfl
  generalize lpA.res.st.toState s2 (ad b 59) = s3 at *
  -- ms_next_pair
  obtain ⟨s4, r4, q4, ra4, g4, m4⟩ := callMM (M := M) hb 59 583 0x031000ef#32 _ rfl rfl (by decide) s3 q3
  have G4 : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s s4 := (G2.trans g3 (fun _ h => h) (by decide)).trans g4 (fun _ h => h) (by decide)
  have M4 : ∀ a, s4.getMem a = s.getMem a := fun a => (m4 a).trans ((m3 a).trans (M2 a))
  have E4 : Env T s4 := Env.frameP hT hE (fun r hr => G4 r (by revert r; decide)) fun a _ _ _ => M4 _
  have W4 := WaitAt.same M4 hw
  obtain ⟨s5, ⟨k5, y5, l5, l5', r5⟩, q5, ra5, a10, a11, W5, f1, f2, g5, m5⟩ := hN s4 i st p q q4 E4 (by omega) h2
    ⟨(G4 _ (by decide)).trans hat.1.1, (G4 _ (by decide)).trans hat.1.2⟩ ((G4 _ (by decide)).trans hat.2.1) ((M4 _).trans hst) W4 (by omega) (by omega)
    ((g4 _ (by decide)).trans ((g3 _ (by decide)).trans x10)) ((g4 _ (by decide)).trans ((g3 _ (by decide)).trans x11))
  have G5 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x28, .x29] s s5 := G4.trans g5 (by decide) (fun _ h => h)
  have S5 : ∀ a < MEMORY_BYTES, ¬ Scr T a → ¬ (Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) → s5.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h h' =>
    (outN m5 ha (by unfold Scr at h; simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans (M4 _)
  have E5 : Env T s5 := Env.frameP hT hE (fun r hr => G5 r (by revert r; decide)) fun a ha h h' => S5 a ha h (by omega)
  have big := (MSteps.trans (MSteps.trans (MSteps.trans (r1.trans r2) r3) r4) r5)
  exact ⟨s5,_,_,by simp only [lpA.res]; omega,by simp only [lpA.res]; omega,big,q5,ra5,
    a10,a11,W5,f1,f2.trans ra4,G5,(fun a ha => (m5 a ha).trans (M4 a)),S5,E5⟩

/-- Resolve the next queued pair and enter the join hash. Both search
modes use this prefix, including the two saved words on the stack. -/
theorem pairEnter (hb : LazyCode image b) (hT : TabOK T)
    (hP : PairSpec image b T) (hN : NextQ image b T)
    {s : MachineState} {i st n : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (hpc : s.pc = ad b 56) (hE : Env T s) (hi : T.Nd i) (h2 : i < T.tip0) (hat : AtS T s i n)
    (hst : s.getMem (BitVec.ofNat 64 (Tab.sa i+8)) = BitVec.ofNat 64 st)
    (hw : WaitAt T s i st (p :: q)) (p1 : p.1 < T.room (2*i)) (p2 : p.2 < T.room (2*i+1)) :
    ∃ t m k, m ≤ 47 ∧ k ≤ 47 ∧ Steps image s m k t ∧ t.pc = ad b 381 ∧ t.getReg .x1 = ad b 598 ∧
      t.getReg .x10 = BitVec.ofNat 64 (T.eb (2*i)+24*p.1) ∧
      t.getReg .x11 = BitVec.ofNat 64 (T.eb (2*i+1)+24*p.2) ∧ WaitAt T t i st q ∧
      t.getMem (BitVec.ofNat 64 (T.F+128)) = BitVec.ofNat 64 (p.1+2^16*p.2) ∧
      t.getMem (BitVec.ofNat 64 (T.F+136)) = ad b 60 ∧
      RegsPreserved [.x1,.x5,.x6,.x10,.x11,.x28,.x29] s t ∧
      MemEqOutside [(T.F+128,T.F+144),(Tab.sa i+24,Tab.sa i+32)] s t ∧
      Same T (fun a => Tab.sa i+24 ≤ a ∧ a < Tab.sa i+32) s t ∧ Env T t := by
  obtain ⟨t, m, k, hm, hk, big, rest⟩ := pairEnterM (M := M_any) hb.to1 hT
    (fun s i st p q h1 h2 h3 h4 h5 h6 => let ⟨t, ⟨k, y, lk, ly, r⟩, rs⟩ := hP s i st p q h1 h2 h3 h4 h5 h6; ⟨t, ⟨k, y, lk, ly, Steps.toMSteps_any r⟩, rs⟩)
    (fun s i st p q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => let ⟨t, ⟨k, y, lk, ly, r⟩, rs⟩ := hN s i st p q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12; ⟨t, ⟨k, y, lk, ly, Steps.toMSteps_any r⟩, rs⟩)
    hpc hE hi h2 hat hst hw p1 p2
  exact ⟨t, m, k, hm, hk, big.toSteps, rest⟩

theorem pairS_specI {I : SimImpl M} (plain : Signer.Plain c) {δ : Nat} {dead : Prop} (hb : WalkCold image b T δ dead) (ho : SrHashOps I image b) (hT : TabOK T) (hM : TabM M T)
    (hP : PairSpecM image b T M) (hN : NextQM M image b T) (hX : NextEndM image b T M) : PairSI I δ image b T c := by
  intro s i st n k x p q l r hpc hE hi h2 hat hq hst hw hl hr ll lr p1 p2
  have hMem : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨F8, F0, F1⟩ := hT.F
  have t2 := hT.tip0.2
  have i2 := hi.1
  have nl : T.Nd (2 * i) := ⟨by omega, by omega⟩
  have nr : T.Nd (2 * i + 1) := ⟨by omega, by omega⟩
  have cl := hT.cap _ nl
  have cr := hT.cap _ nr
  have el := hT.eb _ nl
  have er := hT.eb _ nr
  have hsa : Tab.sa i + 32 ≤ 0x190000 ∧ 0x110000 ≤ Tab.sa i := by unfold Tab.sa; omega
  obtain ⟨s5,_,_,len,cyc,big,q5,ra5,a10,a11,W5,f1,f2,G5,m5,S5,E5⟩ :=
    pairEnterM (lazyCode1 hb) hT hP hN hpc hE hi h2 hat hst hw (by omega) (by omega)
  have val : ∀ {e0 : Nat} {es : List PEnt} {j : Nat}, 0x190000 ≤ e0 → e0 + 24 * j + 24 ≤ srTabLo → j < es.length → EntsAt s e0 es → Val s5 (e0 + 24 * j) (es.getD j default).v :=
    fun {e0 es j} h1 h2 h3 h => by
      obtain ⟨⟨z1, z2, z3⟩, _⟩ := h j h3
      exact ⟨(S5 _ (by omega) (by unfold Scr; omega) (by omega)).trans z1, (S5 _ (by omega) (by unfold Scr; omega) (by omega)).trans z2, z3⟩
  have H := walkJoinI hb ho hT hM s5 q5 E5 hi (log2_lt hT hi) ⟨(G5 _ (by decide)).trans hat.1.1, (G5 _ (by decide)).trans hat.1.2⟩ hq a10 a11
    (by omega) (by omega)
    ⟨hM.okLo (by omega) (by omega), hM.okLo (by omega) (by omega)⟩
    ⟨hM.okLo (by omega) (by omega), hM.okLo (by omega) (by omega)⟩
    (val el.2.2.1 (by omega) p1 hl) (val er.2.2.1 (by omega) p2 hr)
  have H2 : AmtI I image s (askP c k x l r p) (47 + (54 + δ)) _ := AmtI.steps (k1 := 47) (K := 54 + δ) big len cyc
    (Q := fun t e _ m => m = 1 ∧ t.pc = ad b 63 ∧ Env T t ∧ AtS T t i n ∧ ERegs t e ∧ e.li = p.1 ∧ e.ri = p.2 ∧ WaitAt T t i st q ∧
      Same T (fun a => Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) s t ∧ Keep T s t) (by
    unfold Signer.Plain at plain
    simp only [askP, plain, pure_bind]
    refine AmtI.bind H (by omega) ?_
    rintro t a k' m hk' ⟨hm, pt, b10, b11, _, gt, mt⟩
    rw [ra5, adEven1 hb.search] at pt
    have Mt : ∀ a < MEMORY_BYTES, ¬ ((0x1000 ≤ a ∧ a < 0x1060) ∨ (T.F + 120 ≤ a ∧ a < T.F + 128)) → t.getMem (BitVec.ofNat 64 a) = s5.getMem (BitVec.ofNat 64 a) := fun a ha h =>
      outN mt ha (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
    obtain ⟨t', ⟨k7, y7, l7, l7', r7⟩, q7, ra7, c12, g7, m7⟩ := hX t _ pt ((gt _ (by decide)).trans E5.sp) ((Mt _ (by omega) (by omega)).trans f2)
    rw [adEven1 hb.search] at q7
    have r8 := symRun_msteps_reloc (M := M) lpB rfl (hb.search.sub 60 1 (by decide) (by decide)) t' q7 trivial
    have p8 : lpB.res.pc.eval t' + (b + BitVec.ofNat 64 (4 * 60) - 0x1000#64) = ad b 63 := by dsimp only [lpB.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
    rw [p8] at r8
    have g8 : ∀ r, (lpB.res.st.toState t' (ad b 63)).getReg r = t'.getReg r := fun r => SymState.regsPreserved (st := lpB.res.st) (clob := []) rfl t' _ r (by simp)
    have m8 : ∀ a, (lpB.res.st.toState t' (ad b 63)).getMem a = t'.getMem a := fun a => rfl
    have q8 : (lpB.res.st.toState t' (ad b 63)).pc = ad b 63 := rfl
    generalize lpB.res.st.toState t' (ad b 63) = u at *
    have Gu : RegsPreserved ([.x1, .x28, .x29] ++ hCl) s u := fun r hr => by
      have key : ∀ x ∈ [Reg.x1, .x12] ++ hCl ++ [.x1, .x5, .x6, .x10, .x11, .x28, .x29], x ∈ [Reg.x1, .x28, .x29] ++ hCl := by decide
      have hr : r ∉ [Reg.x1, .x12] ++ hCl ++ [.x1, .x5, .x6, .x10, .x11, .x28, .x29] := fun h => hr (key r h)
      rw [List.mem_append, List.mem_append, not_or, not_or] at hr
      rw [g8, g7 r hr.1.1, gt r hr.1.2, G5 r hr.2]
    have Mu : ∀ a, u.getMem a = t.getMem a := fun a => (m8 a).trans (m7 a)
    have Su : Same T (fun a => Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) s u := fun a ha h h' => (Mu _).trans ((Mt a ha (by unfold Scr at h; omega)).trans (S5 a ha h h'))
    refine (AmtI.steps (I := I) (k1 := 4) (K := 0) (r7.trans r8) (by simp only [lpB.res]; omega) (by simp only [lpB.res]; omega) (AmtI.pure ?_)).mono (by omega) fun _ _ _ _ _ h => h
    refine ⟨by omega, q8, Su.env hT (fun a h => by omega) hE fun r hr => Gu r (by revert r; decide),
      ⟨⟨(Gu _ (by decide)).trans hat.1.1, (Gu _ (by decide)).trans hat.1.2⟩, (Gu _ (by decide)).trans hat.2.1, (Gu _ (by decide)).trans hat.2.2⟩,
      ⟨(g8 _).trans ((g7 _ (by decide)).trans b10), (g8 _).trans ((g7 _ (by decide)).trans b11), merkle_hiBit_zero (inMerkle_merkleNodeOf a), ?_, by dsimp only; omega, by dsimp only; omega⟩,
      rfl, rfl, ?_, Su, fun r hr => Gu r fun h => hr ((by decide : ∀ x ∈ [Reg.x1, .x28, .x29] ++ hCl, x ∈ allClob) r h), fun a ha => ?_⟩
    · exact (g8 _).trans (c12.trans ((Mt _ (by omega) (by omega)).trans f1))
    · exact W5.frameZ (nl := 2 ^ 16) (nr := 2 ^ 16) (wait_lt hw (by omega) (by omega)) (fun a h1 h2 => (Mu _).trans (Mt a (by omega) (by omega)))
        (fun j hj => (Mu _).trans (Mt _ (by omega) (by omega))) (fun j hj => (Mu _).trans (Mt _ (by omega) (by omega)))
    · have a0 := ha (0x1000, 0x1060) (by simp)
      have a1 := ha (0x110000, srTabHi) (by simp)
      have a2 := ha (T.F + 112, T.F + 144) (by simp)
      dsimp only at a0 a1 a2
      rw [Mu, mt a, m5 a]
      · simp only [List.forall_mem_cons]
        exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩
      · simp only [List.forall_mem_cons]
        exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
  exact H2.mono (by omega) fun _ _ _ _ _ h => h

theorem pairS_spec (plain : Signer.Plain c) {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) (hP : PairSpec image b T) (hN : NextQ image b T) (hX : NextEnd image b T) : PairS δ image b T c :=
  (pairS_specI (I := SimImpl.plain) plain hb.toCold (SrHashOps.ofCode SimImpl.plain hb.toSrShared loM_any) hT (tabM_any T)
    (fun s i st p q h1 h2 h3 h4 h5 h6 => let ⟨t, ⟨k, y, lk, ly, r⟩, rs⟩ := hP s i st p q h1 h2 h3 h4 h5 h6; ⟨t, ⟨k, y, lk, ly, Steps.toMSteps_any r⟩, rs⟩)
    (fun s i st p q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => let ⟨t, ⟨k, y, lk, ly, r⟩, rs⟩ := hN s i st p q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12; ⟨t, ⟨k, y, lk, ly, Steps.toMSteps_any r⟩, rs⟩)
    (fun s ra h1 h2 h3 => let ⟨t, ⟨k, y, lk, ly, r⟩, rs⟩ := hX s ra h1 h2 h3; ⟨t, ⟨k, y, lk, ly, Steps.toMSteps_any r⟩, rs⟩)).toPairS

/-- **`PutSM`**; only `ReadSpecM` is open (`SrChain.lean`). -/
theorem putS_allM {δ : Nat} {dead : Prop} (hb : WalkCold image b T δ dead) (hT : TabOK T) (hM : TabM M T) (hR : ReadSpecM image b T M) : PutSM M image b T :=
  putS_specM (lazyCode1 hb) hT (shared_append_specM hb.toSrCold hT hM) hR

/-- **`PairSI`**, without open statements. -/
theorem pairS_allI {I : SimImpl M} (plain : Signer.Plain c) {δ : Nat} {dead : Prop} (hb : WalkCold image b T δ dead) (ho : SrHashOps I image b) (hT : TabOK T) (hM : TabM M T) : PairSI I δ image b T c :=
  pairS_specI plain hb ho hT hM (shared_pair_specM hb.toSrCold hT hM) (next_qM hb.toSrCold hT hM) (shared_next_endM hb.toSrCold hT hM)

/-- **`PutS`**; only `ReadSpec` is open (`SrChain.lean`). -/
theorem putS_all {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) (hR : ReadSpec image b T) : PutS image b T := putS_spec (lazyCode hb) hT (shared_append_spec hb.toSrShared hT) hR

/-- **`PairS`**, without open statements. -/
theorem pairS_all (plain : Signer.Plain c) {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) : PairS δ image b T c := pairS_spec plain hb hT (shared_pair_spec hb.toSrShared hT) (next_q hb.toSrShared hT) (shared_next_end hb.toSrShared hT)

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyPut

section E1SrLazyTop

/-! # Tree search, part 4: the lazy phase from the root (`LazyTop`), with 260 own cycles per entry and 280 once -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)
open ShrincsGolfCandidate.S2795.Machine.Specs (allClob)

set_option maxRecDepth 8000

shrincs_block l6 := symRun {} ((CODE_ms_search.drop 57).take 2) 0x1000#64 9

variable {M : MemPred} {image : Image} {b : Word} {T : Tab} {c : Ctx}

theorem have_tot : ∀ st : PSt, have' st = tot st
  | .tip _ => rfl
  | .join _ l r _ _ => by simp only [have', tot, have_tot l, have_tot r]
theorem have_init : ∀ t : Tr, have' (PSt.init t) = 0
  | .tip _ => rfl
  | .join _ _ l r => by simp [PSt.init, have', have_init l, have_init r]
theorem init_es (t : Tr) : (PSt.init t).es = [] := by cases t <;> rfl
theorem even_init : ∀ t : Tr, Even t (PSt.init t)
  | .tip _ => Nat.zero_le _
  | .join _ _ l r => ⟨Nat.zero_le _, by rw [init_es]; rfl, by rw [init_es]; rfl, even_init l, even_init r⟩
theorem most_hard : ∀ t : Tr, most t ≤ t.hardAt
  | .tip _ => le_rfl
  | .join _ n l r => by have := most_hard l; have := most_hard r; simp only [most, Tr.hardAt]; omega
theorem log2_kid {i e : Nat} (hi : 1 ≤ i) (he : e < 2) : (2 * i + e).log2 = i.log2 + 1 := by rw [Nat.log2_def, if_pos (by omega)]; congr 2; omega
theorem fz_le (hT : TabOK T) : ∀ {t : Tr} {i k x : Nat}, Fits T c t i k x → 1 ≤ i → fz t + 27 * i.log2 ≤ 276
  | .tip _, i, _, _, hF, hi => by
      have h0 := hT.tip0.2
      have h1 := hF.2.1
      have : i.log2 < 11 := (Nat.log2_lt (by omega)).mpr (by omega)
      simp only [fz]; omega
  | .join _ _ l r, i, _, _, hF, hi => by
      have h1 := fz_le hT hF.2.2.2.2.2.1 (by omega)
      have h2 := fz_le hT hF.2.2.2.2.2.2 (by omega)
      rw [show 2 * i = 2 * i + 0 from rfl, log2_kid hi (by omega)] at h1
      rw [log2_kid hi (by omega)] at h2
      simp only [fz]; omega

/-- `m1_pair` at the root (`MSteps`): the pair in a0, a1, then `m1_found`. -/
theorem found_blkM {δ : Nat} {dead : Prop} (hb : WalkCold image b T δ dead) (hT : TabOK T) (hPs : PairSpecM image b T M) {s : MachineState} (hpc : s.pc = ad b 56) (hE : Env T s) {n st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (hA : AtS T s 1 n) (hw : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 8)) = BitVec.ofNat 64 st) (hq : WaitAt T s 1 st (p :: q)) :
    ∃ t m k, m ≤ 13 ∧ k ≤ 13 ∧ MSteps M image s m k t ∧ t.pc = ad b 67 ∧ Env T t ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x10 = BitVec.ofNat 64 p.1 ∧
      t.getReg .x11 = BitVec.ofNat 64 p.2 ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  obtain ⟨t1, a1, p1, r1, K1, M1⟩ := callMM (M := M) (lazyCode1 hb) 56 573 0x015000ef#32 _ rfl rfl (by decide) s hpc
  have k1 : ∀ r, r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr => K1 r (by simpa using hr)
  obtain ⟨t2, R2, x10, x11, p2, K2, M2⟩ := hPs t1 1 st p q p1 le_rfl (by omega) ((k1 _ (by decide)).trans hA.2.1) ((M1 _).trans hw) (by
    obtain ⟨e, ps, w0, w1, w2, w3⟩ := hq
    exact ⟨e, ps, w0, (M1 _).trans w1, (M1 _).trans w2, Chain.frameZ (n := ps.sum + 1) (fun j _ => M1 _) ps (fun j hj => Nat.lt_succ_of_le (List.single_le_sum (by simp) j hj)) w3⟩)
  obtain ⟨m, k, hm, hk, a2⟩ := R2
  have x8 : t2.getReg .x8 = 1#64 := (K2 _ (by decide)).trans ((k1 _ (by decide)).trans hA.1.1)
  have a3 := symRun_msteps_reloc (M := M) l6 rfl (hb.search.sub 57 2 (by decide) (by decide)) t2 (by rw [p2, r1, adEven1 hb.search]) trivial
  have r := SymState.regsPreserved (st := l6.res.st) (clob := [.x6]) rfl t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have M3 := SymState.memEq_of_nil (st := l6.res.st) rfl t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have K : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s (l6.res.st.toState t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))) :=
    (K1.trans K2 (by decide) (by decide)).trans r (fun _ h => h) (by decide)
  have Mm : ∀ a, (l6.res.st.toState t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))).getMem a = s.getMem a := fun a => (M3 a).trans ((M2 a).trans (M1 a))
  refine ⟨_, 1 + m + 2, 1 + k + 2, by omega, by omega, (a1.trans a2).trans a3, ?_, ?_, ?_, (r _ (by decide)).trans x10, (r _ (by decide)).trans x11, K.mono (by decide), Mm⟩
  · rw [SymState.toState_pc]
    simp only [l6.res, E.eval, x8]
    exact bv_reloc_off b _ 0x1028#64 _ rfl
  · exact env_same hT (A := fun _ => False) (Same.of_eq Mm) (fun _ h => h.elim) hE (fun r hr => K r ((by decide : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], r ∉ [Reg.x1, .x5, .x6, .x10, .x11]) r hr))
  · exact (K _ (by decide)).trans hA.1.2

/-- `m1_pair` at the root: the pair in a0, a1, then `m1_found`. -/
theorem found_blk {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) (hPs : PairSpec image b T) {s : MachineState} (hpc : s.pc = ad b 56) (hE : Env T s) {n st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (hA : AtS T s 1 n) (hw : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 8)) = BitVec.ofNat 64 st) (hq : WaitAt T s 1 st (p :: q)) :
    ∃ t m k, m ≤ 13 ∧ k ≤ 13 ∧ Steps image s m k t ∧ t.pc = ad b 67 ∧ Env T t ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x10 = BitVec.ofNat 64 p.1 ∧
      t.getReg .x11 = BitVec.ofNat 64 p.2 ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, m, k, hm, hk, a, rest⟩ := found_blkM (M := M_any) hb.toCold hT
    (fun s i st p q h1 h2 h3 h4 h5 h6 => let ⟨t, ⟨k, y, lk, ly, r⟩, rs⟩ := hPs s i st p q h1 h2 h3 h4 h5 h6; ⟨t, ⟨k, y, lk, ly, Steps.toMSteps_any r⟩, rs⟩)
    hpc hE hA hw hq
  exact ⟨t, m, k, hm, hk, a.toSteps, rest⟩

theorem chg_of {s u : MachineState} (h : Same T (SubO T 1) s u) : Chg T (Sub 1) s u := fun a ha h1 h2 => h a ha h1 fun ⟨j, h3, h4, h5⟩ => h2 j h3.geZ h4 h3 h5

/-- Lazy search on both images, parameterized by `I : SimImpl M` and `SrHashOps`. -/
theorem lazy_topI {I : SimImpl M} {δ : Nat} {dead : Prop} (code : ∀ T : Tab, T.few = false → WalkCold image b T δ dead) (ho : SrHashOps I image b) :
    LazyTopI I image b (cJ δ) 280 dead := by
  intro T c β n tl tr k s plain hT hM hdead hE hF hpc h8 h9 h24 hZ
  have hb := code T (fitsHT hT hF)
  have hPut := putS_allM hb hT hM (shared_read_specM hb.toSrCold hT hM hdead)
  have hPair := pairS_allI plain hb ho hT hM
  have hPs := shared_pair_specM hb.toSrCold hT hM
  have fl := hF.2.2.2.2.2.1
  have fr := hF.2.2.2.2.2.2
  have zl := fz_le hT fl (by omega)
  have zr := fz_le hT fr (by omega)
  rw [show (2 * 1 : Nat).log2 = 1 by decide] at zl
  rw [show (2 * 1 + 1 : Nat).log2 = 1 by decide] at zr
  have ml := most_hard tl
  have mr := most_hard tr
  have hA : AtS T s 1 (s.getReg .x25).toNat := ⟨⟨h8, h9⟩, h24, by simp⟩
  have G := fill_okI hb hT hM hPut hF (next_specI plain hb ho hT hM hdead hPut hPair tl _ _ _ fl (by omega)) (next_specI plain hb ho hT hM hdead hPut hPair tr _ _ _ fr (by omega)) (rd := 0) (es := [])
    (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩ (by omega) s hpc hE ⟨_, hA, fun h => absurd rfl h⟩
    ⟨hZ, by simp [init_es], by simp [init_es], even_init tl, even_init tr⟩
  simp only [have_init] at G
  rw [← bind_pure (fillP _ _ _ _ _)]
  refine AmtI.bind G (by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ]; omega)) ?_
  rintro u ⟨ok, h⟩ κ m hκ ⟨Iv, H, u1, u2⟩
  dsimp only at H u1 u2
  rw [have_init, have_init, have_tot, have_tot] at u1
  have e1 := Even.mostZ H.el
  have e2 := Even.mostZ H.er
  rw [have_tot] at e1 e2
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, if_false] at u2
    refine AmtI.pure ⟨Iv.env, Iv.keep.1, Iv.keep.2, chg_of Iv.same, H.lazy, H.ll, H.lr, H.el, H.er, by dsimp only; omega, by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ] at u2 ⊢; omega), ?_⟩
    dsimp only; rw [u2.2.2]; exact u2.2.1
  | true =>
    simp only [if_true] at u2
    obtain ⟨u2, u3, u4, n', u5, _⟩ := u2
    obtain ⟨hl, hr, hs, hq⟩ := h
    cases hq with
    | nil => exact absurd rfl u4
    | cons p q =>
    dsimp only at H u1 e1 e2
    obtain ⟨t, m1, k1, b1, b2, a, p1, E1, x9, x10, x11, K1, M1⟩ := found_blkM hb hT hPs u3 Iv.env u5 H.lazy.2.1 H.lazy.2.2.1
    refine (AmtI.steps (I := I) (k1 := 13) (K := 0) a b1 b2 (AmtI.pure ?_)).mono (by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ] at u2 ⊢; omega)) (fun _ _ _ _ _ h => h)
    have Kt := Iv.keep.trans (Keep.of_eq K1 M1)
    exact ⟨E1, Kt.1, Kt.2, chg_of (Iv.same.trans (Same.of_eq M1)), LazyAt.frameZ hT hF le_rfl (fun _ _ _ _ _ => M1 _) H.lazy, H.ll, H.lr, H.el, H.er, by dsimp only; omega, by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ] at u2 ⊢; omega), p1, x9, x10, x11⟩

/-- Lazy search on both images. Each child subtree contains a staged HT tip. -/
theorem lazy_top {δ : Nat} (code : ∀ T : Tab, T.few = false → WalkAt image b T δ) :
    LazyTop image b (cJ δ) 280 := by
  intro T c β n tl tr k s plain hT hE hF hpc h8 h9 h24 hZ
  have hb := code T (fitsHT hT hF)
  exact (lazy_topI (I := SimImpl.plain) (fun T hf => (code T hf).toCold) (SrHashOps.ofCode SimImpl.plain hb.toSrShared loM_any) T c β n tl tr k s plain hT (tabM_any T) (fun _ => trivial) hE hF hpc h8 h9 h24 hZ).toAmt

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyTop

section E1SrLazyEnd

/-! # Tree search, part 4: the lazy phase, without open statements -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf.Riscv RiscvZkvm.Rv64

abbrev SrHashOps {M : MemPred} := @Z.SrHashOps M

theorem lazyTopI {M : MemPred} {I : SimImpl M} {image : Image} {b : Word} (hb : SrAt image b) (ho : Z.SrHashOps I image b) : LazyTopI I image b 260 280 :=
  Z.lazy_topI (δ := 0) (fun T _ => (hb.walk T).toCold) ho

theorem lazyTopColdSignI {M : MemPred} {I : SimImpl M} {image : Image} {dead : Prop}
    (hc : SrColdSign image SG_PC_ms_search dead) (ho : Z.SrHashOps I image SG_PC_ms_search) :
    LazyTopI I image SG_PC_ms_search 263 280 dead :=
  Z.lazy_topI (δ := 3) (fun _ hf => hc.walkCold hf) ho

theorem lazyTopSignI {M : MemPred} {I : SimImpl M} (ho : Z.SrHashOps I signImage SG_PC_ms_search) : LazyTopI I signImage SG_PC_ms_search 263 280 :=
  lazyTopColdSignI TopE.srAt_sign.toSrColdSign ho

theorem lazyTop {image : Image} {b : Word} (hb : SrAt image b) : LazyTop image b 260 280 :=
  (lazyTopI hb (Z.SrHashOps.ofCode SimImpl.plain hb.toSrShared loM_any)).toLazyTop

theorem lazyTopSign : LazyTop signImage SG_PC_ms_search 263 280 :=
  (lazyTopSignI (Z.SrHashOps.ofCode SimImpl.plain TopE.srAt_sign.toSrShared loM_any)).toLazyTop

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrLazyEnd
