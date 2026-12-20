-- Modified 2026-12-19 (Yukon, size trim 3): doc and block comments removed to keep the submission under the 32 MiB limit; no code change.
-- Modified 2026-12-19 (Yukon, keygen+signer K1L): the lazy walk keeps 105 words, then its jump to the save stub and the entry `jal x20,head`; the save tail and `jalr x0,0(x20)` live in a stub outside the walk (WalkTail/WalkEntry), x20 = head+428 is threaded through FillOK/NextOK/Fixed/LazyTop, the put is generic in its save (SaveS, save_jump), the pop is the half-word `lhu` (popMarked, moved here).
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.Machine.SrLazyTree
import ShrincsGolfCandidate.Match.Machine.SrChain
import ShrincsGolfCandidate.Match.Machine.SrTopBlk
import ShrincsGolfCandidate.Match.Machine.SrRead

section E1SrLazyPut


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

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}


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


theorem callM (hb : LazyCode image b) (i k : Nat) (w : BitVec 32) (off : BitVec 21) (hw : (CODE_ms_search.take 101)[i]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off)))
    (ho : BitVec.ofNat 64 (4 * i) + signExtend21 off = BitVec.ofNat 64 (4 * k)) (s : MachineState) (hpc : s.pc = ad b i) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = ad b k ∧ t.getReg .x1 = ad b (i + 1) ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨t, h1, h2, h3⟩ := callS hb.search hw hd s hpc
  exact ⟨t, h1, by rw [h2, ad, BitVec.add_assoc, ho], h3⟩


theorem putS_spec (hb : LazyCode image b) (hT : TabOK T) (hA : AppendSpec image b T) (hR : ReadSpec image b T) : PutSAt image b T (maskMod T) := by
  intro s p st n e es ds hpc hE h1 h2 hat he hroom hes hds hN hD hn hst
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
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
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := callM hb 63 420 0x594000ef#32 _ rfl rfl (by decide) s hpc
  have E1 : Env T s1 := Env.frameP hT hE (fun r hr => g1 r (by intro h; rw [List.mem_singleton.mp h] at hr; exact absurd hr (by decide))) fun a _ _ _ => m1 _
  have N1 : ∀ {i rd : Nat} {l : List PEnt}, T.Nd i → NodeL T s i rd l → NodeL T s1 i rd l := fun hi h => h.frameZ hi fun a _ => m1 _
  obtain ⟨s2, ⟨k2, y2, l2, l2', r2⟩, at2, _, N2, q2, g2, m2⟩ := hA s1 ch es.length es e q1 E1 hcN
    ⟨⟨(g1 _ (by decide)).trans hat.1.1, (g1 _ (by decide)).trans hat.1.2⟩, (g1 _ (by decide)).trans hat.2.1, (g1 _ (by decide)).trans hat.2.2⟩ (N1 hcN hN) hroom
    ((g1 _ (by decide)).trans v0) ((g1 _ (by decide)).trans v1) v2 ((g1 _ (by decide)).trans v3) v4 v5
  rw [ra1, adEven hb.search] at q2
  have S2 : ∀ a < MEMORY_BYTES, ¬ Own T ch a → s2.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => (outN m2 ha (by
    have o1 : ¬ (T.eb ch + 24 * es.length ≤ a ∧ a < T.eb ch + 24 * es.length + 24) := fun x => h (Or.inr ⟨hcN, Or.inl ⟨by omega, by omega⟩⟩)
    have o2 : ¬ (Tab.sa ch ≤ a ∧ a < Tab.sa ch + 8) := fun x => h (Or.inl ⟨by omega, by omega⟩)
    simp only [List.forall_mem_cons]
    exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)).trans (m1 _)
  have E2 : Env T s2 := Env.frameP hT E1 (fun r hr => g2 r (by revert r; decide)) fun a ha _ h => by
    rw [S2 a ha (fun h' => by have := rg a h'; omega), ← m1]
  -- a0 = s9 - 1
  have r3 := symRun_reloc lpC rfl (CodeAt.sub hb.search 64 1 (by decide)) s2 q2 trivial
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
  obtain ⟨s4, r4, q4, ra4, g4, m4⟩ := callM hb 65 601 0x061000ef#32 _ rfl rfl (by decide) s3 q3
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
  rw [ra4, adEven hb.search] at q5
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
  have r6 := symRun_reloc lpD rfl (CodeAt.sub hb.search 66 1 (by decide)) s5 q5 trivial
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
    unfold maskMod
    rcases Nat.mod_two_eq_zero_or_one st with h | h
    · rw [if_pos h, newP_eq _ _ _ _ (by rw [if_pos h]; omega)]
      simp only [h, if_true] at W6 ⊢
      rw [show min (st / 2) ds.length = ds.length by omega, ← hes]; exact W6
    · rw [if_neg (by omega), newP_eq _ _ _ _ (by rw [if_neg (by omega)]; omega)]
      simp only [h, Nat.one_ne_zero, if_false] at W6 ⊢
      rw [show min (st / 2 + 1) ds.length = ds.length by omega, ← hes]; exact W6


def NextQ (image : Image) (b : Word) (T : Tab) : Prop := ∀ (s : MachineState) (i st : Nat) (p : Nat × Nat) (q : List (Nat × Nat)), s.pc = ad b 583 → Env T s → 1 ≤ i →
  i < T.tip0 → AtN T s i → s.getReg .x24 = BitVec.ofNat 64 (Tab.sa i) → s.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 st → WaitAt T s i st (p :: q) →
  p.1 < T.room (2 * i) → p.2 < T.room (2 * i + 1) → s.getReg .x10 = BitVec.ofNat 64 p.1 → s.getReg .x11 = BitVec.ofNat 64 p.2 →
  ∃ t, Run image s t 33 ∧ t.pc = ad b 381 ∧ t.getReg .x1 = ad b 598 ∧ t.getReg .x10 = BitVec.ofNat 64 (T.eb (2 * i) + 24 * p.1) ∧
    t.getReg .x11 = BitVec.ofNat 64 (T.eb (2 * i + 1) + 24 * p.2) ∧ WaitAt T t i st q ∧ t.getMem (BitVec.ofNat 64 (T.F + 128)) = BitVec.ofNat 64 (p.1 + 2 ^ 16 * p.2) ∧
    t.getMem (BitVec.ofNat 64 (T.F + 136)) = s.getReg .x1 ∧ RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x28, .x29] s t ∧
    MemEqOutside [(T.F + 128, T.F + 144), (Tab.sa i + 24, Tab.sa i + 32)] s t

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

theorem next_q (hc : SrShared image b) (h : TabOK T) : NextQ image b T := by
  intro s i st p q hpc hE h1 h2 hA r24 c1 hW hp1 hp2 r10 r11
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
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
  obtain ⟨s1, t1, m1⟩ : ∃ u, Stp image (ad b 583) 4 4 [.x6] s u ∧ ∀ a, u.getMem a = if a = BitVec.ofNat 64 (T.F + 128) then BitVec.ofNat 64 (p.1 + 2 ^ 16 * p.2) else
      if a = BitVec.ofNat 64 (T.F + 136) then s.getReg .x1 else s.getMem a := by
    have v1 : Ok (s.getReg .x2 + 128#64) := by rw [hE.sp, ad8]; exact ok (by omega) (by omega)
    have v2 : Ok (s.getReg .x2 + 136#64) := by rw [hE.sp, ad8]; exact ok (by omega) (by omega)
    refine ⟨_, ⟨symRun_reloc nx1 rfl (CodeAt.sub hc.next 0 4 (by decide)) s (codeA hpc hc.next)
      (by simp only [Result.obligs, nx1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; exact ⟨v1, v2⟩), by rw [SymState.toState_pc]; dsimp only [nx1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl,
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
  obtain ⟨s2, t2', q2, ra2, g2, m2⟩ := callS (i := 4) hc.next rfl rfl s1 t1.pc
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
  obtain ⟨s3, ⟨n3, k3, hn3, hk3, t3⟩, x10, x11, q3, g3, m3⟩ := shared_kids_core hc h q2' h1 h2 (tabW 0 (by omega)) (tabW 1 (by omega)) ⟨(k2 _ (by decide)).trans hA.1, (k2 _ (by decide)).trans hA.2⟩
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
  have v8 : Ok (s3.getReg .x24 + 8#64) := by rw [x24, ad8]; exact ok (by omega) (by omega)
  have hj : j < T.room (2 * i + st % 2) := by
    rcases Nat.mod_two_eq_zero_or_one st with c | c <;> rw [c] at hp ⊢ <;> simp at hp <;> rw [hp] at hp1 hp2
    · exact hp1
    · exact hp2
  have hbj := h.eb _ (kidNd h1 h2 (st % 2) (Nat.mod_lt _ (by omega)))
  obtain ⟨s4, n4, hn4, t4, x6, m4⟩ : ∃ u n, n ≤ 5 ∧ Stp image (ad b 583) n 10 [.x5, .x6] s3 u ∧ u.getReg .x6 = BitVec.ofNat 64 (T.eb (2 * i + st % 2) + 24 * j) ∧ ∀ a, u.getMem a = s3.getMem a := by
    obtain ⟨u, hu, u6, mu⟩ : ∃ u, Stp image (ad b 583) 4 (if st % 2 = 1 then 10 else 9) [.x5, .x6] s3 u ∧ u.getReg .x6 = s3.getReg .x11 ∧ ∀ a, u.getMem a = s3.getMem a := by
      refine ⟨_, ⟨symRun_reloc nx2 rfl (CodeAt.sub hc.next 5 4 (by decide)) s3 q3 (by simp only [Result.obligs, nx2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; exact v8), ?_,
        SymState.regsPreserved rfl s3 _⟩, rfl, fun a => rfl⟩
      rw [SymState.toState_pc]; dsimp only [nx2.res, E.eval]
      exact pcT (c := CmpOp.ne.eval (s3.getMem (s3.getReg .x24 + 8#64) &&& 1#64) 0#64) (by rw [c3, and1]; exact odd_ne st) rfl rfl
    by_cases c : st % 2 = 1
    · rw [if_pos c] at hu hp
      exact ⟨u, 4, by omega, hu, by rw [u6, x11, hp, c], mu⟩
    · rw [if_neg c] at hu hp
      obtain ⟨w, hw, w6, mw⟩ : ∃ w, Stp image (ad b 583) 1 10 [.x6] u w ∧ w.getReg .x6 = u.getReg .x10 ∧ ∀ a, w.getMem a = u.getMem a :=
        ⟨_, ⟨symRun_reloc nx3 rfl (CodeAt.sub hc.next 9 1 (by decide)) u hu.pc (by trivial), by rw [SymState.toState_pc]; dsimp only [nx3.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl,
          SymState.regsPreserved rfl u _⟩, rfl, fun a => rfl⟩
      exact ⟨w, 5, le_rfl, hu.trans hw [.x5, .x6], by rw [w6, hu.keep .x10, x10, hp, show st % 2 = 0 by omega]; rfl, fun a => (mw a).trans (mu a)⟩
  have hlw : s4.getMem (s4.getReg .x6 + 16#64) = s.getMem (BitVec.ofNat 64 (T.eb (2 * i + st % 2) + 24 * j + 16)) := by
    rw [x6, ad8, m4, o3 _ (fun x hx => by rw [List.mem_singleton.mp hx, tn (by omega)]; dsimp only; omega)]
  have y24 := (t4.keep .x24).trans x24
  -- the queue moves on
  obtain ⟨s5, t5, m5⟩ : ∃ u, Stp image (ad b 583) 4 14 [.x6] s4 u ∧ ∀ a, u.getMem a = if a = BitVec.ofNat 64 (Tab.sa i + 24) then BitVec.ofNat 64 (hd1 ps) else s4.getMem a := by
    have v1 : Ok (s4.getReg .x24 + 24#64) := by rw [y24, ad8]; exact ok (by omega) (by omega)
    have v2 : Ok (s4.getReg .x6 + 16#64) := by rw [x6, ad8]; exact ok (by omega) (by omega)
    refine ⟨_, ⟨symRun_reloc nx4 rfl (CodeAt.sub hc.next 10 4 (by decide)) s4 t4.pc (by simp only [Result.obligs, nx4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; exact ⟨v1, v2⟩),
      by rw [SymState.toState_pc]; dsimp only [nx4.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl, SymState.regsPreserved rfl s4 _⟩, fun a => ?_⟩
    have ev : (s4.getMem (s4.getReg .x6 + 16#64) <<< 16) >>> 48 = BitVec.ofNat 64 (hd1 ps) := by rw [hlw, fld32, ← fj]; rfl
    rw [← ev, ← ad8 (Tab.sa i) 24, ← y24]
    simp only [SymState.toState_getMem, nx4.res, memEval, Addr.eval, E.eval, BinOp.eval, show (16#64 : Word).toNat % 64 = 16 from rfl, show (48#64 : Word).toNat % 64 = 48 from rfl]
  obtain ⟨s6, t6, q6, ra6, g6, m6⟩ := callS (i := 14) hc.next rfl rfl s5 t5.pc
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
  have t2 := hT.tip0.2
  have i2 := hi.1
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hsa : Tab.sa i + 32 ≤ 0x190000 ∧ 0x110000 ≤ Tab.sa i := by unfold Tab.sa; omega
  -- ms_pair
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := callM hb 56 573 0x015000ef#32 _ rfl rfl (by decide) s hpc
  obtain ⟨s2, ⟨k2, y2, l2, l2', r2⟩, x10, x11, q2, g2, m2⟩ := hP s1 i st p q q1 (by omega) h2 ((g1 _ (by decide)).trans hat.2.1) ((m1 _).trans hst) (WaitAt.same m1 hw)
  rw [ra1, adEven hb.search] at q2
  -- not the root
  have G2 : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s s2 := g1.trans g2 (by decide) (by decide)
  have M2 : ∀ a, s2.getMem a = s.getMem a := fun a => (m2 a).trans (m1 a)
  have r3 := symRun_reloc lpA rfl (CodeAt.sub hb.search 57 2 (by decide)) s2 q2 trivial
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
  obtain ⟨s4, r4, q4, ra4, g4, m4⟩ := callM hb 59 583 0x031000ef#32 _ rfl rfl (by decide) s3 q3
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
  have big := (Steps.trans (Steps.trans (Steps.trans (r1.trans r2) r3) r4) r5)
  exact ⟨s5,_,_,by simp only [lpA.res]; omega,by simp only [lpA.res]; omega,big,q5,ra5,
    a10,a11,W5,f1,f2.trans ra4,G5,(fun a ha => (m5 a ha).trans (M4 a)),S5,E5⟩

theorem pairS_spec (plain : Signer.Plain c) {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) (hP : PairSpec image b T) (hN : NextQ image b T) (hX : NextEnd image b T) : PairS δ image b T c := by
  intro s i st n k x p q l r hpc hE hi h2 hat hq hst hw hl hr ll lr p1 p2
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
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
    pairEnter (lazyCode hb) hT hP hN hpc hE hi h2 hat hst hw (by omega) (by omega)
  have val : ∀ {e0 : Nat} {es : List PEnt} {j : Nat}, 0x190000 ≤ e0 → e0 + 24 * j + 24 ≤ srTabLo → j < es.length → EntsAt s e0 es → Val s5 (e0 + 24 * j) (es.getD j default).v :=
    fun {e0 es j} h1 h2 h3 h => by
      obtain ⟨⟨z1, z2, z3⟩, _⟩ := h j h3
      exact ⟨(S5 _ (by omega) (by unfold Scr; omega) (by omega)).trans z1, (S5 _ (by omega) (by unfold Scr; omega) (by omega)).trans z2, z3⟩
  have H := walkJoin hb hT s5 q5 E5 hi (log2_lt hT hi) ⟨(G5 _ (by decide)).trans hat.1.1, (G5 _ (by decide)).trans hat.1.2⟩ hq a10 a11
    (by omega) (by omega) (val el.2.2.1 (by omega) p1 hl) (val er.2.2.1 (by omega) p2 hr)
  have H2 : Amt image s (askP c k x l r p) (47 + (54 + δ)) _ := Amt.steps (k1 := 47) (K := 54 + δ) big len cyc
    (Q := fun t e _ m => m = 1 ∧ t.pc = ad b 63 ∧ Env T t ∧ AtS T t i n ∧ ERegs t e ∧ e.li = p.1 ∧ e.ri = p.2 ∧ WaitAt T t i st q ∧
      Same T (fun a => Tab.sa i + 24 ≤ a ∧ a < Tab.sa i + 32) s t ∧ Keep T s t) (by
    unfold Signer.Plain at plain
    simp only [askP, plain, pure_bind]
    refine Amt.bind H (by omega) ?_
    rintro t a k' m hk' ⟨hm, pt, b10, b11, _, gt, mt⟩
    rw [ra5, adEven hb.search] at pt
    have Mt : ∀ a < MEMORY_BYTES, ¬ ((0x1000 ≤ a ∧ a < 0x1060) ∨ (T.F + 120 ≤ a ∧ a < T.F + 128)) → t.getMem (BitVec.ofNat 64 a) = s5.getMem (BitVec.ofNat 64 a) := fun a ha h =>
      outN mt ha (by simp only [List.forall_mem_cons]; exact ⟨by omega, by omega, fun _ h => absurd h List.not_mem_nil⟩)
    obtain ⟨t', ⟨k7, y7, l7, l7', r7⟩, q7, ra7, c12, g7, m7⟩ := hX t _ pt ((gt _ (by decide)).trans E5.sp) ((Mt _ (by omega) (by omega)).trans f2)
    rw [adEven hb.search] at q7
    have r8 := symRun_reloc lpB rfl (CodeAt.sub hb.search 60 1 (by decide)) t' q7 trivial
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
    refine (Amt.steps (k1 := 4) (K := 0) (r7.trans r8) (by simp only [lpB.res]; omega) (by simp only [lpB.res]; omega) (Amt.pure ?_)).mono (by omega) fun _ _ _ _ _ h => h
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

theorem putS_all {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) (hR : ReadSpec image b T) : PutSAt image b T (maskMod T) := putS_spec (lazyCode hb) hT (shared_append_spec hb.toSrShared hT) hR

theorem pairS_all (plain : Signer.Plain c) {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) : PairS δ image b T c := pairS_spec plain hb hT (shared_pair_spec hb.toSrShared hT) (next_q hb.toSrShared hT) (shared_next_end hb.toSrShared hT)

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyPut

section E1SrLazyTop


namespace ShrincsGolfCandidate.S2769.Machine.Sr.Z

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.TreeT (call_step)
open ShrincsGolfCandidate.S2795.Machine.Specs (allClob)

set_option maxRecDepth 8000

shrincs_block l6 := symRun {} ((CODE_ms_search.drop 57).take 2) 0x1000#64 9

variable {image : Image} {b : Word} {T : Tab} {c : Ctx}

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
theorem fz_le {μ : Nat → Nat} (hT : TabOK T) : ∀ {t : Tr} {i k x : Nat}, FitsM T μ c t i k x → 1 ≤ i → fz t + 27 * i.log2 ≤ 276
  | .tip _, i, _, _, hF, hi => by
      have h0 := hT.tip0.2
      have h1 : i < 2 * T.tip0 := hF.2.1
      have : i.log2 < 11 := (Nat.log2_lt (by omega)).mpr (by omega)
      simp only [fz]; omega
  | .join _ _ l r, i, _, _, hF, hi => by
      have h1 := fz_le hT hF.2.2.2.2.2.1 (by omega)
      have h2 := fz_le hT hF.2.2.2.2.2.2 (by omega)
      rw [show 2 * i = 2 * i + 0 from rfl, log2_kid hi (by omega)] at h1
      rw [log2_kid hi (by omega)] at h2
      simp only [fz]; omega

theorem found_blk {δ : Nat} (hb : WalkAt image b T δ) (hT : TabOK T) (hPs : PairSpec image b T) {s : MachineState} (hpc : s.pc = ad b 56) (hE : Env T s) {n st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (hA : AtS T s 1 n) (hw : s.getMem (BitVec.ofNat 64 (Tab.sa 1 + 8)) = BitVec.ofNat 64 st) (hq : WaitAt T s 1 st (p :: q)) :
    ∃ t m k, m ≤ 13 ∧ k ≤ 13 ∧ Steps image s m k t ∧ t.pc = ad b 67 ∧ Env T t ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧ t.getReg .x10 = BitVec.ofNat 64 p.1 ∧
      t.getReg .x11 = BitVec.ofNat 64 p.2 ∧ RegsPreserved allClob s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h0 := hT.tip0
  obtain ⟨t1, a1, p1, r1, K1, M1⟩ := callM (lazyCode hb) 56 573 0x015000ef#32 _ rfl rfl (by decide) s hpc
  have k1 : ∀ r, r ≠ .x1 → t1.getReg r = s.getReg r := fun r hr => K1 r (by simpa using hr)
  obtain ⟨t2, R2, x10, x11, p2, K2, M2⟩ := hPs t1 1 st p q p1 le_rfl (by omega) ((k1 _ (by decide)).trans hA.2.1) ((M1 _).trans hw) (by
    obtain ⟨e, ps, w0, w1, w2, w3⟩ := hq
    exact ⟨e, ps, w0, (M1 _).trans w1, (M1 _).trans w2, Chain.frameZ (n := ps.sum + 1) (fun j _ => M1 _) ps (fun j hj => Nat.lt_succ_of_le (List.single_le_sum (by simp) j hj)) w3⟩)
  obtain ⟨m, k, hm, hk, a2⟩ := R2
  have x8 : t2.getReg .x8 = 1#64 := (K2 _ (by decide)).trans ((k1 _ (by decide)).trans hA.1.1)
  have a3 := symRun_reloc l6 rfl (CodeAt.sub hb.search 57 2 (by decide)) t2 (by rw [p2, r1, adEven hb.search]) trivial
  have r := SymState.regsPreserved (st := l6.res.st) (clob := [.x6]) rfl t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have M3 := SymState.memEq_of_nil (st := l6.res.st) rfl t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have K : RegsPreserved [.x1, .x5, .x6, .x10, .x11] s (l6.res.st.toState t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))) :=
    (K1.trans K2 (by decide) (by decide)).trans r (fun _ h => h) (by decide)
  have M : ∀ a, (l6.res.st.toState t2 (l6.res.pc.eval t2 + (b + BitVec.ofNat 64 (4 * 57) - 0x1000#64))).getMem a = s.getMem a := fun a => (M3 a).trans ((M2 a).trans (M1 a))
  refine ⟨_, 1 + m + 2, 1 + k + 2, by omega, by omega, (a1.trans a2).trans a3, ?_, ?_, ?_, (r _ (by decide)).trans x10, (r _ (by decide)).trans x11, K.mono (by decide), M⟩
  · rw [SymState.toState_pc]
    simp only [l6.res, E.eval, x8]
    exact bv_reloc_off b _ 0x1028#64 _ rfl
  · exact env_same hT (A := fun _ => False) (Same.of_eq M) (fun _ h => h.elim) hE (fun r hr => K r ((by decide : ∀ r ∈ [Reg.x2, .x18, .x19, .x20, .x21, .x22, .x23], r ∉ [Reg.x1, .x5, .x6, .x10, .x11]) r hr))
  · exact (K _ (by decide)).trans hA.1.2

theorem chg_of {s u : MachineState} (h : Same T (SubO T 1) s u) : Chg T (Sub 1) s u := fun a ha h1 h2 => h a ha h1 fun ⟨j, h3, h4, h5⟩ => h2 j h3.geZ h4 h3 h5

def LazyTopAt (μ : Tab → Nat → Nat) (image : Image) (b : Word) (cL c0 : Nat) : Prop :=
  ∀ (T : Tab) (c : Ctx) (β n : Nat) (tl tr : Tr) (k : Nat) (s : MachineState), Signer.Plain c → TabOK T → Env T s → FitsM T (μ T) c (.join β n tl tr) 1 k 0 → s.pc = ad b 48 →
    s.getReg .x8 = 1#64 → s.getReg .x9 = BitVec.ofNat 64 T.tb → s.getReg .x24 = BitVec.ofNat 64 (Tab.sa 1) →
    LazyAt T s (.join β n tl tr) 1 0 (.join [] (PSt.init tl) (PSt.init tr) 0 []) →
    Amt image s (fillP β (nextP c tl (k - 1) 0) (nextP c tr (k - 1) 1) (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩)
      (cL * (tl.hardAt + tr.hardAt) + c0) fun u y κ m =>
        Env T u ∧ RegsPreserved allClob s u ∧ MemEqOutside (Wr T) s u ∧ Chg T (Sub 1) s u ∧
        LazyAt T u (.join β n tl tr) 1 0 (.join [] y.2.l y.2.r y.2.s y.2.q) ∧
        y.2.l.es.length = (y.2.s + 1) / 2 ∧ y.2.r.es.length = y.2.s / 2 ∧ Even tl y.2.l ∧ Even tr y.2.r ∧
        m = tot y.2.l + tot y.2.r ∧ κ ≤ cL * m + c0 ∧
        match y.2.q with
        | [] => u.pc = ad b 116
        | p :: _ => u.pc = ad b 67 ∧ u.getReg .x9 = BitVec.ofNat 64 T.tb ∧ u.getReg .x10 = BitVec.ofNat 64 p.1 ∧ u.getReg .x11 = BitVec.ofNat 64 p.2

theorem lazy_top_at {δ : Nat} {μ : Tab → Nat → Nat} (code : ∀ T : Tab, T.few = false → WalkAt image b T δ)
    (put : ∀ T : Tab, WalkAt image b T δ → TabOK T → PutSAt image b T (μ T)) :
    LazyTopAt μ image b (cJ δ) 280 := by
  intro T c β n tl tr k s plain hT hE hF hpc h8 h9 h24 hZ
  have hb := code T (stagedM hT hF)
  have hPut := put T hb hT
  have hPair := pairS_all plain hb hT
  have hPs := shared_pair_spec hb.toSrShared hT
  have fl := hF.2.2.2.2.2.1
  have fr := hF.2.2.2.2.2.2
  have zl := fz_le hT fl (by omega)
  have zr := fz_le hT fr (by omega)
  rw [show (2 * 1 : Nat).log2 = 1 by decide] at zl
  rw [show (2 * 1 + 1 : Nat).log2 = 1 by decide] at zr
  have ml := most_hard tl
  have mr := most_hard tr
  have hA : AtS T s 1 (s.getReg .x25).toNat := ⟨⟨h8, h9⟩, h24, by simp⟩
  have G := fill_ok hb hT hPut hF (next_spec plain hb hT hPut hPair tl _ _ _ fl (by omega)) (next_spec plain hb hT hPut hPair tr _ _ _ fr (by omega)) (rd := 0) (es := [])
    (tl.cap + tr.cap) ⟨PSt.init tl, PSt.init tr, 0, []⟩ (by omega) s hpc hE ⟨_, hA, fun h => absurd rfl h⟩
    ⟨hZ, by simp [init_es], by simp [init_es], even_init tl, even_init tr⟩
  simp only [have_init] at G
  rw [← bind_pure (fillP _ _ _ _ _)]
  refine Amt.bind G (by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ]; omega)) ?_
  rintro u ⟨ok, h⟩ κ m hκ ⟨I, H, u1, u2⟩
  dsimp only at H u1 u2
  rw [have_init, have_init, have_tot, have_tot] at u1
  have e1 := Even.mostZ H.el
  have e2 := Even.mostZ H.er
  rw [have_tot] at e1 e2
  cases ok with
  | false =>
    simp only [Bool.false_eq_true, if_false] at u2
    refine Amt.pure ⟨I.env, I.keep.1, I.keep.2, chg_of I.same, H.lazy, H.ll, H.lr, H.el, H.er, by dsimp only; omega, by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ] at u2 ⊢; omega), ?_⟩
    dsimp only; rw [u2.2.2]; exact u2.2.1
  | true =>
    simp only [if_true] at u2
    obtain ⟨u2, u3, u4, n', u5, _⟩ := u2
    obtain ⟨hl, hr, hs, hq⟩ := h
    cases hq with
    | nil => exact absurd rfl u4
    | cons p q =>
    dsimp only at H u1 e1 e2
    obtain ⟨t, m1, k1, b1, b2, a, p1, E1, x9, x10, x11, K1, M1⟩ := found_blk hb hT hPs u3 I.env u5 H.lazy.2.1 H.lazy.2.2.1
    refine (Amt.steps (k1 := 13) (K := 0) a b1 b2 (Amt.pure ?_)).mono (by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ] at u2 ⊢; omega)) (fun _ _ _ _ _ h => h)
    have Kt := I.keep.trans (Keep.of_eq K1 M1)
    exact ⟨E1, Kt.1, Kt.2, chg_of (I.same.trans (Same.of_eq M1)), frameM hT hF le_rfl (fun _ _ _ _ _ => M1 _) H.lazy, H.ll, H.lr, H.el, H.er, by dsimp only; omega, by rcases hb.fee with rfl | rfl <;> (dsimp only [cJ] at u2 ⊢; omega), p1, x9, x10, x11⟩

theorem lazy_top {δ : Nat} (code : ∀ T : Tab, T.few = false → WalkAt image b T δ) :
    LazyTopAt maskMod image b (cJ δ) 280 :=
  lazy_top_at code fun _ hb hT => putS_all hb hT (shared_read_spec hb.toSrShared hT)

theorem lazy_top_mod {δ : Nat} (code : ∀ T : Tab, T.few = false → WalkAt image b T δ)
    (put : ∀ T : Tab, WalkAt image b T δ → TabOK T → PutS image b T) :
    LazyTop image b (cJ δ) 280 :=
  lazy_top_at (μ := Tab.bt) code put

end ShrincsGolfCandidate.S2769.Machine.Sr.Z

end E1SrLazyTop

section E1SrLazyEnd


namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf.Riscv RiscvZkvm.Rv64

theorem lazyTop {image : Image} {b : Word} (hb : SrAt image b) : Z.LazyTopAt Z.maskMod image b 260 280 :=
  Z.lazy_top (δ := 0) (fun T _ => hb.walk T)

theorem lazyTopSign : Z.LazyTopAt Z.maskMod signImage SG_PC_ms_search 263 280 :=
  Z.lazy_top (δ := 3) (fun _ hf => TopE.srAt_sign.walk hf)

end ShrincsGolfCandidate.S2769.Machine.Sr

end E1SrLazyEnd

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Packed
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Scheme

set_option maxRecDepth 8000
variable {im : Image} {pc : Word}

def partners (side j : Nat) (xs : List Nat) : List (Nat × Nat) :=
  xs.map fun k => if side = 0 then (j,k) else (k,j)

def Pending (s : MachineState) (a side j other : Nat) (q : List (Nat × Nat)) : Prop :=
  (extractWord32 (s.getMem (BitVec.ofNat 64 (a+24))) 1).toNat = 1-side ∧
  ∃ xs, (extractWord32 (s.getMem (BitVec.ofNat 64 (a+32))) 0).toNat = hd1 xs ∧
    Chain 32 s other xs ∧ q = partners side j xs

def popCode : List (BitVec 32) := [0x014eee83#32, 0x03d4a023#32]
shrincs_block popBlock := symRun {} popCode 0x1000#64 2

theorem Entries.link {s : MachineState} {eb : Nat} {es : List PEnt}
    (e : Entries s eb es) {i : Nat} (hi : i < es.length) :
    (extractWord32 (s.getMem (BitVec.ofNat 64 (eb+24*i+16))) 1).toNat = fld 32 s eb i := by
  have z := e.2 i hi
  unfold fld lw at z ⊢
  simp [extractWord32, Nat.shiftRight_eq_div_pow]
  omega

theorem pop_run (hc : CodeAt im pc popCode) (s : MachineState) (hp : s.pc = pc)
    (a other side j : Nat) (ha : a%8 = 0) (az : a+64 ≤ 0x60000)
    (oa : other%8 = 0) (ol : 0x700000 ≤ other)
    (ds : List PEnt) (oz : other+24*ds.length ≤ MEMORY_BYTES)
    (p : Nat × Nat) (q : List (Nat × Nat))
    (e : Entries s other ds) (pending : Pending s a side j other (p::q))
    (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (idx : Nat) (ix : idx = if side = 0 then p.2 else p.1) (lt : idx < ds.length)
    (ptr : s.getReg .x29 = BitVec.ofNat 64 (other+24*idx)) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ RegsPreserved [.x29] s t ∧
      MemEqOutside [(a+32,a+40)] s t ∧ Pending t a side j other q := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨sel,xs,_,links,eq⟩ := pending
  cases xs with
  | nil => simp [partners] at eq
  | cons i xs =>
    simp only [partners,List.map_cons,List.cons.injEq] at eq
    have xi : idx = i := by rw [ix,eq.1]; split <;> rfl
    subst i
    have link := (e.link lt).trans links.1
    have step := symRun_reloc popBlock rfl hc s hp (by
      simp only [Result.obligs,popBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,base]
      simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega)
    let t := popBlock.res.st.toState s (popBlock.res.pc.eval s + (pc - 4096#64))
    have mem (r : Word) : t.getMem r =
        if r = BitVec.ofNat 64 (a+32) then
          replaceWord32 (s.getMem (BitVec.ofNat 64 (a+32))) 0
            (extractWord32 (s.getMem (BitVec.ofNat 64 (other+24*idx+16))) 1)
        else s.getMem r := by
      simp only [t,SymState.toState_getMem,popBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,
        StoreKind.merge,base,ptr,bv_ofNat_add a 32,bv_ofNat_add (other+24*idx) 16]
      simp [UnOp.eval,LoadKind.fromWord]
    have same (r : Nat) (hz : r < MEMORY_BYTES) (ne : r ≠ a+32) :
        t.getMem (BitVec.ofNat 64 r) = s.getMem (BitVec.ofNat 64 r) := by
      rw [mem,if_neg]
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      exact ne
    refine ⟨t,step,bv_reloc_pc0 pc 8,SymState.regsPreserved rfl s _,?_,
      by rw [same _ (by omega) (by omega),sel],xs,?_,Chain.congr ?_ links.2,eq.2⟩
    · intro r hr
      have hh : r.toNat < a+32 ∨ a+40 ≤ r.toNat := hr _ (List.mem_cons_self ..)
      rw [mem,if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh
      omega
    · rw [mem,if_pos rfl]
      have h (w : Word) (v : BitVec 32) : extractWord32 (replaceWord32 w 0 v) 0 = v := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [extractWord32,replaceWord32,hi]
      rw [h,link]
    · intro i hi
      have bound := Z.chain_lt links i hi
      unfold fld lw
      rw [mem,if_neg]
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      omega

def countCode : List (BitVec 32) := [
  0x0184e783#32, 0x00178793#32, 0x00f4ac23#32, 0x0084e803#32, 0x00179393#32,
  0x00f383b3#32, 0x00339393#32, 0x00780333#32, 0xfe830313#32]

def saveCode : List (BitVec 32) := [
  0x00d33023#32, 0x00e33423#32, 0x010c9393#32, 0x007c63b3#32, 0x00733823#32]

def ascendCode : List (BitVec 32) := [
  0x00147893#32, 0x00145413#32, 0x00641493#32, 0x012484b3#32]

shrincs_block countBlock := symRun { noAlias := true } countCode 0x1000#64 9
shrincs_block saveBlock := symRun { noAlias := true } saveCode 0x1000#64 5
shrincs_block ascendBlock := symRun {} ascendCode 0x1000#64 4

def countAt (s : MachineState) (c : Nat) :=
  (extractWord32 (s.getMem (BitVec.ofNat 64 (c+24))) 0).toNat


def popMarkedCode : List (BitVec 32) := [0x014ede83#32,0x03d4a023#32]
shrincs_block popMarked := symRun {} popMarkedCode 0x1000#64 2

theorem pop_marked_run (hc : CodeAt im pc popMarkedCode) (s : MachineState) (hp : s.pc = pc)
    (a other side j : Nat) (ha : a%8 = 0) (az : a+64 ≤ 0x60000)
    (oa : other%8 = 0) (ol : 0x700000 ≤ other)
    (ds : List PEnt) (oz : other+24*ds.length ≤ MEMORY_BYTES)
    (p : Nat × Nat) (q : List (Nat × Nat))
    (pending : Pending s a side j other (p::q))
    (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (idx : Nat) (ix : idx = if side = 0 then p.2 else p.1) (lt : idx < ds.length)
    (ptr : s.getReg .x29 = BitVec.ofNat 64 (other+24*idx)) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = pc+8 ∧ RegsPreserved [.x29] s t ∧
      MemEqOutside [(a+32,a+40)] s t ∧ Pending t a side j other q := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨sel,xs,_,links,eq⟩ := pending
  cases xs with
  | nil => simp [partners] at eq
  | cons i xs =>
    simp only [partners,List.map_cons,List.cons.injEq] at eq
    have xi : idx = i := by rw [ix,eq.1]; split <;> rfl
    subst i
    have link :
        ((extractHalfword (s.getMem (BitVec.ofNat 64 (other+24*idx+16))) 2).zeroExtend 32).toNat =
          hd1 xs := by
      rw [← links.1]
      simp [extractHalfword,fld,lw,Nat.shiftRight_eq_div_pow]
      omega
    have step := symRun_reloc popMarked rfl hc s hp (by
      simp only [Result.obligs,popMarked.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr,base]
      simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
        BitVec.toNat_ofNat]
      omega)
    let t := popMarked.res.st.toState s (popMarked.res.pc.eval s + (pc - 4096#64))
    have mem (r : Word) : t.getMem r =
        if r = BitVec.ofNat 64 (a+32) then
          replaceWord32 (s.getMem (BitVec.ofNat 64 (a+32))) 0
            ((extractHalfword (s.getMem (BitVec.ofNat 64 (other+24*idx+16))) 2).zeroExtend 32)
        else s.getMem r := by
      simp only [t,SymState.toState_getMem,popMarked.res,memEval,Addr.eval,E.eval,BinOp.eval,
        StoreKind.merge,base,ptr,bv_ofNat_add a 32,bv_ofNat_add (other+24*idx) 16]
      simp [UnOp.eval,LoadKind.fromWord]
    have same (r : Nat) (hz : r < MEMORY_BYTES) (ne : r ≠ a+32) :
        t.getMem (BitVec.ofNat 64 r) = s.getMem (BitVec.ofNat 64 r) := by
      rw [mem,if_neg]
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      exact ne
    refine ⟨t,step,bv_reloc_pc0 pc 8,SymState.regsPreserved rfl s _,?_,
      by rw [same _ (by omega) (by omega),sel],xs,?_,Chain.congr ?_ links.2,eq.2⟩
    · intro r hr
      have hh : r.toNat < a+32 ∨ a+40 ≤ r.toNat := hr _ (List.mem_cons_self ..)
      rw [mem,if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh
      omega
    · rw [mem,if_pos rfl]
      have h (w : Word) (v : BitVec 32) : extractWord32 (replaceWord32 w 0 v) 0 = v := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp [extractWord32,replaceWord32,hi]
      rw [h,link]
    · intro i hi
      have bound := Z.chain_lt links i hi
      unfold fld lw
      rw [mem,if_neg]
      rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      omega

theorem count_run (hc : CodeAt im pc countCode) (s : MachineState) (hp : s.pc = pc)
    (c eb j : Nat) (ca : c%8 = 0) (cz : c+64 ≤ 0x60000)
    (reg : s.getReg .x9 = BitVec.ofNat 64 c) (cnt : countAt s c = j)
    (ptr : (extractWord32 (s.getMem (BitVec.ofNat 64 (c+8))) 0).toNat = eb)
    (small : j < 65535) :
    ∃ t, Steps im s 9 9 t ∧ t.pc = pc+36 ∧ RegsPreserved [.x6,.x7,.x15,.x16] s t ∧
      t.getReg .x6 = BitVec.ofNat 64 (eb+24*j) ∧ t.getReg .x15 = BitVec.ofNat 64 (j+1) ∧
      t.getReg .x16 = BitVec.ofNat 64 eb ∧ countAt t c = j+1 ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (c+24))) 1 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (c+24))) 1 ∧
      MemEqOutside [(c+24,c+32)] s t := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have step := symRun_reloc countBlock rfl hc s hp (by
    simp only [Result.obligs,countBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,reg]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := countBlock.res.st.toState s (countBlock.res.pc.eval s + (pc - 4096#64))
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 0).zeroExtend 64
  let w := (extractWord32 (s.getMem (s.getReg .x9 + 8#64)) 0).zeroExtend 64
  have va : v = BitVec.ofNat 64 j := by
    unfold v
    rw [reg,bv_ofNat_add c 24,← cnt,countAt]
    apply BitVec.eq_of_toNat_eq
    simp
  have vb : w = BitVec.ofNat 64 eb := by
    unfold w
    rw [reg,bv_ofNat_add c 8,← ptr]
    apply BitVec.eq_of_toNat_eq
    simp
  have mem (q : Word) : t.getMem q =
      if q = BitVec.ofNat 64 (c+24) then
        replaceWord32 (s.getMem (BitVec.ofNat 64 (c+24))) 0 ((v + 1#64).truncate 32)
      else s.getMem q := by
    simp only [t,v,SymState.toState_getMem,countBlock.res,memEval,
      Addr.eval,E.eval,BinOp.eval,StoreKind.merge,reg,bv_ofNat_add c 24]
    rfl
  refine ⟨t,step,bv_reloc_pc0 pc 36,SymState.regsPreserved rfl s _,?_,(congrArg (· + 1#64) va).trans (bv_ofNat_add j 1),vb,?_,?_,?_⟩
  · change w + ((((v+1#64) <<< 1) + v + 1#64) <<< 3) + 18446744073709551592#64 = _
    rw [BitVec.add_assoc ((v+1#64) <<< 1) v,va,vb,bv_ofNat_add j 1,t24,bv_ofNat_add,show eb+24*(j+1) = eb+24*j+24 by omega,
      ← bv_ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  · unfold countAt
    rw [mem,if_pos rfl,va]
    have h (w : Word) (v : BitVec 32) : extractWord32 (replaceWord32 w 0 v) 0 = v := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [extractWord32,replaceWord32,hi]
    rw [h,bv_ofNat_add j 1]; simp; omega
  · rw [mem,if_pos rfl]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [extractWord32,replaceWord32,hi,show 32+i < 64 by omega,show i < 64 by omega,
      BitVec.zeroExtend, BitVec.getElem_setWidth]
    rw [show 18446744069414584320#64 = ~~~((BitVec.allOnes 32).zeroExtend 64) from rfl]
    rw [BitVec.getElem_not, BitVec.zeroExtend, BitVec.getElem_setWidth]
    simp
  · intro r hr
    have hh : r.toNat < c+24 ∨ c+32 ≤ r.toNat := hr _ (List.mem_cons_self ..)
    rw [mem,if_neg]
    rintro rfl
    rw [bv_ofNat_toNat_of_lt (by omega)] at hh
    omega

theorem save_run (hc : CodeAt im pc saveCode) (s : MachineState) (hp : s.pc = pc)
    (eb j : Nat) (ea : eb%8 = 0) (ez : eb+24*(j+1) ≤ MEMORY_BYTES)
    (e : PEnt) (ptr : s.getReg .x6 = BitVec.ofNat 64 (eb+24*j))
    (lo : s.getReg .x13 = nodeLo0 e.v) (hi : s.getReg .x14 = nodeLo1 e.v)
    (top : nodeHiBit e.v = 0)
    (l : s.getReg .x24 = BitVec.ofNat 64 e.li) (r : s.getReg .x25 = BitVec.ofNat 64 e.ri)
    (hl : e.li < 65536) (hr : e.ri < 65536) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+20 ∧ RegsPreserved [.x7] s t ∧
      MemEqOutside [(eb+24*j,eb+24*(j+1))] s t ∧ EntAt t eb j e ∧
      fld 32 t eb j = 0 ∧ fld 48 t eb j = 0 := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  have step := symRun_reloc saveBlock rfl hc s hp (by
    simp only [Result.obligs,saveBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let t := saveBlock.res.st.toState s (saveBlock.res.pc.eval s + (pc - 4096#64))
  have pack : (s.getReg .x24 ||| s.getReg .x25 <<< 16) =
      BitVec.ofNat 64 (2^16*e.ri+e.li) := by
    rw [l,r,BitVec.or_comm]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (by omega : e.li < 2^16)]
  let a := eb+24*j
  have mem (q : Word) : t.getMem q =
      if q = BitVec.ofNat 64 (a+16) then BitVec.ofNat 64 (2^16*e.ri+e.li)
      else if q = BitVec.ofNat 64 (a+8) then nodeLo1 e.v
      else if q = BitVec.ofNat 64 a then nodeLo0 e.v else s.getMem q := by
    simp only [t,SymState.toState_getMem,saveBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,
      ptr,bv_ofNat_add (eb+24*j) 8,bv_ofNat_add (eb+24*j) 16,lo,hi,a]
    rw [← pack,BitVec.add_zero]
    rfl
  have ne (x y : Nat) (h : x ≠ y) (hx : x ≤ 16) (hy : y ≤ 16) :
      ¬BitVec.ofNat 64 (a+x) = BitVec.ofNat 64 (a+y) := by
    unfold a
    rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  have last : lw t eb j = 2^16*e.ri+e.li := by
    unfold lw
    rw [mem,if_pos rfl,bv_ofNat_toNat_of_lt (by omega)]
  refine ⟨t,step,bv_reloc_pc0 pc 20,SymState.regsPreserved rfl s _,?_,
    ⟨⟨?_,?_,top⟩,by rw [last]; omega,hl,hr⟩,?_,?_⟩
  · intro q h
    have hh : q.toNat < eb+24*j ∨ eb+24*(j+1) ≤ q.toNat := h _ (List.mem_cons_self ..)
    rw [mem,if_neg,if_neg,if_neg] <;> rintro rfl <;> unfold a at hh <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh <;> omega
  · change t.getMem (BitVec.ofNat 64 (a+0)) = _
    rw [mem,if_neg (ne 0 16 (by decide) (by decide) (by decide)),
      if_neg (ne 0 8 (by decide) (by decide) (by decide)),Nat.add_zero,if_pos rfl]
  · rw [mem,if_neg (ne 8 16 (by decide) (by decide) (by decide)),if_pos rfl]
  · unfold fld; rw [last]; omega
  · unfold fld; rw [last]; omega

def SaveS (im : Image) (a b : Word) (n : Nat) (lk : Prop) : Prop :=
  ∀ (s : MachineState), s.pc = a → (lk → s.getReg .x20 = b) →
    ∀ (eb j : Nat), eb%8 = 0 → eb+24*(j+1) ≤ MEMORY_BYTES →
    ∀ (e : PEnt), s.getReg .x6 = BitVec.ofNat 64 (eb+24*j) → s.getReg .x13 = nodeLo0 e.v →
    s.getReg .x14 = nodeLo1 e.v → nodeHiBit e.v = 0 →
    s.getReg .x24 = BitVec.ofNat 64 e.li → s.getReg .x25 = BitVec.ofNat 64 e.ri →
    e.li < 65536 → e.ri < 65536 →
    ∃ t, Steps im s n n t ∧ t.pc = b ∧ RegsPreserved [.x7] s t ∧
      MemEqOutside [(eb+24*j,eb+24*(j+1))] s t ∧ EntAt t eb j e ∧
      fld 32 t eb j = 0 ∧ fld 48 t eb j = 0

theorem save_spec5 (hc : CodeAt im pc saveCode) : SaveS im pc (pc+20) 5 False :=
  fun s hp _ eb j ea ez e ptr lo hi top l r hl hr => save_run hc s hp eb j ea ez e ptr lo hi top l r hl hr

def saveHeadCode : List (BitVec 32) := [0x00d33023#32, 0x00e33423#32, 0x010c9393#32]
def walkStubCode : List (BitVec 32) := [0x007c63b3#32, 0x00733823#32, 0x000a0067#32]

shrincs_block saveHeadBlock := symRun { noAlias := true } saveHeadCode 0x1000#64 3
shrincs_block saveTailBlock := symRun { noAlias := true } (walkStubCode.take 2) 0x1000#64 2

theorem jump_x20 {p dst : Word} (hc : CodeAt im p [0x000a0067#32]) (s : MachineState) (hp : s.pc = p)
    (target : s.getReg .x20 &&& ~~~1#64 = dst) : Steps im s 1 1 (s.setPC dst) := by
  have hf := (CodeAt.fetch_at hc 0 0x000a0067#32 rfl s (by simpa using hp)).trans
    (show decodeInstruction 0x000a0067#32 = some (.base (.JALR .x0 .x20 0)) from rfl)
  have hs : ordinaryStep s (.base (.JALR .x0 .x20 0)) = some (s.setPC dst) := by
    have z : signExtend12 (0#12) = 0#64 := rfl
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, z]
    exact congrArg s.setPC (by simpa using target)
  exact Steps.step hf hs (Steps.refl _)

theorem save_jump (hc : CodeAt im pc saveHeadCode) {S : Word} (stub : CodeAt im S walkStubCode)
    (jump : ∀ s : MachineState, s.pc = pc+12 → Steps im s 1 1 (s.setPC S)) {b : Word}
    (al : b &&& ~~~1#64 = b) : SaveS im pc b 7 True := by
  intro s hp link eb j ea ez e ptr lo hi top l r hl hr
  have hm : MEMORY_BYTES = 2^24 := rfl
  have h1 := symRun_reloc saveHeadBlock rfl hc s hp (by
    simp only [Result.obligs,saveHeadBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let u := saveHeadBlock.res.st.toState s (saveHeadBlock.res.pc.eval s + (pc - 4096#64))
  have pu : u.pc = pc+12 := bv_reloc_pc0 pc 12
  have h2 := jump u pu
  let u' := u.setPC S
  have ct : CodeAt im S (walkStubCode.take 2) := by
    have z := CodeAt.sub stub 0 2 (by decide)
    rwa [show S + BitVec.ofNat 64 (4 * 0) = S from BitVec.add_zero S] at z
  have ptr' : u'.getReg .x6 = BitVec.ofNat 64 (eb+24*j) := ptr
  have h3 := symRun_reloc saveTailBlock rfl ct u' rfl (by
    simp only [Result.obligs,saveTailBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr']
    simp only [accessValid,rangeValid, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega)
  let v := saveTailBlock.res.st.toState u' (saveTailBlock.res.pc.eval u' + (S - 4096#64))
  have pv : v.pc = S+8 := bv_reloc_pc0 S 8
  have cr : CodeAt im (S+8) [0x000a0067#32] := CodeAt.sub stub 2 1 (by decide)
  have x20 : v.getReg .x20 = b := link trivial
  have h4 := jump_x20 cr v pv (by rw [x20, al])
  let t := v.setPC b
  have pack : (s.getReg .x24 ||| s.getReg .x25 <<< 16) =
      BitVec.ofNat 64 (2^16*e.ri+e.li) := by
    rw [l,r,BitVec.or_comm]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (by omega : e.li < 2^16)]
  let a := eb+24*j
  have mu (q : Word) : u.getMem q =
      if q = BitVec.ofNat 64 (a+8) then nodeLo1 e.v
      else if q = BitVec.ofNat 64 a then nodeLo0 e.v else s.getMem q := by
    simp only [u,SymState.toState_getMem,saveHeadBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,
      ptr,bv_ofNat_add (eb+24*j) 8,lo,hi,a]
    rw [BitVec.add_zero]
  have u24 : u'.getReg .x24 = s.getReg .x24 := rfl
  have u7 : u'.getReg .x7 = s.getReg .x25 <<< 16 := rfl
  have mv (q : Word) : v.getMem q =
      if q = BitVec.ofNat 64 (a+16) then BitVec.ofNat 64 (2^16*e.ri+e.li) else u.getMem q := by
    simp only [v,SymState.toState_getMem,saveTailBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,
      ptr',bv_ofNat_add (eb+24*j) 16,u24,u7,a]
    rw [← pack]
    rfl
  have mem (q : Word) : t.getMem q =
      if q = BitVec.ofNat 64 (a+16) then BitVec.ofNat 64 (2^16*e.ri+e.li)
      else if q = BitVec.ofNat 64 (a+8) then nodeLo1 e.v
      else if q = BitVec.ofNat 64 a then nodeLo0 e.v else s.getMem q := by
    change v.getMem q = _
    rw [mv, mu]
  have run : Steps im s 7 7 t := ((h1.trans h2).trans h3).trans h4
  have ne (x y : Nat) (h : x ≠ y) (hx : x ≤ 16) (hy : y ≤ 16) :
      ¬BitVec.ofNat 64 (a+x) = BitVec.ofNat 64 (a+y) := by
    unfold a
    rw [← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    omega
  have last : lw t eb j = 2^16*e.ri+e.li := by
    unfold lw
    rw [mem,if_pos rfl,bv_ofNat_toNat_of_lt (by omega)]
  have regs : RegsPreserved [.x7] s t := by
    have g1 : RegsPreserved [.x7] s u := SymState.regsPreserved rfl s _
    have g3 : RegsPreserved [.x7] u' v := SymState.regsPreserved rfl u' _
    intro q hq
    exact (g3 q hq).trans (g1 q hq)
  refine ⟨t,run,rfl,regs,?_,
    ⟨⟨?_,?_,top⟩,by rw [last]; omega,hl,hr⟩,?_,?_⟩
  · intro q h
    have hh : q.toNat < eb+24*j ∨ eb+24*(j+1) ≤ q.toNat := h _ (List.mem_cons_self ..)
    rw [mem,if_neg,if_neg,if_neg] <;> rintro rfl <;> unfold a at hh <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at hh <;> omega
  · change t.getMem (BitVec.ofNat 64 (a+0)) = _
    rw [mem,if_neg (ne 0 16 (by decide) (by decide) (by decide)),
      if_neg (ne 0 8 (by decide) (by decide) (by decide)),Nat.add_zero,if_pos rfl]
  · rw [mem,if_neg (ne 8 16 (by decide) (by decide) (by decide)),if_pos rfl]
  · unfold fld; rw [last]; omega
  · unfold fld; rw [last]; omega

def stateAddr (i : Nat) := 0x40000 + 64*i

theorem ascend_run (hc : CodeAt im pc ascendCode) (s : MachineState) (hp : s.pc = pc)
    (i side : Nat) (hi : i < 2048) (hs : side < 2)
    (id : s.getReg .x8 = BitVec.ofNat 64 (2*i+side)) (base : s.getReg .x18 = 0x40000) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = pc+16 ∧ RegsPreserved [.x8,.x9,.x17] s t ∧
      (∀ q, t.getMem q = s.getMem q) ∧ t.getReg .x8 = BitVec.ofNat 64 i ∧
      t.getReg .x9 = BitVec.ofNat 64 (stateAddr i) ∧ t.getReg .x17 = BitVec.ofNat 64 side := by
  have sh : s.getReg .x8 >>> 1 = BitVec.ofNat 64 i := by
    apply BitVec.eq_of_toNat_eq
    simp only [id,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨_,symRun_reloc ascendBlock rfl hc s hp trivial,bv_reloc_pc0 pc 16,
    SymState.regsPreserved rfl s _,fun _ => rfl,sh,?_,?_⟩
  · change ((s.getReg .x8 >>> 1) <<< 6) + s.getReg .x18 = _
    rw [sh,base]
    apply BitVec.eq_of_toNat_eq
    simp [stateAddr,Nat.shiftLeft_eq]; omega
  · change s.getReg .x8 &&& 1#64 = _
    rw [id,show 1#64 = BitVec.ofNat 64 (2^1-1) by rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by decide),
      Nat.and_two_pow_sub_one_eq_mod,bv_ofNat_toNat_of_lt (by omega)]
    omega

def stageCode := countCode ++ saveCode ++ ascendCode

theorem stage_run (cc : CodeAt im pc countCode) {n : Nat} {lk : Prop}
    (sv : SaveS im (pc+36) (pc+56) n lk) (ca : CodeAt im (pc+56) ascendCode)
    (s : MachineState) (hp : s.pc = pc) (link : lk → s.getReg .x20 = pc+56)
    (i side eb j : Nat) (hi : i < 1024) (hs : side < 2)
    (ea : eb%8 = 0) (el : 0x700000 ≤ eb) (ez : eb+24*(j+1) ≤ MEMORY_BYTES)
    (id : s.getReg .x8 = BitVec.ofNat 64 (2*i+side)) (base : s.getReg .x18 = 0x40000)
    (e : PEnt) (low : s.getReg .x13 = nodeLo0 e.v) (high : s.getReg .x14 = nodeLo1 e.v)
    (top : nodeHiBit e.v = 0)
    (l : s.getReg .x24 = BitVec.ofNat 64 e.li) (r : s.getReg .x25 = BitVec.ofNat 64 e.ri)
    (hl : e.li < 65536) (hr : e.ri < 65536) (small : j < 65535) :
    let c := stateAddr (2*i+side)
    s.getReg .x9 = BitVec.ofNat 64 c → countAt s c = j →
    (extractWord32 (s.getMem (BitVec.ofNat 64 (c+8))) 0).toNat = eb →
    ∃ t, Steps im s (9+n+4) (9+n+4) t ∧ t.pc = pc+72 ∧
      RegsPreserved [.x6,.x7,.x8,.x9,.x15,.x16,.x17] s t ∧
      t.getReg .x8 = BitVec.ofNat 64 i ∧ t.getReg .x9 = BitVec.ofNat 64 (stateAddr i) ∧
      t.getReg .x17 = BitVec.ofNat 64 side ∧ t.getReg .x15 = BitVec.ofNat 64 (j+1) ∧
      t.getReg .x16 = BitVec.ofNat 64 eb ∧ countAt t c = j+1 ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (c+24))) 1 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (c+24))) 1 ∧
      MemEqOutside [(c+24,c+32),(eb+24*j,eb+24*(j+1))] s t ∧
      EntAt t eb j e ∧ fld 32 t eb j = 0 ∧ fld 48 t eb j = 0 := by
  intro c reg cnt ptr
  have hm : MEMORY_BYTES = 2^24 := rfl
  have cz : c+64 ≤ 0x60000 := by unfold c stateAddr; omega
  obtain ⟨u,ru,pu,gu,u6,u15,u16,c1,h1,mu⟩ :=
    count_run cc s hp c eb j (by unfold c stateAddr; omega) cz reg cnt ptr small
  obtain ⟨v,rv,pv,gv,mv,ent,nx,z⟩ := sv u pu (fun h => (gu _ (by decide)).trans (link h)) eb j ea ez e u6
    ((gu _ (by decide)).trans low) ((gu _ (by decide)).trans high) top
    ((gu _ (by decide)).trans l) ((gu _ (by decide)).trans r) hl hr
  have g : RegsPreserved [.x6,.x7,.x15,.x16] s v := gu.trans gv (by decide) (by decide)
  obtain ⟨t,rt,pt,gt,mt,t8,t9,t17⟩ := ascend_run ca v pv
    i side (by omega) hs ((g _ (by decide)).trans id) ((g _ (by decide)).trans base)
  have eq : t.getMem (BitVec.ofNat 64 (c+24)) = u.getMem (BitVec.ofNat 64 (c+24)) := by
    rw [mt]
    apply mv
    simp only [List.mem_singleton,forall_eq]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  refine ⟨t,(ru.trans rv).trans rt,by rw [pt,BitVec.add_assoc]; rfl,
    g.trans gt (by decide) (by decide),t8,t9,t17,?_,?_,?_,by rw [eq,h1],?_,?_⟩
  · rw [gt _ (by decide),gv _ (by decide),u15]
  · rw [gt _ (by decide),gv _ (by decide),u16]
  · unfold countAt at c1 ⊢; rw [eq,c1]
  · intro q hq
    rw [mt,mv,mu]
    · exact fun a ha => hq a (by simp only [List.mem_singleton] at ha; simp [ha])
    · exact fun a ha => hq a (List.mem_cons_of_mem _ ha)
  · simp only [EntAt,Val,fld,lw,mt]
    exact ⟨ent,nx,z⟩

def putPairs (m st : Nat) (es ds : List PEnt) :=
  if st%2 = 0 then newP m es ds st else newP m ds es st

theorem finish_run (hc : CodeAt im pc readPublishCode) (s : MachineState) (hp : s.pc = pc)
    (a m b eb other st : Nat) (hm : 0 < m) (hu : m ≤ 2^20)
    (ba : b%8 = 0) (hi : b+8*m ≤ MEMORY_BYTES)
    (ea : eb%8 = 0) (lo : 0x700000 ≤ eb) (lo' : 0x700000 ≤ other)
    (row : RowAt s a m b) (base : s.getReg .x9 = BitVec.ofNat 64 a)
    (es ds : List PEnt) (e : PEnt) (len : es.length = st/2) (dl : ds.length = (st+1)/2)
    (be : eb+24*(es.length+1) ≤ b) (bo : other+24*ds.length ≤ b)
    (sep : eb+24*(es.length+1) ≤ other ∨ other+24*ds.length ≤ eb)
    (par : s.getReg .x17 = BitVec.ofNat 64 (st%2))
    (ptr : s.getReg .x16 = BitVec.ofNat 64 eb) (idx : s.getReg .x15 = BitVec.ofNat 64 (es.length+1))
    (small : es.length < 65535) (fresh : fld 32 s eb es.length = 0)
    (own : Queues s b m (st%2) eb es es.length)
    (opp : Queues s b m (1-st%2) other ds ds.length)
    (hv : InMerkle e.v ∨ m = 1) (low : s.getReg .x13 = nodeLo0 e.v)
    (high : s.getReg .x14 = nodeLo1 e.v) :
    ∃ t k, (k = 7 ∨ k = 13) ∧ Steps im s (18+k) (30+k) t ∧ t.pc = pc+128 ∧
      RegsPreserved [.x6,.x7,.x13,.x14,.x17,.x28,.x29] s t ∧
      MemEqOutside [(a+24,a+40),(eb,eb+24*es.length),(b,b+8*m)] s t ∧
      Queues t b m (st%2) eb (es++[e]) (es.length+1) ∧ Queues t b m (1-st%2) other ds ds.length ∧
      countAt t a = countAt s a ∧ Payload s t eb (es.length+1) ∧
      Pending t a (st%2) es.length other (putPairs m st (es++[e]) ds) := by
  let X := if st%2 = 0 then es++[e] else ds
  let Y := if st%2 = 0 then ds else es++[e]
  have x : (if st%2 = 0 then X else Y) = es++[e] := by by_cases h : st%2 = 0 <;> simp [X,Y,h]
  have y : (if st%2 = 0 then Y else X) = ds := by by_cases h : st%2 = 0 <;> simp [X,Y,h]
  have he : st/2 < if st%2 = 0 then X.length else Y.length := by
    rw [← apply_ite List.length, x,List.length_append]; simp [len]
  have r := read_publish_data hc s hp a m b eb other hm hu ba hi ea lo lo' row base X Y st
    X.length Y.length le_rfl le_rfl he par ptr (by rw [← len]; exact idx)
    (by omega) (by rw [← len]; exact fresh)
  have dn : (if st%2 = 0 then min (st/2) Y.length else min (st/2+1) X.length) = ds.length := by
    unfold X Y
    by_cases h : st%2 = 0 <;> simp [h] <;> omega
  have vn : ((es++[e]).getD es.length default).v = e.v := by
    simp [List.getD_eq_getElem?_getD]
  have dy : (if st%2 = 0 then Y.length else X.length) = ds.length := by
    rw [← apply_ite List.length,y]
  have pairs : newP m X Y st = putPairs m st (es++[e]) ds := by
    unfold X Y putPairs; split <;> rfl
  simp only [x,y,dy,dn,List.take_length,pairs] at r
  simp only [← len,vn] at r
  have own' : Queues s b m (st%2) eb (es++[e]) es.length := by
    intro z hz
    rw [inResidue_append le_rfl]
    exact own z hz
  obtain ⟨t,k,hk,step,pc',g,f,u,v,l,c,d,w⟩ := r be bo sep own' opp hv low high
  refine ⟨t,k,hk,step,pc',g,?_,u,v,congrArg BitVec.toNat c,d,by omega,w⟩
  have h := Nat.mod_lt e.v.toNat hm
  intro q hq
  apply f
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,slot] at hq ⊢
  omega

def record (tip : Bool) (j : Nat) (e : PEnt) : PEnt :=
  {e with li := if tip then j+1 else e.li+1, ri := if tip then 0 else e.ri+1}

def Saved (s : MachineState) (eb : Nat) (tip : Bool) (es : List PEnt) :=
  Entries s eb (es.mapIdx (record tip))

theorem Saved.extend {s t : MachineState} {eb : Nat} {tip : Bool} {es : List PEnt} {e : PEnt}
    (h : Saved s eb tip es) (g : Payload s t eb es.length)
    (ent : EntAt t eb es.length (record tip es.length e)) (z : fld 48 t eb es.length = 0) :
    Saved t eb tip (es++[e]) := by
  have he := g.entries (by simp) h
  unfold Saved
  rw [List.mapIdx_append]
  simp only [List.mapIdx_cons,List.mapIdx_nil,Nat.zero_add]
  constructor
  · intro j hj
    simp only [List.length_append,List.length_mapIdx,List.length_cons,List.length_nil] at hj
    by_cases hj' : j < es.length
    · have hlt : j < (es.mapIdx (record tip)).length := by simpa using hj'
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hlt]
      exact he.1 j hlt
    · have ej : j = es.length := by omega
      subst j
      simpa [List.getD_eq_getElem?_getD,List.getElem?_append_right] using ent
  · intro j hj
    simp only [List.length_append,List.length_mapIdx,List.length_cons,List.length_nil] at hj
    by_cases hj' : j < es.length
    · exact he.2 j (by simpa using hj')
    · rwa [show j = es.length by omega]

theorem Queues.stage {s t : MachineState} {eb b m side : Nat} {es : List PEnt}
    (q : Queues s b m side eb es es.length)
    (ba : b%8 = 0) (hi : b+8*m ≤ MEMORY_BYTES) (hs : side < 2)
    (be : eb+24*es.length ≤ b)
    (mem : ∀ a, (eb ≤ a ∧ a < eb+24*es.length) ∨ (b ≤ a ∧ a < b+8*m) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) :
    Queues t b m side eb es es.length := by
  intro x hx
  have hm : MEMORY_BYTES = 2^24 := rfl
  have keep (d : Nat) (hd : d ≤ 2) :
      t.getHalfword (BitVec.ofNat 64 (slot b x side+d)) =
      s.getHalfword (BitVec.ofNat 64 (slot b x side+d)) := by
    have eq : alignToDword (BitVec.ofNat 64 (slot b x side+d)) = BitVec.ofNat 64 (b+8*x) := by
      apply BitVec.eq_of_toNat_eq
      unfold slot
      rw [alignToDword_toNat,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
      omega
    rw [MachineState.getHalfword,MachineState.getHalfword,eq,mem _ (by omega)]
  refine ⟨(congrArg BitVec.toNat (keep 0 (by decide))).trans (q x hx).1,
    (congrArg BitVec.toNat (keep 2 (by decide))).trans (q x hx).2.1,Chain.congr ?_ (q x hx).2.2⟩
  intro i hi'
  have := List.mem_range.mp (List.mem_filter.mp hi').1
  unfold fld lw
  rw [mem _ (by omega)]

def putCode := stageCode ++ readPublishCode

structure PutInput (s : MachineState) (i st m b eb other : Nat) (tip : Bool)
    (es ds : List PEnt) (e : PEnt) : Prop where
  node : 1 ≤ i ∧ i < 1024
  mod : 0 < m ∧ m ≤ 2^20
  buckets : b%8 = 0 ∧ b+8*m ≤ MEMORY_BYTES
  slab : eb%8 = 0 ∧ 0x700000 ≤ eb ∧ eb+24*(es.length+1) ≤ b
  sib : 0x700000 ≤ other ∧ other+24*ds.length ≤ b
  sep : eb+24*(es.length+1) ≤ other ∨ other+24*ds.length ≤ eb
  len : es.length = st/2
  dl : ds.length = (st+1)/2
  small : es.length < 65535
  row : RowAt s (stateAddr i) m b
  id : s.getReg .x8 = BitVec.ofNat 64 (2*i+st%2)
  reg : s.getReg .x9 = BitVec.ofNat 64 (stateAddr (2*i+st%2))
  base : s.getReg .x18 = 0x40000
  cnt : countAt s (stateAddr (2*i+st%2)) = es.length
  ptr : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i+st%2)+8))) 0).toNat = eb
  saved : Saved s eb tip es
  own : Queues s b m (st%2) eb es es.length
  opp : Queues s b m (1-st%2) other ds ds.length
  valid : InMerkle e.v ∨ m = 1
  top : nodeHiBit e.v = 0
  low : s.getReg .x13 = nodeLo0 e.v
  high : s.getReg .x14 = nodeLo1 e.v
  left : s.getReg .x24 = BitVec.ofNat 64 (record tip es.length e).li
  right : s.getReg .x25 = BitVec.ofNat 64 (record tip es.length e).ri
  tags : (record tip es.length e).li < 65536 ∧ (record tip es.length e).ri < 65536

def PutS (im : Image) (pc : Word) : Prop :=
  ∀ (s : MachineState) (i st m b eb other : Nat) (tip : Bool) (es ds : List PEnt) (e : PEnt),
    s.pc = pc → PutInput s i st m b eb other tip es ds e →
    let a := stateAddr i
    let c := stateAddr (2*i+st%2)
    ∃ t k, (k = 7 ∨ k = 13) ∧ Steps im s (36+k) (48+k) t ∧ t.pc = pc+200 ∧
      RegsPreserved [.x6,.x7,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x28,.x29] s t ∧
      t.getReg .x8 = BitVec.ofNat 64 i ∧ t.getReg .x9 = BitVec.ofNat 64 a ∧
      countAt t c = es.length+1 ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (c+24))) 1 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (c+24))) 1 ∧
      MemEqOutside [(c+24,c+32),(a+24,a+40),(eb,eb+24*(es.length+1)),(b,b+8*m)] s t ∧
      Saved t eb tip (es++[e]) ∧ Queues t b m (st%2) eb (es++[e]) (es.length+1) ∧
      Queues t b m (1-st%2) other ds ds.length ∧ countAt t a = countAt s a ∧
      Pending t a (st%2) es.length other (putPairs m st (es++[e]) ds)

def PutSJ (im : Image) (pc : Word) (n : Nat) (lk : Prop) : Prop :=
  ∀ (s : MachineState) (i st m b eb other : Nat) (tip : Bool) (es ds : List PEnt) (e : PEnt),
    s.pc = pc → (lk → s.getReg .x20 = pc+56) → PutInput s i st m b eb other tip es ds e →
    let a := stateAddr i
    let c := stateAddr (2*i+st%2)
    ∃ t k, (k = 7 ∨ k = 13) ∧ Steps im s (31+n+k) (43+n+k) t ∧ t.pc = pc+200 ∧
      RegsPreserved [.x6,.x7,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x28,.x29] s t ∧
      t.getReg .x8 = BitVec.ofNat 64 i ∧ t.getReg .x9 = BitVec.ofNat 64 a ∧
      countAt t c = es.length+1 ∧
      extractWord32 (t.getMem (BitVec.ofNat 64 (c+24))) 1 =
        extractWord32 (s.getMem (BitVec.ofNat 64 (c+24))) 1 ∧
      MemEqOutside [(c+24,c+32),(a+24,a+40),(eb,eb+24*(es.length+1)),(b,b+8*m)] s t ∧
      Saved t eb tip (es++[e]) ∧ Queues t b m (st%2) eb (es++[e]) (es.length+1) ∧
      Queues t b m (1-st%2) other ds ds.length ∧ countAt t a = countAt s a ∧
      Pending t a (st%2) es.length other (putPairs m st (es++[e]) ds)

theorem put_core (cc : CodeAt im pc countCode) {n : Nat} {lk : Prop}
    (sv : SaveS im (pc+36) (pc+56) n lk) (ca : CodeAt im (pc+56) ascendCode)
    (cf : CodeAt im (pc+72) readPublishCode) : PutSJ im pc n lk := by
  intro s i st m b eb other tip es ds e hp link h a c
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨il,ih⟩ := h.node
  obtain ⟨ea,el,be⟩ := h.slab
  obtain ⟨ba,bz⟩ := h.buckets
  obtain ⟨ol,bo⟩ := h.sib
  have sep := h.sep
  have ac : a+64 ≤ c := by unfold a c stateAddr; omega
  have cz : c+64 ≤ 0x60000 := by unfold c stateAddr; omega
  obtain ⟨u,ru,pu,gu,u8,u9,u17,u15,u16,cnt,sel,mu,ent,nx,z⟩ :=
    stage_run cc sv ca s hp link i (st%2) eb es.length ih (by omega) ea el (by omega) h.id h.base
      (record tip es.length e) h.low h.high h.top h.left h.right h.tags.1 h.tags.2 h.small
      h.reg h.cnt h.ptr
  have keep (d : Nat) (hd : d ≤ 48) :
      u.getMem (BitVec.ofNat 64 (a+d)) = s.getMem (BitVec.ofNat 64 (a+d)) := by
    apply mu
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  have row : RowAt u a m b :=
    ⟨h.row.align,h.row.bound,by rw [show u.getMem (BitVec.ofNat 64 a) = _ from keep 0 (by decide)]; exact h.row.modulus,
      by rw [keep 8 (by decide)]; exact h.row.buckets,
      by rw [keep 48 (by decide)]; exact h.row.radix⟩
  have same (q : Nat) (hq : (eb ≤ q ∧ q < eb+24*es.length) ∨
      (other ≤ q ∧ q < other+24*ds.length) ∨ (b ≤ q ∧ q < b+8*m)) :
      u.getMem (BitVec.ofNat 64 q) = s.getMem (BitVec.ofNat 64 q) := by
    apply mu
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  have old : Payload s u eb es.length := payload_of_mem fun q h1 h2 => same q (Or.inl ⟨h1,h2⟩)
  have own := h.own.stage (t := u) ba bz (by omega) (by omega) (fun q hq => same q (by tauto))
  have opp := h.opp.stage (t := u) ba bz (by omega) bo (fun q hq => same q (Or.inr hq))
  obtain ⟨t,k,hk,rt,pt,gt,mt,qo,qd,ct,data,wait⟩ :=
    finish_run cf u pu a m b eb other st h.mod.1 h.mod.2 ba bz ea el ol row u9 es ds e
      h.len h.dl be bo sep u17 u16 u15 h.small nx own opp h.valid
      ((gu _ (by decide)).trans h.low) ((gu _ (by decide)).trans h.high)
  have eq : t.getMem (BitVec.ofNat 64 (c+24)) = u.getMem (BitVec.ofNat 64 (c+24)) := by
    apply mt
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  refine ⟨t,k,hk,?_,by rw [pt,BitVec.add_assoc]; rfl,gu.trans gt (by decide) (by decide),
    (gt _ (by decide)).trans u8,(gt _ (by decide)).trans u9,?_,by rw [eq,sel],?_,?_,
    qo,qd,?_,wait⟩
  · rw [show 31+n+k = 9+n+4+(18+k) by omega, show 43+n+k = 9+n+4+(30+k) by omega]
    exact ru.trans rt
  · unfold countAt at cnt ⊢
    rw [eq,cnt]
  · intro q hq
    rw [mt,mu]
    all_goals
      simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hq ⊢
      omega
  · exact data.entries (by simp) (h.saved.extend old ent z)
  · rw [ct]
    unfold countAt
    rw [keep _ (by decide)]

theorem put_run (hc : CodeAt im pc putCode) : PutS im pc := by
  intro s i st m b eb other tip es ds e hp h
  have cc : CodeAt im pc countCode := by
    have h' := CodeAt.sub hc 0 9 (by decide)
    rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h'
  have sv : SaveS im (pc+36) (pc+56) 5 False := by
    have z := @save_spec5 im (pc+36) (CodeAt.sub hc 9 5 (by decide))
    rwa [BitVec.add_assoc] at z
  exact put_core cc sv (CodeAt.sub hc 14 4 (by decide)) (CodeAt.sub hc 18 32 (by decide))
    s i st m b eb other tip es ds e hp False.elim h

open ShrincsGolfCandidate.S2795.Machine.MemPreds

structure Plan where
  entry : Nat → Nat
  bucket : Nat → Nat
  capacity : Nat → Nat
  modulus : Nat → Nat

structure WalkPlan extends Plan where
  layer : Fin 4
  tree : Nat

instance : Coe WalkPlan Plan := ⟨WalkPlan.toPlan⟩

def Plan.top (d : Plan) : WalkPlan := ⟨d, 3, 0⟩
def WalkPlan.width (d : WalkPlan) := htN d.layer
def WalkPlan.limit (d : WalkPlan) := if d.layer.val = 3 then 0xdad2a0 else 0xb80000
def WalkPlan.rowEnd (d : WalkPlan) := if d.layer.val = 3 then 0x50000 else 0x60000

theorem WalkPlan.bounds (d : WalkPlan) :
    412 ≤ d.width ∧ d.width ≤ 992 ∧ d.limit ≤ 0xdad2a0 ∧
    0x40000 + 128*d.width ≤ d.rowEnd ∧ d.rowEnd ≤ 0x60000 := by
  obtain ⟨p,⟨l,hl⟩,tree⟩ := d
  change 412 ≤ htN l ∧ htN l ≤ 992 ∧ (if l = 3 then 0xdad2a0 else 0xb80000 : Nat) ≤ 0xdad2a0 ∧
    0x40000 + 128*htN l ≤ (if l = 3 then 0x50000 else 0x60000 : Nat) ∧
    (if l = 3 then 0x50000 else 0x60000 : Nat) ≤ 0x60000
  interval_cases l <;> decide

def WalkPlan.Valid (d : WalkPlan) : Prop :=
  (∀ i, 2 ≤ i → i < 2*d.width → d.entry i%8 = 0 ∧ 0x700000 ≤ d.entry i ∧
    0 < d.capacity i ∧ d.capacity i < 65535 ∧
    d.entry i + 24*d.capacity i ≤ (if i = (2*d.width-1) then d.bucket 1 else d.entry (i+1))) ∧
  (∀ i, 1 ≤ i → i < d.width → d.bucket i%8 = 0 ∧ 0 < d.modulus i ∧ d.modulus i ≤ 2^20 ∧
    d.bucket i + 8*d.modulus i ≤ (if i = (d.width-1) then d.limit else d.bucket (i+1)))

def Rows (d : WalkPlan) (s : MachineState) (ends : List (List Node)) :
    Tr → Nat → Nat → Nat → Prop
  | .tip n, i, k, x =>
    let lf := leafAtIdx d.layer k x
    d.width ≤ i ∧ i < 2*d.width ∧ d.capacity i = n ∧ lf < d.width ∧
    s.getMem (BitVec.ofNat 64 (stateAddr i+16)) = BitVec.ofNat 64 (256+d.layer.val*4096+lf*65536) ∧
    s.getMem (BitVec.ofNat 64 (stateAddr i+40)) = BitVec.ofNat 64 (0xd4000+72*lf) ∧
    (ends.getD lf []).length = 3 ∧ ∀ j < 3, NodeAt s (BitVec.ofNat 64 (0xd4000+72*lf+24*j))
      ((ends.getD lf []).getD j 0)
  | .join m n l r, i, k, x =>
    1 ≤ i ∧ i < d.width ∧ d.capacity i = n ∧ d.modulus i = m ∧
    RowAt s (stateAddr i) m (d.bucket i) ∧
    s.getMem (BitVec.ofNat 64 (stateAddr i+40)) = 0 ∧
    (i ≠ 1 → s.getMem (BitVec.ofNat 64 (stateAddr i+16)) =
      BitVec.ofNat 64 (512+d.layer.val*4096+x*65536+(k-1)*2^28)) ∧
    Rows d s ends l (2*i) (k-1) (2*x) ∧ Rows d s ends r (2*i+1) (k-1) (2*x+1)

def WalkPlan.Descriptors (d : WalkPlan) (s : MachineState) (ends : List (List Node)) : Prop :=
  Rows d s ends (htShape d.layer) 1 (htHeight d.layer) 0 ∧ ∀ i, 2 ≤ i → i < 2*d.width →
    (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i))) 0).toNat = d.capacity i ∧
    (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+8))) 0).toNat = d.entry i

abbrev Plan.Valid (d : Plan) := d.top.Valid
abbrev Descriptors (d : Plan) := d.top.Descriptors

def Cursor (d : Plan) (s : MachineState) (i st : Nat) (q : List (Nat × Nat)) : Prop :=
  Pending s (stateAddr i) ((st+1)%2) ((st-1)/2) (d.entry (2*i+st%2)) q

def Children (d : Plan) (s : MachineState) (i m : Nat) (l r : PSt) : Prop :=
  Queues s (d.bucket i) m 0 (d.entry (2*i)) l.es l.es.length ∧
  Queues s (d.bucket i) m 1 (d.entry (2*i+1)) r.es r.es.length

def TreeAt (d : Plan) (s : MachineState) : Tr → Nat → PSt → Prop
  | .tip _, i, .tip es => countAt s (stateAddr i) = es.length ∧ Saved s (d.entry i) true es
  | .join m _ tl tr, i, .join es l r st q =>
    countAt s (stateAddr i) = es.length ∧ Saved s (d.entry i) false es ∧
    Cursor d s i st q ∧ Children d s i m l r ∧
    TreeAt d s tl (2*i) l ∧ TreeAt d s tr (2*i+1) r
  | _, _, _ => False

structure WalkAt (image : Image) (put pop : Word) : Prop where
  counts : CodeAt image put putCode
  links : CodeAt image pop popCode

theorem WalkAt.put {put pop : Word} (h : WalkAt im put pop) : PutS im put :=
  put_run h.counts

def LazyTop (image : Image) (fill exhausted accepted : Word) : Prop :=
  ∀ (d : Plan) (ends : List (List Node)) (m n : Nat) (l r : Tr) (s : MachineState),
    htShape 3 = .join m n l r → d.Valid → Descriptors d s ends →
    s.pc = fill → s.getReg .x8 = 1 → s.getReg .x9 = BitVec.ofNat 64 (stateAddr 1) →
    s.getReg .x18 = 0x40000 → s.getReg .x22 = 0x1000 → s.getReg .x23 = 135 →
    s.getReg .x20 = fill+428 →
    s.getMem 0x1008 = 0 → s.getMem 0x1030 = 0 → s.getMem 0x1038 = 0 →
    TreeAt d s (.join m n l r) 1 (.join [] (PSt.init l) (PSt.init r) 0 []) →
    Amt image s (fillP m (nextP (htCtx 3 0 ends) l 8 0) (nextP (htCtx 3 0 ends) r 8 1)
      (l.cap+r.cap) ⟨PSt.init l,PSt.init r,0,[]⟩)
      (192*(l.hardAt+r.hardAt)+512) fun t y cost calls =>
        Descriptors d t ends ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getReg .x18 = 0x40000 ∧ t.getReg .x22 = 0x1000 ∧ t.getReg .x23 = 135 ∧
        MemEqOutside [(0x1000,0x1060),(0x40000,0x50000),(0x700000,0xdad2a0)] s t ∧
        TreeAt d t (.join m n l r) 1 (.join [] y.2.l y.2.r y.2.s y.2.q.tail) ∧
        y.2.l.es.length = (y.2.s+1)/2 ∧ y.2.r.es.length = y.2.s/2 ∧
        Even l y.2.l ∧ Even r y.2.r ∧ calls = tot y.2.l + tot y.2.r ∧ cost ≤ 192*calls+512 ∧
        match y.2.q with
        | [] => t.pc = exhausted
        | p::_ => t.pc = accepted ∧ t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧
            t.getReg .x25 = BitVec.ofNat 64 (p.2+1)

def WalkPlan.clearEnd (d : WalkPlan) := d.bucket (d.width-1) + 8*d.modulus (d.width-1)

theorem WalkPlan.clear_le {d : WalkPlan} (h : d.Valid) : d.clearEnd ≤ d.limit := by
  have bounds := d.bounds
  simpa [clearEnd] using (h.2 (d.width-1) (by omega) (by omega)).2.2.2

theorem WalkPlan.bucket_end {d : WalkPlan} (h : d.Valid) {i : Nat} (il : 1 ≤ i) (ih : i < d.width) :
    d.bucket 1 ≤ d.bucket i ∧ d.bucket i+8*d.modulus i ≤ d.clearEnd := by
  have bounds := d.bounds
  have step (j : Nat) (jl : 1 ≤ j) (jh : j < (d.width-1)) :
      d.bucket j+8*d.modulus j ≤ d.bucket (j+1) := by
    simpa [show j ≠ (d.width-1) by omega] using (h.2 j jl (by omega)).2.2.2
  have mono {x y : Nat} (hx : 1 ≤ x) (le : x ≤ y) (hy : y ≤ (d.width-1)) : d.bucket x ≤ d.bucket y := by
    induction y, le using Nat.le_induction with
    | base => exact le_rfl
    | succ y le ih => exact le_trans (ih (by omega)) (le_trans (Nat.le_add_right ..)
        (step y (by omega) (by omega)))
  refine ⟨mono le_rfl il (by omega),?_⟩
  unfold clearEnd
  by_cases e : i = d.width-1
  · rw [e]
  exact le_trans (step i il (by omega))
    (le_trans (mono (by omega) (by omega) le_rfl) (Nat.le_add_right ..))

theorem WalkPlan.bucket_room {d : WalkPlan} (h : d.Valid) {i : Nat} (il : 1 ≤ i) (ih : i < d.width) :
    d.bucket 1 ≤ d.bucket i ∧ d.bucket i+8*d.modulus i ≤ d.limit :=
  let b := WalkPlan.bucket_end h il ih
  ⟨b.1,le_trans b.2 (WalkPlan.clear_le h)⟩

theorem WalkPlan.init_tree {d : WalkPlan} {s : MachineState} {ends : List (List Node)}
    (h : d.Valid)
    (zero : ∀ i, 1 ≤ i → i < 2*d.width → s.getMem (BitVec.ofNat 64 (stateAddr i+24)) = 0 ∧
      s.getMem (BitVec.ofNat 64 (stateAddr i+32)) = 0)
    (clear : ∀ j < (d.clearEnd - d.bucket 1)/8,
      s.getMem (BitVec.ofNat 64 (d.bucket 1+8*j)) = 0)
    {t : Tr} {i k x : Nat} (rows : Rows d s ends t i k x) : TreeAt d s t i (PSt.init t) := by
  have bounds := d.bounds
  have empty (eb : Nat) (tip : Bool) : Saved s eb tip [] := by
    simp [Saved,Entries,EntsAt]
  induction t generalizing i k x with
  | tip n =>
    obtain ⟨il,ih,_⟩ := rows
    exact ⟨by rw [countAt,(zero i (by omega) ih).1]; rfl,empty _ _⟩
  | join m n l r hl hr =>
    obtain ⟨il,ih,_,hm,_,_,_,rl,rr⟩ := rows
    obtain ⟨z,w⟩ := zero i il (by omega)
    have ba := (h.2 i il ih).1
    have a1 := (h.2 1 le_rfl (by omega)).1
    have upper := WalkPlan.clear_le h
    obtain ⟨le,hi⟩ := WalkPlan.bucket_end h il ih
    rw [hm] at hi
    have mem : MEMORY_BYTES = 2^24 := rfl
    have q (side eb : Nat) (hs : side < 2) : Queues s (d.bucket i) m side eb [] 0 :=
      clear_queues le (by omega) a1 ba (by omega) clear side eb hs []
    refine ⟨by rw [countAt,z]; rfl,empty _ _,?_,?_,hl rl,hr rr⟩
    · exact ⟨by rw [z]; rfl,[],by rw [w]; rfl,True.intro,rfl⟩
    · unfold Children
      rw [Z.init_es,Z.init_es]
      exact ⟨q 0 _ (by decide),q 1 _ (by decide)⟩

theorem WalkPlan.entry_room {d : WalkPlan} (h : d.Valid) {i : Nat} (il : 2 ≤ i) (ih : i < 2*d.width) :
    d.entry i+24*d.capacity i ≤ d.bucket 1 := by
  have bounds := d.bounds
  have step (j : Nat) (jl : 2 ≤ j) (jh : j < (2*d.width-1)) :
      d.entry j + 24*d.capacity j ≤ d.entry (j+1) := by
    simpa [show j ≠ (2*d.width-1) by omega] using (h.1 j jl (by omega)).2.2.2.2
  have last : d.entry (2*d.width-1) + 24*d.capacity (2*d.width-1) ≤ d.bucket 1 := by
    simpa using (h.1 (2*d.width-1) (by omega) (by omega)).2.2.2.2
  by_cases eq : i = (2*d.width-1)
  · exact eq.symm ▸ last
  have mono {x y : Nat} (hx : 2 ≤ x) (le : x ≤ y) (hy : y ≤ (2*d.width-1)) : d.entry x ≤ d.entry y := by
    induction y, le using Nat.le_induction with
    | base => exact le_rfl
    | succ y le ih => exact le_trans (ih (by omega)) (le_trans (Nat.le_add_right ..)
        (step y (by omega) (by omega)))
  have a := step i il (by omega)
  have f := mono (x := i+1) (y := (2*d.width-1)) (by omega) (by omega) le_rfl
  omega

theorem pending_cursor {s : MachineState} {d : Plan} {i st : Nat} {q : List (Nat × Nat)}
    (h : Pending s (stateAddr i) (st%2) (st/2) (d.entry (2*i+(1-st%2))) q) :
    Cursor d s i (st+1) q := by
  unfold Cursor
  rwa [show (st+1+1)%2 = st%2 by omega,show (st+1-1)/2 = st/2 by omega,
    show (st+1)%2 = 1-st%2 by omega]

theorem pop_links {pop : Word} (links : CodeAt im pop popMarkedCode)
    {d : WalkPlan} (h : d.Valid) {i st : Nat} (il : 1 ≤ i) (ih : i < d.width)
    (s : MachineState) (hp : s.pc = pop) (base : s.getReg .x9 = BitVec.ofNat 64 (stateAddr i))
    {p : Nat × Nat} {q : List (Nat × Nat)} (cur : Cursor d s i st (p::q))
    {tip : Bool} {ds : List PEnt} :
    let child := 2*i+st%2
    let idx := if st%2 = 1 then p.2 else p.1
    Saved s (d.entry child) tip ds → ds.length ≤ d.capacity child → idx < ds.length →
    s.getReg .x29 = BitVec.ofNat 64 (d.entry child+24*idx) →
    ∃ t, Steps im s 2 2 t ∧ t.pc = pop+8 ∧ RegsPreserved [.x29] s t ∧
      MemEqOutside [(stateAddr i+32,stateAddr i+40)] s t ∧ Cursor d t i st q := by
  have bounds := d.bounds
  intro child idx saved le lt ptr
  have hm : MEMORY_BYTES = 2^24 := rfl
  have cl : 2 ≤ child := by unfold child; omega
  have ch : child < 2*d.width := by unfold child; omega
  have a := h.1 child cl ch
  have b := WalkPlan.entry_room h cl ch
  have z := (WalkPlan.bucket_room h il ih).2
  have y := (WalkPlan.bucket_room h il ih).1
  exact pop_marked_run links s hp (stateAddr i) (d.entry child) ((st+1)%2) ((st-1)/2) (by unfold stateAddr; omega) (by unfold stateAddr; omega)
    a.1 a.2.1 (ds.mapIdx (record tip)) (by rw [List.length_mapIdx]; omega) p q cur base
    idx (by unfold idx; split <;> split <;> first | rfl | omega) (by rw [List.length_mapIdx]; exact lt) ptr

theorem WalkPlan.put_input {d : WalkPlan} (h : d.Valid)
    {i st : Nat} (il : 1 ≤ i) (ih : i < d.width) {s : MachineState}
    {ends : List (List Node)} (hd : WalkPlan.Descriptors d s ends)
    (row : RowAt s (stateAddr i) (d.modulus i) (d.bucket i))
    {tip : Bool} {es ds : List PEnt} {e : PEnt}
    (len : es.length = st/2) (dl : ds.length = (st+1)/2)
    (base : s.getReg .x18 = 0x40000)
    (valid : InMerkle e.v) (top : nodeHiBit e.v = 0)
    (low : s.getReg .x13 = nodeLo0 e.v) (high : s.getReg .x14 = nodeLo1 e.v)
    (left : s.getReg .x24 = BitVec.ofNat 64 (record tip es.length e).li)
    (right : s.getReg .x25 = BitVec.ofNat 64 (record tip es.length e).ri)
    (tags : (record tip es.length e).li < 65536 ∧ (record tip es.length e).ri < 65536) :
    let j := 2*i+st%2
    let k := 2*i+(1-st%2)
    es.length < d.capacity j → ds.length ≤ d.capacity k →
    s.getReg .x8 = BitVec.ofNat 64 j → s.getReg .x9 = BitVec.ofNat 64 (stateAddr j) →
    countAt s (stateAddr j) = es.length → Saved s (d.entry j) tip es →
    Queues s (d.bucket i) (d.modulus i) (st%2) (d.entry j) es es.length →
    Queues s (d.bucket i) (d.modulus i) (1-st%2) (d.entry k) ds ds.length →
    PutInput s i st (d.modulus i) (d.bucket i) (d.entry j) (d.entry k) tip es ds e := by
  have bounds := d.bounds
  intro j k je kd id reg cnt save own opp
  have hm : MEMORY_BYTES = 2^24 := rfl
  have jl : 2 ≤ j := by unfold j; omega
  have jh : j < 2*d.width := by unfold j; omega
  have kl : 2 ≤ k := by unfold k; omega
  have kh : k < 2*d.width := by unfold k; omega
  obtain ⟨ba,ml,mh,_⟩ := h.2 i il ih
  obtain ⟨ja,lo,_,cap,_⟩ := h.1 j jl jh
  obtain ⟨b,z⟩ := WalkPlan.bucket_room h il ih
  have y := WalkPlan.entry_room h jl jh
  have x := WalkPlan.entry_room h kl kh
  refine ⟨⟨il,by omega⟩,⟨ml,mh⟩,⟨ba,by omega⟩,⟨ja,lo,by omega⟩,
    ⟨(h.1 k kl kh).2.1,by omega⟩,?_,len,dl,by omega,row,id,reg,base,cnt,
    (hd.2 j jl jh).2,save,own,opp,Or.inl valid,top,low,high,left,right,tags⟩
  have adj : j+1 = k ∨ k+1 = j := by unfold j k; omega
  rcases adj with a|a
  · have step := (h.1 j jl jh).2.2.2.2
    rw [if_neg (by omega),a] at step
    exact Or.inl (by omega)
  · have step := (h.1 k kl kh).2.2.2.2
    rw [if_neg (by omega),a] at step
    exact Or.inr (by omega)

open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

def lookCode : List (BitVec 32) := [
  0x0204e303#32, 0x08031e63#32]

def downCode : List (BitVec 32) := [
  0x01c4e303#32, 0x00141413#32, 0x00640433#32, 0x00641493#32, 0x012484b3#32]

def gateCode : List (BitVec 32) := [
  0x0184e303#32, 0x0004e383#32, 0x20737e63#32]

def kindCode : List (BitVec 32) := [
  0x0284b383#32, 0xfc038ae3#32]

def leafCode : List (BitVec 32) := [
  0x0104be03#32, 0x02131e93#32, 0x01de6e33#32, 0x00130c13#32, 0x00000c93#32,
  0x0003be83#32, 0x0083bf03#32, 0x01db3823#32, 0x01eb3c23#32, 0x0103be83#32,
  0x028e9e93#32, 0x01de6e33#32, 0x0183be83#32, 0x0203bf03#32, 0x03db3023#32,
  0x03eb3423#32, 0x0283be83#32, 0x029e9e93#32, 0x01de6e33#32, 0x0303be83#32,
  0x0383bf03#32, 0x03db3823#32, 0x03eb3c23#32, 0x0403be83#32, 0x02ae9e93#32,
  0x01de6e33#32, 0x01cb3023#32, 0x0a40006f#32]

def selectCode : List (BitVec 32) := [
  0x00741393#32, 0x012383b3#32, 0x01c4ee03#32, 0x000e0863#32]

def leftCode : List (BitVec 32) := [
  0x0183ec03#32, 0x00030c93#32, 0x00c0006f#32]

def rightCode : List (BitVec 32) := [
  0x00030c13#32, 0x0583ec83#32]

def ptrCode : List (BitVec 32) := [
  0x0083ee83#32, 0x0483ef03#32, 0x001c1f93#32, 0x018f8fb3#32, 0x003f9f93#32,
  0x01fe86b3#32, 0xfe868693#32, 0x001c9f93#32, 0x019f8fb3#32, 0x003f9f93#32,
  0x01ff0733#32, 0xfe870713#32, 0x00068e93#32, 0x000e0463#32]

def flipCode : List (BitVec 32) := [
  0x00070e93#32]

def packetCode : List (BitVec 32) := [
  0x0104be83#32, 0x01db3023#32, 0x0006b303#32, 0x0086b383#32, 0x00073e03#32,
  0x00873e83#32, 0x006b3823#32, 0x007b3c23#32, 0x03cb3023#32, 0x03db3423#32,
  0x020b3823#32, 0x020b3c23#32, 0x00100313#32, 0x10640663#32]

def askCode : List (BitVec 32) := [
  0x000b0513#32, 0x04000593#32, 0x040b0613#32, 0x00000293#32]

def ecallCode : List (BitVec 32) := [
  0x00000073#32]

def reduceCode : List (BitVec 32) := [
  0x00063683#32, 0x00863703#32, 0x01063303#32, 0x03737333#32, 0x00871713#32,
  0x00875713#32, 0x03831313#32, 0x00e36733#32]

def loopCode : List (BitVec 32) := [
  0xdc5ff06f#32]

def walkCode := lookCode ++ downCode ++ gateCode ++ kindCode ++ leafCode ++
  selectCode ++ leftCode ++ rightCode ++ ptrCode ++ flipCode ++ popMarkedCode ++
  packetCode ++ askCode ++ ecallCode ++ reduceCode ++ countCode ++ saveHeadCode

theorem walk_length : walkCode.length = 105 := rfl

def walkEntryCode : List (BitVec 32) := [0xe59ffa6f#32]

def walkTailCode := walkEntryCode ++ ascendCode ++ readPublishCode ++ loopCode

def walkWords (j : BitVec 32) := walkCode ++ [j] ++ walkTailCode

theorem walk_words_length (j : BitVec 32) : (walkWords j).length = 144 := rfl

structure WalkTail (im : Image) (pc S : Word) : Prop where
  tail : CodeAt im (pc+424) walkTailCode
  stub : CodeAt im S walkStubCode
  jump : ∀ s : MachineState, s.pc = pc+420 → Steps im s 1 1 (s.setPC S)

theorem pop_at (hc : CodeAt im pc walkCode) : CodeAt im (pc+256) popMarkedCode := CodeAt.sub hc 64 2 (by decide)

def walkPreCode : List (BitVec 32) := [0x020b3c23#32]

structure WalkEntry (im : Image) (pc S P : Word) : Prop extends WalkTail im pc S where
  pre : CodeAt im P walkPreCode
  toE : ∀ s : MachineState, s.pc = P+4 → Steps im s 1 1 (s.setPC (pc+424))

shrincs_block walkPreBlock := symRun { noAlias := true } walkPreCode 0x1000#64 1

theorem entry_step {S : Word} (ht : WalkTail im pc S) (s : MachineState) (hp : s.pc = pc+424) :
    Steps im s 1 1 ((s.setReg .x20 (pc+428)).setPC pc) := by
  have c : CodeAt im (pc+424) walkEntryCode := by
    have z := CodeAt.sub ht.tail 0 1 (by decide)
    rwa [show pc+424+BitVec.ofNat 64 (4*0) = pc+424 from BitVec.add_zero _] at z
  have hf := (CodeAt.fetch_at c 0 0xe59ffa6f#32 rfl s (by simpa using hp)).trans
    (show decodeInstruction 0xe59ffa6f#32 = some (.base (.JAL .x20 2096728#21)) from rfl)
  have e1 : s.pc + 4#64 = pc+428 := by rw [hp, BitVec.add_assoc]; rfl
  have e2 : s.pc + signExtend21 2096728#21 = pc := by
    rw [hp, BitVec.add_assoc]
    rw [show (424 : Word) + signExtend21 2096728#21 = 0#64 by decide, BitVec.add_zero]
  have hs : ordinaryStep s (.base (.JAL .x20 2096728#21)) =
      some ((s.setReg .x20 (pc+428)).setPC pc) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
    rw [e1, e2]; rfl
  exact Steps.step hf hs (Steps.refl _)

theorem walk_enter {S P : Word} (he : WalkEntry im pc S P) (s : MachineState) (hp : s.pc = P)
    (x22 : s.getReg .x22 = 0x1000) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = pc ∧ t.getReg .x20 = pc+428 ∧
      RegsPreserved [.x20] s t ∧ t.getMem 0x1038 = 0 ∧ MemEqOutside [(0x1038,0x1040)] s t := by
  have r1 := symRun_reloc walkPreBlock rfl he.pre s hp (by
    simp only [Result.obligs,walkPreBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x22]
    decide)
  let u := walkPreBlock.res.st.toState s (walkPreBlock.res.pc.eval s + (P - 4096#64))
  have pu : u.pc = P+4 := bv_reloc_pc0 P 4
  have r2 := he.toE u pu
  have r3 := entry_step he.toWalkTail (u.setPC (pc+424)) rfl
  have mu (q : Word) : u.getMem q = if q = 0x1038 then 0 else s.getMem q := by
    simp only [u,SymState.toState_getMem,walkPreBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,x22]
    rfl
  refine ⟨_,(r1.trans r2).trans r3,rfl,?_,?_,?_,?_⟩
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
  · intro r hr
    have g : RegsPreserved [] s u := SymState.regsPreserved rfl s _
    have ne : r ≠ .x20 := fun e => hr (by simp [e])
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm ne)]
    exact g r (by simp)
  · change u.getMem 0x1038 = 0
    rw [mu, if_pos rfl]
  · intro q hq
    change u.getMem q = s.getMem q
    rw [mu, if_neg]
    rintro rfl
    have := hq _ (List.mem_cons_self ..)
    simp at this

shrincs_block lookBlock := symRun {} lookCode 0x1000#64 2
shrincs_block downBlock := symRun {} downCode 0x1000#64 5
shrincs_block gateBlock := symRun {} gateCode 0x1000#64 3
shrincs_block kindBlock := symRun {} kindCode 0x1000#64 2
shrincs_block loopBlock := symRun {} loopCode 0x1000#64 1

structure Here (s : MachineState) (i : Nat) : Prop where
  id : s.getReg .x8 = BitVec.ofNat 64 i
  row : s.getReg .x9 = BitVec.ofNat 64 (stateAddr i)
  base : s.getReg .x18 = 0x40000

def headAt (s : MachineState) (i : Nat) :=
  (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+32))) 0).toNat

theorem Cursor.head {s : MachineState} {d : Plan} {i st : Nat} {q : List (Nat × Nat)}
    (h : Cursor d s i st q) :
    (headAt s i = 0 ↔ q = []) ∧
    ∀ p ps, q = p::ps → (if st%2 = 1 then p.2 else p.1) + 1 = headAt s i ∧
      (if st%2 = 1 then p.1 else p.2) = (st-1)/2 := by
  obtain ⟨_,xs,hx,_,rfl⟩ := h
  unfold headAt
  rw [hx]
  cases xs with
  | nil => simp [hd1,partners]
  | cons j xs =>
    simp only [hd1,partners,List.map_cons]
    rcases Nat.mod_two_eq_zero_or_one st with e|e <;>
      simp [e, show (st+1)%2 = 1-st%2 by omega]

theorem loop_run {S : Word} (ht : WalkTail im pc S) (s : MachineState) (hp : s.pc = pc+572) :
    ∃ t, Steps im s 1 1 t ∧ t.pc = pc ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c : CodeAt im (pc+572) loopCode := by
    have z := CodeAt.sub ht.tail 37 1 (by decide)
    rwa [BitVec.add_assoc] at z
  refine ⟨_,symRun_reloc loopBlock rfl c s hp trivial,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  change 3524#64 + (pc + 572 - 4096#64) = pc
  exact (bv_reloc_off pc 572 3524 0 rfl).trans (BitVec.add_zero _)

structure QueueCore (im : Image) (pc : Word) : Prop where
  look : CodeAt im pc lookCode
  down : CodeAt im (pc+8) downCode
  gate : CodeAt im (pc+28) gateCode
  select : CodeAt im (pc+160) selectCode
  left : CodeAt im (pc+176) leftCode
  right : CodeAt im (pc+188) rightCode
  ptr : CodeAt im (pc+196) ptrCode
  flip : CodeAt im (pc+252) flipCode

structure QueueBlocks (im : Image) (pc : Word) : Prop where
  look : CodeAt im pc lookCode
  down : CodeAt im (pc+8) downCode
  gate : CodeAt im (pc+28) gateCode
  select : CodeAt im (pc+160) selectCode
  left : CodeAt im (pc+176) leftCode
  right : CodeAt im (pc+188) rightCode
  ptr : CodeAt im (pc+196) ptrCode
  flip : CodeAt im (pc+252) flipCode
  pop : CodeAt im (pc+256) popCode

theorem QueueBlocks.core (h : QueueBlocks im pc) : QueueCore im pc :=
  ⟨h.look,h.down,h.gate,h.select,h.left,h.right,h.ptr,h.flip⟩

theorem walk_queue (hc : CodeAt im pc walkCode) : QueueCore im pc := by
  refine ⟨?_, CodeAt.sub hc 2 5 (by decide), CodeAt.sub hc 7 3 (by decide),
    CodeAt.sub hc 40 4 (by decide), CodeAt.sub hc 44 3 (by decide),
    CodeAt.sub hc 47 2 (by decide), CodeAt.sub hc 49 14 (by decide),
    CodeAt.sub hc 63 1 (by decide)⟩
  have z := CodeAt.sub hc 0 2 (by decide)
  rwa [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at z

theorem look_core (hc : QueueCore im pc) (s : MachineState) (hp : s.pc = pc)
    {d : Plan} {i st : Nat} {q : List (Nat × Nat)}
    (hi : i < 1024) (node : Here s i) (cur : Cursor d s i st q) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if q = [] then pc+8 else pc+160) ∧
      (t.getReg .x6).toNat = headAt s i ∧ RegsPreserved [.x6] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have c := hc.look
  have step := symRun_reloc lookBlock rfl c s hp (by
    simp only [Result.obligs,lookBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 32#64)) 0).zeroExtend 64
  have val : v.toNat = headAt s i := by
    unfold v headAt
    rw [node.row,bv_ofNat_add (stateAddr i) 32]
    simp; omega
  refine ⟨_,step,?_,val,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if v != 0#64 then 4256#64 else 4104#64) + (pc - 4096#64) = _
  have eq : v = 0#64 ↔ q = [] := by rw [← BitVec.toNat_inj,val]; exact cur.head.1
  by_cases z : v = 0#64
  · simpa [z,eq.mp z] using bv_reloc_pc0 pc 8
  · simpa [z,mt eq.mpr z] using bv_reloc_pc0 pc 160

theorem look_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc)
    {d : Plan} {i st : Nat} {q : List (Nat × Nat)}
    (hi : i < 1024) (node : Here s i) (cur : Cursor d s i st q) :
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if q = [] then pc+8 else pc+160) ∧
      (t.getReg .x6).toNat = headAt s i ∧ RegsPreserved [.x6] s t ∧
      ∀ a, t.getMem a = s.getMem a :=
  look_core (walk_queue hc) s hp hi node cur

theorem down_core (hc : QueueCore im pc) (s : MachineState) (hp : s.pc = pc+8)
    {i st : Nat} (hi : i < 1024) (node : Here s i)
    (sel : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1).toNat = st%2) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+28 ∧ Here t (2*i+st%2) ∧
      RegsPreserved [.x6,.x8,.x9] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c := hc.down
  have step := symRun_reloc downBlock rfl c s hp (by
    simp only [Result.obligs,downBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 1).zeroExtend 64
  have val : v.toNat = st%2 := by
    unfold v
    rw [node.row,bv_ofNat_add (stateAddr i) 24,← sel]
    simp; omega
  have id : (s.getReg .x8 <<< 1) + v = BitVec.ofNat 64 (2*i+st%2) := by
    apply BitVec.eq_of_toNat_eq
    simp only [node.id,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,val,Nat.shiftLeft_eq]
    omega
  refine ⟨_,step,bv_reloc_off pc 8 4116 28 rfl,⟨id,?_,node.base⟩,
    SymState.regsPreserved rfl s _,fun _ => rfl⟩
  change (((s.getReg .x8 <<< 1) + v) <<< 6) + s.getReg .x18 = _
  rw [id,node.base]
  apply BitVec.eq_of_toNat_eq
  simp [stateAddr,Nat.shiftLeft_eq]; omega

theorem down_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc+8)
    {i st : Nat} (hi : i < 1024) (node : Here s i)
    (sel : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1).toNat = st%2) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = pc+28 ∧ Here t (2*i+st%2) ∧
      RegsPreserved [.x6,.x8,.x9] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  down_core (walk_queue hc) s hp hi node sel

theorem gate_core (hc : QueueCore im pc) (s : MachineState) (hp : s.pc = pc+28)
    {i n cap : Nat} (hi : i < 2048) (node : Here s i)
    (cnt : countAt s (stateAddr i) = n)
    (limit : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i))) 0).toNat = cap) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if n < cap then pc+40 else pc+576) ∧
      t.getReg .x6 = BitVec.ofNat 64 n ∧ RegsPreserved [.x6,.x7] s t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have c := hc.gate
  have step := symRun_reloc gateBlock rfl c s hp (by
    simp only [Result.obligs,gateBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 0).zeroExtend 64
  let w := (extractWord32 (s.getMem (s.getReg .x9)) 0).zeroExtend 64
  have vn : v.toNat = n := by
    unfold v
    rw [node.row,bv_ofNat_add (stateAddr i) 24,← cnt,countAt]
    simp; omega
  have wc : w.toNat = cap := by
    unfold w
    rw [node.row,← limit]
    simp; omega
  refine ⟨_,step,?_,show v = _ by rw [← vn]; simp,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if !v.ult w then 4644#64 else 4108#64) + (pc + 28 - 4096#64) = _
  simp only [show (!v.ult w) = true ↔ ¬ n < cap by simp [BitVec.ult,vn,wc]]
  by_cases e : n < cap
  · simpa only [e,not_true_eq_false,ite_true,ite_false] using bv_reloc_off pc 28 4108#64 40 rfl
  · simpa only [e,not_false_eq_true,ite_true,ite_false] using bv_reloc_off pc 28 4644#64 576 rfl

theorem gate_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc+28)
    {i n cap : Nat} (hi : i < 2048) (node : Here s i)
    (cnt : countAt s (stateAddr i) = n)
    (limit : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i))) 0).toNat = cap) :
    ∃ t, Steps im s 3 3 t ∧ t.pc = (if n < cap then pc+40 else pc+576) ∧
      t.getReg .x6 = BitVec.ofNat 64 n ∧ RegsPreserved [.x6,.x7] s t ∧
      ∀ a, t.getMem a = s.getMem a :=
  gate_core (walk_queue hc) s hp hi node cnt limit

theorem kind_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc+40)
    {i : Nat} (hi : i < 2048) (node : Here s i) :
    let ptr := s.getMem (BitVec.ofNat 64 (stateAddr i+40))
    ∃ t, Steps im s 2 2 t ∧ t.pc = (if ptr = 0 then pc else pc+48) ∧
      t.getReg .x7 = ptr ∧ RegsPreserved [.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro ptr
  have c : CodeAt im (pc+40) kindCode := CodeAt.sub hc 10 2 (by decide)
  have step := symRun_reloc kindBlock rfl c s hp (by
    simp only [Result.obligs,kindBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  have val : s.getMem (s.getReg .x9 + 40#64) = ptr := by
    rw [node.row,bv_ofNat_add (stateAddr i) 40]
  refine ⟨_,step,?_,val,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  rw [SymState.toState_pc]
  change (if s.getMem (s.getReg .x9 + 40#64) == 0#64 then 4056#64 else 4104#64) +
    (pc + 40 - 4096#64) = _
  by_cases z : ptr = 0#64
  · simpa [val,z] using (bv_reloc_off pc 40 4056 0 rfl).trans (BitVec.add_zero _)
  · simpa [val,z] using bv_reloc_off pc 40 4104 48 rfl

theorem Here.keep {s t : MachineState} {i : Nat} {rs : List Reg}
    (h : Here s i) (g : RegsPreserved rs s t)
    (e : Reg.x8 ∉ rs ∧ Reg.x9 ∉ rs ∧ Reg.x18 ∉ rs) : Here t i :=
  ⟨(g _ e.1).trans h.id,(g _ e.2.1).trans h.row,(g _ e.2.2).trans h.base⟩

theorem dispatch_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc)
    {d : WalkPlan} {ends : List (List Node)} (hd : WalkPlan.Descriptors d s ends)
    {i st : Nat} {q : List (Nat × Nat)}
    (lo : 1 ≤ i) (hi : i < d.width) (node : Here s i) (cur : Cursor d s i st q) :
    let j := 2*i+st%2
    let n := countAt s (stateAddr j)
    let ptr := s.getMem (BitVec.ofNat 64 (stateAddr j+40))
    ∃ t, Steps im s (if q ≠ [] then 2 else if n < d.capacity j then 12 else 10)
      (if q ≠ [] then 2 else if n < d.capacity j then 12 else 10) t ∧
      RegsPreserved [.x6,.x7,.x8,.x9] s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      if q ≠ [] then t.pc = pc+160 ∧ Here t i ∧ (t.getReg .x6).toNat = headAt s i
      else Here t j ∧ (if n < d.capacity j then
        t.pc = (if ptr = 0 then pc else pc+48) ∧ t.getReg .x6 = BitVec.ofNat 64 n ∧
        t.getReg .x7 = ptr else t.pc = pc+576) := by
  have bounds := d.bounds
  intro j n ptr
  obtain ⟨u,ru,pu,hu,gu,mu⟩ := look_run hc s hp (by omega) node cur
  by_cases e : q = []
  · simp only [e,ne_eq,not_true_eq_false,ite_false,ite_true] at pu ⊢
    have jh : j < 2*d.width := by unfold j; omega
    obtain ⟨v,rv,pv,hv,gv,mv⟩ := down_run hc u pu (st := st) (by omega) (node.keep gu (by decide)) (by
      rw [mu,cur.1]; omega)
    have mem (a : Word) : v.getMem a = s.getMem a := (mv a).trans (mu a)
    obtain ⟨w,rw',pw,cw,gw,mw⟩ := gate_run hc v pv (n := n) (cap := d.capacity j) (by omega) hv
      (by unfold n countAt; rw [mem]) (by rw [mem]; exact (hd.2 j (by unfold j; omega) jh).1)
    have reg : RegsPreserved [.x6,.x7,.x8,.x9] s w :=
      (gu.trans gv (by decide) (by decide) : RegsPreserved [.x6,.x8,.x9] s v).trans gw
        (by decide) (by decide)
    have hw := hv.keep gw (by decide)
    by_cases ok : n < d.capacity j
    · rw [if_pos ok] at pw
      obtain ⟨t,rt,pt,ct,gt,mt⟩ := kind_run hc w pw (by omega) hw
      rw [mw,mem] at pt ct
      simp only [if_pos ok]
      exact ⟨t,((ru.trans rv).trans rw').trans rt,reg.trans gt (by decide) (by decide),
        fun a => (mt a).trans ((mw a).trans (mem a)),hw.keep gt (by decide),pt,
        (gt _ (by decide)).trans cw,ct⟩
    · simp only [if_neg ok] at pw ⊢
      exact ⟨w,(ru.trans rv).trans rw',reg,fun a => (mw a).trans (mem a),hw,pw⟩
  · rw [if_neg e] at pu
    simp only [if_pos e]
    exact ⟨u,ru,gu.mono (by decide),mu,pu,node.keep gu (by decide),hu⟩

shrincs_block selectBlock := symRun {} selectCode 0x1000#64 4
shrincs_block leftBlock := symRun {} leftCode 0x1000#64 3
shrincs_block rightBlock := symRun {} rightCode 0x1000#64 2

theorem select_core (hc : QueueCore im pc) (s : MachineState) (hp : s.pc = pc+160)
    {i st : Nat} (hi : i < 1024) (node : Here s i)
    (sel : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1).toNat = st%2) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if st%2 = 0 then pc+188 else pc+176) ∧
      t.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i)) ∧ (t.getReg .x28).toNat = st%2 ∧
      RegsPreserved [.x7,.x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have c := hc.select
  have step := symRun_reloc selectBlock rfl c s hp (by
    simp only [Result.obligs,selectBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let v := (extractWord32 (s.getMem (s.getReg .x9 + 24#64)) 1).zeroExtend 64
  have val : v.toNat = st%2 := by
    unfold v
    rw [node.row,bv_ofNat_add (stateAddr i) 24,← sel]
    simp; omega
  refine ⟨_,step,?_,?_,val,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · rw [SymState.toState_pc]
    change (if v == 0#64 then 4124#64 else 4112#64) + (pc + 160 - 4096#64) = _
    have eq : v = 0#64 ↔ st%2 = 0 := by rw [← BitVec.toNat_inj,val]; rfl
    by_cases z : v = 0#64
    · simpa [z,eq.mp z] using bv_reloc_off pc 160 4124 188 rfl
    · simpa [z,mt eq.mpr z] using bv_reloc_off pc 160 4112 176 rfl
  · change (s.getReg .x8 <<< 7) + s.getReg .x18 = _
    rw [node.id,node.base]
    apply BitVec.eq_of_toNat_eq
    simp [stateAddr,Nat.shiftLeft_eq]; omega

theorem select_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc+160)
    {i st : Nat} (hi : i < 1024) (node : Here s i)
    (sel : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1).toNat = st%2) :
    ∃ t, Steps im s 4 4 t ∧ t.pc = (if st%2 = 0 then pc+188 else pc+176) ∧
      t.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i)) ∧ (t.getReg .x28).toNat = st%2 ∧
      RegsPreserved [.x7,.x28] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  select_core (walk_queue hc) s hp hi node sel

theorem refs_core (hc : QueueCore im pc) (s : MachineState) (hp : s.pc = pc+160)
    {d : Plan} {i st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (hi : i < 1024) (node : Here s i) (cur : Cursor d s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (cl : countAt s (stateAddr (2*i)) = (st+1)/2)
    (cr : countAt s (stateAddr (2*i+1)) = st/2)
    (lt : p.1 < (st+1)/2 ∧ p.2 < st/2) :
    ∃ t k, (k = 6 ∨ k = 7) ∧ Steps im s k k t ∧ t.pc = pc+196 ∧
      t.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i)) ∧ (t.getReg .x28).toNat = st%2 ∧
      t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ t.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
      RegsPreserved [.x7,.x28,.x24,.x25] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨u,ru,pu,base,v,gu,mu⟩ := select_core hc s hp (st := st) hi node (by rw [cur.1]; omega)
  obtain ⟨opp,own⟩ := cur.head.2 _ _ rfl
  have num : u.getReg .x6 = BitVec.ofNat 64 (headAt s i) := by
    rw [gu _ (by decide),← head]; simp
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [if_pos e] at pu
    simp only [e, Nat.zero_ne_one,ite_false] at opp own
    have c := hc.right
    have step := symRun_reloc rightBlock rfl c u pu (by
      simp only [Result.obligs,rightBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,
        stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
        BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)
    have g := SymState.regsPreserved (st := rightBlock.res.st) (clob := [.x24,.x25]) rfl u
      (rightBlock.res.pc.eval u + (pc + 188 - 4096#64))
    refine ⟨_,6,Or.inl rfl,ru.trans step,bv_reloc_off pc 188 4104 196 rfl,base,v,
      by rw [opp]; exact num,?_,gu.trans g (by decide) (by decide),mu⟩
    change (extractWord32 (u.getMem (u.getReg .x7 + 88#64)) 0).zeroExtend 64 = _
    rw [base,mu,bv_ofNat_add (stateAddr (2*i)) 88,
      show stateAddr (2*i)+88 = stateAddr (2*i+1)+24 by unfold stateAddr; omega,
      show p.2+1 = st/2 by omega,← cr,countAt]
    apply BitVec.eq_of_toNat_eq
    simp
  · rw [if_neg (by omega)] at pu
    simp only [e,ite_true] at opp own
    have c := hc.left
    have step := symRun_reloc leftBlock rfl c u pu (by
      simp only [Result.obligs,leftBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,
        stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
        BitVec.toNat_add,BitVec.toNat_ofNat]
      omega)
    have g := SymState.regsPreserved (st := leftBlock.res.st) (clob := [.x24,.x25]) rfl u
      (leftBlock.res.pc.eval u + (pc + 176 - 4096#64))
    refine ⟨_,7,Or.inr rfl,ru.trans step,bv_reloc_off pc 176 4116 196 rfl,base,v,
      ?_,by rw [opp]; exact num,gu.trans g (by decide) (by decide),mu⟩
    change (extractWord32 (u.getMem (u.getReg .x7 + 24#64)) 0).zeroExtend 64 = _
    rw [base,mu,bv_ofNat_add (stateAddr (2*i)) 24,show p.1+1 = (st+1)/2 by omega,← cl,countAt]
    apply BitVec.eq_of_toNat_eq
    simp

theorem refs_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc+160)
    {d : Plan} {i st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (hi : i < 1024) (node : Here s i) (cur : Cursor d s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (cl : countAt s (stateAddr (2*i)) = (st+1)/2)
    (cr : countAt s (stateAddr (2*i+1)) = st/2)
    (lt : p.1 < (st+1)/2 ∧ p.2 < st/2) :
    ∃ t k, (k = 6 ∨ k = 7) ∧ Steps im s k k t ∧ t.pc = pc+196 ∧
      t.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i)) ∧ (t.getReg .x28).toNat = st%2 ∧
      t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ t.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
      RegsPreserved [.x7,.x28,.x24,.x25] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  refs_core (walk_queue hc) s hp hi node cur head cl cr lt

shrincs_block ptrBlock := symRun {} ptrCode 0x1000#64 14
shrincs_block flipBlock := symRun {} flipCode 0x1000#64 1

private theorem ref_addr (base : Word) (eb j : Nat) (h : base.toNat = eb) :
    base + (((BitVec.ofNat 64 (j+1) <<< 1) + BitVec.ofNat 64 (j+1)) <<< 3) +
      18446744073709551592#64 = BitVec.ofNat 64 (eb+24*j) := by
  rw [show base = BitVec.ofNat 64 eb by rw [← h]; simp,t24,bv_ofNat_add,
    show eb+24*(j+1) = eb+24*j+24 by omega,← bv_ofNat_add,BitVec.add_assoc]
  exact BitVec.add_zero _

theorem ptr_core (hc : QueueCore im pc) (s : MachineState) (hp : s.pc = pc+196)
    {d : Plan} {i st : Nat} {p : Nat × Nat} (hi : i < 1024)
    (base : s.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i))) (side : (s.getReg .x28).toNat = st%2)
    (left : s.getReg .x24 = BitVec.ofNat 64 (p.1+1)) (right : s.getReg .x25 = BitVec.ofNat 64 (p.2+1))
    (bl : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i)+8))) 0).toNat = d.entry (2*i))
    (br : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i+1)+8))) 0).toNat = d.entry (2*i+1)) :
    let l := BitVec.ofNat 64 (d.entry (2*i)+24*p.1)
    let r := BitVec.ofNat 64 (d.entry (2*i+1)+24*p.2)
    ∃ t k, (k = 14 ∨ k = 15) ∧ Steps im s k k t ∧ t.pc = pc+256 ∧
      t.getReg .x13 = l ∧ t.getReg .x14 = r ∧ t.getReg .x29 = (if st%2 = 1 then r else l) ∧
      RegsPreserved [.x13,.x14,.x29,.x30,.x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  intro l r
  have c := hc.ptr
  have step := symRun_reloc ptrBlock rfl c s hp (by
    simp only [Result.obligs,ptrBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,base,
      stateAddr,accessValid,rangeValid,MEMORY_BYTES,Bool.and_eq_true,decide_eq_true_eq,
      BitVec.toNat_add,BitVec.toNat_ofNat]
    omega)
  let u := ptrBlock.res.st.toState s (ptrBlock.res.pc.eval s + (pc+196-4096#64))
  have g : RegsPreserved [.x13,.x14,.x29,.x30,.x31] s u := SymState.regsPreserved rfl s _
  have ul : u.getReg .x13 = l := by
    simp only [u,SymState.toState_getReg,ptrBlock.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,
      LoadKind.fromWord,base,left,bv_ofNat_add (stateAddr (2*i)) 8]
    apply ref_addr
    rw [← bl]; simp; omega
  have ur : u.getReg .x14 = r := by
    simp only [u,SymState.toState_getReg,ptrBlock.res,RegFile.get,E.eval,BinOp.eval,UnOp.eval,
      LoadKind.fromWord,base,right,bv_ofNat_add (stateAddr (2*i)) 72,
      show stateAddr (2*i)+72 = stateAddr (2*i+1)+8 by unfold stateAddr; omega]
    apply ref_addr
    rw [← br]; simp; omega
  have up : u.pc = if st%2 = 0 then pc+256 else pc+252 := by
    change (if s.getReg .x28 == 0#64 then 4156#64 else 4152#64) + (pc+196-4096#64) = _
    have eq : s.getReg .x28 = 0#64 ↔ st%2 = 0 := by rw [← BitVec.toNat_inj,side]; rfl
    by_cases z : s.getReg .x28 = 0#64
    · simpa [z,eq.mp z] using bv_reloc_off pc 196 4156 256 rfl
    · simpa [z,mt eq.mpr z] using bv_reloc_off pc 196 4152 252 rfl
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [if_pos e] at up
    exact ⟨u,14,Or.inl rfl,step,up,ul,ur,by rw [if_neg (by omega)]; exact ul,g,fun _ => rfl⟩
  · rw [if_neg (by omega)] at up
    have f := hc.flip
    have z := symRun_reloc flipBlock rfl f u up trivial
    have gt := SymState.regsPreserved (st := flipBlock.res.st) (clob := [.x29]) rfl u
      (flipBlock.res.pc.eval u + (pc+252-4096#64))
    exact ⟨_,15,Or.inr rfl,step.trans z,bv_reloc_off pc 252 4100 256 rfl,ul,ur,
      by rw [if_pos e]; exact ur,g.trans gt (by decide) (by decide),fun _ => rfl⟩

theorem ptr_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc+196)
    {d : Plan} {i st : Nat} {p : Nat × Nat} (hi : i < 1024)
    (base : s.getReg .x7 = BitVec.ofNat 64 (stateAddr (2*i))) (side : (s.getReg .x28).toNat = st%2)
    (left : s.getReg .x24 = BitVec.ofNat 64 (p.1+1)) (right : s.getReg .x25 = BitVec.ofNat 64 (p.2+1))
    (bl : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i)+8))) 0).toNat = d.entry (2*i))
    (br : (extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr (2*i+1)+8))) 0).toNat = d.entry (2*i+1)) :
    let l := BitVec.ofNat 64 (d.entry (2*i)+24*p.1)
    let r := BitVec.ofNat 64 (d.entry (2*i+1)+24*p.2)
    ∃ t k, (k = 14 ∨ k = 15) ∧ Steps im s k k t ∧ t.pc = pc+256 ∧
      t.getReg .x13 = l ∧ t.getReg .x14 = r ∧ t.getReg .x29 = (if st%2 = 1 then r else l) ∧
      RegsPreserved [.x13,.x14,.x29,.x30,.x31] s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ptr_core (walk_queue hc) s hp hi base side left right bl br

theorem Saved.val {s : MachineState} {eb : Nat} {tip : Bool} {st : PSt} {j : Nat}
    (saved : Saved s eb tip st.es) (lt : j < st.es.length) :
    Val s (eb+24*j) (st.at' j) := by
  have a := (saved.1 j (by simpa using lt)).1
  simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,lt,record,PSt.at'] using a

theorem Cursor.same {s t : MachineState} {d : Plan} {i st : Nat} {q : List (Nat × Nat)}
    (h : Cursor d s i st q) (m : ∀ a, t.getMem a = s.getMem a) : Cursor d t i st q := by
  obtain ⟨sel,xs,hd,ch,eq⟩ := h
  exact ⟨by rw [m,sel],xs,by rw [m,hd],Chain.congr (fun _ _ => by unfold fld lw; rw [m]) ch,eq⟩

theorem Saved.same {s t : MachineState} {eb : Nat} {tip : Bool} {es : List PEnt}
    (h : Saved s eb tip es) (m : ∀ a, t.getMem a = s.getMem a) : Saved t eb tip es :=
  ⟨EntsAt.congr (fun _ _ _ => m _) h.1,fun j hj => by
    have := h.2 j hj; unfold fld lw at this ⊢; rw [m,this]⟩

theorem pair_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc+160)
    {d : WalkPlan} {ends : List (List Node)} (h : d.Valid) (hd : WalkPlan.Descriptors d s ends)
    {i st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)} {l r : PSt} {tl tr : Bool}
    (il : 1 ≤ i) (ih : i < d.width) (node : Here s i) (cur : Cursor d s i st (p::q))
    (head : (s.getReg .x6).toNat = headAt s i)
    (cl : countAt s (stateAddr (2*i)) = (st+1)/2)
    (cr : countAt s (stateAddr (2*i+1)) = st/2)
    (ll : l.es.length = (st+1)/2) (lr : r.es.length = st/2)
    (sl : Saved s (d.entry (2*i)) tl l.es) (sr : Saved s (d.entry (2*i+1)) tr r.es)
    (bl : l.es.length ≤ d.capacity (2*i)) (br : r.es.length ≤ d.capacity (2*i+1))
    (lt : p.1 < l.es.length ∧ p.2 < r.es.length) :
    ∃ t k, k ≤ 24 ∧ Steps im s k k t ∧ t.pc = pc+264 ∧
      t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ t.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
      t.getReg .x13 = BitVec.ofNat 64 (d.entry (2*i)+24*p.1) ∧
      t.getReg .x14 = BitVec.ofNat 64 (d.entry (2*i+1)+24*p.2) ∧
      RegsPreserved [.x7,.x13,.x14,.x24,.x25,.x28,.x29,.x30,.x31] s t ∧
      MemEqOutside [(stateAddr i+32,stateAddr i+40)] s t ∧ Cursor d t i st q := by
  have bounds := d.bounds
  obtain ⟨u,a,ha,ru,pu,base,v,x,y,gu,mu⟩ := refs_run hc s hp (by omega) node cur head cl cr (by omega)
  obtain ⟨w,b,hb,rw',pw,z,w',ptr,gw,mw⟩ := ptr_run hc u pu (d := d) (p := p) (by omega) base v x y
    (by rw [mu]; exact (hd.2 _ (by omega) (by omega)).2)
    (by rw [mu]; exact (hd.2 _ (by omega) (by omega)).2)
  have mem (a : Word) : w.getMem a = s.getMem a := (mw a).trans (mu a)
  have hw := (node.keep gu (by decide)).keep gw (by decide)
  have pop : ∃ t, Steps im w 2 2 t ∧ t.pc = pc+256+8 ∧ RegsPreserved [.x29] w t ∧
      MemEqOutside [(stateAddr i+32,stateAddr i+40)] w t ∧ Cursor d t i st q := by
    rcases Nat.mod_two_eq_zero_or_one st with e|e
    · apply pop_links (pop_at hc) h il ih w pw hw.row (cur.same mem) (tip := tl) (ds := l.es)
      all_goals simp only [e,Nat.add_zero,Nat.zero_ne_one,ite_false] at ptr ⊢
      exacts [sl.same mem,bl,lt.1,ptr]
    · apply pop_links (pop_at hc) h il ih w pw hw.row (cur.same mem) (tip := tr) (ds := r.es)
      all_goals simp only [e,ite_true] at ptr ⊢
      exacts [sr.same mem,br,lt.2,ptr]
  obtain ⟨t,rt,pt,gt,mt,ct⟩ := pop
  refine ⟨t,_,by show a+b+2 ≤ 24; omega,(ru.trans rw').trans rt,
    by rw [pt,BitVec.add_assoc]; rfl,?_,?_,(gt _ (by decide)).trans z,
    (gt _ (by decide)).trans w',?_,fun a ha => (mt a ha).trans (mem a),ct⟩
  · rw [gt _ (by decide),gw _ (by decide),x]
  · rw [gt _ (by decide),gw _ (by decide),y]
  · exact (gu.trans gw (by decide) (by decide) :
      RegsPreserved [.x7,.x13,.x14,.x24,.x25,.x28,.x29,.x30,.x31] s w).trans gt
      (by decide) (by decide)

shrincs_block askBlock := symRun {} askCode 0x1000#64 4
shrincs_block reduceBlock := symRun {} reduceCode 0x1000#64 8

def Packet (s : MachineState) (q : Query) : Prop :=
  ∃ w, q = mkQuery 1 le_rfl w ∧
    ∀ j < 8, s.getMem (0x1000#64 + BitVec.ofNat 64 (8*j)) = w j

structure JoinBlocks (image : Image) (b : Word) : Prop where
  pkt : CodeAt image (b+264) packetCode
  ask : CodeAt image (b+320) askCode
  ec : CodeAt image (b+336) ecallCode
  red : CodeAt image (b+340) reduceCode

theorem walk_join (hc : CodeAt im pc walkCode) : JoinBlocks im pc :=
  ⟨CodeAt.sub hc 66 14 (by decide),CodeAt.sub hc 80 4 (by decide),
   CodeAt.sub hc 84 1 (by decide),CodeAt.sub hc 85 8 (by decide)⟩

structure HashBlocks (im : Image) (pc : Word) : Prop where
  ask : CodeAt im (pc+320) askCode
  ec : CodeAt im (pc+336) ecallCode
  red : CodeAt im (pc+340) reduceCode

theorem JoinBlocks.hash (hc : JoinBlocks im pc) : HashBlocks im pc := ⟨hc.ask,hc.ec,hc.red⟩

theorem reduce_at (hc : HashBlocks im pc) (s : MachineState) (hp : s.pc = pc+340)
    (a : BitVec 256) (addr : s.getReg .x12 = 0x1040) (m : s.getReg .x23 = 135)
    (w0 : s.getMem 0x1040 = a.extractLsb' 0 64)
    (w1 : s.getMem 0x1048 = a.extractLsb' 64 64)
    (w2 : s.getMem 0x1050 = a.extractLsb' 128 64) :
    ∃ t, Steps im s 8 11 t ∧ t.pc = pc+372 ∧
      t.getReg .x13 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x14 = nodeLo1 (merkleNodeOf a) ∧
      RegsPreserved [.x6,.x13,.x14] s t ∧ ∀ x, t.getMem x = s.getMem x := by
  have c : CodeAt im (pc+340) reduceCode := hc.red
  have z := symRun_reloc reduceBlock rfl c s hp (by
    simp only [Result.obligs,reduceBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,addr]
    decide)
  obtain ⟨lo,hi,_⟩ := merkleNodeOf_parts a
  refine ⟨_,z,bv_reloc_off pc 340 4128 372 rfl,?_,?_,SymState.regsPreserved rfl s _,fun _ => rfl⟩
  · change s.getMem (s.getReg .x12) = _
    rw [addr,w0,lo]
  · change (rv64_remu (s.getMem (s.getReg .x12+16#64)) (s.getReg .x23) <<< 56) |||
      ((s.getMem (s.getReg .x12+8#64) <<< 8) >>> 8) = _
    rw [addr,m,show (0x1040:Word)+16#64 = 0x1050 from rfl,show (0x1040:Word)+8#64 = 0x1048 from rfl,
      w1,w2,hi,BitVec.or_comm]
    rfl

theorem reduce_core (hc : JoinBlocks im pc) (s : MachineState) (hp : s.pc = pc+340)
    (a : BitVec 256) (addr : s.getReg .x12 = 0x1040) (m : s.getReg .x23 = 135)
    (w0 : s.getMem 0x1040 = a.extractLsb' 0 64)
    (w1 : s.getMem 0x1048 = a.extractLsb' 64 64)
    (w2 : s.getMem 0x1050 = a.extractLsb' 128 64) :
    ∃ t, Steps im s 8 11 t ∧ t.pc = pc+372 ∧
      t.getReg .x13 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x14 = nodeLo1 (merkleNodeOf a) ∧
      RegsPreserved [.x6,.x13,.x14] s t ∧ ∀ x, t.getMem x = s.getMem x :=
  reduce_at hc.hash s hp a addr m w0 w1 w2

theorem hash_at (hc : HashBlocks im pc) (s : MachineState) (hp : s.pc = pc+320)
    (base : s.getReg .x22 = 0x1000) (m : s.getReg .x23 = 135) {q : Query} (pkt : Packet s q) :
    Amt im s (hQuery q) 15 fun t a _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ t.getReg .x13 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x14 = nodeLo1 (merkleNodeOf a) ∧
      RegsPreserved [.x5,.x6,.x10,.x11,.x12,.x13,.x14] s t ∧
      MemEqOutside [(0x1040,0x1060)] s t := by
  obtain ⟨w,rfl,words⟩ := pkt
  have c : CodeAt im (pc+320) askCode := hc.ask
  have ru := symRun_reloc askBlock rfl c s hp trivial
  let u := askBlock.res.st.toState s (askBlock.res.pc.eval s + (pc+320-4096#64))
  have pu : u.pc = pc+336 := bv_reloc_off pc 320 4112 336 rfl
  have g : RegsPreserved [.x5,.x10,.x11,.x12] s u := SymState.regsPreserved rfl s _
  have x10 : u.getReg .x10 = 0x1000#64 := base
  have x11 : u.getReg .x11 = 64#64 := rfl
  have x12 : u.getReg .x12 = 0x1040#64 := by
    change s.getReg .x22+64#64 = _
    rw [base]; rfl
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at hc.ec 0 0x00000073#32 rfl u (by simpa using pu)).trans decode_ecall
  have hv := hashArgumentsValid_of u _ _ 1 x10 x11 x12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq := hashInput_eq_mkQuery u _ 1 le_rfl w x10 x11 (by decide) (by decide) words
  refine Amt.steps (k1 := 4) (K := 11) ru le_rfl le_rfl ?_
  refine (SimRun.then_steps_var (M := 8) (SimRun.of_hash hf rfl hv hq) ?_).conseq
    (by decide) (fun _ _ _ a _ => a)
  rintro _ a _ ⟨rfl,rfl⟩ _
  have hw := writeHash_getMem_words u a
  rw [x12] at hw
  obtain ⟨t,z,pt,lo,hi,gt,mt⟩ := reduce_at hc (writeHash u a)
    (by rw [writeHash_pc,pu,BitVec.add_assoc]; rfl) a (by rw [writeHash_getReg,x12]; rfl)
    (by rw [writeHash_getReg,g _ (by decide),m]) hw.1 hw.2.1 hw.2.2.1
  refine ⟨8,11,t,le_rfl,z,11,le_rfl,by change 9 ≤ 11; decide,le_rfl,rfl,pt,lo,hi,?_,?_⟩
  · intro r hr
    have a1 : r ∉ [Reg.x6,.x13,.x14] := fun h => hr ((by decide : ∀ i ∈ [Reg.x6,.x13,.x14], i ∈ [Reg.x5,.x6,.x10,.x11,.x12,.x13,.x14]) r h)
    have a2 : r ∉ [Reg.x5,.x10,.x11,.x12] := fun h => hr ((by decide : ∀ i ∈ [Reg.x5,.x10,.x11,.x12], i ∈ [Reg.x5,.x6,.x10,.x11,.x12,.x13,.x14]) r h)
    rw [gt r a1,writeHash_getReg,g r a2]
  · intro x hx
    have hh := hx (0x1040,0x1060) (by simp)
    rw [mt,writeHash_getMem_ne u a x]
    · rfl
    all_goals rw [x12]; intro eq; have := congrArg BitVec.toNat eq; simp at this; omega

theorem hash_core (hc : JoinBlocks im pc) (s : MachineState) (hp : s.pc = pc+320)
    (base : s.getReg .x22 = 0x1000) (m : s.getReg .x23 = 135) {q : Query} (pkt : Packet s q) :
    Amt im s (hQuery q) 15 fun t a _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ t.getReg .x13 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x14 = nodeLo1 (merkleNodeOf a) ∧
      RegsPreserved [.x5,.x6,.x10,.x11,.x12,.x13,.x14] s t ∧
      MemEqOutside [(0x1040,0x1060)] s t :=
  hash_at hc.hash s hp base m pkt

theorem reduce_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc+340)
    (a : BitVec 256) (addr : s.getReg .x12 = 0x1040) (m : s.getReg .x23 = 135)
    (w0 : s.getMem 0x1040 = a.extractLsb' 0 64)
    (w1 : s.getMem 0x1048 = a.extractLsb' 64 64)
    (w2 : s.getMem 0x1050 = a.extractLsb' 128 64) :
    ∃ t, Steps im s 8 11 t ∧ t.pc = pc+372 ∧
      t.getReg .x13 = nodeLo0 (merkleNodeOf a) ∧ t.getReg .x14 = nodeLo1 (merkleNodeOf a) ∧
      RegsPreserved [.x6,.x13,.x14] s t ∧ ∀ x, t.getMem x = s.getMem x :=
  reduce_core (walk_join hc) s hp a addr m w0 w1 w2

theorem hash_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc+320)
    (base : s.getReg .x22 = 0x1000) (m : s.getReg .x23 = 135) {q : Query} (pkt : Packet s q) :
    Amt im s (hQuery q) 15 fun t a _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ t.getReg .x13 = nodeLo0 (merkleNodeOf a) ∧
      t.getReg .x14 = nodeLo1 (merkleNodeOf a) ∧
      RegsPreserved [.x5,.x6,.x10,.x11,.x12,.x13,.x14] s t ∧
      MemEqOutside [(0x1040,0x1060)] s t :=
  hash_core (walk_join hc) s hp base m pkt

shrincs_block packetBlock := symRun { noAlias := true } packetCode 0x1000#64 14

private theorem packet_oblig (s : MachineState) (i x y : Nat)
    (hi : i < 1024) (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (l : s.getReg .x13 = BitVec.ofNat 64 x) (r : s.getReg .x14 = BitVec.ofNat 64 y)
    (ax : x%8 = 0) (lx : 0x700000 ≤ x) (bx : x+16 ≤ MEMORY_BYTES)
    (ay : y%8 = 0) (ly : 0x700000 ≤ y) (by' : y+16 ≤ MEMORY_BYTES) :
    packetBlock.res.obligs s := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  simp only [Result.obligs,packetBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
    base,l,r,stateAddr,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,
    BitVec.toNat_add,BitVec.toNat_ofNat]
  repeat' apply And.intro
  all_goals first | exact True.intro | omega | (intro h; have := congrArg BitVec.toNat h; simp at this; omega)

def packetState (s : MachineState) (z : Word) := packetBlock.res.st.toState s z

private theorem packet_mem (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s (packetState s z) := by
  apply SymState.memEqOutside s _
  intro kv hkv a ha
  have h0 := ha (0x1000,0x1008) (by simp)
  have h1 := ha (0x1010,0x1040) (by simp)
  simp only [packetBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
  rcases hkv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval,E.eval,base] at this; omega)

private theorem packet_words (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    let t := packetState s z
    t.getMem 4096#64 = s.getMem (s.getReg .x9 + 16#64) ∧
    t.getMem 4112#64 = s.getMem (s.getReg .x13) ∧
    t.getMem 4120#64 = s.getMem (s.getReg .x13+8#64) ∧
    t.getMem 4128#64 = s.getMem (s.getReg .x14) ∧
    t.getMem 4136#64 = s.getMem (s.getReg .x14+8#64) ∧
    t.getMem 4144#64 = 0 ∧ t.getMem 4152#64 = 0 := by
  simp [packetState,SymState.toState_getMem,packetBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,base]

theorem packet_at (hc : JoinBlocks im pc) (s : MachineState) (hp : s.pc = pc+264)
    {i x y layer treeId : Nat} (hi : i < 1024) (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (l : s.getReg .x13 = BitVec.ofNat 64 x) (r : s.getReg .x14 = BitVec.ofNat 64 y)
    (ax : x%8 = 0) (lx : 0x700000 ≤ x) (bx : x+16 ≤ MEMORY_BYTES)
    (ay : y%8 = 0) (ly : 0x700000 ≤ y) (by' : y+16 ≤ MEMORY_BYTES)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 treeId)
    {v w : Node} (vl : Val s x v) (vr : Val s y w)
    {k j : Nat} (header : i ≠ 1 → s.getMem (BitVec.ofNat 64 (stateAddr i+16)) =
      packHdr0 0 KIND_H_HT layer j (k-1) 0 0) :
    ∃ t, Steps im s 14 14 t ∧ t.pc = (if i = 1 then pc+584 else pc+320) ∧
      RegsPreserved [.x6,.x7,.x28,.x29] s t ∧
      MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s t ∧
      (i ≠ 1 → Packet t (wireHN layer treeId j (k-1) 0 v w)) := by
  have c : CodeAt im (pc+264) packetCode := hc.pkt
  have a := symRun_reloc packetBlock rfl c s hp (packet_oblig s i x y hi node base l r ax lx bx ay ly by')
  let z := packetBlock.res.pc.eval s + (pc+264-4096#64)
  have mem := packet_mem s z base
  refine ⟨packetState s z,a,?_,SymState.regsPreserved rfl s _,mem,?_⟩
  · change (if s.getReg .x8 == 1#64 then 4416#64 else 4152#64) + (pc+264-4096#64) = _
    have eq : s.getReg .x8 = 1#64 ↔ i = 1 := by
      rw [node.id,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by omega)]; rfl
    by_cases h : s.getReg .x8 = 1#64
    · simpa [h,eq.mp h] using bv_reloc_off pc 264 4416 584 rfl
    · simpa [h,mt eq.mpr h] using bv_reloc_off pc 264 4152 320 rfl
  · intro hn
    obtain ⟨w0,w2,w3,w4,w5,w6,w7⟩ := packet_words s z base
    rw [node.row,bv_ofNat_add (stateAddr i) 16,header hn] at w0
    rw [l,vl.1] at w2
    rw [l,bv_ofNat_add x 8,vl.2.1] at w3
    rw [r,vr.1] at w4
    rw [r,bv_ofNat_add y 8,vr.2.1] at w5
    have mask : hiMaskOf [v,w] = 0 := by rw [hiMaskOf_pair,vl.2.2,vr.2.2]
    unfold wireHN wireCircuit
    rw [mask]
    refine ⟨_,rfl,?_⟩
    intro n h
    interval_cases n
    · exact w0
    · exact (mem 4104#64 (by decide)).trans tree
    exacts [w2,w3,w4,w5,w6,w7]

theorem packet_core (hc : JoinBlocks im pc) (s : MachineState) (hp : s.pc = pc+264)
    {i x y : Nat} (hi : i < 412) (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (l : s.getReg .x13 = BitVec.ofNat 64 x) (r : s.getReg .x14 = BitVec.ofNat 64 y)
    (ax : x%8 = 0) (lx : 0x700000 ≤ x) (bx : x+16 ≤ MEMORY_BYTES)
    (ay : y%8 = 0) (ly : 0x700000 ≤ y) (by' : y+16 ≤ MEMORY_BYTES)
    (tree : s.getMem 0x1008 = 0)
    {v w : Node} (vl : Val s x v) (vr : Val s y w)
    {k j : Nat} (header : i ≠ 1 → s.getMem (BitVec.ofNat 64 (stateAddr i+16)) =
      packHdr0 0 KIND_H_HT 3 j (k-1) 0 0) :
    ∃ t, Steps im s 14 14 t ∧ t.pc = (if i = 1 then pc+584 else pc+320) ∧
      RegsPreserved [.x6,.x7,.x28,.x29] s t ∧
      MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s t ∧
      (i ≠ 1 → Packet t (wireHN 3 0 j (k-1) 0 v w)) :=
  packet_at (layer := 3) (treeId := 0) hc s hp (by omega) node base l r ax lx bx ay ly by'
    tree vl vr header

theorem packet_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc+264)
    {i x y layer treeId : Nat} (hi : i < 1024) (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (l : s.getReg .x13 = BitVec.ofNat 64 x) (r : s.getReg .x14 = BitVec.ofNat 64 y)
    (ax : x%8 = 0) (lx : 0x700000 ≤ x) (bx : x+16 ≤ MEMORY_BYTES)
    (ay : y%8 = 0) (ly : 0x700000 ≤ y) (by' : y+16 ≤ MEMORY_BYTES)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 treeId)
    {v w : Node} (vl : Val s x v) (vr : Val s y w)
    {k j : Nat} (header : i ≠ 1 → s.getMem (BitVec.ofNat 64 (stateAddr i+16)) =
      packHdr0 0 KIND_H_HT layer j (k-1) 0 0) :
    ∃ t, Steps im s 14 14 t ∧ t.pc = (if i = 1 then pc+584 else pc+320) ∧
      RegsPreserved [.x6,.x7,.x28,.x29] s t ∧
      MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s t ∧
      (i ≠ 1 → Packet t (wireHN layer treeId j (k-1) 0 v w)) :=
  packet_at (walk_join hc) s hp hi node base l r ax lx bx ay ly by' tree vl vr header

shrincs_block leafBlock := symRun { noAlias := true } leafCode 0x1000#64 28

private theorem leaf_oblig (s : MachineState) (i x : Nat) (hi : i < 2048)
    (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (ptr : s.getReg .x7 = BitVec.ofNat 64 x)
    (ax : x%8 = 0) (lx : 0xd4000 ≤ x) (bx : x+72 ≤ MEMORY_BYTES) :
    leafBlock.res.obligs s := by
  have hm : MEMORY_BYTES = 2^24 := rfl
  simp only [Result.obligs,leafBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,node.row,
    base,ptr,stateAddr,accessValid,rangeValid,Bool.and_eq_true,decide_eq_true_eq,
    BitVec.toNat_add,BitVec.toNat_ofNat]
  repeat' apply And.intro
  all_goals first | exact True.intro | omega | (intro h; have := congrArg BitVec.toNat h; simp at this; omega)

def leafState (s : MachineState) (z : Word) := leafBlock.res.st.toState s z

private theorem leaf_mem (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s (leafState s z) := by
  apply SymState.memEqOutside s _
  intro kv hkv a ha
  have h0 := ha (0x1000,0x1008) (by simp)
  have h1 := ha (0x1010,0x1040) (by simp)
  simp only [leafBlock.res,List.mem_cons,List.not_mem_nil,or_false] at hkv
  rcases hkv with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval,E.eval,base] at this; omega)

private theorem leaf_words (s : MachineState) (z : Word)
    (base : s.getReg .x22 = 0x1000#64) :
    let t := leafState s z
    let x := s.getReg .x7
    t.getMem 4096#64 = s.getMem (s.getReg .x9 + 16#64) ||| (s.getReg .x6 <<< 33) |||
      (s.getMem (x+16#64) <<< 40) ||| (s.getMem (x+40#64) <<< 41) |||
        (s.getMem (x+64#64) <<< 42) ∧
    t.getMem 4112#64 = s.getMem x ∧ t.getMem 4120#64 = s.getMem (x+8#64) ∧
    t.getMem 4128#64 = s.getMem (x+24#64) ∧ t.getMem 4136#64 = s.getMem (x+32#64) ∧
    t.getMem 4144#64 = s.getMem (x+48#64) ∧ t.getMem 4152#64 = s.getMem (x+56#64) := by
  simp [leafState,SymState.toState_getMem,leafBlock.res,memEval,Addr.eval,E.eval,BinOp.eval,base]

private theorem leaf_mask (a b c : Node) :
    (BitVec.ofNat 64 (nodeHiBit a) <<< 40) ||| (BitVec.ofNat 64 (nodeHiBit b) <<< 41) |||
      (BitVec.ofNat 64 (nodeHiBit c) <<< 42) = BitVec.ofNat 64 (hiMaskOf [a,b,c]) <<< 40 := by
  rw [← Z.mask3,BitVec.shiftLeft_or_distrib,BitVec.shiftLeft_or_distrib,
    ← BitVec.shiftLeft_add,← BitVec.shiftLeft_add]

theorem leaf_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc+48)
    {i lf n treeId : Nat} {layer : Fin 4} (hi : i < 2048) (hl : lf < 1024) (hn : n < 128)
    (node : Here s i) (base : s.getReg .x22 = 0x1000#64)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 treeId)
    (nonce : s.getReg .x6 = BitVec.ofNat 64 n)
    (ptr : s.getReg .x7 = BitVec.ofNat 64 (0xd4000+72*lf))
    (hdr : s.getMem (BitVec.ofNat 64 (stateAddr i+16)) = Z.leafHdr layer lf)
    (a b c : Node) (ha : NodeAt s (s.getReg .x7) a)
    (hb : NodeAt s (s.getReg .x7+24#64) b) (hd : NodeAt s (s.getReg .x7+48#64) c) :
    ∃ t, Steps im s 28 28 t ∧ t.pc = pc+320 ∧
      t.getReg .x24 = BitVec.ofNat 64 (n+1) ∧ t.getReg .x25 = 0 ∧
      RegsPreserved [.x24,.x25,.x28,.x29,.x30] s t ∧
      MemEqOutside [(0x1000,0x1008),(0x1010,0x1040)] s t ∧
      Packet t (Fold.wireFoldLeaf layer treeId lf n [a,b,c]) := by
  have code : CodeAt im (pc+48) leafCode := CodeAt.sub hc 12 28 (by decide)
  have st := symRun_reloc leafBlock rfl code s hp (leaf_oblig s i _ hi node base ptr
    (by omega) (by omega) (by unfold MEMORY_BYTES; omega))
  let z := leafBlock.res.pc.eval s + (pc+48-4096#64)
  have mem := leaf_mem s z base
  refine ⟨leafState s z,st,bv_reloc_off pc 48 4368 320 rfl,
    (congrArg (· + 1#64) nonce).trans (bv_ofNat_add n 1),rfl,
    SymState.regsPreserved rfl s _,mem,?_⟩
  obtain ⟨w0,w2,w3,w4,w5,w6,w7⟩ := leaf_words s z base
  obtain ⟨a0,a1,a2⟩ := ha
  obtain ⟨b0,b1,b2⟩ := hb
  obtain ⟨c0,c1,c2⟩ := hd
  rw [BitVec.add_assoc] at b1 b2 c1 c2
  change s.getMem (s.getReg .x7+40#64) = _ at b2
  change s.getMem (s.getReg .x7+64#64) = _ at c2
  rw [node.row,bv_ofNat_add (stateAddr i) 16,hdr,nonce,a2,b2,c2,
    BitVec.or_assoc (Z.leafHdr layer lf ||| _),BitVec.or_assoc (Z.leafHdr layer lf ||| _),
    leaf_mask,BitVec.or_assoc,BitVec.or_comm (BitVec.ofNat 64 n <<< 33),← BitVec.or_assoc,
    Z.header3 layer.isLt (by omega) hn] at w0
  unfold Fold.wireFoldLeaf wireCircuit
  refine ⟨_,rfl,?_⟩
  intro j hj
  interval_cases j
  · exact w0
  · exact (mem 4104#64 (by decide)).trans tree
  exacts [w2.trans a0,w3.trans a1,w4.trans b0,w5.trans b1,w6.trans c0,w7.trans c1]

structure Ready (s : MachineState) (tip : Bool) (n : Nat) (e : PEnt) : Prop where
  valid : InMerkle e.v
  top : nodeHiBit e.v = 0
  low : s.getReg .x13 = nodeLo0 e.v
  high : s.getReg .x14 = nodeLo1 e.v
  left : s.getReg .x24 = BitVec.ofNat 64 (record tip n e).li
  right : s.getReg .x25 = BitVec.ofNat 64 (record tip n e).ri
  tags : (record tip n e).li < 65536 ∧ (record tip n e).ri < 65536

def askClob : List Reg := [.x5,.x6,.x7,.x10,.x11,.x12,.x13,.x14,.x24,.x25,.x28,.x29,.x30,.x31]

def askRange : List (Nat × Nat) := [(0x1000,0x1008),(0x1010,0x1060)]

theorem tip_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc+48)
    {d : WalkPlan} {ends : List (List Node)} {i k x cap n : Nat}
    (rows : Rows d s ends (.tip cap) i k x)
    (ht : k = 0 ∨ k = 1 ∧ htDeep d.layer ≤ 2*x) (hn : n < 128)
    (node : Here s i) (base : s.getReg .x22 = 0x1000) (m : s.getReg .x23 = 135)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 d.tree)
    (nonce : s.getReg .x6 = BitVec.ofNat 64 n)
    (ptr : s.getReg .x7 = s.getMem (BitVec.ofNat 64 (stateAddr i+40))) :
    Amt im s (tipP (htCtx d.layer d.tree ends) k x n) 43 fun t e _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ Ready t true n e ∧
      RegsPreserved askClob s t ∧ MemEqOutside askRange s t := by
  have bounds := d.bounds
  let lf := leafAtIdx d.layer k x
  obtain ⟨_,hi,_,hl,hdr,addr,len,nds⟩ := rows
  rw [addr] at ptr
  have ends3 : ∃ a b c, ends.getD lf [] = [a,b,c] := by
    change (ends.getD lf []).length = 3 at len
    generalize ends.getD lf [] = es at len ⊢
    obtain ⟨a,es,rfl⟩ := List.exists_cons_of_ne_nil (show es ≠ [] by intro e; simp [e] at len)
    obtain ⟨b,es,rfl⟩ := List.exists_cons_of_ne_nil (show es ≠ [] by intro e; simp [e] at len)
    obtain ⟨c,es,rfl⟩ := List.exists_cons_of_ne_nil (show es ≠ [] by intro e; simp [e] at len)
    simp at len
    exact ⟨a,b,c,by rw [len]⟩
  obtain ⟨a,b,c,h3⟩ := ends3
  unfold lf at h3
  rw [h3] at nds
  obtain ⟨u,ru,pu,lu,rr,gu,mu,pkt⟩ := leaf_run (layer := d.layer) (lf := lf) hc s hp (by omega) (by omega) hn node base tree nonce ptr hdr
    a b c (by rw [ptr]; exact nds 0 (by decide))
    (by rw [ptr,bv_ofNat_add _ 24]; exact nds 1 (by decide))
    (by rw [ptr,bv_ofNat_add _ 48]; exact nds 2 (by decide))
  have p := hash_run hc u pu ((gu _ (by decide)).trans base) ((gu _ (by decide)).trans m) pkt
  simp only [tipP,htCtx,if_pos ht,h3,pure_bind]
  refine Amt.steps (k1 := 28) (K := 15) ru le_rfl le_rfl (Amt.bind p le_rfl ?_)
  rintro t ans cost calls _ ⟨rfl,pt,lo,high,gt,mt⟩
  have valid := inMerkle_merkleNodeOf ans
  refine Amt.pure ⟨rfl,pt,⟨valid,merkle_hiBit_zero valid,lo,high,(gt _ (by decide)).trans lu,
    (gt _ (by decide)).trans rr,by simp [record]; omega⟩,
    gu.trans gt (by decide) (by decide),?_⟩
  intro a ha
  rw [mt,mu]
  all_goals
    simp only [askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at ha ⊢
    omega

theorem TreeAt.saved {d : WalkPlan} {s : MachineState} {ends : List (List Node)}
    {t : Tr} {i k x : Nat} {st : PSt} (rows : Rows d s ends t i k x)
    (at' : TreeAt d s t i st) (ev : Even t st) :
    countAt s (stateAddr i) = st.es.length ∧ st.es.length ≤ d.capacity i ∧
    ∃ tip, Saved s (d.entry i) tip st.es := by
  cases t <;> cases st
  · exact ⟨at'.1,rows.2.2.1.symm ▸ ev,true,at'.2⟩
  · exact at'.elim
  · exact at'.elim
  · exact ⟨at'.1,rows.2.2.1.symm ▸ ev.1,false,at'.2.1⟩

theorem WalkPlan.slab {d : WalkPlan} (h : d.Valid) {i j : Nat} (il : 2 ≤ i)
    (ih : i < 2*d.width) (lt : j < d.capacity i) :
    let a := d.entry i+24*j
    a%8 = 0 ∧ 0x700000 ≤ a ∧ a+16 ≤ MEMORY_BYTES := by
  have bounds := d.bounds
  intro a
  obtain ⟨al,lo,_⟩ := h.1 i il ih
  have up := WalkPlan.entry_room h il ih
  have z := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
  unfold a MEMORY_BYTES; omega

theorem Cursor.frameHash {u t : MachineState} {d : WalkPlan} {i st : Nat} {q : List (Nat × Nat)}
    (cq : Cursor d u i st q) (h : d.Valid) (il : 1 ≤ i) (ih : i < d.width)
    (same : ∀ j, 0x40000 ≤ j → j < 2^64 →
      t.getMem (BitVec.ofNat 64 j) = u.getMem (BitVec.ofNat 64 j)) : Cursor d t i st q := by
  have bounds := d.bounds
  obtain ⟨sel,xs,hd',ch,eq⟩ := cq
  refine ⟨by rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),sel],
    xs,by rw [same _ (by unfold stateAddr; omega) (by unfold stateAddr; omega),hd'],
    Chain.congr ?_ ch,eq⟩
  intro j hj
  have hj' : j < 2^32 := by
    cases xs with
    | nil => simp at hj
    | cons y ys =>
      rcases List.mem_cons.mp hj with e|e
      · subst j
        rw [hd1] at hd'
        omega
      · have := Z.chain_lt ch j e; omega
  have lo := (h.1 (2*i+st%2) (by omega) (by omega)).2.1
  have up := WalkPlan.entry_room h (i := 2*i+st%2) (by omega) (by omega)
  have z := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
  unfold fld lw
  rw [same _ (by omega) (by omega)]

def takeRange (i : Nat) : List (Nat × Nat) :=
  [(stateAddr i+32,stateAddr i+40),(0x1000,0x1008),(0x1010,0x1040)]

theorem take_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc+160)
    {d : WalkPlan} {ends : List (List Node)} (h : d.Valid) (hd : WalkPlan.Descriptors d s ends)
    {i k x m cap st : Nat} {tl tr : Tr} {l r : PSt} {es : List PEnt}
    {p : Nat × Nat} {q : List (Nat × Nat)}
    (rows : Rows d s ends (.join m cap tl tr) i k x)
    (at' : TreeAt d s (.join m cap tl tr) i (.join es l r st (p::q)))
    (ev : Even (.join m cap tl tr) (.join es l r st (p::q)))
    (lt : p.1 < l.es.length ∧ p.2 < r.es.length)
    (hk : k ≤ 10) (hx : x < 4096) (node : Here s i)
    (base : s.getReg .x22 = 0x1000) (tree : s.getMem 0x1008 = BitVec.ofNat 64 d.tree)
    (head : (s.getReg .x6).toNat = headAt s i) :
    ∃ t n, n ≤ 38 ∧ Steps im s n n t ∧ t.pc = (if i = 1 then pc+584 else pc+320) ∧
      t.getReg .x24 = BitVec.ofNat 64 (p.1+1) ∧ t.getReg .x25 = BitVec.ofNat 64 (p.2+1) ∧
      RegsPreserved askClob s t ∧ MemEqOutside (takeRange i) s t ∧ Cursor d t i st q ∧
      (i ≠ 1 → Packet t (wireHN d.layer d.tree x (k-1) 0 (l.at' p.1) (r.at' p.2))) := by
  have bounds := d.bounds
  obtain ⟨il,ih,_,_,_,_,hdr,rl,rr⟩ := rows
  obtain ⟨_,_,cur,_,al,ar⟩ := at'
  obtain ⟨_,ll,lr,el,er⟩ := ev
  obtain ⟨cl,bl,flagL,sl⟩ := al.saved rl el
  obtain ⟨cr,br,flagR,sr⟩ := ar.saved rr er
  obtain ⟨u,n,hn,ru,pu,a,b,pl,pr,gu,mu,cq⟩ :=
    pair_run hc s hp h hd il ih node cur head (cl.trans ll) (cr.trans lr) ll lr sl sr bl br lt
  have hm : MEMORY_BYTES = 2^24 := rfl
  obtain ⟨ax,lx,bx⟩ := WalkPlan.slab h (by omega) (by omega) (lt.1.trans_le bl)
  obtain ⟨ay,ly,by'⟩ := WalkPlan.slab h (by omega) (by omega) (lt.2.trans_le br)
  have read (j : Nat) (hj : j < MEMORY_BYTES) (outside : j < stateAddr i+32 ∨ stateAddr i+40 ≤ j) :
      u.getMem (BitVec.ofNat 64 j) = s.getMem (BitVec.ofNat 64 j) :=
    Z.outN mu hj (by simpa using outside)
  have val {j : Nat} {v : Node} (lo : 0x700000 ≤ j) (up : j+16 ≤ MEMORY_BYTES) (z : Val s j v) :
      Val u j v :=
    ⟨(read _ (by omega) (by unfold stateAddr; omega)).trans z.1,
     (read _ (by omega) (by unfold stateAddr; omega)).trans z.2.1,z.2.2⟩
  have word : i ≠ 1 → u.getMem (BitVec.ofNat 64 (stateAddr i+16)) =
      packHdr0 0 KIND_H_HT d.layer x (k-1) 0 0 := by
    intro ne
    rw [read _ (by unfold stateAddr; omega) (by omega),hdr ne]
    simp [packHdr0,KIND_H_HT,Nat.mod_eq_of_lt (show d.layer.val < 16 by omega),Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt (show k-1 < 32 by omega)]
  have tree' : u.getMem 0x1008 = BitVec.ofNat 64 d.tree :=
    (read 0x1008 (by decide) (by unfold stateAddr; omega)).trans tree
  obtain ⟨t,rt,pt,gt,mt,pkt⟩ := packet_run hc u pu (by omega) (node.keep gu (by decide))
    ((gu _ (by decide)).trans base) pl pr ax lx bx ay ly by' tree'
    (val lx bx (sl.val lt.1)) (val ly by' (sr.val lt.2)) word
  refine ⟨t,n+14,by omega,ru.trans rt,pt,(gt _ (by decide)).trans a,(gt _ (by decide)).trans b,
    gu.trans gt (by decide) (by decide),?_,?_,pkt⟩
  · intro j hj
    rw [mt,mu]
    all_goals
      simp only [takeRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true] at hj ⊢
      omega
  · apply cq.frameHash h il ih
    intro j lo up
    apply mt
    rw [bv_ofNat_toNat_of_lt up]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

def joinRange (i : Nat) := (stateAddr i+32,stateAddr i+40) :: askRange

theorem join_run (hc : CodeAt im pc walkCode) (s : MachineState) (hp : s.pc = pc+160)
    {d : WalkPlan} {ends : List (List Node)} (h : d.Valid) (hd : WalkPlan.Descriptors d s ends)
    {i k x m cap st : Nat} {tl tr : Tr} {l r : PSt} {es : List PEnt}
    {p : Nat × Nat} {q : List (Nat × Nat)}
    (rows : Rows d s ends (.join m cap tl tr) i k x)
    (at' : TreeAt d s (.join m cap tl tr) i (.join es l r st (p::q)))
    (ev : Even (.join m cap tl tr) (.join es l r st (p::q)))
    (lt : p.1 < l.es.length ∧ p.2 < r.es.length)
    (hk : k ≤ 10) (hx : x < 4096) (ne : i ≠ 1)
    (ht : ¬ (k = 0 ∨ k = 1 ∧ htDeep d.layer ≤ 2*x))
    (node : Here s i) (base : s.getReg .x22 = 0x1000) (m135 : s.getReg .x23 = 135)
    (tree : s.getMem 0x1008 = BitVec.ofNat 64 d.tree) (head : (s.getReg .x6).toNat = headAt s i) :
    Amt im s (askP (htCtx d.layer d.tree ends) k x l r p) 53 fun t e _ calls =>
      calls = 1 ∧ t.pc = pc+372 ∧ Ready t false es.length e ∧ e.li = p.1 ∧ e.ri = p.2 ∧
      RegsPreserved askClob s t ∧ MemEqOutside (joinRange i) s t ∧ Cursor d t i st q := by
  obtain ⟨u,n,hn,ru,pu,a,b,gu,mu,cq,pkt⟩ :=
    take_run hc s hp h hd rows at' ev lt hk hx node base tree head
  rw [if_neg ne] at pu
  have z := hash_run hc u pu ((gu _ (by decide)).trans base) ((gu _ (by decide)).trans m135) (pkt ne)
  obtain ⟨il,ih,_,_,_,_,_,rl,rr⟩ := rows
  obtain ⟨_,_,_,_,al,ar⟩ := at'
  obtain ⟨_,_,_,el,er⟩ := ev
  have tagL := (al.saved rl el).2.1.trans_lt (h.1 _ (by omega) (by omega)).2.2.2.1
  have tagR := (ar.saved rr er).2.1.trans_lt (h.1 _ (by omega) (by omega)).2.2.2.1
  simp only [askP,htCtx,if_neg ht,pure_bind]
  refine Amt.steps (k1 := 38) (K := 15) ru hn hn (Amt.bind z le_rfl ?_)
  rintro t ans cost calls _ ⟨rfl,pt,lo,high,gt,mt⟩
  have valid := inMerkle_merkleNodeOf ans
  refine Amt.pure ⟨rfl,pt,⟨valid,merkle_hiBit_zero valid,lo,high,(gt _ (by decide)).trans a,
    (gt _ (by decide)).trans b,by simp [record]; omega⟩,rfl,rfl,
    gu.trans gt (by decide) (by decide),?_,?_⟩
  · intro j hj
    rw [mt,mu]
    all_goals
      simp only [joinRange,takeRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
        implies_true,and_true] at hj ⊢
      omega
  · apply cq.frameHash h il ih
    intro j lo up
    apply mt
    rw [bv_ofNat_toNat_of_lt up]
    simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    omega

def Located (layer : Fin 4) (t : Tr) (i k x : Nat) : Prop :=
  k ≤ 10 ∧ x < i ∧ ∃ depth, t = shape layer (htDeep layer) k depth x

theorem located_top : Located 3 (htShape 3) 1 9 0 :=
  ⟨by decide,by decide,0,rfl⟩

variable {layer : Fin 4}

theorem Located.tip {i k x n : Nat} (a : Located layer (.tip n) i k x) :
    n = mNonce layer ∧ (k = 0 ∨ k = 1 ∧ htDeep layer ≤ 2*x) := by
  obtain ⟨_,_,depth,e⟩ := a
  cases k with
  | zero =>
    simp [shape,show layer.val ≠ 4 by omega] at e
    exact ⟨e,Or.inl rfl⟩
  | succ k =>
    rw [shape] at e
    split at e
    · rename_i h
      exact ⟨Tr.tip.inj e,Or.inr ⟨by omega,h.2.2⟩⟩
    · contradiction

theorem Located.join {i k x m n : Nat} {l r : Tr} (a : Located layer (.join m n l r) i k x) :
    0 < k ∧ ¬ (k = 0 ∨ k = 1 ∧ htDeep layer ≤ 2*x) ∧
    Located layer l (2*i) (k-1) (2*x) ∧ Located layer r (2*i+1) (k-1) (2*x+1) := by
  obtain ⟨hk,hx,depth,e⟩ := a
  cases k with
  | zero => simp [shape,show layer.val ≠ 4 by omega] at e
  | succ k =>
    rw [shape] at e
    split at e
    · contradiction
    · rename_i h
      have : layer.val ≠ 4 := by omega
      obtain ⟨_,_,ll,rr⟩ := Tr.join.inj e
      exact ⟨by omega,by omega,⟨by omega,by omega,depth+1,ll⟩,by omega,by omega,depth+1,rr⟩

theorem Located.failure {t : Tr} {i k x : Nat} (a : Located layer t i k x) :
    Z.fz t ≤ 27*k+6 := by
  induction t generalizing i k x with
  | tip => simp [Z.fz]
  | join m n l r hl hr =>
    obtain ⟨hk,_,al,ar⟩ := a.join
    have := hl al
    have := hr ar
    rw [Z.fz]; omega

def Indexed : PSt → Prop
  | .tip _ => True
  | .join es l r _ q =>
    (∀ p ∈ q, p.1 < l.es.length ∧ p.2 < r.es.length) ∧
    (∀ e ∈ es, e.li < l.es.length ∧ e.ri < r.es.length) ∧ Indexed l ∧ Indexed r

theorem indexed_init (t : Tr) : Indexed (PSt.init t) := by
  induction t <;> simp [PSt.init,Indexed, *]

theorem Indexed.pop {es : List PEnt} {l r : PSt} {st : Nat} {p : Nat × Nat} {q : List (Nat × Nat)}
    (z : Indexed (.join es l r st (p::q))) (e : PEnt) (a : e.li = p.1) (b : e.ri = p.2) :
    Indexed (.join (es++[e]) l r st q) := by
  obtain ⟨valid,old,hl,hr⟩ := z
  refine ⟨fun j hj => valid j (List.mem_cons_of_mem _ hj),?_,hl,hr⟩
  intro j hj
  rcases List.mem_append.mp hj with h|h
  · exact old j h
  · rw [List.mem_singleton.mp h,a,b]
    exact valid p List.mem_cons_self

theorem Indexed.newPairs {es : List PEnt} {l r : PSt} {st m : Nat}
    (old : ∀ e ∈ es, e.li < l.es.length ∧ e.ri < r.es.length)
    (hl : Indexed l) (hr : Indexed r) :
    Indexed (.join es l r (st+1) (newP m l.es r.es st)) :=
  ⟨fun _ h => newP_lt h,old,hl,hr⟩

structure Unchanged (d : WalkPlan) (s t : MachineState) (i : Nat) : Prop where
  selector : extractWord32 (t.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1 =
    extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr i+24))) 1
  head : t.getMem (BitVec.ofNat 64 (stateAddr i+32)) =
    s.getMem (BitVec.ofNat 64 (stateAddr i+32))
  buckets : Eqr s t (d.bucket i) (d.bucket i+8*d.modulus i)
  child : ∀ j, 2*i ≤ j → j ≤ 2*i+1 →
    countAt t (stateAddr j) = countAt s (stateAddr j) ∧
    Eqr s t (d.entry j) (d.entry j+24*d.capacity j)

def Outside (d : WalkPlan) (s t : MachineState) (i : Nat) : Prop :=
  ∀ j, 1 ≤ j → j < d.width → ¬ Sub i j → Unchanged d s t j

variable {d : WalkPlan} {s t u : MachineState} {i : Nat}

theorem Unchanged.trans (a : Unchanged d s t i) (b : Unchanged d t u i) :
    Unchanged d s u i :=
  ⟨b.selector.trans a.selector,b.head.trans a.head,
    fun j l h => (b.buckets j l h).trans (a.buckets j l h),fun j l h =>
      ⟨(b.child j l h).1.trans (a.child j l h).1,fun p lo hi =>
        ((b.child j l h).2 p lo hi).trans ((a.child j l h).2 p lo hi)⟩⟩

theorem Outside.trans (a : Outside d s t i) (b : Outside d t u i) : Outside d s u i :=
  fun j l h z => (a j l h z).trans (b j l h z)

theorem Outside.up {e : Nat} (a : Outside d s t (2*i+e)) (he : e < 2) : Outside d s t i :=
  fun j l h z => a j l h fun sub => z (sub.upZ he)

theorem Unchanged.cursor {st : Nat} {l r : PSt} {q : List (Nat × Nat)}
    (g : Unchanged d s t i) (lc : l.es.length ≤ d.capacity (2*i))
    (rc : r.es.length ≤ d.capacity (2*i+1))
    (valid : ∀ p ∈ q, p.1 < l.es.length ∧ p.2 < r.es.length)
    (cur : Cursor d s i st q) : Cursor d t i st q := by
  obtain ⟨sel,xs,hd,ch,eq⟩ := cur
  refine ⟨by rw [g.selector,sel],xs,by rw [g.head,hd],Chain.congr ?_ ch,eq⟩
  intro j hj
  rw [eq] at valid
  have v := valid _ (List.mem_map_of_mem (f := fun k =>
    if (st+1)%2 = 0 then ((st-1)/2,k) else (k,(st-1)/2)) hj)
  apply fld_congr (g.child (2*i+st%2) (by omega) (by omega)).2
  rcases Nat.mod_two_eq_zero_or_one st with e|e
  · rw [e,Nat.add_zero]
    rw [if_neg (by omega)] at v
    exact v.1.trans_le lc
  · rw [e]
    rw [if_pos (by omega)] at v
    exact v.2.trans_le rc

theorem Unchanged.children {l r : PSt} {m : Nat} (g : Unchanged d s t i)
    (h : d.Valid) (il : 1 ≤ i) (ih : i < d.width) (hm : d.modulus i = m)
    (lc : l.es.length ≤ d.capacity (2*i)) (rc : r.es.length ≤ d.capacity (2*i+1))
    (q : Children d s i m l r) : Children d t i m l r := by
  have bounds := d.bounds
  subst m
  have hz : MEMORY_BYTES = 2^24 := rfl
  have ba := (h.2 i il ih).1
  obtain ⟨lo,up⟩ := WalkPlan.bucket_room h il ih
  have bl := WalkPlan.entry_room h (i := 2*i) (by omega) (by omega)
  have br := WalkPlan.entry_room h (i := 2*i+1) (by omega) (by omega)
  refine ⟨q.1.stage ba (by omega) (by decide) (by omega) ?_,
          q.2.stage ba (by omega) (by decide) (by omega) ?_⟩
  · rintro a (⟨a1,a2⟩|⟨a1,a2⟩)
    · exact (g.child _ le_rfl (by omega)).2 a a1 (by omega)
    · exact g.buckets a a1 a2
  · rintro a (⟨a1,a2⟩|⟨a1,a2⟩)
    · exact (g.child _ (by omega) le_rfl).2 a a1 (by omega)
    · exact g.buckets a a1 a2

def Below (d : WalkPlan) (s t : MachineState) (i : Nat) : Prop :=
  ∀ j, Sub i j → j < d.width → Unchanged d s t j

theorem Saved.frame {tip : Bool} {es : List PEnt} (a : Saved s (d.entry i) tip es)
    (le : es.length ≤ d.capacity i) (g : Eqr s t (d.entry i) (d.entry i+24*d.capacity i)) :
    Saved t (d.entry i) tip es :=
  (payload_of_mem g).entries (by simpa using le) a

theorem TreeAt.frame {ends : List (List Node)} {tr : Tr} {k x : Nat} {st : PSt}
    (a : TreeAt d s tr i st) (h : d.Valid) (rows : Rows d s ends tr i k x)
    (ev : Even tr st) (idx : Indexed st) (g : Below d s t i)
    (cnt : countAt t (stateAddr i) = countAt s (stateAddr i))
    (slab : Eqr s t (d.entry i) (d.entry i+24*d.capacity i)) :
    TreeAt d t tr i st := by
  induction tr generalizing i st k x with
  | tip n =>
    cases st with
    | join => exact a.elim
    | tip es =>
      have le := (a.saved rows ev).2.1
      exact ⟨cnt.trans a.1,a.2.frame le slab⟩
  | join m n l r hl hr =>
    cases st with
    | tip => exact a.elim
    | join es u v step q =>
      have le := (a.saved rows ev).2.1
      obtain ⟨il,ih,_,mod,_,_,_,rl,rr⟩ := rows
      obtain ⟨c,rec',cur,ch,al,ar⟩ := a
      obtain ⟨_,_,_,el,er⟩ := ev
      obtain ⟨ok,_,xl,xr⟩ := idx
      have lc := (al.saved rl el).2.1
      have rc := (ar.saved rr er).2.1
      have gi := g i (Sub.reflZ i) ih
      have gl := gi.child (2*i) le_rfl (by omega)
      have gr := gi.child (2*i+1) (by omega) le_rfl
      exact ⟨cnt.trans c,rec'.frame le slab,gi.cursor lc rc ok cur,gi.children h il ih mod lc rc ch,
        hl al rl el xl (fun j sub => g j (Sub.upZ (e := 0) (by decide) sub)) gl.1 gl.2,
        hr ar rr er xr (fun j sub => g j (Sub.upZ (e := 1) (by decide) sub)) gr.1 gr.2⟩

structure Fixed (d : WalkPlan) (s t : MachineState) : Prop where
  root : countAt t (stateAddr 1) = countAt s (stateAddr 1)
  row : ∀ j < 2*d.width, ∀ off < 64, off < 24 ∨ 40 ≤ off →
    t.getMem (BitVec.ofNat 64 (stateAddr j+off)) = s.getMem (BitVec.ofNat 64 (stateAddr j+off))
  tree : t.getMem 0x1008 = s.getMem 0x1008
  mem : MemEqOutside [(0x1000,0x1060),(0x40000,d.rowEnd),(0x700000,d.limit)] s t
  regs : ∀ r ∈ [Reg.x2,.x18,.x22,.x23,.x20], t.getReg r = s.getReg r

theorem Fixed.trans (a : Fixed d s t) (b : Fixed d t u) : Fixed d s u :=
  ⟨b.root.trans a.root,fun j hj k hk g => (b.row j hj k hk g).trans (a.row j hj k hk g),
    b.tree.trans a.tree,fun p hp => (b.mem p hp).trans (a.mem p hp),
    fun r hr => (b.regs r hr).trans (a.regs r hr)⟩

structure RowFrame (d : WalkPlan) (s t : MachineState) : Prop where
  row : ∀ j < 2*d.width, ∀ off < 64, off < 24 ∨ 40 ≤ off →
    t.getMem (BitVec.ofNat 64 (stateAddr j+off)) = s.getMem (BitVec.ofNat 64 (stateAddr j+off))
  read : ∀ z, 0xd4000 ≤ z → z < 0x100000 →
    t.getMem (BitVec.ofNat 64 z) = s.getMem (BitVec.ofNat 64 z)

theorem Fixed.inputs (f : Fixed d s t) : RowFrame d s t := by
  refine ⟨f.row,?_⟩
  intro z lo up
  have bounds := d.bounds
  apply f.mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  omega

theorem RowFrame.rows (f : RowFrame d s t) {ends : List (List Node)} {tr : Tr} {k x : Nat}
    (a : Rows d s ends tr i k x) : Rows d t ends tr i k x := by
  have bounds := d.bounds
  induction tr generalizing i k x with
  | tip n =>
    obtain ⟨il,ih,cap,lf,hdr,ptr,len,nds⟩ := a
    refine ⟨il,ih,cap,lf,(f.row i ih 16 (by decide) (by decide)).trans hdr,
      (f.row i ih 40 (by decide) (by decide)).trans ptr,len,?_⟩
    intro j hj
    have g := nds j hj
    have read := f.read
    unfold NodeAt at g ⊢
    rw [bv_ofNat_add _ 8,bv_ofNat_add _ 16] at g ⊢
    rw [read _ (by omega) (by omega),read _ (by omega) (by omega),read _ (by omega) (by omega)]
    exact g
  | join m n l r hl hr =>
    obtain ⟨il,ih,cap,mod,row,z,hdr,rl,rr⟩ := a
    have g := f.row i (by omega)
    exact ⟨il,ih,cap,mod,⟨row.align,row.bound,by rw [show t.getMem (BitVec.ofNat 64 (stateAddr i)) = _ from g 0 (by decide) (by decide)]; exact row.modulus,
      by rw [g 8 (by decide) (by decide)]; exact row.buckets,
      by rw [g 48 (by decide) (by decide)]; exact row.radix⟩,
      (g 40 (by decide) (by decide)).trans z,fun h => (g 16 (by decide) (by decide)).trans (hdr h),
      hl rl,hr rr⟩

theorem RowFrame.descriptors (f : RowFrame d s t) {ends : List (List Node)}
    (a : WalkPlan.Descriptors d s ends) : WalkPlan.Descriptors d t ends := by
  refine ⟨f.rows a.1,fun j lo hi => ?_⟩
  have z : t.getMem (BitVec.ofNat 64 (stateAddr j)) = s.getMem (BitVec.ofNat 64 (stateAddr j)) :=
    f.row j hi 0 (by decide) (by decide)
  rw [z,f.row j hi 8 (by decide) (by decide)]
  exact a.2 j lo hi

theorem Fixed.rows (f : Fixed d s t) {ends : List (List Node)} {tr : Tr} {k x : Nat}
    (a : Rows d s ends tr i k x) : Rows d t ends tr i k x :=
  f.inputs.rows a

theorem Fixed.descriptors (f : Fixed d s t) {ends : List (List Node)}
    (a : WalkPlan.Descriptors d s ends) : WalkPlan.Descriptors d t ends :=
  f.inputs.descriptors a

theorem WalkPlan.slab_before (h : d.Valid) {j : Nat} (il : 2 ≤ i) (ij : i < j) (jh : j < 2*d.width) :
    d.entry i+24*d.capacity i ≤ d.entry j := by
  induction j,ij using Nat.le_induction with
  | base => simpa [show i ≠ (2*d.width-1) by omega] using (h.1 i il (by omega)).2.2.2.2
  | succ j le ih =>
    have step := (h.1 j (by omega) (by omega)).2.2.2.2
    rw [if_neg (by omega)] at step
    exact (ih (by omega)).trans ((Nat.le_add_right ..).trans step)

theorem WalkPlan.buckets_before (h : d.Valid) {j : Nat} (il : 1 ≤ i) (ij : i < j) (jh : j < d.width) :
    d.bucket i+8*d.modulus i ≤ d.bucket j := by
  induction j,ij using Nat.le_induction with
  | base => simpa [show i ≠ (d.width-1) by omega] using (h.2 i il (by omega)).2.2.2
  | succ j le ih =>
    have step := (h.2 j (by omega) (by omega)).2.2.2
    rw [if_neg (by omega)] at step
    exact (ih (by omega)).trans ((Nat.le_add_right ..).trans step)

def putRange (d : WalkPlan) (i j n : Nat) : List (Nat × Nat) :=
  [(stateAddr j+24,stateAddr j+32),(stateAddr i+24,stateAddr i+40),
   (d.entry j,d.entry j+24*n),(d.bucket i,d.bucket i+8*d.modulus i)]

structure WriteBack (d : WalkPlan) (s t : MachineState) (i j n : Nat) : Prop where
  mem : MemEqOutside (putRange d i j n) s t
  regs : RegsPreserved [.x6,.x7,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x28,.x29] s t
  sel : extractWord32 (t.getMem (BitVec.ofNat 64 (stateAddr j+24))) 1 =
    extractWord32 (s.getMem (BitVec.ofNat 64 (stateAddr j+24))) 1
  cnt : countAt t (stateAddr i) = countAt s (stateAddr i)

variable {j n : Nat}

theorem WriteBack.fixed (w : WriteBack d s t i j n) (h : d.Valid)
    (il : 1 ≤ i) (ih : i < d.width) (jl : 2*i ≤ j) (jh : j ≤ 2*i+1) (le : n ≤ d.capacity j) :
    Fixed d s t := by
  have bounds := d.bounds
  have a := (h.1 j (by omega) (by omega)).2.1
  have b := WalkPlan.entry_room h (i := j) (by omega) (by omega)
  obtain ⟨c,e⟩ := WalkPlan.bucket_room h il ih
  refine ⟨?_,?_,?_,?_,fun r hr => w.regs r ((by decide : ∀ r ∈ [Reg.x2,.x18,.x22,.x23,.x20],
    r ∉ [Reg.x6,.x7,.x8,.x9,.x13,.x14,.x15,.x16,.x17,.x28,.x29]) r hr)⟩
  · by_cases eq : i = 1
    · exact eq ▸ w.cnt
    unfold countAt
    apply congrArg (fun x => (extractWord32 x 0).toNat)
    apply w.mem
    simp only [putRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro l hl off ho bound
    apply w.mem
    simp only [putRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · apply w.mem
    simp only [putRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
    omega
  · intro p hp
    apply w.mem
    simp only [putRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr] at hp ⊢
    omega

theorem WriteBack.other (w : WriteBack d s t i j n) (h : d.Valid)
    (il : 1 ≤ i) (ih : i < d.width) (jl : 2*i ≤ j) (jh : j ≤ 2*i+1) (le : n ≤ d.capacity j)
    (k : Nat) (kl : 1 ≤ k) (kh : k < d.width) (ne : k ≠ i) : Unchanged d s t k := by
  have bounds := d.bounds
  have a := (h.1 j (by omega) (by omega)).2.1
  have b := WalkPlan.entry_room h (i := j) (by omega) (by omega)
  obtain ⟨c,e⟩ := WalkPlan.bucket_room h il ih
  have read (x : Nat) (hx : x < 2^64)
      (g : (x < stateAddr j+24 ∨ stateAddr j+32 ≤ x) ∧
        (x < stateAddr i+24 ∨ stateAddr i+40 ≤ x) ∧
        (x < d.entry j ∨ d.entry j+24*n ≤ x) ∧
        (x < d.bucket i ∨ d.bucket i+8*d.modulus i ≤ x)) :
      t.getMem (BitVec.ofNat 64 x) = s.getMem (BitVec.ofNat 64 x) := by
    apply w.mem
    rw [bv_ofNat_toNat_of_lt hx]
    simpa [putRange] using g
  unfold stateAddr at read
  constructor
  · by_cases eq : k = j
    · exact eq.symm ▸ w.sel
    unfold stateAddr
    rw [read _ (by omega) (by omega)]
  · unfold stateAddr
    exact read _ (by omega) (by omega)
  · obtain ⟨lo,up⟩ := WalkPlan.bucket_room h kl kh
    have sep : d.bucket i+8*d.modulus i ≤ d.bucket k ∨ d.bucket k+8*d.modulus k ≤ d.bucket i := by
      rcases lt_or_gt_of_ne ne with g|g
      · exact Or.inr (WalkPlan.buckets_before h kl g ih)
      · exact Or.inl (WalkPlan.buckets_before h il g kh)
    intro x xl xh
    exact read x (by omega) (by omega)
  · intro l ll lh
    have hl := (h.1 l (by omega) (by omega)).2.1
    have hu := WalkPlan.entry_room h (i := l) (by omega) (by omega)
    have sep : d.entry j+24*d.capacity j ≤ d.entry l ∨ d.entry l+24*d.capacity l ≤ d.entry j := by
      rcases lt_or_gt_of_ne (show l ≠ j by omega) with g|g
      · exact Or.inr (WalkPlan.slab_before h (by omega) g (by omega))
      · exact Or.inl (WalkPlan.slab_before h (by omega) g (by omega))
    constructor
    · by_cases eq : l = i
      · exact eq.symm ▸ w.cnt
      unfold countAt stateAddr
      rw [read _ (by omega) (by omega)]
    · intro x xl xh
      exact read x (by omega) (by omega)

theorem Queues.same {b m side eb : Nat} {es : List PEnt} (a : Queues s b m side eb es n)
    (g : ∀ p, t.getMem p = s.getMem p) : Queues t b m side eb es n := by
  intro x hx
  obtain ⟨hd,tl,ch⟩ := a x hx
  refine ⟨?_,?_,Chain.congr (fun _ _ => by unfold fld lw; rw [g]) ch⟩
  · rw [MachineState.getHalfword,g]; exact hd
  · rw [MachineState.getHalfword,g]; exact tl

theorem even_and {x : BitVec 64} (h : x.toNat % 2 = 0) : x &&& ~~~1#64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  by_cases i0 : i = 0
  · subst i0
    have : x.getLsbD 0 = false := by
      rw [BitVec.getLsbD, Nat.testBit_zero]; simp [h]
    simp only [BitVec.getLsbD_one, this]; simp
  · simp [hi, i0]

theorem four_add {p : BitVec 64} (h4 : p.toNat % 4 = 0) (hz : p.toNat + 4 < 2^64) :
    (p+4#64).toNat % 2 = 0 := by
  rw [BitVec.toNat_add]; simp; omega

theorem put_back (hc : CodeAt im pc walkCode) {S : Word} (ht : WalkTail im pc S)
    (hp : s.pc = pc+372) (link : s.getReg .x20 = pc+428) (h : d.Valid)
    (il : 1 ≤ i) (ih : i < d.width) {st : Nat} {tip : Bool} {es ds : List PEnt} {e : PEnt}
    (room : es.length < d.capacity (2*i+st%2))
    (input : PutInput s i st (d.modulus i) (d.bucket i) (d.entry (2*i+st%2))
      (d.entry (2*i+(1-st%2))) tip es ds e) :
    let j := 2*i+st%2
    let l := 2*i+(1-st%2)
    ∃ t k, (k = 7 ∨ k = 13) ∧ Steps im s (39+k) (51+k) t ∧ t.pc = pc ∧ Here t i ∧
      WriteBack d s t i j (es.length+1) ∧ Fixed d s t ∧ Outside d s t i ∧
      (∀ a, 1 ≤ a → a < d.width → a ≠ i → Unchanged d s t a) ∧
      countAt t (stateAddr j) = es.length+1 ∧ Saved t (d.entry j) tip (es++[e]) ∧
      Queues t (d.bucket i) (d.modulus i) (st%2) (d.entry j) (es++[e]) (es.length+1) ∧
      Queues t (d.bucket i) (d.modulus i) (1-st%2) (d.entry l) ds ds.length ∧
      Cursor d t i (st+1) (putPairs (d.modulus i) st (es++[e]) ds) := by
  have bounds := d.bounds
  intro j l
  have cc : CodeAt im (pc+372) countCode := CodeAt.sub hc 93 9 (by decide)
  have chd : CodeAt im (pc+372+36) saveHeadCode := by
    have z := CodeAt.sub hc 102 3 (by decide)
    rwa [show pc+BitVec.ofNat 64 (4*102) = pc+372+36 by rw [BitVec.add_assoc]; rfl] at z
  have ca : CodeAt im (pc+372+56) ascendCode := by
    have z := CodeAt.sub ht.tail 1 4 (by decide)
    rwa [show pc+424+BitVec.ofNat 64 (4*1) = pc+372+56 by
      rw [BitVec.add_assoc,BitVec.add_assoc]; rfl] at z
  have cf : CodeAt im (pc+372+72) readPublishCode := by
    have z := CodeAt.sub ht.tail 5 32 (by decide)
    rwa [show pc+424+BitVec.ofNat 64 (4*5) = pc+372+72 by
      rw [BitVec.add_assoc,BitVec.add_assoc]; rfl] at z
  have sv : SaveS im (pc+372+36) (pc+372+56) 7 True :=
    save_jump chd ht.stub (fun s q => ht.jump s (by rw [q,BitVec.add_assoc,BitVec.add_assoc]; rfl))
      (by
        rw [show pc+372+56 = pc+424+4#64 by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl]
        exact even_and (four_add ht.tail.2.1
          (by have := ht.tail.2.2.1; simp only [show walkTailCode.length = 38 from rfl] at this; omega)))
  obtain ⟨u,k,hk,ru,pu,gu,x8,x9,cnt,sel,mu,save,own,opp,count,wait⟩ :=
    put_core cc sv ca cf s i st _ _ _ _ tip es ds e hp
      (fun _ => by rw [link,BitVec.add_assoc]; rfl) input
  rw [BitVec.add_assoc] at pu
  obtain ⟨v,rv,pv,gv,mv⟩ := loop_run ht u pu
  have wr : WriteBack d s v i j (es.length+1) :=
    ⟨fun p hp => (mv p).trans (mu p hp),gu.trans gv (by decide) (by decide),
     by rw [mv]; exact sel,by unfold countAt; rw [mv]; exact count⟩
  have jl : 2*i ≤ j := by unfold j; omega
  have jh : j ≤ 2*i+1 := by unfold j; omega
  have fixed := wr.fixed h il ih jl jh room
  have other := wr.other h il ih jl jh room
  refine ⟨v,k,hk,?_,pv,⟨(gv _ (by decide)).trans x8,(gv _ (by decide)).trans x9,
    (fixed.regs _ (by decide)).trans input.base⟩,wr,fixed,
    fun a lo hi sub => other a lo hi (fun eq => sub (eq.symm ▸ Sub.reflZ i)),other,
    by unfold countAt; rw [mv]; exact cnt,save.same mv,own.same mv,opp.same mv,?_⟩
  · simpa only [Nat.add_right_comm _ k 1] using ru.trans rv
  · rw [input.len] at wait
    exact (pending_cursor wait).same mv

theorem ask_fixed (hi : i < 2*d.width) (reg : RegsPreserved askClob s t)
    (mem : MemEqOutside (joinRange i) s t) : Fixed d s t := by
  have bounds := d.bounds
  refine ⟨?_,?_,?_,?_,fun r hr => reg r ((by decide : ∀ r ∈ [Reg.x2,.x18,.x22,.x23,.x20],
    r ∉ askClob) r hr)⟩
  · unfold countAt
    apply congrArg (fun x => (extractWord32 x 0).toNat)
    apply mem
    simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro j hj off ho bound
    apply mem
    simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true,stateAddr]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · apply mem
    simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true,stateAddr]
    change (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104) ∧ (4104 < _ ∨ _ ≤ 4104)
    omega
  · intro p hp
    apply mem
    simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true,stateAddr] at hp ⊢
    omega

theorem TreeAt.reframe {ends : List (List Node)} {k x m cap st : Nat} {tl tr : Tr}
    {l r : PSt} {es : List PEnt} {old : List (Nat × Nat)}
    (at' : TreeAt d s (.join m cap tl tr) i (.join es l r st old))
    (h : d.Valid) (rows : Rows d s ends (.join m cap tl tr) i k x)
    (ev : Even (.join m cap tl tr) (.join es l r st old))
    (idx : Indexed (.join es l r st old)) (root : i = 1 → es = [])
    (read : ∀ a, 0x40000 ≤ a → a < 0xdad2a0 →
      a < stateAddr i+32 ∨ stateAddr i+40 ≤ a →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) :
    Outside d s t i ∧ countAt t (stateAddr i) = es.length ∧ Saved t (d.entry i) false es ∧
    Children d t i m l r ∧ TreeAt d t tl (2*i) l ∧ TreeAt d t tr (2*i+1) r := by
  have bounds := d.bounds
  have le := (at'.saved rows ev).2.1
  obtain ⟨il,ih,_,mod,_,_,_,rl,rr⟩ := rows
  obtain ⟨cnt,rec',_,ch,al,ar⟩ := at'
  obtain ⟨_,_,_,el,er⟩ := ev
  obtain ⟨_,_,xl,xr⟩ := idx
  unfold stateAddr at read
  have same (a : Nat) (lo : 0x700000 ≤ a) (up : a < d.limit) :=
    read a (by omega) (by omega) (by omega)
  have bd := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
  have slab (j : Nat) (jl : 2 ≤ j) (jh : j < 2*d.width) :
      Eqr s t (d.entry j) (d.entry j+24*d.capacity j) := by
    have := (h.1 j jl jh).2.1
    have := WalkPlan.entry_room h jl jh
    intro a l u
    exact same a (by omega) (by omega)
  have count (j : Nat) (jh : j < 2*d.width) : countAt t (stateAddr j) = countAt s (stateAddr j) := by
    unfold countAt stateAddr
    rw [read _ (by omega) (by omega) (by omega)]
  have first : 0x700000 ≤ d.bucket 1 := by
    have := (h.1 2 (by decide) (by omega)).2.1
    have := WalkPlan.entry_room h (i := 2) (by decide) (by omega)
    omega
  have other (j : Nat) (jl : 1 ≤ j) (jh : j < d.width) (ne : j ≠ i) : Unchanged d s t j := by
    constructor
    · unfold stateAddr
      rw [read _ (by omega) (by omega) (by omega)]
    · unfold stateAddr
      exact read _ (by omega) (by omega) (by omega)
    · obtain ⟨lo,up⟩ := WalkPlan.bucket_room h jl jh
      intro a l u
      exact same a (by omega) (by omega)
    · exact fun a l u => ⟨count a (by omega),slab a (by omega) (by omega)⟩
  have below (j : Nat) (g : i < j) : Below d s t j := by
    intro a sub hi
    have := sub.geZ
    exact other a (by omega) hi (by omega)
  refine ⟨fun a lo hi sub => other a lo hi (fun eq => sub (eq.symm ▸ Sub.reflZ i)),
    (count i (by omega)).trans cnt,?_,?_,
    al.frame h rl el xl (below _ (by omega)) (count _ (by omega)) (slab _ (by omega) (by omega)),
    ar.frame h rr er xr (below _ (by omega)) (count _ (by omega)) (slab _ (by omega) (by omega))⟩
  · by_cases eq : i = 1
    · simp [root eq,Saved,Entries,EntsAt]
    exact rec'.frame le (slab i (by omega) (by omega))
  · subst m
    have lc := (al.saved rl el).2.1
    have rc := (ar.saved rr er).2.1
    have hz : MEMORY_BYTES = 2^24 := rfl
    have ba := (h.2 i il ih).1
    obtain ⟨lo,up⟩ := WalkPlan.bucket_room h il ih
    have bl := WalkPlan.entry_room h (i := 2*i) (by omega) (by omega)
    have br := WalkPlan.entry_room h (i := 2*i+1) (by omega) (by omega)
    refine ⟨ch.1.stage ba (by omega) (by decide) (by omega) ?_,
            ch.2.stage ba (by omega) (by decide) (by omega) ?_⟩
    · rintro a (⟨a1,a2⟩|⟨a1,a2⟩)
      · exact slab (2*i) (by omega) (by omega) a a1 (by omega)
      · exact same a (by omega) (by omega)
    · rintro a (⟨a1,a2⟩|⟨a1,a2⟩)
      · exact slab (2*i+1) (by omega) (by omega) a a1 (by omega)
      · exact same a (by omega) (by omega)

theorem TreeAt.replaceQueue {ends : List (List Node)} {k x m cap st : Nat} {tl tr : Tr}
    {l r : PSt} {es : List PEnt} {old q : List (Nat × Nat)}
    (at' : TreeAt d s (.join m cap tl tr) i (.join es l r st old))
    (h : d.Valid) (rows : Rows d s ends (.join m cap tl tr) i k x)
    (ev : Even (.join m cap tl tr) (.join es l r st old))
    (idx : Indexed (.join es l r st old)) (root : i = 1 → es = [])
    (read : ∀ a, 0x40000 ≤ a → a < 0xdad2a0 →
      a < stateAddr i+32 ∨ stateAddr i+40 ≤ a →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a)) (cur : Cursor d t i st q) :
    Outside d s t i ∧ TreeAt d t (.join m cap tl tr) i (.join es l r st q) := by
  obtain ⟨out,cnt,save,ch,al,ar⟩ := at'.reframe h rows ev idx root read
  exact ⟨out,cnt,save,cur,ch,al,ar⟩

theorem TreeAt.take {ends : List (List Node)} {k x m cap st : Nat} {tl tr : Tr}
    {l r : PSt} {es : List PEnt} {p : Nat × Nat} {q : List (Nat × Nat)}
    (at' : TreeAt d s (.join m cap tl tr) i (.join es l r st (p::q)))
    (h : d.Valid) (rows : Rows d s ends (.join m cap tl tr) i k x)
    (ev : Even (.join m cap tl tr) (.join es l r st (p::q)))
    (idx : Indexed (.join es l r st (p::q))) (root : i = 1 → es = [])
    (mem : MemEqOutside (joinRange i) s t) (cur : Cursor d t i st q) :
    Outside d s t i ∧ TreeAt d t (.join m cap tl tr) i (.join es l r st q) := by
  apply at'.replaceQueue h rows ev idx root _ cur
  intro a lo up g
  apply mem
  rw [bv_ofNat_toNat_of_lt (by omega)]
  simp only [joinRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true]
  omega

structure Filling (d : WalkPlan) (m n : Nat) (l r : Tr) (i : Nat) (es : List PEnt)
    (s : MachineState) (a : HalfP) : Prop where
  tree : TreeAt d s (.join m n l r) i (.join es a.l a.r a.s a.q)
  even : Even (.join m n l r) (.join es a.l a.r a.s a.q)
  refs : Indexed (.join es a.l a.r a.s a.q)

def FillPost (pc : Word) (d : WalkPlan) (m n : Nat) (l r : Tr) (i : Nat) (es : List PEnt)
    (s : MachineState) (a : HalfP) (u : MachineState) (y : Bool × HalfP) (cost calls : Nat) :=
  Fixed d s u ∧ Outside d s u i ∧ Filling d m n l r i es u y.2 ∧
  calls + Z.have' a.l + Z.have' a.r = Z.have' y.2.l + Z.have' y.2.r ∧
  if y.1 then cost ≤ 192*calls+2 ∧ u.pc = pc+160 ∧ y.2.q ≠ [] ∧ Here u i ∧
    (u.getReg .x6).toNat = headAt u i
  else cost ≤ 192*calls+12+max (Z.fz l) (Z.fz r) ∧ u.pc = pc+576 ∧ y.2.q = []

def FillOK (im : Image) (pc : Word) (d : WalkPlan) (ends : List (List Node))
    (m n : Nat) (l r : Tr) (i k x : Nat) : Prop :=
  ∀ (s : MachineState) (es : List PEnt) (a : HalfP) (fuel : Nat),
    l.cap+r.cap ≤ fuel+a.s → (i = 1 → es = []) →
    WalkPlan.Descriptors d s ends → Rows d s ends (.join m n l r) i k x →
    s.pc = pc → Here s i → s.getReg .x22 = 0x1000 → s.getReg .x23 = 135 →
    s.getReg .x20 = pc+428 →
    s.getMem 0x1008 = BitVec.ofNat 64 d.tree → Filling d m n l r i es s a →
    Amt im s (fillP m (nextP (htCtx d.layer d.tree ends) l (k-1) (2*x))
      (nextP (htCtx d.layer d.tree ends) r (k-1) (2*x+1)) fuel a)
      (192*(Z.most l+Z.most r-(Z.have' a.l+Z.have' a.r))+12+max (Z.fz l) (Z.fz r))
      (FillPost pc d m n l r i es s a)

theorem lazy_of_fill (hc : CodeAt im pc walkCode)
    (fill : ∀ (d : Plan) (ends : List (List Node)) (m n : Nat) (l r : Tr),
      d.Valid → Located 3 (.join m n l r) 1 9 0 → FillOK im pc d.top ends m n l r 1 9 0) :
    LazyTop im pc (pc+576) (pc+584) := by
  intro d ends m n l r s eq h hd hp x8 x9 x18 x22 x23 x20 tree _ _ a
  have loc : Located 3 (.join m n l r) 1 9 0 := eq ▸ located_top
  have rows : Rows d.top s ends (.join m n l r) 1 9 0 := eq ▸ hd.1
  have ini : Filling d.top m n l r 1 [] s ⟨PSt.init l,PSt.init r,0,[]⟩ :=
    ⟨a,Z.even_init (.join m n l r),indexed_init (.join m n l r)⟩
  have run := fill d ends m n l r h loc s [] _ (l.cap+r.cap) le_rfl (fun _ => rfl)
    hd rows hp ⟨x8,x9,x18⟩ x22 x23 x20 tree ini
  have bound := loc.failure
  rw [Z.fz] at bound
  have ml := Z.most_hard l
  have mr := Z.most_hard r
  simp only [Z.have_init,Nat.add_zero,Nat.sub_zero] at run
  rw [← bind_pure (fillP _ _ _ _ _)]
  refine Amt.bind run (by omega) ?_
  rintro u ⟨ok,b⟩ cost calls le ⟨f,_,⟨at',ev,idx⟩,num,exit⟩
  rw [Z.have_init,Z.have_init,Z.have_tot,Z.have_tot] at num
  have ev' := ev
  obtain ⟨_,ll,lr,el,er⟩ := ev
  have du := f.descriptors hd
  have base := (f.regs .x22 (by decide)).trans x22
  have zero := f.tree.trans tree
  cases ok with
  | false =>
    simp only [Bool.false_eq_true,if_false] at exit
    obtain ⟨bill,pu,empty⟩ := exit
    refine Amt.pure ⟨du,f.regs _ (by decide),(f.regs _ (by decide)).trans x18,base,
      (f.regs _ (by decide)).trans x23,f.mem,?_,ll,lr,el,er,by simpa using num,by omega,?_⟩
    · rw [empty,List.tail_nil]; rwa [empty] at at'
    · dsimp only; rw [empty]; exact pu
  | true =>
    simp only [if_true] at exit
    obtain ⟨bill,pu,ne,here,head⟩ := exit
    obtain ⟨bl,br,step,q⟩ := b
    cases q with
    | nil => exact absurd rfl ne
    | cons p q =>
      have ru := f.rows rows
      obtain ⟨t,z,hz,step',pt,lx,rx,reg,mem,cur,_⟩ :=
        take_run hc u pu h du ru at' ev' (idx.1 p List.mem_cons_self) (by decide)
          (by decide) here base zero head
      have out : MemEqOutside (joinRange 1) u t := by
        intro j hj
        apply mem
        simp only [joinRange,takeRange,askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,
          implies_true,and_true] at hj ⊢
        omega
      have fixed := f.trans (ask_fixed (d := d.top) (by change 1 < 824; decide) reg out)
      have next := (at'.take h ru ev' idx (fun _ => rfl) out cur).2
      refine (Amt.steps (k1 := 38) (K := 0) step' hz hz (Amt.pure ?_)).mono
        (by omega) (fun _ _ _ _ _ g => g)
      exact ⟨fixed.descriptors hd,fixed.regs _ (by decide),(fixed.regs _ (by decide)).trans x18,
        (fixed.regs _ (by decide)).trans x22,(fixed.regs _ (by decide)).trans x23,fixed.mem,
        next,ll,lr,el,er,by simpa using num,by omega,by simpa using pt,lx,rx⟩

theorem Unchanged.same (mem : ∀ a, t.getMem a = s.getMem a) : Unchanged d s t i :=
  ⟨by rw [mem],mem _,fun _ _ _ => mem _,fun _ _ _ =>
    ⟨by unfold countAt; rw [mem],fun _ _ _ => mem _⟩⟩

theorem Fixed.dispatch (mem : ∀ a, t.getMem a = s.getMem a)
    (reg : RegsPreserved [.x6,.x7,.x8,.x9] s t) : Fixed d s t :=
  ⟨by unfold countAt; rw [mem],fun _ _ _ _ _ => mem _,mem _,fun _ _ => mem _,fun r hr =>
    reg r ((by decide : ∀ r ∈ [Reg.x2,.x18,.x22,.x23,.x20],r ∉ [Reg.x6,.x7,.x8,.x9]) r hr)⟩

theorem Rows.cap {ends : List (List Node)} {k x : Nat} {l : Tr}
    (rows : Rows d s ends l i k x) : d.capacity i = l.cap := by
  cases l <;> exact rows.2.2.1

theorem Filling.same {ends : List (List Node)} {k x m n : Nat} {l r : Tr}
    {a : HalfP} {es : List PEnt}
    (f : Filling d m n l r i es s a) (h : d.Valid)
    (rows : Rows d s ends (.join m n l r) i k x) (mem : ∀ p, t.getMem p = s.getMem p) :
    Filling d m n l r i es t a :=
  ⟨f.tree.frame h rows f.even f.refs (fun _ _ _ => Unchanged.same mem)
    (by unfold countAt; rw [mem]) (fun _ _ _ => mem _),f.even,f.refs⟩

theorem fill_stop (hc : CodeAt im pc walkCode)
    {ends : List (List Node)} {m n k x fuel : Nat} {l r : Tr} {es : List PEnt} {a : HalfP}
    (h : d.Valid) (hd : WalkPlan.Descriptors d s ends) (rows : Rows d s ends (.join m n l r) i k x)
    (hp : s.pc = pc) (node : Here s i) (f : Filling d m n l r i es s a)
    (enough : l.cap+r.cap ≤ fuel+a.s)
    (stop : a.q ≠ [] ∨ fuel = 0 ∨
      d.capacity (2*i+a.s%2) ≤ countAt s (stateAddr (2*i+a.s%2))) :
    Amt im s (fillP m (nextP (htCtx d.layer d.tree ends) l (k-1) (2*x))
      (nextP (htCtx d.layer d.tree ends) r (k-1) (2*x+1)) fuel a)
      (192*(Z.most l+Z.most r-(Z.have' a.l+Z.have' a.r))+12+max (Z.fz l) (Z.fz r))
      (FillPost pc d m n l r i es s a) := by
  obtain ⟨u,run,reg,mem,exit⟩ := dispatch_run hc s hp hd rows.1 rows.2.1 node f.tree.2.2.1
  have fixed := Fixed.dispatch (d := d) mem reg
  have far : Outside d s u i := fun _ _ _ _ => Unchanged.same mem
  have fu := f.same h rows mem
  by_cases wait : a.q ≠ []
  · simp only [if_pos wait] at run exit
    have answer : fillP m (nextP (htCtx d.layer d.tree ends) l (k-1) (2*x))
        (nextP (htCtx d.layer d.tree ends) r (k-1) (2*x+1)) fuel a = pure (true,a) := by
      have empty : a.q.isEmpty = false := List.isEmpty_eq_false_iff.mpr wait
      cases fuel <;> simp [fillP,empty]
    rw [answer]
    refine (Amt.steps (k1 := 2) (K := 0) run le_rfl le_rfl (Amt.pure ?_)).mono
      (by omega) (fun _ _ _ _ _ g => g)
    exact ⟨fixed,far,fu,by simp,by simp only [if_true]; exact
      ⟨le_rfl,exit.1,wait,exit.2.1,by unfold headAt; rw [mem]; exact exit.2.2⟩⟩
  have empty : a.q = [] := not_not.mp wait
  obtain ⟨_,_,_,_,_,_,_,rl,rr⟩ := rows
  obtain ⟨_,ll,lr,el,er⟩ := f.even
  obtain ⟨_,_,_,_,al,ar⟩ := f.tree
  have left := (al.saved rl el).1
  have right := (ar.saved rr er).1
  have full : d.capacity (2*i+a.s%2) ≤ countAt s (stateAddr (2*i+a.s%2)) := by
    rcases stop with w|e|g
    · contradiction
    · have := Z.Even.capZ el
      have := Z.Even.capZ er
      rcases Nat.mod_two_eq_zero_or_one a.s with eq|eq
      · rw [eq,Nat.add_zero,rl.cap,left]; omega
      · rw [eq,rr.cap,right]; omega
    · exact g
  simp only [if_neg wait,if_neg (Nat.not_lt.mpr full)] at run exit
  have answer : fillP m (nextP (htCtx d.layer d.tree ends) l (k-1) (2*x))
      (nextP (htCtx d.layer d.tree ends) r (k-1) (2*x+1)) fuel a = pure (false,a) := by
    cases fuel with
    | zero => simp [fillP,empty]
    | succ fuel =>
      by_cases side : a.s%2 = 0
      · rw [side,Nat.add_zero,rl.cap,left] at full
        simp [fillP,empty,side,Z.next_full el full]
        rw [← empty]
      · rw [show a.s%2 = 1 by omega,rr.cap,right] at full
        simp [fillP,empty,side,Z.next_full er full]
        rw [← empty]
  rw [answer]
  refine (Amt.steps (k1 := 10) (K := 0) run le_rfl le_rfl (Amt.pure ?_)).mono
    (by omega) (fun _ _ _ _ _ g => g)
  exact ⟨fixed,far,fu,by simp,by simp only [Bool.false_eq_true,if_false]; exact
    ⟨by omega,exit.2,empty⟩⟩

def isLeaf : Tr → Bool
  | .tip _ => true
  | .join .. => false

def NextPost (pc : Word) (d : WalkPlan) (l : Tr) (i : Nat) (a : PSt)
    (s t : MachineState) (y : Bool × PSt) (cost calls : Nat) : Prop :=
  Fixed d s t ∧ Outside d s t i ∧ Even l y.2 ∧ Indexed y.2 ∧
  calls + Z.have' a = Z.have' y.2 ∧
  if y.1 then cost + 76 ≤ 192*calls ∧ t.pc = pc+372 ∧ Here t i ∧
    ∃ b e, y.2 = Z.push e b ∧ b.es = a.es ∧ Ready t (isLeaf l) b.es.length e ∧
      TreeAt d t l i b ∧ Even l b ∧ Indexed b
  else cost ≤ 192*calls+Z.fz l ∧ t.pc = pc+576 ∧ y.2.es = a.es ∧
    TreeAt d t l i y.2

def NextOK (im : Image) (pc : Word) (d : WalkPlan) (ends : List (List Node))
    (l : Tr) (i k x : Nat) : Prop :=
  ∀ (s : MachineState) (a : PSt), WalkPlan.Descriptors d s ends → Rows d s ends l i k x →
    s.pc = (if s.getMem (BitVec.ofNat 64 (stateAddr i+40)) = 0 then pc else pc+48) →
    Here s i → s.getReg .x6 = BitVec.ofNat 64 a.es.length →
    s.getReg .x7 = s.getMem (BitVec.ofNat 64 (stateAddr i+40)) →
    s.getReg .x22 = 0x1000 → s.getReg .x23 = 135 → s.getReg .x20 = pc+428 →
    s.getMem 0x1008 = BitVec.ofNat 64 d.tree →
    TreeAt d s l i a → Even l a → Indexed a → a.es.length < l.cap →
    Amt im s (nextP (htCtx d.layer d.tree ends) l k x a) (192*(Z.most l-Z.have' a)+Z.fz l)
      (NextPost pc d l i a s)

theorem next_tip (hc : CodeAt im pc walkCode) {ends : List (List Node)} {k x n : Nat}
    (loc : Located d.layer (.tip n) i k x) (h : d.Valid) :
    NextOK im pc d ends (.tip n) i k x := by
  have bounds := d.bounds
  intro s a hd rows hp node num ptr base m _ tree at' ev idx lt
  cases a with
  | join => exact at'.elim
  | tip es =>
    obtain ⟨rfl',branch⟩ := loc.tip
    subst n
    change es.length < mNonce d.layer at lt
    have hnonce : mNonce d.layer ≤ 8 := by
      exact (by decide : ∀ l < 4, mNonce l ≤ 8) _ d.layer.isLt
    have rr := rows
    obtain ⟨lo,hi,_,lf,_,pn,_⟩ := rr
    have nz : s.getMem (BitVec.ofNat 64 (stateAddr i+40)) ≠ 0 := by
      rw [pn]
      intro e
      have c := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega)] at c
      change _ = 0 at c
      omega
    rw [if_neg nz] at hp
    rw [nextP,if_pos lt]
    have z := tip_run hc s hp (n := es.length) rows branch (by omega) node base m tree num ptr
    simp only [Z.most,Z.have',Z.fz]
    refine Amt.bind z (by omega) ?_
    rintro t e cost calls le ⟨rfl,pt,ready,reg,mem⟩
    have fixed := ask_fixed (d := d) hi reg (i := i) (fun j hj => mem j (fun x hx => hj x (List.mem_cons_of_mem _ hx)))
    have eq (a : Nat) (l : 0x40000 ≤ a) (u : a < 2^64) :
        t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := by
      apply mem
      rw [bv_ofNat_toNat_of_lt u]
      simp only [askRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      omega
    have b := (WalkPlan.bucket_room h (i := 1) le_rfl (by omega)).2
    have slab (j : Nat) (jl : 2 ≤ j) (jh : j < 2*d.width) :
        Eqr s t (d.entry j) (d.entry j+24*d.capacity j) := by
      have := (h.1 j jl jh).2.1
      have := WalkPlan.entry_room h jl jh
      intro a l u
      exact eq a (by omega) (by omega)
    have cnt (j : Nat) (jh : j < 2*d.width) : countAt t (stateAddr j) = countAt s (stateAddr j) := by
      unfold countAt stateAddr
      rw [eq _ (by omega) (by omega)]
    have far : Outside d s t i := by
      intro j jl jh _
      have := (h.1 2 (by decide) (by omega)).2.1
      have := WalkPlan.entry_room h (i := 2) (by decide) (by omega)
      obtain ⟨lb,ub⟩ := WalkPlan.bucket_room h jl jh
      refine ⟨?_,?_,fun a l u => eq a (by omega) (by omega),fun a l u =>
        ⟨cnt a (by omega),slab a (by omega) (by omega)⟩⟩
      · unfold stateAddr; rw [eq _ (by omega) (by omega)]
      · unfold stateAddr; exact eq _ (by omega) (by omega)
    have saved := at'.2.frame (show es.length ≤ d.capacity i by rw [rows.cap]; exact ev)
      (slab i (by omega) hi)
    refine Amt.pure ⟨fixed,far,by simp [Even]; omega,True.intro,by simp [Z.have',Nat.add_comm],?_⟩
    exact ⟨by omega,pt,node.keep reg (by decide),.tip es,e,rfl,rfl,ready,
      ⟨(cnt i hi).trans at'.1,saved⟩,ev,idx⟩

theorem next_join (hc : CodeAt im pc walkCode) {ends : List (List Node)}
    {m n k x : Nat} {l r : Tr} (il : 2 ≤ i)
    (loc : Located d.layer (.join m n l r) i k x) (h : d.Valid)
    (fill : FillOK im pc d ends m n l r i k x) :
    NextOK im pc d ends (.join m n l r) i k x := by
  have bounds := d.bounds
  intro s a hd rows hp node num ptr base m135 link tree at' ev idx lt
  cases a with
  | tip => exact at'.elim
  | join es u v st q =>
    change es.length < n at lt
    have hut := Z.Even.mostZ ev.2.2.2.1
    have hvt := Z.Even.mostZ ev.2.2.2.2
    rw [rows.2.2.2.2.2.1,if_pos rfl] at hp
    have run := fill s es ⟨u,v,st,q⟩ (l.cap+r.cap) (by omega) (by omega)
      hd rows hp node base m135 link tree ⟨at',ev,idx⟩
    rw [nextP,if_pos lt]
    simp only [Z.most,Z.have',Z.fz] at run ⊢
    refine Amt.bind run (by omega) ?_
    rintro t ⟨ok,⟨a,b,j,qs⟩⟩ cost calls le ⟨f,far,⟨atT,evT,idxT⟩,num,exit⟩
    dsimp only at atT evT idxT num exit
    cases ok with
    | false =>
      simp only [Bool.false_eq_true,if_false] at exit
      exact Amt.pure ⟨f,far,evT,idxT,by simp only [Z.have']; omega,by
        simp only [Bool.false_eq_true,if_false,Z.fz]
        exact ⟨by have := exit.1; omega,exit.2.1,rfl,atT⟩⟩
    | true =>
      simp only [if_true] at exit
      obtain ⟨bill,pt,ne,here,head⟩ := exit
      cases qs with
      | nil => exact absurd rfl ne
      | cons p rest =>
        have rt := f.rows rows
        have z := join_run hc t pt h (f.descriptors hd) rt atT evT (idxT.1 p List.mem_cons_self)
          loc.1 (by have := loc.2.1; have := rows.2.1; omega) (by omega) loc.join.2.1 here
          ((f.regs _ (by decide)).trans base) ((f.regs _ (by decide)).trans m135)
          (f.tree.trans tree) head
        have ha := Z.Even.mostZ evT.2.2.2.1
        have hb := Z.Even.mostZ evT.2.2.2.2
        refine Amt.bind z (by omega) ?_
        rintro w e fee blocks low ⟨rfl,pw,ready,li,ri,reg,mem,cur⟩
        obtain ⟨far',atW⟩ := atT.take h rt evT idxT (by omega) mem cur
        have ff := f.trans (ask_fixed (d := d) (i := i) (by have := rows.2.1; omega) reg mem)
        refine Amt.pure ⟨ff,far.trans far',⟨by simp; omega,evT.2⟩,idxT.pop e li ri,
          by simp only [Z.have',List.length_append,List.length_cons,List.length_nil]; omega,?_⟩
        exact ⟨by omega,pw,here.keep reg (by decide),.join es a b j rest,e,rfl,rfl,ready,
          atW,⟨evT.1,evT.2⟩,⟨fun g hg => idxT.1 g (List.mem_cons_of_mem _ hg),idxT.2⟩⟩

theorem TreeAt.records {l : Tr} {a : PSt} (g : TreeAt d s l i a) :
    Saved s (d.entry i) (isLeaf l) a.es := by
  cases l <;> cases a
  · exact g.2
  · exact g.elim
  · exact g.elim
  · exact g.2.1

theorem TreeAt.push {ends : List (List Node)} {k x : Nat} {l : Tr} {a : PSt} {e : PEnt}
    (g : TreeAt d s l i a) (h : d.Valid) (rows : Rows d s ends l i k x)
    (ev : Even l a) (idx : Indexed a) (below : Below d s t i)
    (cnt : countAt t (stateAddr i) = a.es.length+1)
    (saved : Saved t (d.entry i) (isLeaf l) (a.es++[e])) : TreeAt d t l i (Z.push e a) := by
  cases l with
  | tip =>
    cases a with
    | tip es => exact ⟨by simpa [PSt.es] using cnt,saved⟩
    | join => exact g.elim
  | join m n l r =>
    cases a with
    | tip => exact g.elim
    | join es u v j q =>
      obtain ⟨il,ih,_,mod,_,_,_,rl,rr⟩ := rows
      obtain ⟨_,_,cur,ch,al,ar⟩ := g
      obtain ⟨_,_,_,el,er⟩ := ev
      obtain ⟨ok,_,xl,xr⟩ := idx
      have lc := (al.saved rl el).2.1
      have rc := (ar.saved rr er).2.1
      have gi := below i (Sub.reflZ i) ih
      have gl := gi.child (2*i) le_rfl (by omega)
      have gr := gi.child (2*i+1) (by omega) le_rfl
      refine ⟨?_,saved,gi.cursor lc rc ok cur,gi.children h il ih mod lc rc ch,
        al.frame h rl el xl (fun j sub => below j (Sub.upZ (e := 0) (by decide) sub)) gl.1 gl.2,
        ar.frame h rr er xr (fun j sub => below j (Sub.upZ (e := 1) (by decide) sub)) gr.1 gr.2⟩
      simpa [PSt.es] using cnt

theorem WriteBack.sibling {a b len : Nat} (w : WriteBack d s t i a len)
    (h : d.Valid) (il : 1 ≤ i) (ih : i < d.width) (al : 2*i ≤ a) (ah : a ≤ 2*i+1)
    (bl : 2*i ≤ b) (bh : b ≤ 2*i+1) (ne : b ≠ a) (room : len ≤ d.capacity a) :
    countAt t (stateAddr b) = countAt s (stateAddr b) ∧
    Eqr s t (d.entry b) (d.entry b+24*d.capacity b) := by
  have bounds := d.bounds
  have := (h.1 a (by omega) (by omega)).2.1
  have := (h.1 b (by omega) (by omega)).2.1
  have := WalkPlan.entry_room h (i := a) (by omega) (by omega)
  have := WalkPlan.entry_room h (i := b) (by omega) (by omega)
  obtain ⟨lo,hi⟩ := WalkPlan.bucket_room h il ih
  have sep : d.entry a+24*d.capacity a ≤ d.entry b ∨ d.entry b+24*d.capacity b ≤ d.entry a := by
    rcases lt_or_gt_of_ne ne with g|g
    · exact Or.inr (WalkPlan.slab_before h (by omega) g (by omega))
    · exact Or.inl (WalkPlan.slab_before h (by omega) g (by omega))
  constructor
  · unfold countAt
    apply congrArg (fun x => (extractWord32 x 0).toNat)
    apply w.mem
    simp only [putRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega
  · intro j jl jh
    apply w.mem
    simp only [putRange,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,stateAddr]
    rw [bv_ofNat_toNat_of_lt (by omega)]
    omega

theorem keep_saved {es : List PEnt} (il : 1 ≤ i) (ih : i < d.width) (root : i = 1 → es = [])
    (cnt : countAt s (stateAddr i) = es.length) (saved : Saved s (d.entry i) false es)
    (le : es.length ≤ d.capacity i) (far : Outside d s t i)
    (eq : i = 1 → countAt t (stateAddr i) = countAt s (stateAddr i)) :
    countAt t (stateAddr i) = es.length ∧ Saved t (d.entry i) false es := by
  by_cases e : i = 1
  · exact ⟨(eq e).trans cnt,by simp [root e,Saved,Entries,EntsAt]⟩
  have g := far (i/2) (by omega) (by omega) (fun sub => by have := sub.geZ; omega)
  have r := g.child i (by omega) (by omega)
  exact ⟨r.1.trans cnt,saved.frame le r.2⟩

theorem Filling.change {ends : List (List Node)} {k x m n : Nat} {l r : Tr}
    {a : HalfP} {es : List PEnt} {b c : PSt} (f : Filling d m n l r i es s a)
    (h : d.Valid) (rows : Rows d s ends (.join m n l r) i k x)
    (root : i = 1 → es = []) (empty : a.q = [])
    (fixed : Fixed d s t) (far : Outside d s t i) (g : Unchanged d s t i)
    (bl : b.es.length = a.l.es.length) (cr : c.es.length = a.r.es.length)
    (eb : Even l b) (ec : Even r c) (ib : Indexed b) (ic : Indexed c)
    (tb : TreeAt d t l (2*i) b) (tc : TreeAt d t r (2*i+1) c)
    (lb : b.es = a.l.es) (rc : c.es = a.r.es) :
    Filling d m n l r i es t ⟨b,c,a.s,[]⟩ := by
  have le := (f.tree.saved rows f.even).2.1
  obtain ⟨il,ih,_,mod,_,_,_,rl,rr⟩ := rows
  obtain ⟨⟨cnt,sv,cur,ch,al,ar⟩,⟨en,ll,lr,el,er⟩,⟨valid,old,_,_⟩⟩ := f
  obtain ⟨cnt',sv'⟩ := keep_saved il ih root cnt sv le far (fun e => e.symm ▸ fixed.root)
  have lc := (al.saved rl el).2.1
  have dr := (ar.saved rr er).2.1
  refine ⟨⟨cnt',sv',empty ▸ g.cursor lc dr valid cur,?_,tb,tc⟩,
    ⟨en,bl.trans ll,cr.trans lr,eb,ec⟩,⟨by simp,?_,ib,ic⟩⟩
  · have z := g.children h il ih mod lc dr ch
    simpa only [Children,lb,rc] using z
  · simpa only [bl,cr] using old

def advance (m : Nat) (a b : PSt) (st : Nat) : HalfP :=
  ⟨a,b,st+1,newP m a.es b.es st⟩

theorem Filling.left (hc : CodeAt im pc walkCode) {S : Word} (ht : WalkTail im pc S)
    {ends : List (List Node)} {k x m n st : Nat} {l r : Tr}
    {a b : PSt} {es : List PEnt} {e : PEnt}
    (f : Filling d m n l r i es s ⟨a,b,st,[]⟩)
    (h : d.Valid) (hd : WalkPlan.Descriptors d s ends) (rows : Rows d s ends (.join m n l r) i k x)
    (root : i = 1 → es = []) (side : st%2 = 0)
    (hp : s.pc = pc+372) (link : s.getReg .x20 = pc+428) (here : Here s (2*i)) (ready : Ready s (isLeaf l) a.es.length e)
    (ev : Even l (Z.push e a)) (idx : Indexed (Z.push e a)) :
    ∃ t c, c ≤ 64 ∧ Steps im s (c-12) c t ∧ t.pc = pc ∧ Here t i ∧
      Fixed d s t ∧ Outside d s t i ∧ Filling d m n l r i es t (advance m (Z.push e a) b st) := by
  have le := (f.tree.saved rows f.even).2.1
  obtain ⟨il,ih,_,mod,row,_,_,rl,rr⟩ := rows
  subst m
  obtain ⟨⟨cnt,sv,_,⟨ql,qr⟩,al,ar⟩,⟨en,ll,lr,el,er⟩,⟨_,old,xl,xr⟩⟩ := f
  dsimp only at ll lr el er old xl xr al ar ql qr
  have room := Z.Even.capZ ev
  rw [Z.push_es,List.length_append,← rl.cap] at room
  have room' : a.es.length < d.capacity (2*i+st%2) := by simp [side]; simpa using room
  have limit := (ar.saved rr er).2.1
  have inp := WalkPlan.put_input h il ih hd row (st := st) (es := a.es) (ds := b.es)
    (e := e) (tip := isLeaf l) (by omega) (by omega) here.base
    ready.valid ready.top ready.low ready.high ready.left ready.right ready.tags room'
  simp only [side,Nat.add_zero,show 1-0 = 1 from rfl] at inp
  have input := inp limit here.id here.row (al.saved rl el).1 al.records ql qr
  have steps := put_back (st := st) (es := a.es) (ds := b.es) (e := e) (tip := isLeaf l)
    hc ht hp link h il ih room'
  simp only [side,Nat.add_zero,show 1-0 = 1 from rfl,putPairs,if_true] at steps
  obtain ⟨t,c,fee,run,pt,hp',w,fix,far,other,count,saved,own,opp,wait⟩ := steps input
  have below (j : Nat) (g : i < j) : Below d s t j :=
    fun z sub hi => other z (by have := sub.geZ; omega) hi (by have := sub.geZ; omega)
  have push := al.push h rl el xl (below _ (by omega)) count saved
  have sib := w.sibling (b := 2*i+1) h il ih (by omega) (by omega) (by omega) (by omega)
    (by omega) room
  have opp' := ar.frame h rr er xr (below _ (by omega)) sib.1 sib.2
  obtain ⟨cnt',sv'⟩ := keep_saved il ih root cnt sv le far (fun _ => w.cnt)
  refine ⟨t,51+c,by omega,by rw [show 51+c-12 = 39+c by omega]; exact run,pt,hp',fix,far,
    ⟨cnt',sv',?_,⟨?_,opp⟩,push,opp'⟩,⟨en,?_,?_,ev,er⟩,Indexed.newPairs ?_ idx xr⟩
  · simpa only [advance,Z.push_es] using wait
  · simpa only [advance,Z.push_es,List.length_append,List.length_cons,List.length_nil] using own
  · simp only [advance,Z.push_es,List.length_append,List.length_cons,List.length_nil]; omega
  · simp only [advance]; omega
  · intro j hj
    have := old j hj
    simp only [advance,Z.push_es,List.length_append,List.length_cons,List.length_nil]; omega

theorem Filling.right (hc : CodeAt im pc walkCode) {S : Word} (ht : WalkTail im pc S)
    {ends : List (List Node)} {k x m n st : Nat} {l r : Tr}
    {a b : PSt} {es : List PEnt} {e : PEnt}
    (f : Filling d m n l r i es s ⟨a,b,st,[]⟩)
    (h : d.Valid) (hd : WalkPlan.Descriptors d s ends) (rows : Rows d s ends (.join m n l r) i k x)
    (root : i = 1 → es = []) (side : st%2 = 1)
    (hp : s.pc = pc+372) (link : s.getReg .x20 = pc+428) (here : Here s (2*i+1)) (ready : Ready s (isLeaf r) b.es.length e)
    (ev : Even r (Z.push e b)) (idx : Indexed (Z.push e b)) :
    ∃ t c, c ≤ 64 ∧ Steps im s (c-12) c t ∧ t.pc = pc ∧ Here t i ∧
      Fixed d s t ∧ Outside d s t i ∧ Filling d m n l r i es t (advance m a (Z.push e b) st) := by
  have le := (f.tree.saved rows f.even).2.1
  obtain ⟨il,ih,_,mod,row,_,_,rl,rr⟩ := rows
  subst m
  obtain ⟨⟨cnt,sv,_,⟨ql,qr⟩,al,ar⟩,⟨en,ll,lr,el,er⟩,⟨_,old,xl,xr⟩⟩ := f
  dsimp only at ll lr el er old xl xr al ar ql qr
  have room := Z.Even.capZ ev
  rw [Z.push_es,List.length_append,← rr.cap] at room
  have room' : b.es.length < d.capacity (2*i+st%2) := by simp [side]; simpa using room
  have limit := (al.saved rl el).2.1
  have inp := WalkPlan.put_input h il ih hd row (st := st) (es := b.es) (ds := a.es)
    (e := e) (tip := isLeaf r) (by omega) (by omega) here.base
    ready.valid ready.top ready.low ready.high ready.left ready.right ready.tags room'
  simp only [side,Nat.add_zero,show 1-1 = 0 from rfl] at inp
  have input := inp limit here.id here.row (ar.saved rr er).1 ar.records qr ql
  have steps := put_back (st := st) (es := b.es) (ds := a.es) (e := e) (tip := isLeaf r)
    hc ht hp link h il ih room'
  simp only [side,Nat.add_zero,show 1-1 = 0 from rfl,putPairs,one_ne_zero,if_false] at steps
  obtain ⟨t,c,fee,run,pt,hp',w,fix,far,other,count,saved,own,opp,wait⟩ := steps input
  have below (j : Nat) (g : i < j) : Below d s t j :=
    fun z sub hi => other z (by have := sub.geZ; omega) hi (by have := sub.geZ; omega)
  have push := ar.push h rr er xr (below _ (by omega)) count saved
  have sib := w.sibling (b := 2*i) h il ih (by omega) (by omega) (by omega) (by omega)
    (by omega) room
  have opp' := al.frame h rl el xl (below _ (by omega)) sib.1 sib.2
  obtain ⟨cnt',sv'⟩ := keep_saved il ih root cnt sv le far (fun _ => w.cnt)
  refine ⟨t,51+c,by omega,by rw [show 51+c-12 = 39+c by omega]; exact run,pt,hp',fix,far,
    ⟨cnt',sv',?_,⟨opp,?_⟩,opp',push⟩,⟨en,?_,?_,el,ev⟩,Indexed.newPairs ?_ xl idx⟩
  · simpa only [advance,Z.push_es] using wait
  · simpa only [advance,Z.push_es,List.length_append,List.length_cons,List.length_nil] using own
  · simp only [advance]; omega
  · simp only [advance,Z.push_es,List.length_append,List.length_cons,List.length_nil]; omega
  · intro j hj
    have := old j hj
    simp only [advance,Z.push_es,List.length_append,List.length_cons,List.length_nil]; omega

def FillRun (im : Image) (pc : Word) (d : WalkPlan) (ends : List (List Node))
    (m n : Nat) (l r : Tr) (i k x : Nat) (es : List PEnt)
    (fuel : Nat) (s : MachineState) (a : HalfP) :=
  Amt im s (fillP m (nextP (htCtx d.layer d.tree ends) l (k-1) (2*x))
    (nextP (htCtx d.layer d.tree ends) r (k-1) (2*x+1)) fuel a)
    (192*(Z.most l+Z.most r-(Z.have' a.l+Z.have' a.r))+12+max (Z.fz l) (Z.fz r))
    (FillPost pc d m n l r i es s a)

theorem fill_resume {ends : List (List Node)} {m n k x fuel fee calls z : Nat}
    {l r : Tr} {es : List PEnt} {a b : HalfP}
    (bill : fee+76 ≤ 192*calls) (count : calls+Z.have' a.l+Z.have' a.r = Z.have' b.l+Z.have' b.r)
    (fixed : Fixed d s u) (far : Outside d s u i)
    (lim : z ≤ 64) (step : Steps im t (z-12) z u)
    (bnd : Filling d m n l r i es u b)
    (rec' : FillRun im pc d ends m n l r i k x es fuel u b) :
    Amt im t (fillP m (nextP (htCtx d.layer d.tree ends) l (k-1) (2*x))
      (nextP (htCtx d.layer d.tree ends) r (k-1) (2*x+1)) fuel b)
      (192*(Z.most l+Z.most r-(Z.have' a.l+Z.have' a.r))+max (Z.fz l) (Z.fz r)-fee)
      (fun w y c q => FillPost pc d m n l r i es s a w y (12+(fee+c)) (calls+q)) := by
  have ml := Z.Even.mostZ bnd.even.2.2.2.1
  have mr := Z.Even.mostZ bnd.even.2.2.2.2
  unfold FillRun at rec'
  refine (Amt.steps (k1 := 64) (K := 192*(Z.most l+Z.most r-(Z.have' b.l+Z.have' b.r))+12+
    max (Z.fz l) (Z.fz r)) step (by omega) lim (rec'.mono le_rfl ?_)).mono
    (by omega) (fun _ _ _ _ _ g => g)
  rintro w y c q _ ⟨ft,ot,st,ct,budget⟩
  refine ⟨fixed.trans ft,far.trans ot,st,by omega,?_⟩
  split at budget <;> rename_i eq
  · rw [if_pos eq]
    exact ⟨by have := budget.1; omega,budget.2⟩
  · rw [if_neg eq]
    exact ⟨by have := budget.1; omega,budget.2⟩

theorem fill_left (hc : CodeAt im pc walkCode) {S : Word} (ht : WalkTail im pc S)
    {ends : List (List Node)} {m n k x fuel : Nat} {l r : Tr} {es : List PEnt} {a : HalfP}
    (h : d.Valid) (hd : WalkPlan.Descriptors d s ends) (rows : Rows d s ends (.join m n l r) i k x)
    (hp : s.pc = pc) (node : Here s i) (f : Filling d m n l r i es s a)
    (root : i = 1 → es = []) (base : s.getReg .x22 = 0x1000)
    (m135 : s.getReg .x23 = 135) (link : s.getReg .x20 = pc+428) (tree : s.getMem 0x1008 = BitVec.ofNat 64 d.tree)
    (empty : a.q = []) (side : a.s%2 = 0)
    (lt : countAt s (stateAddr (2*i+a.s%2)) < d.capacity (2*i+a.s%2))
    (next : NextOK im pc d ends l (2*i) (k-1) (2*x))
    (rec' : ∀ (u : MachineState) (b : HalfP), b.s = a.s+1 → u.pc = pc → Here u i →
      Fixed d s u → Filling d m n l r i es u b → FillRun im pc d ends m n l r i k x es fuel u b) :
    FillRun im pc d ends m n l r i k x es (fuel+1) s a := by
  obtain ⟨u,run,reg,mem,exit⟩ := dispatch_run hc s hp hd rows.1 rows.2.1 node f.tree.2.2.1
  simp only [if_neg (not_not.mpr empty),if_pos lt] at run exit
  simp only [side,Nat.add_zero] at exit
  have fix := Fixed.dispatch (d := d) mem reg
  have fu := f.same h rows mem
  have il := rows.1
  have ih := rows.2.1
  obtain ⟨rl,rr⟩ := rows.2.2.2.2.2.2.2
  obtain ⟨al,ar⟩ := f.tree.2.2.2.2
  obtain ⟨el,er⟩ := f.even.2.2.2
  obtain ⟨xl,xr⟩ := f.refs.2.2
  have eq := (al.saved rl el).1
  rw [side,Nat.add_zero,eq,rl.cap] at lt
  rw [eq,← mem] at exit
  have child := next u a.l (fix.descriptors hd) (fix.rows rl) exit.2.1 exit.1
    exit.2.2.1 exit.2.2.2 ((fix.regs _ (by decide)).trans base)
    ((fix.regs _ (by decide)).trans m135) ((fix.regs _ (by decide)).trans link) (fix.tree.trans tree) fu.tree.2.2.2.2.1 el xl lt
  have ml := Z.Even.mostZ el
  have mr := Z.Even.mostZ er
  unfold FillRun
  rw [fillP,if_neg (by simp [empty]),if_pos side,
    show ∀ v w : Nat, v+12+w = 12+(v+w) from fun v w => by omega]
  refine Amt.steps run le_rfl le_rfl (Amt.bind child (by omega) ?_)
  rintro t ⟨ok,b⟩ cost calls le ⟨fixed,far,eb,ib,num,exit⟩
  dsimp only at eb ib num exit
  have ff := fix.trans fixed
  have out : Outside d s t (2*i) := Outside.trans (fun _ _ _ _ => Unchanged.same mem) far
  have up : Outside d s t i := out.up (e := 0) (by decide)
  have g := out i il ih (fun sub => by have := sub.geZ; omega)
  have gr := g.child (2*i+1) (by omega) le_rfl
  have sib := ar.frame h rr er xr (fun j sub hi =>
    out j (by have := sub.geZ; omega) hi (fun z => Sub.neZ il z sub)) gr.1 gr.2
  have move (v : PSt) (a1 : v.es = a.l.es) (a2 : TreeAt d t l (2*i) v)
      (a3 : Even l v) (a4 : Indexed v) : Filling d m n l r i es t ⟨v,a.r,a.s,[]⟩ :=
    f.change h rows root empty ff up g (congrArg List.length a1) rfl a3 er a4 xr a2 sib a1 rfl
  cases ok with
  | false =>
    simp only [Bool.false_eq_true,if_false] at exit ⊢
    obtain ⟨bill,pt,len,at'⟩ := exit
    refine Amt.pure ⟨ff,up,?_,by dsimp only; omega,?_⟩
    · simpa only [empty] using move b len at' eb ib
    · simp only [Bool.false_eq_true,if_false]
      exact ⟨by omega,pt,empty⟩
  | true =>
    simp only [if_true] at exit ⊢
    obtain ⟨bill,pt,here,v,e,rfl,len,ready,at',ev,idx⟩ := exit
    obtain ⟨w,z,lim,step,pw,hw,fw,ow,st⟩ :=
      (move v len at' ev idx).left hc ht h (ff.descriptors hd) (ff.rows rows) root side pt
        ((ff.regs _ (by decide)).trans link) here ready eb ib
    have fx := ff.trans fw
    exact fill_resume (a := a) bill (by simp only; omega)
      fx (up.trans ow) lim step st (rec' w _ rfl pw hw fx st)

theorem fill_right (hc : CodeAt im pc walkCode) {S : Word} (ht : WalkTail im pc S)
    {ends : List (List Node)} {m n k x fuel : Nat} {l r : Tr} {es : List PEnt} {a : HalfP}
    (h : d.Valid) (hd : WalkPlan.Descriptors d s ends) (rows : Rows d s ends (.join m n l r) i k x)
    (hp : s.pc = pc) (node : Here s i) (f : Filling d m n l r i es s a)
    (root : i = 1 → es = []) (base : s.getReg .x22 = 0x1000)
    (m135 : s.getReg .x23 = 135) (link : s.getReg .x20 = pc+428) (tree : s.getMem 0x1008 = BitVec.ofNat 64 d.tree)
    (empty : a.q = []) (side : a.s%2 = 1)
    (lt : countAt s (stateAddr (2*i+a.s%2)) < d.capacity (2*i+a.s%2))
    (next : NextOK im pc d ends r (2*i+1) (k-1) (2*x+1))
    (rec' : ∀ (u : MachineState) (b : HalfP), b.s = a.s+1 → u.pc = pc → Here u i →
      Fixed d s u → Filling d m n l r i es u b → FillRun im pc d ends m n l r i k x es fuel u b) :
    FillRun im pc d ends m n l r i k x es (fuel+1) s a := by
  obtain ⟨u,run,reg,mem,exit⟩ := dispatch_run hc s hp hd rows.1 rows.2.1 node f.tree.2.2.1
  simp only [if_neg (not_not.mpr empty),if_pos lt] at run exit
  simp only [side] at exit
  have fix := Fixed.dispatch (d := d) mem reg
  have fu := f.same h rows mem
  have il := rows.1
  have ih := rows.2.1
  obtain ⟨rl,rr⟩ := rows.2.2.2.2.2.2.2
  obtain ⟨al,ar⟩ := f.tree.2.2.2.2
  obtain ⟨el,er⟩ := f.even.2.2.2
  obtain ⟨xl,xr⟩ := f.refs.2.2
  have eq := (ar.saved rr er).1
  rw [side,eq,rr.cap] at lt
  rw [eq,← mem] at exit
  have child := next u a.r (fix.descriptors hd) (fix.rows rr) exit.2.1 exit.1
    exit.2.2.1 exit.2.2.2 ((fix.regs _ (by decide)).trans base)
    ((fix.regs _ (by decide)).trans m135) ((fix.regs _ (by decide)).trans link) (fix.tree.trans tree) fu.tree.2.2.2.2.2 er xr lt
  have ml := Z.Even.mostZ el
  have mr := Z.Even.mostZ er
  unfold FillRun
  rw [fillP,if_neg (by simp [empty]),if_neg (by omega : ¬ a.s%2 = 0),
    show ∀ v w : Nat, v+12+w = 12+(v+w) from fun v w => by omega]
  refine Amt.steps run le_rfl le_rfl (Amt.bind child (by omega) ?_)
  rintro t ⟨ok,b⟩ cost calls le ⟨fixed,far,eb,ib,num,exit⟩
  dsimp only at eb ib num exit
  have ff := fix.trans fixed
  have out : Outside d s t (2*i+1) := Outside.trans (fun _ _ _ _ => Unchanged.same mem) far
  have up : Outside d s t i := out.up (e := 1) (by decide)
  have g := out i il ih (fun sub => by have := sub.geZ; omega)
  have gr := g.child (2*i) le_rfl (by omega)
  have sib := al.frame h rl el xl (fun j sub hi =>
    out j (by have := sub.geZ; omega) hi (fun z => Sub.neZ il sub z)) gr.1 gr.2
  have move (v : PSt) (a1 : v.es = a.r.es) (a2 : TreeAt d t r (2*i+1) v)
      (a3 : Even r v) (a4 : Indexed v) : Filling d m n l r i es t ⟨a.l,v,a.s,[]⟩ :=
    f.change h rows root empty ff up g rfl (congrArg List.length a1) el a3 xl a4 sib a2 rfl a1
  cases ok with
  | false =>
    simp only [Bool.false_eq_true,if_false] at exit ⊢
    obtain ⟨bill,pt,len,at'⟩ := exit
    refine Amt.pure ⟨ff,up,?_,by dsimp only; omega,?_⟩
    · simpa only [empty] using move b len at' eb ib
    · simp only [Bool.false_eq_true,if_false]
      exact ⟨by omega,pt,empty⟩
  | true =>
    simp only [if_true] at exit ⊢
    obtain ⟨bill,pt,here,v,e,rfl,len,ready,at',ev,idx⟩ := exit
    obtain ⟨w,z,lim,step,pw,hw,fw,ow,st⟩ :=
      (move v len at' ev idx).right hc ht h (ff.descriptors hd) (ff.rows rows) root side pt
        ((ff.regs _ (by decide)).trans link) here ready eb ib
    have fx := ff.trans fw
    exact fill_resume (a := a) bill (by simp only; omega)
      fx (up.trans ow) lim step st (rec' w _ rfl pw hw fx st)

theorem fill_ok (hc : CodeAt im pc walkCode) {S : Word} (ht : WalkTail im pc S)
    {ends : List (List Node)} {m n k x : Nat} {l r : Tr} (h : d.Valid)
    (left : NextOK im pc d ends l (2*i) (k-1) (2*x))
    (right : NextOK im pc d ends r (2*i+1) (k-1) (2*x+1)) :
    FillOK im pc d ends m n l r i k x := by
  intro s es a fuel enough root hd rows hp node base m135 link tree f
  induction fuel generalizing s a with
  | zero => exact fill_stop hc h hd rows hp node f enough (Or.inr (Or.inl rfl))
  | succ fuel ih =>
    by_cases wait : a.q ≠ []
    · exact fill_stop hc h hd rows hp node f enough (Or.inl wait)
    have empty := not_not.mp wait
    by_cases room : countAt s (stateAddr (2*i+a.s%2)) < d.capacity (2*i+a.s%2)
    · have again (u : MachineState) (b : HalfP) (step : b.s = a.s+1) (pu : u.pc = pc)
          (here : Here u i) (fx : Fixed d s u) (bnd : Filling d m n l r i es u b) :
          FillRun im pc d ends m n l r i k x es fuel u b :=
        ih u b (by omega) (fx.descriptors hd) (fx.rows rows) pu here
          ((fx.regs _ (by decide)).trans base) ((fx.regs _ (by decide)).trans m135)
          ((fx.regs _ (by decide)).trans link) (fx.tree.trans tree) bnd
      rcases Nat.mod_two_eq_zero_or_one a.s with side|side
      · exact fill_left hc ht h hd rows hp node f root base m135 link tree empty side room left again
      · exact fill_right hc ht h hd rows hp node f root base m135 link tree empty side room right again
    · exact fill_stop hc h hd rows hp node f enough (Or.inr (Or.inr (Nat.le_of_not_gt room)))

theorem next_ok (hc : CodeAt im pc walkCode) {S : Word} (ht : WalkTail im pc S) {ends : List (List Node)}
    {k x : Nat} {l : Tr} (h : d.Valid) (il : 2 ≤ i) (loc : Located d.layer l i k x) :
    NextOK im pc d ends l i k x := by
  induction l generalizing i k x with
  | tip => exact next_tip hc loc h
  | join m n l r left right =>
    obtain ⟨_,_,ll,lr⟩ := loc.join
    exact next_join hc il loc h (fill_ok hc ht h (left (by omega) ll) (right (by omega) lr))

theorem walk_lazy_top {image : Image} {fill : BitVec 64}
    (walk : CodeAt image fill walkCode) {S : Word} (ht : WalkTail image fill S) :
    LazyTop image fill (fill+576) (fill+584) := by
  apply lazy_of_fill walk
  intro d ends m n l r h loc
  obtain ⟨_,_,ll,lr⟩ := loc.join
  exact fill_ok walk ht h (next_ok walk ht h (by decide) ll) (next_ok walk ht h (by decide) lr)


theorem init_tree {d : Plan} {s : MachineState} {ends : List (List Node)}
    (h : d.Valid)
    (zero : ∀ i, 1 ≤ i → i < 824 → s.getMem (BitVec.ofNat 64 (stateAddr i+24)) = 0 ∧
      s.getMem (BitVec.ofNat 64 (stateAddr i+32)) = 0)
    (clear : ∀ j < (0xdad2a0 - d.bucket 1)/8,
      s.getMem (BitVec.ofNat 64 (d.bucket 1+8*j)) = 0)
    {t : Tr} {i k x : Nat} (rows : Rows d.top s ends t i k x) : TreeAt d s t i (PSt.init t) :=
  WalkPlan.init_tree (d := d.top) h zero (fun j hj => clear j (by
    have le : d.top.clearEnd ≤ 0xdad2a0 := WalkPlan.clear_le (d := d.top) h
    change j < (d.top.clearEnd - d.bucket 1)/8 at hj
    omega)) rows

theorem Plan.put_input {d : Plan} (h : d.Valid)
    {i st : Nat} (il : 1 ≤ i) (ih : i < 412) {s : MachineState}
    {ends : List (List Node)} (hd : Descriptors d s ends)
    (row : RowAt s (stateAddr i) (d.modulus i) (d.bucket i))
    {tip : Bool} {es ds : List PEnt} {e : PEnt}
    (len : es.length = st/2) (dl : ds.length = (st+1)/2)
    (base : s.getReg .x18 = 0x40000)
    (valid : InMerkle e.v) (top : nodeHiBit e.v = 0)
    (low : s.getReg .x13 = nodeLo0 e.v) (high : s.getReg .x14 = nodeLo1 e.v)
    (left : s.getReg .x24 = BitVec.ofNat 64 (record tip es.length e).li)
    (right : s.getReg .x25 = BitVec.ofNat 64 (record tip es.length e).ri)
    (tags : (record tip es.length e).li < 65536 ∧ (record tip es.length e).ri < 65536) :
    let j := 2*i+st%2
    let k := 2*i+(1-st%2)
    es.length < d.capacity j → ds.length ≤ d.capacity k →
    s.getReg .x8 = BitVec.ofNat 64 j → s.getReg .x9 = BitVec.ofNat 64 (stateAddr j) →
    countAt s (stateAddr j) = es.length → Saved s (d.entry j) tip es →
    Queues s (d.bucket i) (d.modulus i) (st%2) (d.entry j) es es.length →
    Queues s (d.bucket i) (d.modulus i) (1-st%2) (d.entry k) ds ds.length →
    PutInput s i st (d.modulus i) (d.bucket i) (d.entry j) (d.entry k) tip es ds e :=
  WalkPlan.put_input (d := d.top) h il ih hd row len dl base valid top low high left right tags

theorem Plan.bucket_room {p : Plan} (h : p.Valid) {i : Nat} (il : 1 ≤ i) (ih : i < 412) :
    p.bucket 1 ≤ p.bucket i ∧ p.bucket i+8*p.modulus i ≤ 0xdad2a0 :=
  WalkPlan.bucket_room (d := p.top) h il ih

theorem Plan.entry_room {p : Plan} (h : p.Valid) {i : Nat} (il : 2 ≤ i) (ih : i < 824) :
    p.entry i+24*p.capacity i ≤ p.bucket 1 :=
  WalkPlan.entry_room (d := p.top) h il ih

end ShrincsGolfCandidate.S2769.Machine.Sr.Packed
