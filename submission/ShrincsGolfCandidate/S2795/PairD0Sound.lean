-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairDef
import ShrincsGolfCandidate.S2795.PairD0Prog
import ShrincsGolfCandidate.S2795.PairD0e

/-!
# Soundness of the kernel program for step D0
-/
namespace P512S
open PD0
open ShrincsGolfCandidate.M167_2832.SplitFast (nth)
open Finset

/-- Entry `[a][b][c]`. -/
noncomputable def at3' (V : List (List (List ℕ))) (a b c : ℕ) : ℕ := nth 0 (nth [] (nth [] V a) b) c
/-- The one-target table stored in `V` at scale `2 ^ e`. Owner loads of 8 or more share row 8. -/
noncomputable def tabQ (V : List (List (List ℕ))) (e : ℕ) : Tab := fun a b h => ((at3' V (min a 8) (a + b - min a 8) h : ℕ) : ℚ) / 2 ^ e
/-- The local table stored in `KT` (slots of 128 bits, highest owner load first, three levels each) at scale `2 ^ 40`. -/
noncomputable def kdQ (KT : List (List (List ℕ))) (d a b x y : ℕ) : ℚ :=
  (at3' KT (a + b) x y / (2 ^ 128) ^ (3 * (min (a + b) 8 - min a 8) + d) % 2 ^ 128 : ℕ) / 2 ^ 40
/-- Without the hits at the other leaf. -/
noncomputable def k1Q (KT : List (List (List ℕ))) (a b x : ℕ) : ℚ := ∑ y ∈ range (a + b - x + 1), kdQ KT 0 a b x y
/-- A family literal at scale `2 ^ (2 * g)`. -/
noncomputable def famQ (f : FamL) (g : ℕ) : Fam :=
  ⟨fun x y => ((nth 0 (nth [] f.E x) y : ℕ) : ℚ) / 2 ^ (2 * g), (f.be : ℚ) / 2 ^ 16, (f.e1 : ℚ) / 2 ^ 16, (f.e0 : ℚ) / 2 ^ 16⟩

theorem tabQ_eq (V : List (List (List ℕ))) (e : ℕ) : tabQ V e = tabN V e := rfl
theorem kdQ_eq (KT : List (List (List ℕ))) : kdQ KT = kdN KT := rfl
theorem k1Q_eq (KT : List (List (List ℕ))) : k1Q KT = k1N KT := rfl
theorem famQ_eq (f : FamL) (g : ℕ) : famQ f g = famN f g := rfl

/-- The bound D0 for larger tables. -/
theorem d0_up {I : Type} [Fintype I] [DecidableEq I] {q : ℕ} (hI : Fintype.card I = q) {Φ : (I → Owner) → Owner → Owner → ℚ}
    {K1 : ℕ → ℕ → ℕ → ℚ} {W X W' X' : Tab} {fs : List Fam} (w0 : ∀ a b h, 0 ≤ W a b h) (x0 : ∀ a b h, 0 ≤ X a b h)
    (w : ∀ a b h, a + b + h ≤ q → W a b h ≤ W' a b h) (x : ∀ a b h, a + b + h ≤ q → X a b h ≤ X' a b h)
    (d : D0OK q Φ (d0B K1 [W, X] fs)) : D0OK q Φ (d0B K1 [W', X'] fs) := by
  intro p t t' ht
  refine (d p t t' ht).trans ?_
  have lq : ∀ t, sA p t + sB p t + sH p t ≤ q := fun t => by rw [← card_L, ← hI]; exact card_le_univ _
  have a1 := mul_le_mul (w _ _ _ (lq t)) (w _ _ _ (lq t')) (w0 _ _ _) ((w0 _ _ _).trans (w _ _ _ (lq t)))
  have a2 := mul_le_mul (x _ _ _ (lq t)) (x _ _ _ (lq t')) (x0 _ _ _) ((x0 _ _ _).trans (x _ _ _ (lq t)))
  simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linarith

theorem next_up {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} {q : ℕ} {κ : ℚ} {F N N' : Tab} (h : NextOk KD q κ F N)
    (u : ∀ a b h, a + b + h ≤ q → N a b h ≤ N' a b h) : NextOk KD q κ F N' := fun a b c hq => by
  obtain ⟨h1, h2⟩ := h a b c hq
  exact ⟨h1.trans (u _ _ _ hq), h2.trans (pow_le_pow_left₀ h1 (u _ _ _ hq) 2)⟩

theorem tabN_nn (V : List (List (List ℕ))) (e a b h : ℕ) : 0 ≤ tabN V e a b h := by unfold tabN; positivity

/-- The law with two leaves gives the law with one. -/
theorem k1_of_kd {q : ℕ} {KT : List (List (List ℕ))} (h : KDOK q (kdQ KT)) : K1OK q (k1Q KT) := by
  exact k1_sum h

/-- **Soundness of one round.** If the program does not fail, it hands tables `W'`, `X'`, `G'` to its continuation, and they bound the pair
value one round earlier: `W W + X X + merge terms`, and also `W W + G G`. -/
theorem sliceR_sound {Q q : ℕ} (hQ : q ≤ Q) (h28 : Q ≤ 28) {KT : List (List (List ℕ))} (hK : KTchk Q KT = true) (law : KDOK q (kdQ KT))
    {kW tW kX tX kW' kG' eW eG eW' eG' g1 g2 : ℕ} (sW : eW' + tW = eW + 57) (sG : eG' + tX = eG + 57) {f1 f2 : FamL}
    (s1 : eG' + f1.t = g1 + 104) (s2 : eG' + f2.t = g2 + 104) (p1 : 0 < f1.e0) (p2 : 0 < f2.e0)
    {W G : List (List (List ℕ))} {k : List (List (List ℕ)) → List (List (List ℕ)) → List (List (List ℕ)) → ℕ}
    (hr : sliceR q KT kW tW kX tX kW' kG' f1 f2 W G k ≠ 0) :
    ∃ W' X' G', sliceR q KT kW tW kX tX kW' kG' f1 f2 W G k = k W' X' G' ∧
      TabOk q ((kW' : ℚ) / 2 ^ 16) (tabQ W' eW') ∧ TabOk q ((kG' : ℚ) / 2 ^ 16) (tabQ G' eG') ∧
      ∀ {I : Type} [Fintype I] [DecidableEq I], Fintype.card I = q → ∀ Φ : (I → Owner) → Owner → Owner → ℚ,
        D0OK q Φ (d0B (k1Q KT) [tabQ W eW, tabQ G eG] []) → M1OK q Φ (m1B [famQ f1 g1, famQ f2 g2]) →
        D0OK q (pairRound Φ) (d0B (k1Q KT) [tabQ W' eW', tabQ X' eG'] [famQ f1 g1, famQ f2 g2]) ∧
        D0OK q (pairRound Φ) (d0B (k1Q KT) [tabQ W' eW', tabQ G' eG'] []) := by
  have hq : q ≤ 28 := hQ.trans h28
  unfold sliceR at hr ⊢
  obtain ⟨c1, hr⟩ := cond_ne hr
  rw [cond_tr _ _ c1]
  obtain ⟨c2, hr⟩ := cond_ne hr
  rw [cond_tr _ _ c2]
  simp only [fn2_eq, fn3_eq] at hr ⊢
  obtain ⟨hl, hr⟩ := cond_ne hr
  rw [cond_tr _ _ hl]
  obtain ⟨Wc, XW, e1, r1, o1⟩ := clo_tab (shp_rep c1) hr
  rw [e1] at hr ⊢
  obtain ⟨Gc, XG, e2, r2, o2⟩ := clo_tab (shp_rep c2) hr
  rw [e2] at hr ⊢
  unfold d0R at hr ⊢
  obtain ⟨Wn, YW, e3, r3, n3⟩ := nextD_ok hQ hq hK r1 hr
  rw [e3] at hr ⊢
  obtain ⟨W', XW', e4, r4, o4⟩ := clo_tab r3 hr
  rw [e4] at hr ⊢
  obtain ⟨X', YX, e5, r5, n5⟩ := nextD_ok hQ hq hK r2 hr
  rw [e5] at hr ⊢
  obtain ⟨Gn, YG, S1, S2, e6, r6, F1, F2, sq6⟩ := xg3_ok hQ hq hK hl r5 hr
  rw [e6] at hr ⊢
  obtain ⟨G', XG', e7, r7, o7⟩ := clo_tab r6 hr
  refine ⟨W', X', G', e7, (o4 eW').1, (o7 eG').1, fun {I} _ _ hI Φ d m => ?_⟩
  rw [k1Q_eq, tabQ_eq, tabQ_eq] at d
  rw [famQ_eq, famQ_eq] at m ⊢
  rw [k1Q_eq, tabQ_eq, tabQ_eq, tabQ_eq]
  have D := d0_step hI (k1_of_kd law) law (fs := [famN f1 g1, famN f2 g2]) (by
      intro f hf
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      exacts [famN_ok q g1 p1, famN_ok q g2 p2])
    (o1 eW).1 (o2 eG).1 (next_up (n3 eW eW' sW) (o4 eW').2) (n5 eG eG' sG)
    (d0_up hI (tabN_nn W eW) (tabN_nn G eG) (o1 eW).2 (o2 eG).2 d) m
  refine ⟨D, fun p t t' ht => (D p t t' ht).trans ?_⟩
  have hC : sA p t + sB p t + sH p t + (sA p t' + sB p t' + sH p t') + (q - (clL p t).card - (clL p t').card) = q := by
    rw [← card_L, ← card_L]
    have : (clL p t).card + (clL p t').card ≤ q := by rw [← card_union_of_disjoint (dL p ht), ← hI]; exact card_le_univ _
    omega
  generalize q - (clL p t).card - (clL p t').card = C at *
  generalize sA p t = a at *
  generalize sB p t = b at *
  generalize sH p t = h at *
  generalize sA p t' = a' at *
  generalize sB p t' = b' at *
  generalize sH p t' = h' at *
  let T : (ℕ → ℕ → ℕ → ℕ) → Tab := fun S a b h => (S (min a 8) (a + b - min a 8) h : ℕ) / 2 ^ eG'
  have m1 : _ ≤ T S1 a b h * T S1 a' b' h' := fam_mrg F1 p1 s1 hC
  have m2 : _ ≤ T S2 a b h * T S2 a' b' h' := fam_mrg F2 p2 s2 hC
  have key : ∀ a b h, a + b + h ≤ q → tabN X' eG' a b h ^ 2 + ([S1, S2].map fun S => T S a b h ^ 2).sum ≤ tabN G' eG' a b h ^ 2 := fun a b h hq => by
    refine le_trans ?_ (pow_le_pow_left₀ (tabN_nn Gn eG' a b h) ((o7 eG').2 a b h hq) 2)
    have s := sq6 (min a 8) (a + b - min a 8) h
    unfold tabN
    rw [at3_rep r5 (min_le_right a 8) (by omega), at3_rep r6 (min_le_right a 8) (by omega)]
    simp only [T, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, div_pow]
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← add_assoc]; exact_mod_cast s
  have c := cs_list [S1, S2] (fun S => T S a b h) (fun S => T S a' b' h') (tabN_nn G' eG' a b h) (tabN_nn G' eG' a' b' h')
    (key a b h (by omega)) (key a' b' h' (by omega))
  rw [k1Q_eq]
  simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at c ⊢
  clear key
  clear_value T
  linarith
end P512S
