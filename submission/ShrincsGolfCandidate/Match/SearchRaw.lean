-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.SearchNode

/-! One node of the search when hash answers are uniform and node values are a projection `π` of them. A value
has at most a share `κ` of the answers. Residue tails may include a bias factor. -/

open Finset BigOperators

namespace ShrincsGolfCandidate.Match

section raw
variable {V R γ : Type*} [Fintype V] [Fintype R] [Fintype γ] [DecidableEq R] [DecidableEq V]
  [DecidableEq γ]

/-- The answer at one point, projected, hits a value fixed by the others with probability at most `κ`. -/
lemma pr_coord_le [Nonempty V] {N : Type*} [DecidableEq N] (π : V → N) (κ : ℝ)
    (hκ : ∀ y, (#{v | π v = y} : ℝ) ≤ κ * Fintype.card V) (a : γ) (φ : (γ → V) → N) (G : (γ → V) → Prop)
    (hφ : ∀ h v, φ (Function.update h a v) = φ h) (hG : ∀ h v, G (Function.update h a v) ↔ G h) :
    pr (fun h => π (h a) = φ h ∧ G h) ≤ κ * pr G := by
  classical
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  -- sum over the answers at `a`
  have e : ∀ h, (π (h a) = φ h ∧ G h) ↔ ∃ v ∈ (univ : Finset V), h a = v ∧ (π v = φ h ∧ G h) :=
    fun h => ⟨fun H => ⟨h a, mem_univ _, rfl, H⟩, fun ⟨v, _, e, H⟩ => by rw [e]; exact H⟩
  have step : ∀ v, pr (fun h : γ → V => h a = v ∧ (π v = φ h ∧ G h))
      = pr (fun h : γ → V => π v = φ h ∧ G h) / Fintype.card V := fun v =>
    pr_coord a (fun _ => v) (fun h => π v = φ h ∧ G h) (fun _ _ => rfl) fun h u => by rw [hφ, hG]
  calc pr (fun h => π (h a) = φ h ∧ G h)
      ≤ ∑ v, pr (fun h : γ → V => h a = v ∧ (π v = φ h ∧ G h)) := by
        unfold pr
        rw [← expect_sum_comm]
        refine ex_le_ex fun h => ?_
        exact (ind_le (Q := h a = h a ∧ (π (h a) = φ h ∧ G h)) fun H => ⟨rfl, H⟩).trans (single_le_sum
          (f := fun v => @ite ℝ (h a = v ∧ (π v = φ h ∧ G h)) (Classical.propDecidable _) 1 0)
          (fun v _ => by split_ifs <;> norm_num) (mem_univ (h a)))
    _ = 𝔼 h : γ → V, (∑ v, if π v = φ h ∧ G h then (1 : ℝ) else 0) / Fintype.card V := by
        rw [sum_congr rfl fun v _ => step v, ← expect_div, expect_sum_comm, sum_div]
        refine sum_congr rfl fun v _ => ?_
        congr 1
        exact expect_congr rfl fun h _ => by congr
    _ ≤ 𝔼 h : γ → V, κ * (if G h then (1 : ℝ) else 0) := by
        refine ex_le_ex fun h => ?_
        by_cases hg : G h
        · simp only [hg, and_true, if_true, mul_one]
          rw [div_le_iff₀ hV, sum_boole]
          exact hκ (φ h)
        · simp [hg]
    _ = κ * pr G := by rw [← mul_expect]; rfl

/-- One node: too few matched twin-free pairs. `δ` is for lists that lose two entries to one coincidence;
two coincidences cost `M ^ 4 / |V| ^ 2`. -/
theorem node_raw_of_tail [Nonempty V] {N : Type*} [DecidableEq N] (π : V → N) (κ : ℝ) (hκ : ∀ y, (#{v | π v = y} : ℝ) ≤ κ * Fintype.card V)
    (res : N → R) (U I J : Finset γ) (hd : Disjoint I J)
    (hI : I ⊆ U) (hJ : J ⊆ U) {n M T : ℕ} (hn : n ≤ #I) (hm : n ≤ #J) (hM : #U ≤ M) (ρ δ : ℝ)
    (hρ : 0 ≤ ρ)
    (hb : ∀ (X Y : Finset γ), Disjoint X Y → ∀ {i j : ℕ}, i ≤ #X → j ≤ #Y → i ≤ n → j ≤ n →
      pr (fun h => cntS (fun v => res (π v)) X Y h < T) ≤ ρ * pT R i j T)
    (d1 : pT R (n - 2) n T ≤ δ) (d2 : pT R (n - 1) (n - 1) T ≤ δ) (d3 : pT R n (n - 2) T ≤ δ) :
    pr (fun h : γ → V => cntU res U I J (fun x => π (h x)) < T) ≤ ρ * pT R n n T
      + (M : ℝ) ^ 2 * (κ * (ρ * δ))
      + (M : ℝ) ^ 4 * κ ^ 2 := by
  classical
  have hV : (0 : ℝ) < Fintype.card V := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card V)
  have κ0 : 0 ≤ κ := by
    have := (Nat.cast_nonneg (α := ℝ) _).trans (hκ (π (Classical.arbitrary V)))
    exact nonneg_of_mul_nonneg_left this hV
  set E1 : (γ → V) → Prop := fun h => cntS (fun v => res (π v)) I J h < T
  set E2 : γ × γ → (γ → V) → Prop := fun a h => π (h a.1) = π (h a.2) ∧ cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h < T
  set E3 : (γ × γ) × (γ × γ) → (γ → V) → Prop := fun a h => π (h a.1.1) = π (h a.1.2) ∧ π (h a.2.1) = π (h a.2.2)
  set Q : Finset ((γ × γ) × (γ × γ)) := (U.offDiag ×ˢ U.offDiag).filter
    fun a => a.1.1 ≠ a.2.1 ∧ a.1.1 ≠ a.2.2
  have cover : ∀ h : γ → V, cntU res U I J (fun x => π (h x)) < T →
      (E1 h ∨ ∃ a ∈ U.offDiag, E2 a h) ∨ ∃ a ∈ Q, E3 a h := by
    intro h hlt
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    by_cases hc : ∃ a ∈ U.offDiag, π (h a.1) = π (h a.2)
    · obtain ⟨a, ha, hab⟩ := hc
      have h2' : T ≤ cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h := by
        by_contra hh; exact h2 a ha ⟨hab, not_le.1 hh⟩
      have hu : ∀ x ∈ U, x ≠ a.1 → x ≠ a.2 → Uniq U (fun x => π (h x)) x := by
        intro x hx hx1 hx2 y hy hyx hyv
        refine h3 ((x, y), a) ?_ ⟨hyv.symm, hab⟩
        simp only [Q, mem_filter, mem_product, mem_offDiag]
        exact ⟨⟨⟨hx, hy, hyx.symm⟩, mem_offDiag.1 ha⟩, hx1, hx2⟩
      refine absurd (h2'.trans (card_le_card ?_)) (not_le.2 hlt)
      intro p hp
      simp only [mem_filter, mem_product, mem_sdiff, mem_insert, mem_singleton, not_or] at hp ⊢
      obtain ⟨⟨⟨p1, p2, p3⟩, p4, p5, p6⟩, p7⟩ := hp
      exact ⟨⟨p1, p4⟩, hu _ (hI p1) p2 p3, hu _ (hJ p4) p5 p6, p7⟩
    · push Not at hc
      have hu : ∀ x ∈ U, Uniq U (fun x => π (h x)) x := fun x hx y hy hyx => hc (y, x) (mem_offDiag.2 ⟨hy, hx, hyx⟩)
      refine absurd ((not_lt.1 h1).trans (card_le_card ?_)) (not_le.2 hlt)
      intro p hp
      simp only [mem_filter, mem_product] at hp ⊢
      exact ⟨hp.1, hu _ (hI hp.1.1), hu _ (hJ hp.1.2), hp.2⟩
  have cU : (#U.offDiag : ℝ) ≤ (M : ℝ) ^ 2 := by
    have : #U.offDiag ≤ M ^ 2 := by
      rw [offDiag_card, sq]; exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hM hM)
    exact_mod_cast this
  have cQ : (#Q : ℝ) ≤ (M : ℝ) ^ 4 := by
    calc (#Q : ℝ) ≤ #U.offDiag * #U.offDiag := by
          exact_mod_cast (card_filter_le _ _).trans (card_product _ _).le
      _ ≤ (M : ℝ) ^ 2 * (M : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  have b1 : pr E1 ≤ ρ * pT R n n T := hb I J hd hn hm le_rfl le_rfl
  have b2 : pr (fun h => ∃ a ∈ U.offDiag, E2 a h) ≤
      #U.offDiag * (κ * (ρ * δ)) := by
    refine pr_exists _ _ _ fun a ha => ?_
    obtain ⟨_, _, hne⟩ := mem_offDiag.1 ha
    have sz : ∀ K : Finset γ, #K - #(({a.1, a.2} : Finset γ) ∩ K) ≤ #(K \ {a.1, a.2}) := fun K => by
      have := card_sdiff_add_card_inter K {a.1, a.2}
      rw [inter_comm] at this
      omega
    have two : #(({a.1, a.2} : Finset γ) ∩ I) + #(({a.1, a.2} : Finset γ) ∩ J) ≤ 2 := by
      rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right hd))]
      exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans card_le_two
    have sI := sz I
    have sJ := sz J
    have hd' := disjoint_of_subset_left (sdiff_subset (s := I) (t := {a.1, a.2}))
      (disjoint_of_subset_right (sdiff_subset (s := J) (t := {a.1, a.2})) hd)
    have main : pr (fun h => cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h < T) ≤ ρ * δ := by
      rcases (by omega : #(({a.1, a.2} : Finset γ) ∩ I) = 0 ∨ (#(({a.1, a.2} : Finset γ) ∩ I) ≤ 1 ∧
          #(({a.1, a.2} : Finset γ) ∩ J) ≤ 1) ∨ #(({a.1, a.2} : Finset γ) ∩ J) = 0) with h | h | h
      · exact (hb _ _ hd' (by omega) (by omega) (by omega) (by omega)).trans (mul_le_mul_of_nonneg_left d3 hρ)
      · exact (hb _ _ hd' (by omega) (by omega) (by omega) (by omega)).trans (mul_le_mul_of_nonneg_left d2 hρ)
      · exact (hb _ _ hd' (by omega) (by omega) (by omega) (by omega)).trans (mul_le_mul_of_nonneg_left d1 hρ)
    refine (pr_coord_le π κ hκ a.1 (fun h => π (h a.2))
      (fun h => cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h < T) ?_ ?_).trans
      (mul_le_mul_of_nonneg_left main κ0)
    · intro h v; simp [Function.update_of_ne hne.symm]
    · intro h v
      have : cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) (Function.update h a.1 v)
          = cntS (fun v => res (π v)) (I \ {a.1, a.2}) (J \ {a.1, a.2}) h := by
        unfold cntS
        congr 1
        refine filter_congr fun p hp => ?_
        simp only [mem_product, mem_sdiff, mem_insert, mem_singleton, not_or] at hp
        rw [Function.update_of_ne hp.1.2.1, Function.update_of_ne hp.2.2.1]
      rw [this]
  have b3 : pr (fun h => ∃ a ∈ Q, E3 a h) ≤ #Q * κ ^ 2 := by
    refine pr_exists _ _ _ fun a ha => ?_
    simp only [Q, mem_filter, mem_product, mem_offDiag] at ha
    obtain ⟨⟨⟨_, _, n1⟩, _, _, n2⟩, n3, n4⟩ := ha
    have one : pr (fun h : γ → V => π (h a.2.1) = π (h a.2.2)) ≤ κ := by
      have := pr_coord_le π κ hκ a.2.1 (fun h => π (h a.2.2)) (fun _ => True)
        (fun h v => by simp [Function.update_of_ne n2.symm]) (fun _ _ => Iff.rfl)
      simp only [and_true] at this
      exact this.trans (mul_le_of_le_one_right κ0 (pr_le_one _))
    refine (pr_coord_le π κ hκ a.1.1 (fun h => π (h a.1.2)) (fun h => π (h a.2.1) = π (h a.2.2)) ?_ ?_).trans
      ((mul_le_mul_of_nonneg_left one κ0).trans (le_of_eq (sq κ).symm))
    · intro h v; simp [Function.update_of_ne n1.symm]
    · intro h v; simp [Function.update_of_ne n3.symm, Function.update_of_ne n4.symm]
  have p0 : 0 ≤ κ * (ρ * δ) := mul_nonneg κ0 (mul_nonneg hρ ((pr_nonneg _).trans d1))
  calc _ ≤ _ := pr_mono cover
    _ ≤ (pr E1 + pr fun h => ∃ a ∈ U.offDiag, E2 a h) + pr fun h => ∃ a ∈ Q, E3 a h :=
        (pr_or _ _).trans (add_le_add_left (pr_or _ _) _)
    _ ≤ _ := add_le_add (add_le_add b1 (b2.trans (mul_le_mul_of_nonneg_right cU p0)))
        (b3.trans (mul_le_mul_of_nonneg_right cQ (by positivity)))

theorem node_raw [Nonempty V] {N : Type*} [DecidableEq N] (π : V → N) (κ : ℝ) (hκ : ∀ y, (#{v | π v = y} : ℝ) ≤ κ * Fintype.card V)
    (res : N → R) (hb : Bal fun v => res (π v)) (U I J : Finset γ) (hd : Disjoint I J)
    (hI : I ⊆ U) (hJ : J ⊆ U) {n M T : ℕ} (hn : n ≤ #I) (hm : n ≤ #J) (hM : #U ≤ M) (δ : ℝ)
    (d1 : pT R (n - 2) n T ≤ δ) (d2 : pT R (n - 1) (n - 1) T ≤ δ) (d3 : pT R n (n - 2) T ≤ δ) :
    pr (fun h : γ → V => cntU res U I J (fun x => π (h x)) < T) ≤ pT R n n T
      + (M : ℝ) ^ 2 * (κ * δ)
      + (M : ℝ) ^ 4 * κ ^ 2 := by
  simpa only [one_mul] using node_raw_of_tail π κ hκ res U I J hd hI hJ hn hm hM 1 δ
    zero_le_one (fun X Y h _ _ hi hj _ _ => by rw [one_mul]; exact pr_cntS_le _ hb X Y h hi hj)
    d1 d2 d3

end raw

end ShrincsGolfCandidate.Match
