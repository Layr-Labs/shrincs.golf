-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairR0Own
/-! Round 0: the sets of signatures in the own groups. -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_split_finset umean_restrict_finset funProdEquiv)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n g : ℕ}

/-- Leaves of the signatures in `S`. -/
def lf (S : Finset I) (P : I → Own1 n) : S → L16 := fun i => (P i.val).2
theorem lf_dep (S : Finset I) : Dep S (lf (n := n) S) := fun P P' h => funext fun i => by unfold lf; rw [h i.val i.2]

theorem frc_S {p : I → Own0 n g} {t : Own0 n g} {S : Finset I} (h : c0G p t = S) (l : L16) (r : I → L16) (v : I → Wd0) :
    frc0 p t l r v = frZ0 (ow t.2 fun i : S => (p i.val).2) l (fun i => r i.val) fun i => v i.val.val := by
  subst h
  have e : own0 p t = ow t.2 fun i : c0G p t => (p i.val).2 := by
    ext i
    have := (mem_filter.mp i.2).2
    simp only [own0, ow, mem_filter, mem_univ, true_and]
    exact ⟨fun h => by rw [h], fun h => Prod.ext this h⟩
  have gen : ∀ M M' : Finset (c0G p t), M = M' → frZ0 M l (fun i => r i.val) (fun i => v i.val.val) = frZ0 M' l (fun i => r i.val) fun i => v i.val.val := by rintro M _ rfl; rfl
  exact gen _ _ e

theorem grp_S {P : I → Own1 n} {u : Fin n} {S : Finset I} (h1 : ∀ i ∈ S, P i ∈ Wc u) (h2 : ∀ i, i ∉ S → P i ∉ Wc u) (e : I → Fin g) (a : Fin g) :
    c0G (fun i => ((P i).1, e i)) (u, a) = S := by
  ext i
  simp only [c0G, mem_filter, mem_univ, true_and]
  have m : P i ∈ Wc u ↔ (P i).1 = u := by simp [Wc]
  rw [← m]
  exact ⟨fun h => by by_contra c; exact h2 i c h, h1 i⟩

/-- One group. -/
theorem cv2_one {P : I → Own1 n} {u : Fin n} {S : Finset I} (h1 : ∀ i ∈ S, P i ∈ Wc u) (h2 : ∀ i, i ∉ S → P i ∉ Wc u) (a b : Fin g) (l m : L16) :
    cv2 P (u, a) (u, b) l m = q2 a b l m (lf S P) := by
  have : Nonempty (Fin g) := ⟨a⟩
  unfold cv2 q2
  rw [← umean_restrict_finset S]
  refine umean_congr fun e => ?_
  simp only [frc_S (grp_S h1 h2 e _)]
  refine (umean_restrict_finset S fun v : S → Wd0 => frZ0 (ow a fun i : S => e i.val) l (lf S P) (fun i => v i.val) * frZ0 (ow b fun i : S => e i.val) m (lf S P) fun i => v i.val).trans ?_
  split_ifs with h
  · subst h; rw [pz02_up]
  · rw [pz0_mul (ow_dis h _)]

/-- Two groups. -/
theorem cv2_two {P : I → Own1 n} {u u' : Fin n} {S S' : Finset I} (d : Disjoint S S') (h1 : ∀ i ∈ S, P i ∈ Wc u) (h2 : ∀ i, i ∉ S → P i ∉ Wc u) (h1' : ∀ i ∈ S', P i ∈ Wc u')
    (h2' : ∀ i, i ∉ S' → P i ∉ Wc u') (a b : Fin g) (l m : L16) : cv2 P (u, a) (u', b) l m = q1 a l (lf S P) * q1 b m (lf S' P) := by
  have : Nonempty (Fin g) := ⟨a⟩
  unfold cv2
  simp only [frc_S (grp_S h1 h2 _ _), frc_S (grp_S h1' h2' _ _)]
  have D : ∀ (S : Finset I) (M : Finset S) l, Dep S fun v : I → Wd0 => frZ0 M l (lf S P) fun i => v i.val.val := fun S M l v v' h => by
    show frZ0 M l _ _ = frZ0 M l _ _
    congr 1; exact funext fun i => h i.val.val i.val.2
  have w : ∀ (S : Finset I) (M : Finset S) l, umean (I → Wd0) (fun v => frZ0 M l (lf S P) fun i => v i.val.val) = pz0 M l (lf S P) := fun S M l => by
    rw [umean_restrict_finset S fun v : S → Wd0 => frZ0 M l (lf S P) fun i => v i.val, pz0_up]
  have e1 : ∀ e : I → Fin g, umean (I → Wd0) (fun v => frZ0 (ow a fun i : S => e i.val) l (lf S P) (fun i => v i.val.val) * frZ0 (ow b fun i : S' => e i.val) m (lf S' P) fun i => v i.val.val) =
      pz0 (ow a fun i : S => e i.val) l (lf S P) * pz0 (ow b fun i : S' => e i.val) m (lf S' P) := fun e => by rw [indep (D S _ l) (D S' _ m) d, w, w]
  refine (umean_congr e1).trans ?_
  have D' : ∀ (S : Finset I) (a : Fin g) l, Dep S fun e : I → Fin g => pz0 (ow a fun i : S => e i.val) l (lf S P) := fun S a l e e' h => by
    show pz0 (ow a _) l _ = pz0 (ow a _) l _
    rw [show (fun i : S => e i.val) = fun i : S => e' i.val from funext fun i => h i.val i.2]
  rw [indep (D' S a l) (D' S' b m) d, umean_restrict_finset S fun e => pz0 (ow a e) l (lf S P), umean_restrict_finset S' fun e => pz0 (ow b e) m (lf S' P)]
  rfl

/-- Sum over the group sizes. -/
theorem cond1 [NeZero n] (u : Fin n) (Y : (I → Own1 n) → ℚ) (B : ℕ → ℚ) (h : ∀ S : Finset I, umean (I → Own1 n) (fun P => inC (Wc u) S P * inC (Wc u)ᶜ Sᶜ P * Y P) ≤ B S.card) :
    umean (I → Own1 n) Y ≤ bin1 (Fintype.card I) B := by
  have e : ∀ P, Y P = ∑ S ∈ (univ : Finset I).powerset, inC (Wc u) S P * inC (Wc u)ᶜ Sᶜ P * Y P := fun P => by
    rw [← sum_mul]
    have := inC_split (subset_univ (Wc u)) univ P
    rw [inC_univ] at this
    simp only [← compl_eq_univ_sdiff] at this
    rw [← this, one_mul]
  rw [umean_congr e, umean_sum]
  have := sum_powerset_apply_card B (x := (univ : Finset I))
  simp only [nsmul_eq_mul, card_univ] at this
  unfold bin1
  rw [← this]
  exact sum_le_sum fun S _ => h S
theorem cond2 [NeZero n] {u u' : Fin n} (ne : u ≠ u') (Y : (I → Own1 n) → ℚ) (B : ℕ → ℕ → ℚ)
    (h : ∀ S S' : Finset I, Disjoint S S' → umean (I → Own1 n) (fun P => inC (Wc u) S P * inC (Wc u') S' P * inC (Wc u ∪ Wc u')ᶜ (S ∪ S')ᶜ P * Y P) ≤ B S.card S'.card) :
    umean (I → Own1 n) Y ≤ bin2 (Fintype.card I) B := by
  refine cond1 u Y (fun N => ∑ M ∈ range (Fintype.card I - N + 1), ((Fintype.card I - N).choose M : ℚ) * B N M) fun S => ?_
  have sub : Wc u' ⊆ (Wc u)ᶜ := fun c hc => by simp only [Wc, mem_compl, mem_filter, mem_univ, true_and] at hc ⊢; rw [hc]; exact ne.symm
  have e : ∀ P, inC (Wc u) S P * inC (Wc u)ᶜ Sᶜ P * Y P = ∑ S' ∈ Sᶜ.powerset, inC (Wc u) S P * inC (Wc u') S' P * inC (Wc u ∪ Wc u')ᶜ (S ∪ S')ᶜ P * Y P := fun P => by
    rw [inC_split sub, mul_sum, sum_mul]
    refine sum_congr rfl fun S' _ => ?_
    rw [compl_union, compl_union, ← sdiff_eq_inter_compl, ← sdiff_eq_inter_compl]; ring
  rw [umean_congr e, umean_sum]
  have := sum_powerset_apply_card (B S.card) (x := Sᶜ)
  simp only [nsmul_eq_mul, card_compl] at this
  rw [← this]
  exact sum_le_sum fun S' hS => h S S' (disjoint_of_subset_right (mem_powerset.mp hS) disjoint_compl_right)

/-- Own signatures: the group has probability `1 / n`, then the leaves are uniform. -/
theorem ownE [NeZero n] (u : Fin n) (S : Finset I) (F : (S → L16) → ℚ) :
    umean (I → Own1 n) (fun P => inC (Wc u) S P * F (lf S P)) = (1 / n) ^ S.card * umean (S → L16) F := by
  rw [← umean_equiv (funProdEquiv I (Fin n) L16).symm, umean_prod]
  have e : ∀ (w : I → Fin n) (r : I → L16), inC (Wc u) S ((funProdEquiv I (Fin n) L16).symm (w, r)) * F (lf S ((funProdEquiv I (Fin n) L16).symm (w, r))) =
      (∏ i ∈ S, if w i = u then (1 : ℚ) else 0) * F fun i => r i.val := fun w r => by
    congr 1
    exact prod_congr rfl fun i _ => by simp [Wc, funProdEquiv]
  simp only [e, umean_mul_left, umean_mul_right]
  rw [mean_w (fun a => if a = u then (1 : ℚ) else 0) S, umean_restrict_finset S F]
  congr 2
  unfold umean; simp
end P512S
