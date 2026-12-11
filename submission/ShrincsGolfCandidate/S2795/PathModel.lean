import ShrincsGolfCandidate.S2795.PairStep
/-!
# One round with 16 leaves for any local rule (`PathModel.lean`)

Signatures are drawn one at a time: `peel` turns the mean over a class of signatures into an iterated operator on the counts.
-/
namespace P512E
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset)
open Finset Function

section
variable {I : Type} [Fintype I] [DecidableEq I] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

/-- Draw coordinate `i` separately. -/
theorem mean_upd (i : I) (f : (I → A) → ℚ) : umean (I → A) f = umean A fun a => umean (I → A) fun r => f (update r i a) := by
  let e : A × (I → A) ≃ A × (I → A) :=
    { toFun := fun z => (z.2 i, update z.2 i z.1), invFun := fun z => (z.2 i, update z.2 i z.1)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  have h1 := umean_equiv e fun z => f z.2
  rw [umean_prod, umean_prod] at h1
  simp only [e, Equiv.coe_fn_mk] at h1
  rw [h1, umean_const]

/-- Draws of `S` in the set `P`. -/
def hs (S : Finset I) (P : Finset A) (r : I → A) : ℕ := (S.filter fun i => r i ∈ P).card

theorem hs_upd {i : I} {S : Finset I} (hi : i ∉ S) (P : Finset A) (r : I → A) (a : A) : hs S P (update r i a) = hs S P r := by
  unfold hs; congr 1; exact filter_congr fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]
theorem hs_insert {i : I} {S : Finset I} (hi : i ∉ S) (P : Finset A) (r : I → A) (a : A) :
    hs (insert i S) P (update r i a) = hs S P r + if a ∈ P then 1 else 0 := by
  have e := hs_upd hi P r a
  unfold hs at e ⊢
  rw [filter_insert, update_self]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hi]), e]
  · rw [e, add_zero]
theorem hs_le (S : Finset I) (P : Finset A) (r : I → A) : hs S P r ≤ S.card := card_filter_le _ _
theorem hs_empty (S : Finset I) (r : I → A) : hs S (∅ : Finset A) r = 0 := by simp [hs]
theorem hs_leaf {P Q : Finset A} (h : Disjoint P Q) (S : Finset I) (r : I → A) : hs S (P ∪ Q) r = hs S P r + hs S Q r := by
  unfold hs
  rw [← card_union_of_disjoint]
  · congr 1; ext i; simp only [mem_filter, mem_union]; tauto
  · rw [disjoint_left]; intro i; simp only [mem_filter]; rintro ⟨_, h1⟩ ⟨_, h2⟩; exact disjoint_left.mp h h1 h2

/-- One more draw: weights `a`, `b`, `c` of the three outcomes. -/
def TP {R : Type} [Semiring R] (a b c : R) (f : ℕ → ℕ → R) (j k : ℕ) : R := a * f (j + 1) k + b * f j (k + 1) + c * f j k

theorem TP_shift {R : Type} [Semiring R] (a b c : R) (j0 k0 : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ → R) (j k : ℕ),
    ((TP a b c)^[n] fun j k => f (j0 + j) (k0 + k)) j k = ((TP a b c)^[n] f) (j0 + j) (k0 + k)
  | 0, _, _, _ => rfl
  | n + 1, f, j, k => by rw [iterate_succ_apply, iterate_succ_apply, ← TP_shift a b c j0 k0 n]; rfl

theorem TP_comm {R : Type} [CommSemiring R] (a b c a' b' c' : R) : Function.Commute (TP a b c) (TP a' b' c') := fun f => by
  funext j k; simp only [TP]; ring

theorem TP_cast (a b c : ℕ) (d e : ℚ) (hd : d ≠ 0) : ∀ (n : ℕ) (f : ℕ → ℕ → ℕ),
    (TP ((a : ℚ) / d) (b / d) (c / d))^[n] (fun j k => (f j k : ℚ) / e) = fun j k => (((TP a b c)^[n] f) j k : ℚ) / (d ^ n * e)
  | 0, f => by simp
  | n + 1, f => by
    have h : TP ((a : ℚ) / d) (b / d) (c / d) (fun j k => (f j k : ℚ) / e) = fun j k => ((TP a b c f) j k : ℚ) / (d * e) := by
      funext j k; simp only [TP]; push_cast; field_simp
    rw [iterate_succ_apply, h, TP_cast a b c d (d * e) hd n, iterate_succ_apply]
    funext j k; rw [pow_succ]; ring_nf

theorem TP_mono {a b c : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : ∀ (n B : ℕ) {f g : ℕ → ℕ → ℚ}, (∀ j k, j + k ≤ B + n → f j k ≤ g j k) →
    ∀ j k, j + k ≤ B → ((TP a b c)^[n] f) j k ≤ ((TP a b c)^[n] g) j k
  | 0, _, _, _, h, j, k, hj => h j k hj
  | n + 1, B, f, g, h, j, k, hj => by
    rw [iterate_succ_apply, iterate_succ_apply]
    refine TP_mono ha hb hc n B (fun j k hj => ?_) j k hj
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h _ _ (by omega)) ha) (mul_le_mul_of_nonneg_left (h _ _ (by omega)) hb))
      (mul_le_mul_of_nonneg_left (h _ _ (by omega)) hc)

/-- **Peeling.** The draws of `S` count in `P` and in `Q`; `F r` does not look at them. -/
theorem peel {P Q : Finset A} (hd : Disjoint P Q) (S : Finset I) : ∀ F : (I → A) → ℕ → ℕ → ℚ, (∀ r, ∀ i ∈ S, ∀ a, F (update r i a) = F r) →
    umean (I → A) (fun r => F r (hs S P r) (hs S Q r)) = umean (I → A) fun r =>
      ((TP ((P.card : ℚ) / Fintype.card A) (Q.card / Fintype.card A) (((Fintype.card A : ℚ) - P.card - Q.card) / Fintype.card A))^[S.card] (F r)) 0 0 := by
  induction S using Finset.induction_on with
  | empty => intro F _; simp [hs]
  | insert i S hi ih =>
    intro F hF
    have p : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have one : ∀ (f : ℕ → ℕ → ℚ) j k, umean A (fun a => f (j + if a ∈ P then 1 else 0) (k + if a ∈ Q then 1 else 0)) =
        TP ((P.card : ℚ) / Fintype.card A) (Q.card / Fintype.card A) (((Fintype.card A : ℚ) - P.card - Q.card) / Fintype.card A) f j k := fun f j k => by
      have e : ∀ a, f (j + if a ∈ P then 1 else 0) (k + if a ∈ Q then 1 else 0) =
          f j k + ((if a ∈ P then f (j + 1) k - f j k else 0) + if a ∈ Q then f j (k + 1) - f j k else 0) := fun a => by
        by_cases h1 : a ∈ P
        · simp [h1, disjoint_left.mp hd h1]
        · by_cases h2 : a ∈ Q <;> simp [h1, h2]
      unfold umean TP
      simp_rw [e]
      rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, univ_inter, univ_inter, sum_const, sum_const, sum_const, card_univ]
      simp only [nsmul_eq_mul]; field_simp; ring
    rw [mean_upd i, card_insert_of_notMem hi]
    simp only [hs_insert hi, hF _ i (mem_insert_self i S)]
    rw [umean_comm]
    simp_rw [one]
    rw [ih (fun r => TP _ _ _ (F r)) fun r j hj a => by rw [hF r j (mem_insert_of_mem hj) a]]
    exact umean_congr fun r => by rw [iterate_succ_apply]
end

/-! ### The round -/
abbrev L16 := Fin 16
/-- The other leaves that give the same low bits next (`mo` is 8 or 4). -/
def Ex (mo : ℕ) (l : L16) : Finset L16 := univ.filter fun x => x ≠ l ∧ x.val % mo = l.val % mo
theorem not_Ex (mo : ℕ) (l : L16) : Disjoint {l} (Ex mo l) := by simp [Ex]

section
attribute [local instance 10] Classical.propDecidable
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Score class `i` after a round with score `d`, from the classes of the later rounds. -/
def cls {R : Type} [AddCommMonoid R] (J n d i : ℕ) (u : ℕ → R) : R := ∑ i' ∈ range n, if min (i' + d) J = i then u i' else 0

theorem cls_mom {Θ : Type} [Fintype Θ] {J n : ℕ} (hn : n = J ∨ n = J + 1) (d : ℕ) {i : ℕ} (hi : i < n) (S : Θ → ℕ) {X : Θ → ℚ} (hX : ∀ θ, 0 ≤ X θ) :
    umean Θ (fun θ => if min (d + S θ) J = i then X θ else 0) ≤ cls J n d i fun i' => umean Θ fun θ => if min (S θ) J = i' then X θ else 0 := by
  have h : ∀ i', (if min (i' + d) J = i then umean Θ (fun θ => if min (S θ) J = i' then X θ else 0) else 0) =
      umean Θ fun θ => if min (i' + d) J = i ∧ min (S θ) J = i' then X θ else 0 := fun i' => by
    by_cases hc : min (i' + d) J = i
    · simp only [hc, if_true, true_and]
    · simp only [hc, if_false, false_and]; simp [umean]
  unfold cls
  simp_rw [h]
  rw [← umean_sum]
  refine umean_mono fun θ => ?_
  by_cases hc : min (d + S θ) J = i
  · rw [if_pos hc]
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun i' => if min (i' + d) J = i ∧ min (S θ) J = i' then X θ else 0)
      (fun i' _ => by split_ifs; exacts [hX θ, le_rfl]) (mem_range.mpr (show min (S θ) J < n by omega)))
    exact (if_pos ⟨by omega, rfl⟩).symm
  · rw [if_neg hc]; exact sum_nonneg fun i' _ => by split_ifs; exacts [hX θ, le_rfl]

set_option maxHeartbeats 400000 in
/-- **One round with 16 leaves.** `G ⊆ L`: the target's group and low-bit class. The local rule (factor `f`, score `Y`) sees the leaves of the group
and some `Λ`; `W x e d` bounds its law over `x` hits at the target leaf, `e` hits in `Ex` and score `d`. `U` bounds the later rounds by state and class. -/
theorem round16 {Λ Θ : Type} [Fintype Λ] [Fintype Θ] (mo : ℕ) (l : L16) {G L : Finset I} (hGL : G ⊆ L) {s h o q : ℕ} (hG : G.card = s)
    (hL : (L \ G).card = h) (ho : (Lᶜ).card = o) (hq : s + h + o = q) {J n D : ℕ} (hn : n = J ∨ n = J + 1)
    (f : (G → L16) → Λ → ℚ) (hf : ∀ r z, 0 ≤ f r z) (Y : (G → L16) → Λ → ℕ) (S : (I → L16) → Θ → ℕ) (X : (I → L16) → Θ → ℚ) (hX : ∀ r θ, 0 ≤ X r θ)
    {W : ℕ → ℕ → ℕ → ℚ} (hW : ∀ x e, x + e ≤ s → ∀ d, umean (G → L16) (fun r => umean Λ fun z => if hs univ {l} r = x ∧ hs univ (Ex mo l) r = e ∧ Y r z = d then f r z else 0) ≤ W x e d)
    (hD : ∀ x e, x + e ≤ s → ∀ d, D < d → W x e d = 0)
    {U : ℕ → ℕ → ℕ → ℕ → ℚ} (hU : ∀ r, ∀ i < n, umean Θ (fun θ => if min (S r θ) J = i then X r θ else 0) ≤
      U (hs G {l} r) (hs (L \ G) {l} r) (hs G (Ex mo l) r + hs (L \ G) (Ex mo l) r + hs Lᶜ ({l} ∪ Ex mo l) r) i) (hU0 : ∀ x j k i, 0 ≤ U x j k i)
    {i : ℕ} (hi : i < n) :
    umean (I → L16) (fun r => umean Λ fun z => umean Θ fun θ => if min (Y (fun i => r i.val) z + S r θ) J = i then f (fun i => r i.val) z * X r θ else 0) ≤
      ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range (D + 1), W x e d *
        ((TP ((1 : ℚ) / 16) ((Ex mo l).card / 16) ((16 - 1 - (Ex mo l).card) / 16))^[h]
          ((TP ((0 : ℚ) / 16) ((1 + (Ex mo l).card) / 16) ((16 - 0 - (1 + (Ex mo l).card)) / 16))^[o] fun j k => cls J n d i (U x j k))) 0 e := by
  set E := Ex mo l with hE
  have dE : Disjoint {l} E := not_Ex mo l
  set TO := TP ((0 : ℚ) / 16) ((1 + E.card) / 16) ((16 - 0 - (1 + E.card)) / 16) with hTO
  set TH := TP ((1 : ℚ) / 16) (E.card / 16) ((16 - 1 - E.card) / 16) with hTH
  have cE : E.card ≤ 15 := by
    have : E ⊆ univ.erase l := fun x hx => by simp only [hE, Ex, mem_filter] at hx; simp [hx.2.1]
    simpa using card_le_card this
  have cE' : (E.card : ℚ) ≤ 15 := by exact_mod_cast cE
  let Φ : ℕ → ℕ → ℕ → ℕ → ℚ := fun d x j k => cls J n d i (U x j k)
  have Φ0 : ∀ d x j k, 0 ≤ Φ d x j k := fun d x j k => sum_nonneg fun i' _ => by split_ifs; exacts [hU0 _ _ _ _, le_rfl]
  -- later rounds
  have h1 : ∀ r z, umean Θ (fun θ => if min (Y (fun i => r i.val) z + S r θ) J = i then f (fun i => r i.val) z * X r θ else 0) ≤
      f (fun i => r i.val) z * Φ (Y (fun i => r i.val) z) (hs G {l} r) (hs (L \ G) {l} r) (hs G E r + hs (L \ G) E r + hs Lᶜ ({l} ∪ E) r) := fun r z => by
    have e : ∀ θ, (if min (Y (fun i => r i.val) z + S r θ) J = i then f (fun i => r i.val) z * X r θ else 0) =
        f (fun i => r i.val) z * if min (Y (fun i => r i.val) z + S r θ) J = i then X r θ else 0 := fun θ => by split_ifs <;> simp
    simp_rw [e]
    rw [umean_mul_left]
    refine mul_le_mul_of_nonneg_left ((cls_mom hn _ hi (S r) (hX r)).trans (sum_le_sum fun i' hi' => ?_)) (hf _ _)
    split_ifs
    · exact hU r i' (mem_range.mp hi')
    · exact le_rfl
  refine (umean_mono fun r => umean_mono fun z => h1 r z).trans ?_
  -- the classes outside the group
  have pG : ∀ (r : I → L16) i a, i ∉ G → (fun j : G => update r i a j.val) = fun j : G => r j.val := fun r i a hi => by
    funext j; exact update_of_ne (fun h : j.val = i => hi (by rw [← h]; exact j.2)) _ _
  have uG : ∀ (r : I → L16) i a P, i ∉ G → hs G P (update r i a) = hs G P r := fun r i a P hi => hs_upd hi P r a
  have step : ∀ z, umean (I → L16) (fun r => f (fun i => r i.val) z *
        Φ (Y (fun i => r i.val) z) (hs G {l} r) (hs (L \ G) {l} r) (hs G E r + hs (L \ G) E r + hs Lᶜ ({l} ∪ E) r)) =
      umean (I → L16) fun r => f (fun i => r i.val) z * (TH^[h] (TO^[o] (Φ (Y (fun i => r i.val) z) (hs G {l} r)))) 0 (hs G E r) := fun z => by
    have lin : ∀ (a b c t : ℚ) (n : ℕ) (g : ℕ → ℕ → ℚ) j k, ((TP a b c)^[n] fun j k => t * g j k) j k = t * ((TP a b c)^[n] g) j k := by
      intro a b c t n
      induction n with
      | zero => intro g j k; rfl
      | succ n ih =>
        intro g j k
        have e : TP a b c (fun j k => t * g j k) = fun j k => t * TP a b c g j k := by funext j k; simp only [TP]; ring
        rw [iterate_succ_apply, iterate_succ_apply, e, ih]
    have p1 := peel (A := L16) (P := ∅) (Q := {l} ∪ E) (by simp) Lᶜ (fun r j k => f (fun i => r i.val) z *
      Φ (Y (fun i => r i.val) z) (hs G {l} r) (hs (L \ G) {l} r + j) (hs G E r + hs (L \ G) E r + k)) fun r i hi a => by
        have hi1 : i ∉ L := mem_compl.mp hi
        have hi2 : i ∉ G := fun h => hi1 (hGL h)
        have hi3 : i ∉ L \ G := fun h => hi1 (mem_sdiff.mp h).1
        simp only [pG r i a hi2, uG r i a _ hi2, hs_upd hi3]
    have p2 := peel (A := L16) dE (L \ G) (fun r j k => f (fun i => r i.val) z *
      (TO^[o] (Φ (Y (fun i => r i.val) z) (hs G {l} r))) j (hs G E r + k)) fun r i hi a => by
        have hi2 : i ∉ G := (mem_sdiff.mp hi).2
        simp only [pG r i a hi2, uG r i a _ hi2]
    simp only [hs_empty, add_zero, Fintype.card_fin, card_empty, Nat.cast_zero, card_union_of_disjoint dE, card_singleton, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, ho, hL] at p1 p2
    rw [p1]
    refine Eq.trans (umean_congr fun r => ?_) (p2.trans (umean_congr fun r => ?_))
    · rw [lin, ← hTO, hTO, TP_shift _ _ _ (hs (L \ G) {l} r) (hs G E r + hs (L \ G) E r) o (Φ (Y (fun i => r i.val) z) (hs G {l} r)) 0 0]; rfl
    · rw [lin]
      have := TP_shift ((1 : ℚ) / 16) (E.card / 16) ((16 - 1 - E.card) / 16) 0 (hs G E r) h (TO^[o] (Φ (Y (fun i => r i.val) z) (hs G {l} r))) 0 0
      simp only [zero_add, add_zero] at this
      rw [this]
  rw [umean_comm]
  simp_rw [step]
  -- the local law
  let Ψ : ℕ → ℕ → ℕ → ℚ := fun x e d => (TH^[h] (TO^[o] (Φ d x))) 0 e
  have Ψ0 : ∀ x e d, 0 ≤ Ψ x e d := fun x e d => by
    have z : ∀ (a b c : ℚ) n, (TP a b c)^[n] (fun _ _ => 0) = fun _ _ => 0 := fun a b c n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply, show TP a b c (fun _ _ => 0) = fun _ _ => 0 by funext j k; simp [TP], ih]
    have a1 := TP_mono (a := (0 : ℚ) / 16) (b := (1 + E.card) / 16) (c := (16 - 0 - (1 + E.card)) / 16) (by norm_num) (by positivity) (div_nonneg (by linarith) (by norm_num)) o
    have a2 := TP_mono (a := (1 : ℚ) / 16) (b := E.card / 16) (c := (16 - 1 - E.card) / 16) (by norm_num) (by positivity) (div_nonneg (by linarith) (by norm_num)) h e
      (f := fun _ _ => 0) (g := TO^[o] (Φ d x)) (fun j k _ => by have := a1 (j + k) (f := fun _ _ => 0) (g := Φ d x) (fun j k _ => Φ0 d x j k) j k le_rfl; rwa [z] at this) 0 e (by omega)
    rwa [z] at a2
  have e1 : ∀ (g : G → L16) (P : Finset L16) (r : I → L16), (fun i : G => r i.val) = g → hs G P r = hs univ P g := fun g P r h => by
    subst h; unfold hs
    symm
    refine card_bij (fun i _ => i.val) (fun i hi => ?_) (fun a _ b _ h => Subtype.ext h) fun i hi => ⟨⟨i, (mem_filter.mp hi).1⟩, ?_, rfl⟩
    · simpa using hi
    · simpa using (mem_filter.mp hi).2
  have e2 := fun z => umean_restrict_finset G (A := L16) fun g => f g z * Ψ (hs univ {l} g) (hs univ E g) (Y g z)
  have e3 : ∀ z, umean (I → L16) (fun r => f (fun i => r i.val) z * (TH^[h] (TO^[o] (Φ (Y (fun i => r i.val) z) (hs G {l} r)))) 0 (hs G E r)) =
      umean (G → L16) fun g => f g z * Ψ (hs univ {l} g) (hs univ E g) (Y g z) := fun z => by
    rw [← e2 z]; exact umean_congr fun r => by rw [e1 _ {l} r rfl, e1 _ E r rfl]
  simp_rw [e3]
  rw [umean_comm, ← umean_prod (fun p : (G → L16) × Λ => f p.1 p.2 * Ψ (hs univ {l} p.1) (hs univ E p.1) (Y p.1 p.2))]
  obtain ⟨N, hN⟩ : ∃ N, ∀ p : (G → L16) × Λ, Y p.1 p.2 ≤ N := ⟨∑ p : (G → L16) × Λ, Y p.1 p.2, fun p => single_le_sum (f := fun p : (G → L16) × Λ => Y p.1 p.2) (fun _ _ => Nat.zero_le _) (mem_univ p)⟩
  have hc : ∀ g : G → L16, hs univ {l} g + hs univ E g ≤ s := fun g => by
    rw [← hs_leaf dE, ← hG, ← Fintype.card_coe]; exact hs_le _ _ _
  have e4 : ∀ p : (G → L16) × Λ, f p.1 p.2 * Ψ (hs univ {l} p.1) (hs univ E p.1) (Y p.1 p.2) =
      ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range (D + N + 1),
        (if hs univ {l} p.1 = x ∧ hs univ E p.1 = e ∧ Y p.1 p.2 = d then f p.1 p.2 else 0) * Ψ x e d := fun p => by
    have := hc p.1; have := hN p
    rw [sum_eq_single_of_mem (hs univ {l} p.1) (mem_range.mpr (by omega)) fun x _ hx => sum_eq_zero fun e _ => sum_eq_zero fun d _ => by rw [if_neg fun h => hx h.1.symm, zero_mul],
      sum_eq_single_of_mem (hs univ E p.1) (mem_range.mpr (by omega)) fun e _ he => sum_eq_zero fun d _ => by rw [if_neg fun h => he h.2.1.symm, zero_mul],
      sum_eq_single_of_mem (Y p.1 p.2) (mem_range.mpr (by omega)) fun d _ hd => by rw [if_neg fun h => hd h.2.2.symm, zero_mul], if_pos ⟨rfl, rfl, rfl⟩]
  have hW' : ∀ x e, x + e ≤ s → ∀ d, umean ((G → L16) × Λ) (fun p => if hs univ {l} p.1 = x ∧ hs univ E p.1 = e ∧ Y p.1 p.2 = d then f p.1 p.2 else 0) ≤ W x e d :=
    fun x e hx d => by rw [umean_prod]; exact hW x e hx d
  rw [umean_congr e4]
  simp only [umean_sum, umean_mul_right]
  refine sum_le_sum fun x hx => sum_le_sum fun e he => ?_
  have hxe : x + e ≤ s := by rw [mem_range] at hx he; omega
  refine (sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (hW' x e hxe d) (Ψ0 x e d)).trans (le_of_eq ?_)
  symm
  refine sum_subset (range_subset_range.mpr (by omega)) fun d _ hd => ?_
  rw [hD x e hxe d (by rw [mem_range] at hd; omega), zero_mul]
end
end P512E
