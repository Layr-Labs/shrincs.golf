-- Modified 2026-12-18 by Kasimir for paired selection counts and routed coverage.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.CodeWFireF4
import ShrincsGolfCandidate.Bgs4.Ext2899.DetachedGameR97
set_option debug.skipKernelTC true
/-! # Weighted middle code: half-known roots. From `S2795/HalfHit`, `HalfCover`, `HalfBound`; nothing depends on the number of leaves (`CodeWHalf.lean`) -/
section
namespace ShrincsGolfCandidate.CodeW.Half

open OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.CodeW.Fire
open scoped BigOperators ENNReal

theorem pow_step (n k : Nat) : n ^ (k + 1) + (k + 1) * n ^ k ≤ (n + 1) ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : n ^ (k + 1) ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
    calc n ^ (k + 1 + 1) + (k + 1 + 1) * n ^ (k + 1) = n * (n ^ (k + 1) + (k + 1) * n ^ k) + n ^ (k + 1) := by ring
      _ ≤ n * (n + 1) ^ (k + 1) + (n + 1) ^ (k + 1) := Nat.add_le_add (Nat.mul_le_mul_left _ ih) h1
      _ = _ := by ring

/-- **Hits**: a product bound without independence between the events. -/
theorem hits_le {X I : Type} [DecidableEq I] (D : ProbComp X) (E : I → X → Prop) [∀ i x, Decidable (E i x)] (w : I → ℝ≥0∞) : ∀ (n : Nat) (T : Finset I),
    (∀ i ∈ T, Pr[E i | D] ≤ w i) → (∀ i ∈ T, ∀ j ∈ T, ∀ x, E i x → E j x → i = j) →
    Pr[fun l => ∀ i ∈ T, ∃ x ∈ l, E i x | sampleList D n] ≤ (n : ℝ≥0∞) ^ T.card * ∏ i ∈ T, w i := by
  intro n
  induction n with
  | zero =>
    intro T _ _
    rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · refine (le_of_eq ?_).trans zero_le
      rw [probEvent_eq_zero_iff]
      intro l hl h
      simp only [sampleList, support_pure, Set.mem_singleton_iff] at hl
      subst hl
      obtain ⟨x, hx, _⟩ := h i hi
      exact absurd hx List.not_mem_nil
  | succ n ih =>
    intro T hw hd
    have h1 : Pr[fun l => ∀ i ∈ T, ∃ x ∈ l, E i x | sampleList D (n + 1)] ≤
        Pr[fun l => ∀ i ∈ T, ∃ x ∈ l, E i x | sampleList D n] +
          ∑ i ∈ T, Pr[E i | D] * Pr[fun l => ∀ j ∈ T.erase i, ∃ x ∈ l, E j x | sampleList D n] := by
      have e : sampleList D (n + 1) = D >>= fun x => sampleList D n >>= fun xs => pure (x :: xs) := rfl
      rw [e, probEvent_bind_eq_tsum]
      have pt : ∀ x, Pr[fun l => ∀ i ∈ T, ∃ x ∈ l, E i x | sampleList D n >>= fun xs => pure (x :: xs)] ≤
          Pr[fun l => ∀ i ∈ T, ∃ x ∈ l, E i x | sampleList D n] +
          ∑ i ∈ T, (if E i x then 1 else 0) * Pr[fun l => ∀ j ∈ T.erase i, ∃ x ∈ l, E j x | sampleList D n] := by
        intro x
        have e2 : Pr[fun l => ∀ i ∈ T, ∃ x ∈ l, E i x | sampleList D n >>= fun xs => pure (x :: xs)] =
            Pr[fun l => ∀ i ∈ T, ∃ y ∈ x :: l, E i y | sampleList D n] := by
          rw [bind_pure_comp, probEvent_map]; rfl
        rw [e2]
        by_cases hx : ∃ i ∈ T, E i x
        · obtain ⟨i, hi, hix⟩ := hx
          refine le_add_left ((?_ : _ ≤ (if E i x then 1 else 0) * Pr[fun l => ∀ j ∈ T.erase i, ∃ x ∈ l, E j x | sampleList D n]).trans
            (Finset.single_le_sum (f := fun i => (if E i x then 1 else 0) * Pr[fun l => ∀ j ∈ T.erase i, ∃ x ∈ l, E j x | sampleList D n]) (fun _ _ => zero_le) hi))
          rw [if_pos hix, one_mul]
          refine probEvent_mono fun l _ h j hj => ?_
          obtain ⟨hj1, hj2⟩ := Finset.mem_erase.mp hj
          obtain ⟨y, hy, hjy⟩ := h j hj2
          rcases List.mem_cons.mp hy with rfl | hy
          · exact absurd (hd j hj2 i hi _ hjy hix) hj1
          · exact ⟨y, hy, hjy⟩
        · refine le_add_right (probEvent_mono fun l _ h j hj => ?_)
          obtain ⟨y, hy, hjy⟩ := h j hj
          rcases List.mem_cons.mp hy with rfl | hy
          · exact absurd ⟨j, hj, hjy⟩ hx
          · exact ⟨y, hy, hjy⟩
      refine (ENNReal.tsum_le_tsum fun x => mul_le_mul_right (pt x) _).trans ?_
      simp only [mul_add, Finset.mul_sum]
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      refine add_le_add (mul_le_of_le_one_left zero_le tsum_probOutput_le_one) (Finset.sum_le_sum fun i _ => ?_)
      rw [probEvent_eq_tsum_ite (mx := D) (p := E i), ← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun x => ?_
      split_ifs <;> simp
    refine h1.trans ((add_le_add (ih T hw hd) (Finset.sum_le_sum (g := fun _ => (n : ℝ≥0∞) ^ (T.card - 1) * ∏ i ∈ T, w i) fun i hi => ?_)).trans ?_)
    · refine (mul_le_mul' (hw i hi) (ih (T.erase i) (fun j hj => hw j (Finset.mem_of_mem_erase hj))
        fun j hj k hk => hd j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk))).trans (le_of_eq ?_)
      rw [Finset.card_erase_of_mem hi, ← Finset.mul_prod_erase T w hi]
      ring
    · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← add_mul]
      refine mul_le_mul_left ?_ _
      rcases hk : T.card with _ | k
      · simp
      · rw [Nat.add_sub_cancel]; exact_mod_cast pow_step n k

/-- Union bound with a count. -/
theorem un {A I : Type} (σ : ProbComp A) (s : Finset I) (E : I → A → Prop) (k : Nat) (b : ℝ≥0∞) (hk : s.card ≤ k)
    (h : ∀ i ∈ s, Pr[E i | σ] ≤ b) : Pr[fun t => ∃ i ∈ s, E i t | σ] ≤ k * b := by
  refine (probEvent_exists_finset_le_sum _ σ _).trans ((Finset.sum_le_card_nsmul _ _ b h).trans ?_)
  rw [nsmul_eq_mul]; exact mul_le_mul_left (by exact_mod_cast hk) _

/-- Events of a signature: `(0, 16 a + x)` is round-0 owner `a` with leaf `x`, and `(r, o)` is owner `o` in round `r`. -/
def ev (U : Nat) (s : Nat × Nat) (c : Paired.Selection) : Prop := if s.1 = 0 then View.owner U c 0 * 16 + c.leaf 0 = s.2 else View.owner U c s.1 = s.2
/-- Events `s` that occur once in `K s` signatures. -/
def K (s : Nat × Nat) : Nat := if s.1 = 0 then 1024 else 512
def okS (U : Nat) (s : Nat × Nat) : Prop := s.1 = 0 ∧ U = 64 ∨ 2 ≤ s.1 ∧ s.1 ≤ 14

theorem xor_cancel' {a b o : Nat} (h : a ^^^ o = b ^^^ o) : a = b := by
  have := congrArg (· ^^^ o) h; simpa [Nat.xor_assoc] using this

theorem card_of_inj {C : Type} [Fintype C] (N : Nat) (f : Nat → C → C) (hf : ∀ a, Function.Injective (f a)) (E : C → Prop) [DecidablePred E]
    (h : ∀ a < N, ∀ b < N, ∀ c c', E c → E c' → f a c = f b c' → a = b) : (Finset.univ.filter E).card * N ≤ Fintype.card C := by
  have := Finset.card_le_card_of_injOn (s := Finset.univ.filter E ×ˢ Finset.range N) (t := Finset.univ) (fun x => f x.2 x.1)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun x hx y hy e => by
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx hy
      have h1 := h _ hx.2 _ hy.2 _ _ hx.1 hy.1 e
      simp only [h1] at e
      exact Prod.ext (hf _ e) h1)
  rwa [Finset.card_product, Finset.card_range, Finset.card_univ] at this

open Classical in
theorem card_of_shift (N : Nat) (M : Nat → Paired.Selection) (E : Paired.Selection → Prop)
    (h : ∀ a < N, ∀ b < N, ∀ c c', E c → E c' → act (M a) c = act (M b) c' → a = b) :
    (Finset.univ.filter E).card * N ≤ Fintype.card Paired.Selection :=
  card_of_inj N (fun a => act (M a)) (fun a => act_inj (M a)) E h

open Classical in
theorem card_ev (j : Nat) (hj : 1 ≤ j) (s : Nat × Nat) (hs : okS (2 ^ j) s) : (Finset.univ.filter (ev (2 ^ j) s)).card * K s ≤ Fintype.card Paired.Selection := by
  obtain ⟨r, o⟩ := s
  rcases hs with ⟨hr, hU⟩ | ⟨h2, h14⟩
  · obtain rfl : r = 0 := hr
    refine card_of_shift 1024 (mk 1) _ fun a ha b hb c c' h h' e => ?_
    have h1 : View.owner (2 ^ j) c 0 * 16 + c.leaf 0 = o := h
    have h1' : View.owner (2 ^ j) c' 0 * 16 + c'.leaf 0 = o := h'
    have l1 := (step4 (2 ^ j) c (r := 0) (by omega)).2
    have l2 := (step4 (2 ^ j) c' (r := 0) (by omega)).2
    have l3 : ∀ a, (mk 1 a).leaf 0 = a % 16 % 16 := fun a => mk_leaf 1 a 0 (by omega)
    have e1 := congrArg (fun c => View.owner (2 ^ j) c 0) e
    have e2 := congrArg (fun c => c.leaf 0) e
    simp only [owner_act _ _ 0 (by omega), leaf_act, l3, (mk_one (U := 2 ^ j) ha (by omega)).1, (mk_one (U := 2 ^ j) hb (by omega)).1,
      show View.owner (2 ^ j) c' 0 = View.owner (2 ^ j) c 0 by omega, show c'.leaf 0 = c.leaf 0 by omega] at e1 e2
    have := xor_cancel' e1; have := xor_cancel' e2
    omega
  · simp only at h2 h14
    have hK : K (r, o) = 512 := if_neg (by simp only; omega)
    have hE : ∀ c, ev (2 ^ j) (r, o) c → View.owner (2 ^ j) c r = o := fun c h => by unfold ev at h; rwa [if_neg (by simp only; omega)] at h
    rw [hK]
    refine card_of_shift 512 (mk r) _ fun a ha b hb c c' h h' e => ?_
    have h1 : ∀ e < 512, View.owner (2 ^ j) (mk r e) r = e := fun e he => by
      rcases (by omega : r = 2 ∨ r = 3 ∨ 4 ≤ r) with rfl | rfl | h4
      · exact (mk_two he (Nat.pow_le_pow_right (n := 2) (by decide) hj)).2.2
      · exact (mk_three he).2.2.2
      · exact (mk_hi he h4 h14).2.2.2
    have := congrArg (fun c => View.owner (2 ^ j) c r) e
    simp only [owner_act _ _ r (by omega), h1 a ha, h1 b hb, hE _ h, hE _ h'] at this
    exact xor_cancel' this

theorem share_le {a k M C : Nat} (hM0 : 0 < M) (hk : 0 < k) (hC : 0 < C) (h : a * k ≤ C) :
    a • ((36 : ℝ≥0∞) / ((M * C : Nat) : ℝ≥0∞)) ≤ 36 / M / k := by
  have hM' : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM0.ne'
  have hk' : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  have hC' : (C : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  rw [nsmul_eq_mul, ENNReal.le_div_iff_mul_le (.inl hk') (.inl (ENNReal.natCast_ne_top _)), Nat.cast_mul, div_eq_mul_inv,
    ENNReal.mul_inv (.inl hM') (.inl (ENNReal.natCast_ne_top _)), div_eq_mul_inv]
  calc (a : ℝ≥0∞) * (36 * ((M : ℝ≥0∞)⁻¹ * (C : ℝ≥0∞)⁻¹)) * k = 36 * (M : ℝ≥0∞)⁻¹ * (((a * k : Nat) : ℝ≥0∞) * (C : ℝ≥0∞)⁻¹) := by push_cast; ring
    _ ≤ 36 * (M : ℝ≥0∞)⁻¹ * ((C : ℝ≥0∞) * (C : ℝ≥0∞)⁻¹) := by gcongr
    _ = _ := by rw [ENNReal.mul_inv_cancel hC' (ENNReal.natCast_ne_top _), mul_one]

end ShrincsGolfCandidate.CodeW.Half

end
section
namespace ShrincsGolfCandidate.CodeW.Half

open ShrincsGolfCandidate.CodeW.Fire
open Finset
open scoped Classical

/-- `S` hits every event of `T`. -/
def HS (U : Nat) (S : Set Paired.Selection) (T : Finset (Nat × Nat)) : Prop := ∀ s ∈ T, ∃ c ∈ S, ev U s c
/-- The events of `T` exclude each other and have the given probabilities. -/
def Ex (U : Nat) (T : Finset (Nat × Nat)) : Prop := (∀ s ∈ T, okS U s) ∧ ∀ s ∈ T, ∀ s' ∈ T, ∀ c, ev U s c → ev U s' c → s = s'

theorem ev_owner {U r o : Nat} (hr : r ≠ 0) (c : Paired.Selection) : ev U (r, o) c ↔ View.owner U c r = o := by unfold ev; rw [if_neg hr]
theorem ev_twin {U o : Nat} (c : Paired.Selection) : ev U (0, o) c ↔ View.owner U c 0 * 16 + c.leaf 0 = o := Iff.rfl

/-- Twin signatures for children `a, ..., a + n - 1`, without the one in `X`. -/
def tw (a n : Nat) (X : Finset Nat) : Finset (Nat × Nat) := (range n \ X).image fun y => (0, (a + y + 512) % 1024)
/-- Round-2 owners `Q` below round-1 owners `m` modulo 32. -/
def bl (m : Nat) (Q : Finset Nat) : Finset (Nat × Nat) := Q.image fun z => (2, 16 * m + z)

theorem mem_tw {a n : Nat} {X : Finset Nat} {s} : s ∈ tw a n X ↔ ∃ y, y < n ∧ y ∉ X ∧ s = (0, (a + y + 512) % 1024) := by
  unfold tw; simp only [mem_image, mem_sdiff, mem_range]
  exact ⟨fun ⟨y, h, e⟩ => ⟨y, h.1, h.2, e.symm⟩, fun ⟨y, h1, h2, e⟩ => ⟨y, ⟨h1, h2⟩, e.symm⟩⟩
theorem mem_bl {m : Nat} {Q : Finset Nat} {s} : s ∈ bl m Q ↔ ∃ z ∈ Q, s = (2, 16 * m + z) := by
  unfold bl; simp only [mem_image]; exact ⟨fun ⟨y, h, e⟩ => ⟨y, h, e.symm⟩, fun ⟨y, h, e⟩ => ⟨y, h, e.symm⟩⟩

theorem tw_card {a n : Nat} {X : Finset Nat} (hn : n ≤ 1024) (hX : X ⊆ range n) : (tw a n X).card = n - X.card := by
  unfold tw
  rw [card_image_of_injOn, card_sdiff_of_subset hX, card_range]
  intro y hy z hz h
  simp only [coe_sdiff, coe_range, Set.mem_diff, Set.mem_Iio, Prod.mk.injEq, true_and] at hy hz h
  omega
theorem bl_card (m : Nat) (Q : Finset Nat) : (bl m Q).card = Q.card := by
  unfold bl; exact card_image_of_injective _ fun y z h => by simp only [Prod.mk.injEq, true_and] at h; omega

theorem tw_ex (a n : Nat) (X : Finset Nat) : Ex 64 (tw a n X) := by
  refine ⟨fun s hs => ?_, fun s hs s' hs' c h h' => ?_⟩
  · obtain ⟨y, _, _, rfl⟩ := mem_tw.mp hs; exact .inl ⟨rfl, rfl⟩
  · obtain ⟨y, _, _, rfl⟩ := mem_tw.mp hs; obtain ⟨z, _, _, rfl⟩ := mem_tw.mp hs'
    rw [ev_twin] at h h'; rw [← h, ← h']

theorem two_ex (U m m' : Nat) (Q Q' : Finset Nat) : Ex U (bl m Q ∪ bl m' Q') := by
  have h0 : ∀ s ∈ bl m Q ∪ bl m' Q', s.1 = 2 := fun s hs => by
    rcases mem_union.mp hs with h | h <;> (obtain ⟨z, _, rfl⟩ := mem_bl.mp h; rfl)
  refine ⟨fun s hs => .inr (by rw [h0 s hs]; decide), fun s hs s' hs' c h h' => ?_⟩
  obtain ⟨r, o⟩ := s; obtain ⟨r', o'⟩ := s'
  obtain rfl : r = 2 := h0 _ hs; obtain rfl : r' = 2 := h0 _ hs'
  rw [ev_owner (by decide)] at h h'; rw [← h, ← h']
theorem two_card {m m' : Nat} (h : m ≠ m') {Q Q' : Finset Nat} (hQ : Q ⊆ range 16) (hQ' : Q' ⊆ range 16) : (bl m Q ∪ bl m' Q').card = Q.card + Q'.card := by
  rw [card_union_of_disjoint, bl_card, bl_card]
  refine disjoint_left.mpr fun s hs hs' => ?_
  obtain ⟨y, hy, rfl⟩ := mem_bl.mp hs; obtain ⟨z, hz, e⟩ := mem_bl.mp hs'
  have := mem_range.mp (hQ hy); have := mem_range.mp (hQ' hz)
  simp only [Prod.mk.injEq, true_and] at e
  omega

/-- Seven twins and the block below the eighth child. -/
def one (h x : Nat) (Q : Finset Nat) : Finset (Nat × Nat) := tw (8 * h) 8 {x} ∪ bl ((8 * h + x) % 32) Q

theorem one_ex {h x : Nat} {Q : Finset Nat} (hx : x < 8) (hQ : Q ⊆ range 16) : Ex 64 (one h x Q) := by
  have key : ∀ s ∈ tw (8 * h) 8 {x}, ∀ s' ∈ bl ((8 * h + x) % 32) Q, ∀ c, ev 64 s c → ev 64 s' c → False := fun s hs s' hs' c e e' => by
    obtain ⟨y, hy, hyx, rfl⟩ := mem_tw.mp hs; obtain ⟨z, hz, rfl⟩ := mem_bl.mp hs'
    rw [ev_twin] at e; rw [ev_owner (by decide)] at e'
    have hz := mem_range.mp (hQ hz)
    have hyx : y ≠ x := fun h => hyx (mem_singleton.mpr h)
    have s0 := (step4 64 c (r := 0) (by omega)).1
    have s1 := (dig4 64 c (r := 1) (by omega)).1
    simp only [Nat.zero_add, Nat.reduceAdd] at s0 s1
    omega
  have hb := two_ex 64 ((8 * h + x) % 32) 0 Q ∅
  refine ⟨fun s hs => ?_, fun s hs s' hs' c e e' => ?_⟩
  · rcases mem_union.mp hs with hs | hs
    · exact (tw_ex _ _ _).1 s hs
    · exact hb.1 s (mem_union_left _ hs)
  · rcases mem_union.mp hs with hs | hs <;> rcases mem_union.mp hs' with hs' | hs'
    · exact (tw_ex _ _ _).2 s hs s' hs' c e e'
    · exact (key s hs s' hs' c e e').elim
    · exact (key s' hs' s hs c e' e).elim
    · exact hb.2 s (mem_union_left _ hs) s' (mem_union_left _ hs') c e e'

theorem one_disj (h x : Nat) (Q : Finset Nat) : Disjoint (tw (8 * h) 8 {x}) (bl ((8 * h + x) % 32) Q) := disjoint_left.mpr fun s hs hs' => by
  obtain ⟨y, _, _, rfl⟩ := mem_tw.mp hs; obtain ⟨z, _, e⟩ := mem_bl.mp hs'
  simp at e

/-- One child of an unsigned owner. -/
theorem child_cases {j o x : Nat} {S : Set Paired.Selection} (hj : j ≤ 6) (h4 : ¬ F4 (2 ^ j) S) (ho : o < 2 ^ j) (hx : x < 16)
    (hk : View.known (2 ^ j) {h ∈ S | View.owner (2 ^ j) h 0 ≠ o} 1 (child 0 o x)) :
    (2 ^ j = 64 ∧ ∃ c ∈ S, ev (2 ^ j) (0, (16 * o + x + 512) % 1024) c) ∨
      ∃ Q ∈ powersetCard 13 (range 16), HS (2 ^ j) S (bl ((16 * o + x) % 32) Q) := by
  have hch : child 0 o x = (16 * o + x) % 512 := by unfold child; rw [roundL_lo (by decide)]; omega
  rw [hch, known_iff _ (by decide)] at hk
  rcases hk with ⟨c, ⟨hc, hne⟩, e⟩ | hk
  · left
    have h1 := step4 (2 ^ j) c (r := 0) (by omega)
    simp only [Nat.zero_add] at h1
    have h2 : View.owner (2 ^ j) c 0 < 2 ^ j := by rw [owner_zero]; exact Nat.mod_lt _ (by positivity)
    have h3 : 2 ^ j = 64 ∨ 2 ^ j ≤ 32 := by
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · exact .inl rfl
      · exact .inr (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : j ≤ 5))
    rcases h3 with h3 | h3
    · exact ⟨h3, c, hc, (ev_twin c).mpr (by omega)⟩
    · omega
  · right
    rw [roundL_lo (by decide)] at hk
    have hk' : ∀ z < 16, View.known (2 ^ j) S 2 (16 * ((16 * o + x) % 32) + z) := fun z hz => by
      have := View.knownRev_mono (T := S) (fun _ h => h.1) _ _ (hk z hz)
      rwa [show child 1 ((16 * o + x) % 512) z = 16 * ((16 * o + x) % 32) + z by unfold child; rw [roundL_lo (by decide)]; omega] at this
    have h3 : (fset (2 ^ j) S 3).card ≤ 3 := by
      by_contra h; exact h4 ⟨3, le_rfl, by decide, by omega⟩
    have hn := full_lt (g := 0) (g' := 0) h3 ((range 16).filter fun z => ¬ View.opened (2 ^ j) S 2 (16 * ((16 * o + x) % 32) + z))
      (fun z => (16 * ((16 * o + x) % 32) + z) % 64) (fun a ha b hb e => by
        simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha hb e; omega) (fun z hz => by
        obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
        exact ⟨Nat.mod_lt _ (by decide), full_of le_rfl (by decide) (hk' z (mem_range.mp hz1)) hz2⟩)
    have hs := card_filter_add_card_filter_not (s := range 16) fun z => View.opened (2 ^ j) S 2 (16 * ((16 * o + x) % 32) + z)
    rw [card_range] at hs
    obtain ⟨Q, hQ, hQc⟩ := exists_subset_card_eq (by omega : 13 ≤ ((range 16).filter fun z => View.opened (2 ^ j) S 2 (16 * ((16 * o + x) % 32) + z)).card)
    refine ⟨Q, mem_powersetCard.mpr ⟨hQ.trans (filter_subset _ _), hQc⟩, fun s hs => ?_⟩
    obtain ⟨z, hz, rfl⟩ := mem_bl.mp hs
    obtain ⟨c, hc, e⟩ := (mem_filter.mp (hQ hz)).2
    exact ⟨c, hc, (ev_owner (by decide) c).mpr e⟩

/-- The indirect ways to know a half, other than four full groups. -/
def Two (U : Nat) (S : Set Paired.Selection) : Prop := ∃ m ∈ range 32, ∃ m' ∈ range 32, m ≠ m' ∧ ∃ Q ∈ powersetCard 13 (range 16), ∃ Q' ∈ powersetCard 13 (range 16),
  HS U S (bl m Q ∪ bl m' Q')
def One (U : Nat) (S : Set Paired.Selection) : Prop := ∃ h ∈ range 128, ∃ x ∈ range 8, ∃ Q ∈ powersetCard 13 (range 16), HS U S (one h x Q)

theorem hs_union {U : Nat} {S : Set Paired.Selection} {T T' : Finset (Nat × Nat)} (h : HS U S T) (h' : HS U S T') : HS U S (T ∪ T') := fun s hs =>
  (mem_union.mp hs).elim (h s) (h' s)

/-- **A half**: four full groups, two blocks, a block and 7 twin signatures, or 8 twin signatures. -/
theorem half_cases {j o b : Nat} {S : Set Paired.Selection} (hj : j ≤ 6) (ho : o < 2 ^ j) (hb : b < 2) (hk : View.halfKnown (2 ^ j) S o b) :
    (F4 (2 ^ j) S ∨ Two (2 ^ j) S ∨ 2 ^ j = 64 ∧ One (2 ^ j) S) ∨ 2 ^ j = 64 ∧ HS (2 ^ j) S (tw (8 * (2 * o + b)) 8 ∅) := by
  by_cases h4 : F4 (2 ^ j) S
  · exact .inl (.inl h4)
  have hU : 2 ^ j ≤ 64 := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have hc := fun x (hx : x < 8) => child_cases hj h4 ho (by omega : 8 * b + x < 16) (hk x hx)
  simp only [show ∀ x, 16 * o + (8 * b + x) = 8 * (2 * o + b) + x from fun x => by omega] at hc
  by_cases ha : ∀ x < 8, 2 ^ j = 64 ∧ ∃ c ∈ S, ev (2 ^ j) (0, (8 * (2 * o + b) + x + 512) % 1024) c
  · refine .inr ⟨(ha 0 (by decide)).1, fun s hs => ?_⟩
    obtain ⟨y, hy, _, rfl⟩ := mem_tw.mp hs
    exact (ha y hy).2
  push Not at ha
  obtain ⟨x, hx, hnx⟩ := ha
  obtain ⟨Q, hQ, hQh⟩ := (hc x hx).resolve_left fun h => h.2.elim fun c h' => hnx h.1 c h'.1 h'.2
  by_cases hb' : ∀ y < 8, y ≠ x → 2 ^ j = 64 ∧ ∃ c ∈ S, ev (2 ^ j) (0, (8 * (2 * o + b) + y + 512) % 1024) c
  · obtain ⟨y, hy, hyx⟩ : ∃ y < 8, y ≠ x := by
      rcases Nat.eq_zero_or_pos x with rfl | h
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by omega⟩
    refine .inl (.inr (.inr ⟨(hb' y hy hyx).1, 2 * o + b, mem_range.mpr (by omega), x, mem_range.mpr hx, Q, hQ, hs_union (fun s hs => ?_) hQh⟩))
    obtain ⟨z, hz, hzx, rfl⟩ := mem_tw.mp hs
    exact (hb' z hz fun h => hzx (mem_singleton.mpr h)).2
  · push Not at hb'
    obtain ⟨y, hy, hyx, hny⟩ := hb'
    obtain ⟨Q', hQ', hQh'⟩ := (hc y hy).resolve_left fun h => h.2.elim fun c h' => hny h.1 c h'.1 h'.2
    exact .inl (.inr (.inl ⟨_, mem_range.mpr (Nat.mod_lt _ (by decide)), _, mem_range.mpr (Nat.mod_lt _ (by decide)), by omega, Q, hQ, Q', hQ', hs_union hQh hQh'⟩))

/-- **A whole root**: an indirect way, or 16 twin signatures. -/
theorem root_cases {j o : Nat} {S : Set Paired.Selection} (hj : j ≤ 6) (ho : o < 2 ^ j) (hk : ∀ b < 2, View.halfKnown (2 ^ j) S o b) :
    (F4 (2 ^ j) S ∨ Two (2 ^ j) S ∨ 2 ^ j = 64 ∧ One (2 ^ j) S) ∨ 2 ^ j = 64 ∧ HS (2 ^ j) S (tw (16 * o) 16 ∅) := by
  rcases half_cases hj ho (by decide) (hk 0 (by decide)) with h | ⟨hU, h0⟩
  · exact .inl h
  rcases half_cases hj ho (by decide) (hk 1 (by decide)) with h | ⟨_, h1⟩
  · exact .inl h
  refine .inr ⟨hU, fun s hs => ?_⟩
  obtain ⟨y, hy, hn, rfl⟩ := mem_tw.mp hs
  by_cases h8 : y < 8
  · exact h0 _ (mem_tw.mpr ⟨y, h8, hn, by rw [show 8 * (2 * o + 0) = 16 * o by omega]⟩)
  · exact h1 _ (mem_tw.mpr ⟨y - 8, by omega, notMem_empty _, by rw [show 8 * (2 * o + 1) + (y - 8) = 16 * o + y by omega]⟩)

/-- The owners that `f4_witness` gives. -/
noncomputable def nd (r : Nat) (A G : Finset Nat) (f : (g : Nat) → g ∈ G → Finset Nat) : Finset (Nat × Nat) :=
  need1 r A G ∪ need2 r G (fun g => if hg : g ∈ G then f g hg else ∅)

/-- They contain 32 events that exclude each other. -/
theorem f4_events (U : Nat) {r : Nat} {A G : Finset Nat} {f : (g : Nat) → g ∈ G → Finset Nat} (hr : r ∈ Icc 3 14) (hA : A ∈ powersetCard 4 (range 64))
    (hf : f ∈ G.pi fun _ => powersetCard 5 (range 8)) (hx : r = 14 → G = ∅) :
    ∃ T : Finset (Nat × Nat), T.card = 32 ∧ Ex U T ∧ (∀ s ∈ T, s.1 ≠ 0) ∧ ∀ S, (∀ s ∈ nd r A G f, View.opened U S s.1 s.2) → HS U S T := by
  obtain ⟨hr1, hr2⟩ := mem_Icc.mp hr
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq ((Nat.le_add_right 32 G.card).trans
    (need_card r A G (fun g => if hg : g ∈ G then f g hg else ∅) (mem_powersetCard.mp hA).2 fun g hg => by
      have := mem_powersetCard.mp (mem_pi.mp hf g hg); simp only [dif_pos hg]; exact ⟨this.2, this.1⟩))
  have hm : ∀ s ∈ T, (s.1 = r ∧ s.2 % 64 ∉ G) ∨ (s.1 = r + 1 ∧ r < 14 ∧ s.2 / 8 ∈ G) := fun s hs => by
    rcases mem_union.mp (hT hs) with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      exact .inl ⟨rfl, (mem_filter.mp hp).2⟩
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      obtain ⟨hp1, hp2⟩ := mem_sigma.mp hp
      rw [dif_pos hp1] at hp2
      have := mem_range.mp ((mem_powersetCard.mp (mem_pi.mp hf _ hp1)).1 hp2)
      refine .inr ⟨rfl, ?_, by simp only; rwa [show (8 * p.1 + p.2) / 8 = p.1 by omega]⟩
      by_contra h14
      rw [hx (by omega)] at hp1; exact absurd hp1 (notMem_empty _)
  have h3 : ∀ s ∈ T, s.1 ≠ 0 ∧ 2 ≤ s.1 ∧ s.1 ≤ 14 := fun s hs => by rcases hm s hs with h | h <;> omega
  refine ⟨T, hTc, ⟨fun s hs => .inr (h3 s hs).2, fun s hs s' hs' c h1 h2 => ?_⟩, fun s hs => (h3 s hs).1, fun S ho s hs => ?_⟩
  · replace h1 := (ev_owner (h3 s hs).1 c).mp h1
    replace h2 := (ev_owner (h3 s' hs').1 c).mp h2
    have key : ∀ s ∈ T, ∀ s' ∈ T, View.owner U c s.1 = s.2 → View.owner U c s'.1 = s'.2 → s.1 = r → s'.1 = r + 1 → False := fun s hs s' hs' h1 h2 h3 h4 => by
      have a := (hm s hs).resolve_right (by omega)
      have b := (hm s' hs').resolve_left (by omega)
      have := (dig3 U c (r := r) (by omega) b.2.1).1
      rw [← h4, h2, ← h3, h1] at this
      exact a.2 (this ▸ b.2.2)
    rcases hm s hs with a | a <;> rcases hm s' hs' with b | b
    · exact Prod.ext (by omega) (by rw [← h1, ← h2, a.1, b.1])
    · exact (key s hs s' hs' h1 h2 a.1 b.1).elim
    · exact (key s' hs' s hs h2 h1 b.1 a.1).elim
    · exact Prod.ext (by omega) (by rw [← h1, ← h2, a.1, b.1])
  · obtain ⟨c, hc, e⟩ := ho s (hT hs)
    exact ⟨c, hc, (ev_owner (h3 s hs).1 c).mpr e⟩

end ShrincsGolfCandidate.CodeW.Half

end
section
namespace ShrincsGolfCandidate.CodeW.Half

open OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.CodeW.Fire
open scoped BigOperators ENNReal

set_option exponentiation.threshold 1000

noncomputable def oq (x : ℚ) : ℝ≥0∞ := ENNReal.ofReal (x : ℝ)
theorem oq_mono {a b : ℚ} (h : a ≤ b) : oq a ≤ oq b := ENNReal.ofReal_le_ofReal (by exact_mod_cast h)
theorem oq_add {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : oq (a + b) = oq a + oq b := by
  unfold oq; rw [Rat.cast_add, ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]
theorem oq_mul {a : ℚ} (ha : 0 ≤ a) (b : ℚ) : oq (a * b) = oq a * oq b := by
  unfold oq; rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast ha)]
theorem oq_nat (n : Nat) : oq n = n := by unfold oq; rw [Rat.cast_natCast, ENNReal.ofReal_natCast]
theorem oq_nm (n : Nat) (b : ℚ) : (n : ℝ≥0∞) * oq b = oq (n * b) := by rw [oq_mul (Nat.cast_nonneg n), oq_nat]
theorem oq_pow {a : ℚ} (ha : 0 ≤ a) (k : Nat) : oq a ^ k = oq (a ^ k) := by
  unfold oq; rw [Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast ha)]

/-- Price of one event: load `n * 36 / M` over `k`. -/
def pr (n M k : Nat) : ℚ := (n * 36 : Nat) / (M * k : ℚ)
theorem pr_nonneg (n M k : Nat) : 0 ≤ pr n M k := by unfold pr; positivity
theorem pr_eq {n M k : Nat} (hM : 0 < M) (hk : 0 < k) : ((n * 36 : Nat) : ℝ≥0∞) / M / k = oq (pr n M k) := by
  unfold oq pr
  have h1 : (0 : ℝ) < M := by exact_mod_cast hM
  have h2 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← div_div, Rat.cast_div, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast, ENNReal.ofReal_div_of_pos h2, ENNReal.ofReal_div_of_pos h1,
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

section
theorem prod_const' {T : Finset (Nat × Nat)} {n M k c : Nat} (hc : T.card = c) (h : ∀ s ∈ T, K s = k) :
    ∏ s ∈ T, oq (pr n M (K s)) = oq (pr n M k ^ c) := by
  rw [Finset.prod_congr rfl fun s hs => by rw [h s hs], Finset.prod_const, hc, oq_pow (pr_nonneg _ _ _)]

theorem K_tw {a n : Nat} {X : Finset Nat} : ∀ s ∈ tw a n X, K s = 1024 := fun s hs => by obtain ⟨_, _, _, rfl⟩ := mem_tw.mp hs; rfl
theorem K_bl {m : Nat} {Q : Finset Nat} : ∀ s ∈ bl m Q, K s = 512 := fun s hs => by obtain ⟨_, _, rfl⟩ := mem_bl.mp hs; rfl

def twoB (n M : Nat) : ℚ := (32 : Nat) * ((32 : Nat) * ((560 : Nat) * ((560 : Nat) * pr n M 512 ^ 26)))
def oneB (n M : Nat) : ℚ := (128 : Nat) * ((8 : Nat) * ((560 : Nat) * (pr n M 1024 ^ 7 * pr n M 512 ^ 13)))
def f4B (n M : Nat) : ℚ := (12 : Nat) * ((635376 : Nat) * ((4 : Nat) * ((4960 : Nat) * ((175616 : Nat) * pr n M 512 ^ 32))))
end

/-- Indirect ways, for `N` positions of which `N2` have 64 owners. -/
def indB (N N2 n M : Nat) : ℚ := N * f4B n M + (N * twoB n M + N2 * oneB n M)

theorem f4B_nonneg (n M : Nat) : 0 ≤ f4B n M := by have := pr_nonneg n M 512; unfold f4B; positivity
theorem twoB_nonneg (n M : Nat) : 0 ≤ twoB n M := by have := pr_nonneg n M 512; unfold twoB; positivity
theorem oneB_nonneg (n M : Nat) : 0 ≤ oneB n M := by have := pr_nonneg n M 512; have := pr_nonneg n M 1024; unfold oneB; positivity

section
end

/-- Shallow leaves. -/
def sf (a b : Nat) : Finset (Fin (a + b)) := Finset.univ.filter fun i => a ≤ i.val
theorem mem_sf {a b : Nat} (i : Fin (a + b)) : i ∈ sf a b ↔ a ≤ i.val := by unfold sf; simp
theorem card_sf (a b : Nat) : (sf a b).card = b := by
  unfold sf
  rw [Finset.card_filter, Fin.sum_univ_add, Finset.sum_congr rfl fun i _ => by rw [Fin.val_castAdd, if_neg (by omega)], Finset.sum_const_zero, zero_add,
    Finset.sum_congr rfl fun i _ => by rw [Fin.val_natAdd, if_pos (by omega)], Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

end ShrincsGolfCandidate.CodeW.Half

end
