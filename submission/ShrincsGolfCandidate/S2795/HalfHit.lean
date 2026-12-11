import ShrincsGolfCandidate.S2795.Pos
import ShrincsGolfCandidate.S2795.FireAct
import ShrincsGolfCandidate.Bgs4.Ext2899.DetachedGameR97

/-! # Half-known roots: signatures that hit given owners (`HalfHit.lean`)

`n` independent draws hit `k` given events that exclude each other with probability at most `n ^ k` times the product of their
probabilities. An event here is a position together with an owner, or with a round-0 owner and leaf. -/

namespace ShrincsGolfCandidate.S2795.Half

open OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open ShrincsGolfCandidate.S2795.Fire
open scoped BigOperators ENNReal

/-! ### General part -/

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

/-! ### Owners -/

/-- Events of a signature: `(0, 16 a + x)` is round-0 owner `a` with leaf `x`, and `(r, o)` is owner `o` in round `r`. -/
def ev (U : Nat) (s : Nat × Nat) (c : Choice) : Prop := if s.1 = 0 then owner U c 0 * 16 + c.leaf 0 = s.2 else owner U c s.1 = s.2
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
theorem card_of_shift (N : Nat) (M : Nat → Choice) (E : Choice → Prop)
    (h : ∀ a < N, ∀ b < N, ∀ c c', E c → E c' → act (M a) c = act (M b) c' → a = b) :
    (Finset.univ.filter E).card * N ≤ Fintype.card Choice :=
  card_of_inj N (fun a => act (M a)) (fun a => act_inj (M a)) E h

open Classical in
theorem card_ev (j : Nat) (hj : 1 ≤ j) (s : Nat × Nat) (hs : okS (2 ^ j) s) : (Finset.univ.filter (ev (2 ^ j) s)).card * K s ≤ Fintype.card Choice := by
  obtain ⟨r, o⟩ := s
  rcases hs with ⟨hr, hU⟩ | ⟨h2, h14⟩
  · obtain rfl : r = 0 := hr
    refine card_of_shift 1024 (mk 1) _ fun a ha b hb c c' h h' e => ?_
    have h1 : owner (2 ^ j) c 0 * 16 + c.leaf 0 = o := h
    have h1' : owner (2 ^ j) c' 0 * 16 + c'.leaf 0 = o := h'
    have l1 := (step4 (2 ^ j) c (r := 0) (by omega)).2
    have l2 := (step4 (2 ^ j) c' (r := 0) (by omega)).2
    have l3 : ∀ a, (mk 1 a).leaf 0 = a % 16 % 16 := fun a => mk_leaf 1 a 0 (by omega)
    have e1 := congrArg (fun c => owner (2 ^ j) c 0) e
    have e2 := congrArg (fun c => c.leaf 0) e
    simp only [owner_act _ _ 0 (by omega), leaf_act, l3, (mk_one (U := 2 ^ j) ha (by omega)).1, (mk_one (U := 2 ^ j) hb (by omega)).1,
      show owner (2 ^ j) c' 0 = owner (2 ^ j) c 0 by omega, show c'.leaf 0 = c.leaf 0 by omega] at e1 e2
    have := xor_cancel' e1; have := xor_cancel' e2
    omega
  · simp only at h2 h14
    have hK : K (r, o) = 512 := if_neg (by simp only; omega)
    have hE : ∀ c, ev (2 ^ j) (r, o) c → owner (2 ^ j) c r = o := fun c h => by unfold ev at h; rwa [if_neg (by simp only; omega)] at h
    rw [hK]
    refine card_of_shift 512 (mk r) _ fun a ha b hb c c' h h' e => ?_
    have h1 : ∀ e < 512, owner (2 ^ j) (mk r e) r = e := fun e he => by
      rcases (by omega : r = 2 ∨ r = 3 ∨ 4 ≤ r) with rfl | rfl | h4
      · exact (mk_two he (Nat.pow_le_pow_right (n := 2) (by decide) hj)).2.2
      · exact (mk_three he).2.2.2
      · exact (mk_hi he h4 h14).2.2.2
    have := congrArg (fun c => owner (2 ^ j) c r) e
    simp only [owner_act _ _ r (by omega), h1 a ha, h1 b hb, hE _ h, hE _ h'] at this
    exact xor_cancel' this

/-! ### The law of a signed digest -/

/-- Draws of a key with usable positions `S` (the field `dist` of `IsKey`). -/
def Draw (S : Finset HTPos) (D : ProbComp GoodDigest) : Prop := ∀ g : GoodDigest, Pr[= g | D] =
    if g.pos ∈ S then (g.pos.slot : ℝ≥0∞) / ((wgt S * Fintype.card Choice : Nat) : ℝ≥0∞) else 0

theorem slot_le (p : HTPos) : p.slot ≤ 36 := by unfold HTPos.slot lw; split_ifs <;> decide

def gdE : GoodDigest ≃ HTPos × Choice := ⟨fun g => (g.pos, g.ch), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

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

open Classical in
theorem draw_le {S : Finset HTPos} {D : ProbComp GoodDigest} (hD : Draw S D) {M : Nat} (hM0 : 0 < M) (hM : M ≤ wgt S) (p : HTPos)
    (E : Choice → Prop) (k : Nat) (hk : 0 < k) (h : (Finset.univ.filter E).card * k ≤ Fintype.card Choice) :
    Pr[fun g => g.pos = p ∧ E g.ch | D] ≤ 36 / M / k := by
  have h1 : Pr[fun g => g.pos = p ∧ E g.ch | D] ≤ ∑ c ∈ Finset.univ.filter E, (36 : ℝ≥0∞) / ((M * Fintype.card Choice : Nat) : ℝ≥0∞) := by
    rw [probEvent_eq_tsum_ite, ← gdE.symm.tsum_eq, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single p]
    · rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun c _ => ?_
      change (if p = p ∧ E c then Pr[= (⟨p, c⟩ : GoodDigest) | D] else 0) ≤ _
      by_cases hc : E c
      · rw [if_pos ⟨rfl, hc⟩, if_pos hc, hD]
        split_ifs
        · exact ENNReal.div_le_div (by exact_mod_cast slot_le p) (by exact_mod_cast Nat.mul_le_mul_right _ hM)
        · exact zero_le
      · rw [if_neg fun h => hc h.2, if_neg hc]
    · intro q _ hq
      refine Finset.sum_eq_zero fun c _ => if_neg fun h => hq h.1
    · exact fun h => absurd (Finset.mem_univ _) h
  refine h1.trans ?_
  rw [Finset.sum_const]
  exact share_le hM0 hk Fintype.card_pos h

/-- The signed digests `t` hit every event of `T` at position `p`. -/
def Hit (t : List GoodDigest) (p : HTPos) (T : Finset (Nat × Nat)) : Prop := ∀ s ∈ T, ∃ c, (⟨p, c⟩ : GoodDigest) ∈ t ∧ ev p.U s c

/-- **Hits at one position**: each event costs the load `n * 36 / M` over 512 or 1,024. -/
theorem hit_le {S : Finset HTPos} {D : ProbComp GoodDigest} (hD : Draw S D) {M : Nat} (hM0 : 0 < M) (hM : M ≤ wgt S) (n : Nat) (p : HTPos)
    (T : Finset (Nat × Nat)) (hT : ∀ s ∈ T, okS p.U s) (hd : ∀ s ∈ T, ∀ s' ∈ T, ∀ c, ev p.U s c → ev p.U s' c → s = s') :
    Pr[fun t => Hit t p T | sampleList D n] ≤ ∏ s ∈ T, ((n * 36 : Nat) : ℝ≥0∞) / M / (K s : Nat) := by
  classical
  have h := hits_le D (fun s (g : GoodDigest) => g.pos = p ∧ ev p.U s g.ch) (fun s => 36 / M / (K s : Nat)) n T
    (fun s hs => draw_le hD hM0 hM p _ (K s) (by unfold K; split_ifs <;> decide) (card_ev p.uLog (by unfold HTPos.uLog; omega) s (hT s hs)))
    (fun s hs s' hs' g h h' => hd s hs s' hs' g.ch h.2 h'.2)
  refine (probEvent_mono fun t _ ht s hs => ?_).trans (h.trans (le_of_eq ?_))
  · obtain ⟨c, hc, he⟩ := ht s hs
    exact ⟨_, hc, rfl, he⟩
  · rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp only [div_eq_mul_inv]; push_cast; ring

end ShrincsGolfCandidate.S2795.Half
