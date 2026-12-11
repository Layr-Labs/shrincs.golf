import ShrincsGolfCandidate.S2795.Wots
import ShrincsGolfCandidate.S2795.Counts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Function

/-! # The WOTS code (`WotsProof.lean`). Lane `codec`. -/

namespace ShrincsGolfCandidate.S2795

namespace WotsCode

/-- Common form of `digFind` and `splitFind`: first index whose block of `c j` ranks holds `r`. -/
def find (c : Nat → Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, d, r => (d, r)
  | fuel + 1, d, r => if r < c d then (d, r) else find c fuel (d + 1) (r - c d)

theorem digFind_eq (w k s : Nat) : ∀ fuel d r, digFind w k s fuel d r = find (fun d => if d ≤ s then cntW w k (s - d) else 0) fuel d r
  | 0, _, _ => rfl
  | fuel + 1, d, r => by simp only [digFind, find, digFind_eq w k s fuel]

theorem splitFind_eq (w h g V : Nat) : ∀ fuel d r, splitFind w h g V fuel d r = find (fun d => cntW w h d * cntW w g (V - d)) fuel d r
  | 0, _, _ => rfl
  | fuel + 1, d, r => by simp only [splitFind, find, splitFind_eq w h g V fuel]

theorem find_spec (c : Nat → Nat) : ∀ fuel d r, r < ∑ j ∈ Finset.range fuel, c (d + j) →
    d ≤ (find c fuel d r).1 ∧ (find c fuel d r).1 < d + fuel ∧ (find c fuel d r).2 < c (find c fuel d r).1 ∧
      r = ∑ j ∈ Finset.Ico d (find c fuel d r).1, c j + (find c fuel d r).2
  | 0, _, _, h => by simp at h
  | fuel + 1, d, r, h => by
    rw [Finset.sum_range_succ', Nat.add_zero d, Finset.sum_congr rfl fun j _ => by rw [show d + (j + 1) = d + 1 + j by omega]] at h
    rw [find]
    by_cases hr : r < c d
    · rw [if_pos hr]; exact ⟨le_rfl, by simp, hr, by simp⟩
    · rw [if_neg hr]
      obtain ⟨a, b, e, f⟩ := find_spec c fuel (d + 1) (r - c d) (by omega)
      refine ⟨by omega, by omega, e, ?_⟩
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      omega

theorem find_eq (c : Nat → Nat) : ∀ fuel d d' r', d ≤ d' → d' < d + fuel → r' < c d' →
    find c fuel d (∑ j ∈ Finset.Ico d d' , c j + r') = (d', r')
  | 0, _, _, _, h, h', _ => by omega
  | fuel + 1, d, d', r', h, h', hr => by
    rw [find]
    rcases Nat.eq_or_lt_of_le h with rfl | h1
    · simp [hr]
    · rw [Finset.sum_eq_sum_Ico_succ_bot h1, if_neg (by omega), ← find_eq c fuel (d + 1) d' r' h1 (by omega) hr]
      congr 1; omega

/-- The last block needs no test. -/
theorem find_succ (c : Nat → Nat) : ∀ fuel d r, r < ∑ j ∈ Finset.range (fuel + 1), c (d + j) → find c fuel d r = find c (fuel + 1) d r
  | 0, d, r, h => by
    rw [Finset.sum_range_one, Nat.add_zero] at h
    simp [find, h]
  | fuel + 1, d, r, h => by
    rw [Finset.sum_range_succ', Nat.add_zero d, Finset.sum_congr rfl fun j _ => by rw [show d + (j + 1) = d + 1 + j by omega]] at h
    rw [find, show find c (fuel + 1 + 1) d r = if r < c d then (d, r) else find c (fuel + 1) (d + 1) (r - c d) from rfl]
    by_cases hr : r < c d
    · rw [if_pos hr, if_pos hr]
    · rw [if_neg hr, if_neg hr, find_succ c fuel (d + 1) _ (by omega)]

theorem sum_prefix_lt (c : Nat → Nat) {n d r : Nat} (hd : d < n) (hr : r < c d) :
    ∑ j ∈ Finset.Ico 0 d, c j + r < ∑ j ∈ Finset.range n, c j := by
  have h1 : ∑ j ∈ Finset.range (d + 1), c j ≤ ∑ j ∈ Finset.range n, c j :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hd)
  rw [Finset.sum_range_succ] at h1
  rw [← Finset.range_eq_Ico]
  omega

/-- `find` from 0 numbers the pairs `(d, r)` with `r < c d`. -/
theorem find_bij (c : Nat → Nat) (n : Nat) :
    Set.BijOn (find c n 0) (Set.Iio (∑ j ∈ Finset.range n, c j)) {x | x.1 < n ∧ x.2 < c x.1} := by
  have key := fun r (h : r ∈ Set.Iio (∑ j ∈ Finset.range n, c j)) => find_spec c n 0 r (by simpa only [Nat.zero_add, Set.mem_Iio] using h)
  refine ⟨fun r h => ⟨by simpa using (key r h).2.1, (key r h).2.2.1⟩, fun r h r' h' e => ?_, fun x hx => ?_⟩
  · rw [(key r h).2.2.2, (key r' h').2.2.2, e]
  · exact ⟨_, sum_prefix_lt c hx.1 hx.2, find_eq c n 0 x.1 x.2 (Nat.zero_le _) (by have := hx.1; omega) hx.2⟩

/-- Words of `k` digits below `w` with digit sum `s`. -/
def HalfOK (w k s : Nat) (v : List Nat) : Prop := v.length = k ∧ (∀ d ∈ v, d < w) ∧ v.sum = s

/-- `unrankHalf` numbers the words of one half. -/
theorem unrankHalf_bij (w : Nat) : ∀ k s, Set.BijOn (unrankHalf w k s) (Set.Iio (cntW w k s)) {v | HalfOK w k s v}
  | 0, s => by
    refine ⟨fun r h => ?_, fun r h r' h' _ => ?_, fun v hv => ?_⟩
    · simp only [Set.mem_Iio, cntW] at h
      split_ifs at h with hs
      · simp [unrankHalf, HalfOK, hs]
      · omega
    · simp only [Set.mem_Iio, cntW] at h h'
      split_ifs at h h' <;> omega
    · obtain ⟨h1, _, h3⟩ := hv
      obtain rfl := List.length_eq_zero_iff.1 h1
      simp only [List.sum_nil] at h3
      exact ⟨0, by simp [cntW, ← h3], rfl⟩
  | k + 1, s => by
    have F := find_bij (fun d => if d ≤ s then cntW w k (s - d) else 0) w
    have hc : ∀ x : Nat × Nat, x.2 < (if x.1 ≤ s then cntW w k (s - x.1) else 0) ↔ x.1 ≤ s ∧ x.2 < cntW w k (s - x.1) := by
      intro x; split_ifs with h <;> simp [h]
    have hu : ∀ r, unrankHalf w (k + 1) s r = (find (fun d => if d ≤ s then cntW w k (s - d) else 0) w 0 r).1 ::
        unrankHalf w k (s - (find (fun d => if d ≤ s then cntW w k (s - d) else 0) w 0 r).1)
          (find (fun d => if d ≤ s then cntW w k (s - d) else 0) w 0 r).2 := fun r => by
      simp only [unrankHalf, digFind_eq]
    generalize find (fun d => if d ≤ s then cntW w k (s - d) else 0) w 0 = f at F hu
    refine ⟨fun r h => ?_, fun r h r' h' e => ?_, fun v hv => ?_⟩
    · obtain ⟨h1, h2⟩ := F.1 h
      obtain ⟨h2, h3⟩ := (hc _).1 h2
      obtain ⟨a, b, c⟩ := (unrankHalf_bij w k _).1 h3
      show HalfOK _ _ _ _
      rw [hu]
      refine ⟨by rw [List.length_cons, a], fun d hd => ?_, by rw [List.sum_cons, c]; omega⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact h1
      · exact b d hd
    · obtain ⟨_, h2⟩ := F.1 h
      obtain ⟨_, h2'⟩ := F.1 h'
      have h3 := ((hc _).1 h2).2
      have h3' := ((hc _).1 h2').2
      rw [hu, hu, List.cons.injEq] at e
      obtain ⟨e1, e2⟩ := e
      rw [← e1] at h3' e2
      exact F.2.1 h h' (Prod.ext e1 ((unrankHalf_bij w k _).2.1 h3 h3' e2))
    · obtain ⟨h1, h2, h3⟩ := hv
      obtain ⟨d, t, rfl⟩ := List.exists_cons_of_length_eq_add_one h1
      rw [List.sum_cons] at h3
      obtain ⟨r', hr', e⟩ := (unrankHalf_bij w k (s - d)).2.2
        (show t ∈ {v | HalfOK w k (s - d) v} from ⟨by simpa using h1, fun x hx => h2 x (List.mem_cons_of_mem _ hx), by omega⟩)
      obtain ⟨r, hr, e'⟩ := F.2.2 (show (d, r') ∈ _ from ⟨h2 d List.mem_cons_self, (hc (d, r')).2 ⟨by simp only; omega, hr'⟩⟩)
      exact ⟨r, hr, by rw [hu, e', e]⟩

/-- The two halves together, for any shape. -/
theorem split_bij (w h g V : Nat) : Set.BijOn
    (fun r => let x := splitFind w h g V V 0 r
      unrankHalf w h x.1 (x.2 / cntW w g (V - x.1)) ++ unrankHalf w g (V - x.1) (x.2 % cntW w g (V - x.1)))
    (Set.Iio (∑ j ∈ Finset.range (V + 1), cntW w h j * cntW w g (V - j))) {v | HalfOK w (h + g) V v} := by
  have F := (find_bij (fun d => cntW w h d * cntW w g (V - d)) (V + 1)).congr (f₂ := splitFind w h g V V 0) fun r hr => by
    rw [splitFind_eq, find_succ _ V _ _ (by simpa only [Nat.zero_add, Set.mem_Iio] using hr)]
  generalize splitFind w h g V V 0 = f at F
  have pos : ∀ {x : Nat × Nat}, x.2 < cntW w h x.1 * cntW w g (V - x.1) → 0 < cntW w g (V - x.1) := fun {x} hx =>
    Nat.pos_of_ne_zero fun h0 => by rw [h0] at hx; simp at hx
  refine ⟨fun r hr => ?_, fun r hr r' hr' e => ?_, fun v hv => ?_⟩
  · obtain ⟨h1, h2⟩ := F.1 hr
    obtain ⟨a, b, c⟩ := (unrankHalf_bij w h _).1 (Set.mem_Iio.2 ((Nat.div_lt_iff_lt_mul (pos h2)).2 h2))
    obtain ⟨a', b', c'⟩ := (unrankHalf_bij w g _).1 (Set.mem_Iio.2 (Nat.mod_lt (f r).2 (pos h2)))
    refine ⟨by simp only [List.length_append, a, a'], fun d hd => ?_, by simp only [List.sum_append, c, c']; omega⟩
    rcases List.mem_append.1 hd with hd | hd
    · exact b d hd
    · exact b' d hd
  · obtain ⟨h1, h2⟩ := F.1 hr
    obtain ⟨h1', h2'⟩ := F.1 hr'
    have p := pos h2
    have p' := pos h2'
    have u := Set.mem_Iio.2 ((Nat.div_lt_iff_lt_mul p).2 h2)
    have u' := Set.mem_Iio.2 ((Nat.div_lt_iff_lt_mul p').2 h2')
    have q := Set.mem_Iio.2 (Nat.mod_lt (f r).2 p)
    have q' := Set.mem_Iio.2 (Nat.mod_lt (f r').2 p')
    obtain ⟨e1, e2⟩ := List.append_inj e (((unrankHalf_bij w h _).1 u).1.trans ((unrankHalf_bij w h _).1 u').1.symm)
    have e0 : (f r).1 = (f r').1 := by
      rw [← ((unrankHalf_bij w h _).1 u).2.2, ← ((unrankHalf_bij w h _).1 u').2.2, e1]
    rw [← e0] at e1 e2 u' q'
    have a := (unrankHalf_bij w h _).2.1 u u' e1
    have b := (unrankHalf_bij w g _).2.1 q q' e2
    refine F.2.1 hr hr' (Prod.ext e0 ?_)
    rw [← Nat.div_add_mod (f r).2 (cntW w g (V - (f r).1)), a, b, Nat.div_add_mod]
  · obtain ⟨h1, h2, h3⟩ := hv
    have hs : (v.take h).sum + (v.drop h).sum = V := by rw [← List.sum_append, List.take_append_drop, h3]
    obtain ⟨i, hi, ei⟩ := (unrankHalf_bij w h (v.take h).sum).2.2
      (show v.take h ∈ {v | HalfOK w h _ v} from ⟨by simp [h1], fun x hx => h2 x (List.mem_of_mem_take hx), rfl⟩)
    obtain ⟨j, hj, ej⟩ := (unrankHalf_bij w g (V - (v.take h).sum)).2.2
      (show v.drop h ∈ {v | HalfOK w g _ v} from ⟨by simp [h1], fun x hx => h2 x (List.mem_of_mem_drop hx), by omega⟩)
    rw [Set.mem_Iio] at hi hj
    have hR : 0 < cntW w g (V - (v.take h).sum) := by omega
    obtain ⟨r, hr, e⟩ := F.2.2 (show ((v.take h).sum, cntW w g (V - (v.take h).sum) * i + j) ∈ _ from ⟨by simp only; omega, by
      calc _ < cntW w g (V - (v.take h).sum) * (i + 1) := by rw [Nat.mul_succ]; omega
        _ ≤ _ := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hi⟩)
    refine ⟨r, hr, ?_⟩
    simp only [e]
    rw [Nat.mul_add_div hR, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, ei, ej, List.take_append_drop]

theorem N_HTX_eq {l : Nat} (hl : l < 4) :
    N_HTX l = ∑ j ∈ Finset.range (htV l + 1), cntW (htW l) (htLeft l) j * cntW (htW l) (htRight l) (htV l - j) := by
  rw [Scheme.Counts.totRow_all l hl, Scheme.Counts.totRow_eq (by interval_cases l <;> decide)]

end WotsCode

/-- `unrankWots` numbers the words: each rank below `N_HTX l` gives a word, each word has one rank. -/
theorem unrankWots_bij {l : Nat} (hl : l < 4) : Set.BijOn (unrankWots l) (Set.Iio (N_HTX l)) {v | WotsOK l v} := by
  have h := WotsCode.split_bij (htW l) (htLeft l) (htRight l) (htV l)
  rw [← WotsCode.N_HTX_eq hl, show htLeft l + htRight l = htL l by unfold htLeft htRight; omega] at h
  exact h

theorem unrankWots_ok {l r : Nat} (hl : l < 4) (hr : r < N_HTX l) : WotsOK l (unrankWots l r) := (unrankWots_bij hl).1 hr

theorem unrankWots_inj {l r r' : Nat} (hl : l < 4) (hr : r < N_HTX l) (hr' : r' < N_HTX l) (h : unrankWots l r = unrankWots l r') : r = r' :=
  (unrankWots_bij hl).2.1 hr hr' h

/-- Two words of one layer where `v` is at least `u` everywhere are equal, so a forger has to find an earlier chain value. -/
theorem wots_antichain {l : Nat} {u v : List Nat} (hu : WotsOK l u) (hv : WotsOK l v) (h : List.Forall₂ (· ≤ ·) u v) : u = v := by
  have hs : u.sum = v.sum := hu.2.2.trans hv.2.2.symm
  clear hu hv
  induction h with
  | nil => rfl
  | @cons a b s t hab hst ih =>
    have := List.Forall₂.sum_le_sum hst
    simp only [List.sum_cons] at hs
    obtain rfl : a = b := by omega
    rw [ih (by omega)]

end ShrincsGolfCandidate.S2795
