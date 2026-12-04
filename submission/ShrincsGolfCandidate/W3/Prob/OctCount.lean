import ShrincsGolfCandidate.W3.Spec.Cpors
import ShrincsGolfCandidate.W3.Prob.OctCountDP
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn

/-!
# Exact Acceptance Count for Wave 3 Chained PORS+FP (`cpAccept`)

Proves the exact number of `BitVec 256` digests accepted by `cpAccept`:
```
  #{d : BitVec 256 | cpAccept d = true} = 2 ^ 78 * 37500 * 2 ^ 9 * (9! * N)
```
where `N = 270,345,589,169,258,030,387,987,297,963,474,944` is the exact number of `9`-element
subsets of `[0, 2^17)` with Octopus auth size `≤ 92`.

Bit budget (`256 = 78 + 16 + 9 * 18`):
* `16` PoW bits (`d[48, 64)`, `37500` accepted values);
* `9 * 18` field bits (three `18`-bit fields in each of words `1..3`), each split into a `17`-bit
  leaf index and a free `1`-bit chain height (`2^9` height choices, `9! * N` ordered distinct
  `9`-tuples of indices with `octSize ≤ 92`);
* `78` unconstrained free bits (`d[0, 48)` plus the `10` high unused bits of each of words `1..3`:
  `d[118, 128)`, `d[182, 192)`, `d[246, 256)`).
-/

namespace ShrincsGolfCandidate.W3.Prob
open ShrincsGolfCandidate.W3.Spec ShrincsGolfCandidate.W3.Prob.OctCount Finset

/-! ### 1. Table lookup lemmas for `OctCount.tab` -/

private theorem getD_addRow : ∀ (a b : List Nat) (i : Nat),
    (addRow a b).getD i 0 = a.getD i 0 + b.getD i 0
  | [], b, i => by simp only [addRow, List.getD_nil, Nat.zero_add]
  | a :: as, [], i => by simp only [addRow, List.getD_nil, Nat.add_zero]
  | a :: as, b :: bs, 0 => by simp only [addRow, List.getD_cons_zero]
  | a :: as, b :: bs, i + 1 => by simp only [addRow, List.getD_cons_succ, getD_addRow as bs i]

private theorem getD_scaleRow (c : Nat) : ∀ (r : List Nat) (i : Nat),
    (scaleRow c r).getD i 0 = c * r.getD i 0
  | [], i => by simp only [scaleRow, List.map_nil, List.getD_nil, Nat.mul_zero]
  | a :: as, 0 => by simp only [scaleRow, List.map_cons, List.getD_cons_zero]
  | a :: as, i + 1 => by
      simp only [scaleRow, List.map_cons, List.getD_cons_succ]
      exact getD_scaleRow c as i

private theorem getD_take {α : Type*} : ∀ (n : Nat) (l : List α) (i : Nat) (d : α),
    (l.take n).getD i d = if i < n then l.getD i d else d
  | 0, _, _, _ => by simp only [List.take_zero, List.getD_nil, Nat.not_lt_zero, ↓reduceIte]
  | _ + 1, [], _, _ => by simp only [List.take_nil, List.getD_nil, ite_self]
  | n + 1, _ :: _, 0, _ => by
      simp only [List.take_succ_cons, List.getD_cons_zero, Nat.zero_lt_succ, ↓reduceIte]
  | n + 1, _ :: xs, i + 1, d => by
      simp only [List.take_succ_cons, List.getD_cons_succ, Nat.add_lt_add_iff_right]
      exact getD_take n xs i d

private theorem getD_replicate_append : ∀ (k : Nat) (r : List Nat) (i : Nat),
    (List.replicate k 0 ++ r).getD i 0 = if k ≤ i then r.getD (i - k) 0 else 0
  | 0, r, i => by simp only [List.replicate_zero, List.nil_append, Nat.zero_le, ↓reduceIte,
      Nat.sub_zero]
  | k + 1, r, 0 => by
      rw [List.replicate_succ, List.cons_append, List.getD_cons_zero,
        if_neg (Nat.not_succ_le_zero k)]
  | k + 1, r, i + 1 => by
      simp only [List.replicate_succ, List.cons_append, List.getD_cons_succ,
        Nat.add_le_add_iff_right, Nat.add_sub_add_right]
      exact getD_replicate_append k r i

private theorem getD_shiftRow (d : Nat) (r : List Nat) {i : Nat} (hi : i < 93) :
    (shiftRow d r).getD i 0 = if d ≤ i then r.getD (i - d) 0 else 0 := by
  unfold shiftRow
  rw [getD_take, if_pos hi, getD_replicate_append]

private theorem getD_replicate_zero : ∀ (n i : Nat),
    (List.replicate n 0).getD i 0 = 0
  | 0, _ => by simp only [List.replicate_zero, List.getD_nil]
  | _ + 1, 0 => by simp only [List.replicate_succ, List.getD_cons_zero]
  | n + 1, i + 1 => by
      simp only [List.replicate_succ, List.getD_cons_succ]
      exact getD_replicate_zero n i

private theorem getD_replicate_lt {α : Type*} : ∀ (n : Nat) (x d : α) {i : Nat},
    i < n → (List.replicate n x).getD i d = x
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, _, _, 0, _ => by simp only [List.replicate_succ, List.getD_cons_zero]
  | n + 1, x, d, i + 1, hi => by
      simp only [List.replicate_succ, List.getD_cons_succ]
      exact getD_replicate_lt n x d (Nat.lt_of_succ_lt_succ hi)

private theorem getD_foldr_row (c : Nat → Nat) (r : Nat → List Nat) (init : List Nat) (b : Nat) :
    ∀ l : List Nat,
      (l.foldr (fun m acc =>
        let cm := c m
        if cm = 0 then acc else addRow (scaleRow cm (r m)) acc) init).getD b 0 =
        (l.map (fun m => c m * (r m).getD b 0)).sum + init.getD b 0
  | [] => by simp only [List.foldr_nil, List.map_nil, List.sum_nil, Nat.zero_add]
  | m :: ms => by
      rw [List.foldr_cons, List.map_cons, List.sum_cons]
      dsimp only
      by_cases hc : c m = 0
      · rw [if_pos hc, getD_foldr_row c r init b ms, hc, Nat.zero_mul, Nat.zero_add]
      · rw [if_neg hc, getD_addRow, getD_scaleRow, getD_foldr_row c r init b ms, Nat.add_assoc]

private theorem list_range_map_sum (n : Nat) (f : Nat → Nat) :
    ((List.range n).map f).sum = ∑ m ∈ Finset.range n, f m := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
      simp

private theorem getD_rowAt (t : List (List Nat)) (k : Nat) {b : Nat} (hb : b < 93) :
    (rowAt t k).getD b 0 =
      ∑ m ∈ Finset.range 10,
        if 2 * m - k ≤ b then wt m k * (t.getD m []).getD (b - (2 * m - k)) 0 else 0 := by
  unfold rowAt
  rw [getD_foldr_row (fun m => wt m k) (fun m => shiftRow (2 * m - k) (t.getD m []))
      (List.replicate 93 0) b (List.range 10)]
  rw [getD_replicate_zero, Nat.add_zero, list_range_map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [getD_shiftRow (2 * m - k) (t.getD m []) hb]
  split_ifs <;> simp

private theorem getD_map_range {α : Type*} (n : Nat) (f : Nat → α) (d : α) {k : Nat} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem getD_stepTab (t : List (List Nat)) {k : Nat} (hk : k < 10) :
    (stepTab t).getD k [] = rowAt t k := by
  unfold stepTab
  exact getD_map_range 10 (rowAt t) [] hk

private theorem getD_tab0 {k b : Nat} (hb : b < 93) :
    (tab0.getD k []).getD b 0 = if k ≤ 1 then 1 else 0 := by
  rcases k with _ | _ | k
  · change (List.replicate 93 1).getD b 0 = 1
    exact getD_replicate_lt 93 1 0 hb
  · change (List.replicate 93 1).getD b 0 = 1
    exact getD_replicate_lt 93 1 0 hb
  · have hge : ¬ (k + 2 ≤ 1) := by omega
    rw [if_neg hge]
    change ((List.replicate 8 (List.replicate 93 0)).getD k []).getD b 0 = 0
    by_cases hk : k < 8
    · rw [getD_replicate_lt 8 (List.replicate 93 0) [] hk, getD_replicate_zero]
    · have hdef : (List.replicate 8 (List.replicate 93 0)).getD k [] = [] :=
        List.getD_eq_default _ _ (by simp; omega)
      rw [hdef]
      rfl

/-! ### 2. `octStep` and `octSizeAux` on sorted `Finset Nat` -/

private theorem octStep_spec : ∀ l : List Nat, l.Pairwise (· < ·) →
    (octStep l).1.Pairwise (· < ·) ∧
    (∀ z, z ∈ (octStep l).1 ↔ ∃ x ∈ l, x / 2 = z) ∧
    2 * (octStep l).1.length = l.length + (octStep l).2 := by
  intro l
  induction l using octStep.induct with
  | case1 =>
      intro _; simp [octStep]
  | case2 x =>
      intro _; simp [octStep, eq_comm]
  | case3 x y rest hdiv ih =>
      intro hl
      rw [List.pairwise_cons] at hl
      rcases hl with ⟨hx, hyrest⟩
      rw [List.pairwise_cons] at hyrest
      rcases hyrest with ⟨hy, hrest⟩
      have hxy : x < y := hx y (List.mem_cons_self ..)
      rcases ih hrest with ⟨hpw, hmem, hlen⟩
      have hoct : octStep (x :: y :: rest) = ((x / 2) :: (octStep rest).1, (octStep rest).2) := by
        simp [octStep, hdiv]
      rw [hoct]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, hpw⟩
        rcases (hmem z).mp hz with ⟨w, hw, rfl⟩
        have hyw : y < w := hy w hw
        omega
      · intro z
        simp only [List.mem_cons, hmem]
        constructor
        · rintro (rfl | ⟨w, hw, rfl⟩)
          · exact ⟨x, Or.inl rfl, rfl⟩
          · exact ⟨w, Or.inr (Or.inr hw), rfl⟩
        · rintro ⟨w, hw, rfl⟩
          rcases hw with rfl | rfl | hw
          · exact Or.inl rfl
          · exact Or.inl hdiv.symm
          · exact Or.inr ⟨w, hw, rfl⟩
      · simp only [List.length_cons] at hlen ⊢
        omega
  | case4 x y rest hndiv ih =>
      intro hl
      rw [List.pairwise_cons] at hl
      rcases hl with ⟨hx, hyrest⟩
      have hxy : x < y := hx y (List.mem_cons_self ..)
      have hy : ∀ w ∈ rest, y < w := (List.pairwise_cons.mp hyrest).1
      rcases ih hyrest with ⟨hpw, hmem, hlen⟩
      have hoct : octStep (x :: y :: rest) =
          ((x / 2) :: (octStep (y :: rest)).1, (octStep (y :: rest)).2 + 1) := by
        simp [octStep, hndiv]
      rw [hoct]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun z hz => ?_, hpw⟩
        rcases (hmem z).mp hz with ⟨w, hw, rfl⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · omega
        · have hyw : y < w := hy w hw
          omega
      · intro z
        simp only [List.mem_cons, hmem]
        constructor
        · rintro (rfl | ⟨w, hw, rfl⟩)
          · exact ⟨x, Or.inl rfl, rfl⟩
          · exact ⟨w, Or.inr hw, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          rcases hw with rfl | hw
          · exact Or.inl rfl
          · exact Or.inr ⟨w, hw, rfl⟩
      · simp only [List.length_cons] at hlen ⊢
        omega

private theorem pairwise_lt_of_pairwise_le_nodup : ∀ {l : List Nat},
    l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·)
  | [], _, _ => List.Pairwise.nil
  | _ :: _, hle, hnd => by
      rw [List.pairwise_cons] at hle
      rw [List.nodup_cons] at hnd
      rw [List.pairwise_cons]
      refine ⟨fun y hy => Nat.lt_of_le_of_ne (hle.1 y hy) (fun h => hnd.1 (h ▸ hy)),
        pairwise_lt_of_pairwise_le_nodup hle.2 hnd.2⟩

private theorem sort_pairwise_lt (S : Finset Nat) : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  pairwise_lt_of_pairwise_le_nodup (S.pairwise_sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))

private theorem eq_sort_of_pairwise_lt_mem {l : List Nat} {T : Finset Nat}
    (hpw : l.Pairwise (· < ·)) (hmem : ∀ x, x ∈ l ↔ x ∈ T) :
    l = T.sort (· ≤ ·) := by
  have hle : l.Pairwise (· ≤ ·) := hpw.imp (fun h => Nat.le_of_lt h)
  have hnd : l.Nodup := hpw.imp (fun h => Nat.ne_of_lt h)
  have hperm : l.Perm (T.sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup hnd (T.sort_nodup (· ≤ ·))).mpr fun x => by
      rw [hmem, Finset.mem_sort]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2)
    hle (T.pairwise_sort (· ≤ ·))

private theorem octStep_sort_fst (S : Finset Nat) :
    (octStep (S.sort (· ≤ ·))).1 = (S.image (· / 2)).sort (· ≤ ·) := by
  rcases octStep_spec (S.sort (· ≤ ·)) (sort_pairwise_lt S) with ⟨hpw, hmem, _⟩
  apply eq_sort_of_pairwise_lt_mem hpw
  intro z
  rw [hmem, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (Finset.mem_sort (· ≤ ·)).mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (Finset.mem_sort (· ≤ ·)).mpr hx, rfl⟩

private theorem octStep_sort_snd (S : Finset Nat) :
    (octStep (S.sort (· ≤ ·))).2 = 2 * (S.image (· / 2)).card - S.card := by
  rcases octStep_spec (S.sort (· ≤ ·)) (sort_pairwise_lt S) with ⟨_, _, hlen⟩
  rw [octStep_sort_fst, Finset.length_sort, Finset.length_sort] at hlen
  omega

private theorem octSizeAux_sort_succ (h : Nat) (S : Finset Nat) :
    octSizeAux (h + 1) (S.sort (· ≤ ·)) =
      (2 * (S.image (· / 2)).card - S.card) + octSizeAux h ((S.image (· / 2)).sort (· ≤ ·)) := by
  simp only [octSizeAux, octStep_sort_fst, octStep_sort_snd]

/-! ### 3. Fiber counting and exact DP recurrence -/

private def doubleSet (T : Finset Nat) : Finset Nat :=
  T.biUnion (fun t => {2 * t, 2 * t + 1})

private def fiber (T : Finset Nat) (k : Nat) : Finset (Finset Nat) :=
  ((doubleSet T).powersetCard k).filter (fun S => S.image (· / 2) = T)

private theorem mem_doubleSet {T : Finset Nat} {x : Nat} :
    x ∈ doubleSet T ↔ x / 2 ∈ T := by
  unfold doubleSet
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, ht, rfl | rfl⟩ <;> simpa [show (2 * t + 1) / 2 = t by omega]
  · intro h
    refine ⟨x / 2, h, ?_⟩
    omega

private theorem notMem_of_mem_fiber {a : Nat} {T : Finset Nat} (ha : a ∉ T) {k : Nat}
    {S : Finset Nat} (hS : S ∈ fiber T k) :
    2 * a ∉ S ∧ 2 * a + 1 ∉ S := by
  have himg : S.image (· / 2) = T := (Finset.mem_filter.mp hS).2
  constructor
  · intro h
    have : (2 * a) / 2 ∈ T := himg ▸ Finset.mem_image_of_mem (· / 2) h
    exact ha (by simpa using this)
  · intro h
    have : (2 * a + 1) / 2 ∈ T := himg ▸ Finset.mem_image_of_mem (· / 2) h
    have hdiv : (2 * a + 1) / 2 = a := by omega
    exact ha (hdiv ▸ this)

private theorem insert_even_mem_fiber {a : Nat} {T : Finset Nat} (ha : a ∉ T) {k : Nat}
    {S : Finset Nat} (hS : S ∈ fiber T k) :
    insert (2 * a) S ∈ fiber (insert a T) (k + 1) := by
  rcases Finset.mem_filter.mp hS with ⟨hSp, himg⟩
  rcases Finset.mem_powersetCard.mp hSp with ⟨hsub, hcard⟩
  have ⟨h2a, _⟩ := notMem_of_mem_fiber ha hS
  rw [fiber, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rw [mem_doubleSet]
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · simp
    · exact Finset.mem_insert_of_mem (mem_doubleSet.mp (hsub hxS))
  · rw [Finset.card_insert_of_notMem h2a, hcard]
  · rw [Finset.image_insert, himg]
    simp

private theorem insert_odd_mem_fiber {a : Nat} {T : Finset Nat} (ha : a ∉ T) {k : Nat}
    {S : Finset Nat} (hS : S ∈ fiber T k) :
    insert (2 * a + 1) S ∈ fiber (insert a T) (k + 1) := by
  rcases Finset.mem_filter.mp hS with ⟨hSp, himg⟩
  rcases Finset.mem_powersetCard.mp hSp with ⟨hsub, hcard⟩
  have ⟨_, h2a1⟩ := notMem_of_mem_fiber ha hS
  have hdiv : (2 * a + 1) / 2 = a := by omega
  rw [fiber, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rw [mem_doubleSet]
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · rw [hdiv]; exact Finset.mem_insert_self a T
    · exact Finset.mem_insert_of_mem (mem_doubleSet.mp (hsub hxS))
  · rw [Finset.card_insert_of_notMem h2a1, hcard]
  · rw [Finset.image_insert, himg, hdiv]

private theorem insert_both_mem_fiber {a : Nat} {T : Finset Nat} (ha : a ∉ T) {k : Nat}
    {S : Finset Nat} (hS : S ∈ fiber T k) :
    insert (2 * a) (insert (2 * a + 1) S) ∈ fiber (insert a T) (k + 2) := by
  rcases Finset.mem_filter.mp hS with ⟨hSp, himg⟩
  rcases Finset.mem_powersetCard.mp hSp with ⟨hsub, hcard⟩
  have ⟨h2a, h2a1⟩ := notMem_of_mem_fiber ha hS
  have hdiv : (2 * a + 1) / 2 = a := by omega
  have h2a_not : 2 * a ∉ insert (2 * a + 1) S := by simp [h2a]
  rw [fiber, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rw [mem_doubleSet]
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · simp
    · rcases Finset.mem_insert.mp hx1 with rfl | hxS
      · rw [hdiv]; exact Finset.mem_insert_self a T
      · exact Finset.mem_insert_of_mem (mem_doubleSet.mp (hsub hxS))
  · rw [Finset.card_insert_of_notMem h2a_not, Finset.card_insert_of_notMem h2a1, hcard]
  · rw [Finset.image_insert, Finset.image_insert, himg, hdiv,
      show (2 * a) / 2 = a by omega, Finset.insert_idem]

private theorem card_fiber_eq_wt (T : Finset Nat) : ∀ k, (fiber T k).card = wt T.card k := by
  induction T using Finset.induction_on with
  | empty =>
      intro k
      cases k with
      | zero =>
          have h : fiber ∅ 0 = {∅} := by
            ext S
            simp [fiber, doubleSet]
          rw [h]; simp [wt]
      | succ k =>
          have h : fiber ∅ (k + 1) = ∅ := by
            ext S
            simp only [fiber, doubleSet, Finset.biUnion_empty, Finset.mem_filter,
              Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false]
            rintro ⟨⟨rfl, hc⟩, _⟩
            simp at hc
          rw [h]; simp [wt]
  | @insert a T ha ih =>
      intro k
      rw [Finset.card_insert_of_notMem ha]
      have hinj0 : ∀ j, Set.InjOn (insert (2 * a)) (fiber T j : Set (Finset Nat)) := by
        intro j S₁ hS₁ S₂ hS₂ heq
        have h1 := (notMem_of_mem_fiber ha hS₁).1
        have h2 := (notMem_of_mem_fiber ha hS₂).1
        have := congrArg (fun X => X.erase (2 * a)) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      have hinj1 : ∀ j, Set.InjOn (insert (2 * a + 1)) (fiber T j : Set (Finset Nat)) := by
        intro j S₁ hS₁ S₂ hS₂ heq
        have h1 := (notMem_of_mem_fiber ha hS₁).2
        have h2 := (notMem_of_mem_fiber ha hS₂).2
        have := congrArg (fun X => X.erase (2 * a + 1)) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      have hinj2 : ∀ j, Set.InjOn (fun S => insert (2 * a) (insert (2 * a + 1) S))
          (fiber T j : Set (Finset Nat)) := by
        intro j S₁ hS₁ S₂ hS₂ heq
        have ⟨h10, h11⟩ := notMem_of_mem_fiber ha hS₁
        have ⟨h20, h21⟩ := notMem_of_mem_fiber ha hS₂
        have h10' : 2 * a ∉ insert (2 * a + 1) S₁ := by simp [h10]
        have h20' : 2 * a ∉ insert (2 * a + 1) S₂ := by simp [h20]
        have heq1 := congrArg (fun X => X.erase (2 * a)) heq
        simp only [Finset.erase_insert h10', Finset.erase_insert h20'] at heq1
        have heq2 := congrArg (fun X => X.erase (2 * a + 1)) heq1
        simpa [Finset.erase_insert h11, Finset.erase_insert h21] using heq2
      have hdecomp : ∀ m (S : Finset Nat), S ∈ fiber (insert a T) m →
          (2 * a ∈ S ∧ 2 * a + 1 ∉ S ∧ 1 ≤ m ∧ S.erase (2 * a) ∈ fiber T (m - 1)) ∨
          (2 * a ∉ S ∧ 2 * a + 1 ∈ S ∧ 1 ≤ m ∧ S.erase (2 * a + 1) ∈ fiber T (m - 1)) ∨
          (2 * a ∈ S ∧ 2 * a + 1 ∈ S ∧ 2 ≤ m ∧
            (S.erase (2 * a)).erase (2 * a + 1) ∈ fiber T (m - 2)) := by
        intro m S hS
        rcases Finset.mem_filter.mp hS with ⟨hSp, himg⟩
        rcases Finset.mem_powersetCard.mp hSp with ⟨hsub, hcard⟩
        have hne_pair : 2 * a ∈ S ∨ 2 * a + 1 ∈ S := by
          have ha_mem : a ∈ S.image (· / 2) := himg ▸ Finset.mem_insert_self a T
          rcases Finset.mem_image.mp ha_mem with ⟨x, hxS, hxdiv⟩
          have : x = 2 * a ∨ x = 2 * a + 1 := by omega
          rcases this with rfl | rfl
          · exact Or.inl hxS
          · exact Or.inr hxS
        by_cases h0 : 2 * a ∈ S <;> by_cases h1 : 2 * a + 1 ∈ S
        · right; right
          have hne : 2 * a + 1 ≠ 2 * a := by omega
          have h1' : 2 * a + 1 ∈ S.erase (2 * a) := Finset.mem_erase.mpr ⟨hne, h1⟩
          have hcard1 : (S.erase (2 * a)).card = m - 1 := by
            rw [Finset.card_erase_of_mem h0, hcard]
          have hcard2 : ((S.erase (2 * a)).erase (2 * a + 1)).card = m - 2 := by
            rw [Finset.card_erase_of_mem h1', hcard1]; omega
          have hm2 : 2 ≤ m := by
            have hpos1 : 0 < (S.erase (2 * a)).card := Finset.card_pos.mpr ⟨2 * a + 1, h1'⟩
            have hpos0 : 0 < S.card := Finset.card_pos.mpr ⟨2 * a, h0⟩
            omega
          refine ⟨h0, h1, hm2, ?_⟩
          rw [fiber, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨?_, hcard2⟩, ?_⟩
          · intro x hx
            rw [Finset.mem_erase, Finset.mem_erase] at hx
            rw [mem_doubleSet]
            have hxdiv : x / 2 ∈ insert a T := mem_doubleSet.mp (hsub hx.2.2)
            rcases Finset.mem_insert.mp hxdiv with heqa | hxT
            · omega
            · exact hxT
          · ext t
            simp only [Finset.mem_image, Finset.mem_erase]
            constructor
            · rintro ⟨x, ⟨hx1, hx0, hxS⟩, rfl⟩
              have hxdiv : x / 2 ∈ insert a T := mem_doubleSet.mp (hsub hxS)
              rcases Finset.mem_insert.mp hxdiv with heqa | hxT
              · omega
              · exact hxT
            · intro ht
              have ht_mem : t ∈ S.image (· / 2) := himg ▸ Finset.mem_insert_of_mem ht
              rcases Finset.mem_image.mp ht_mem with ⟨x, hxS, rfl⟩
              have hne_a : x / 2 ≠ a := fun h => ha (h ▸ ht)
              exact ⟨x, ⟨by omega, by omega, hxS⟩, rfl⟩
        · left
          have hm1 : 1 ≤ m := by
            have := Finset.card_pos.mpr ⟨2 * a, h0⟩; omega
          refine ⟨h0, h1, hm1, ?_⟩
          rw [fiber, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨?_, by rw [Finset.card_erase_of_mem h0, hcard]⟩, ?_⟩
          · intro x hx
            rw [Finset.mem_erase] at hx
            rw [mem_doubleSet]
            have hxdiv : x / 2 ∈ insert a T := mem_doubleSet.mp (hsub hx.2)
            rcases Finset.mem_insert.mp hxdiv with heqa | hxT
            · have : x = 2 * a + 1 := by omega
              exact absurd (this ▸ hx.2) h1
            · exact hxT
          · ext t
            simp only [Finset.mem_image, Finset.mem_erase]
            constructor
            · rintro ⟨x, ⟨hx0, hxS⟩, rfl⟩
              have hxdiv : x / 2 ∈ insert a T := mem_doubleSet.mp (hsub hxS)
              rcases Finset.mem_insert.mp hxdiv with heqa | hxT
              · have : x = 2 * a + 1 := by omega
                exact absurd (this ▸ hxS) h1
              · exact hxT
            · intro ht
              have ht_mem : t ∈ S.image (· / 2) := himg ▸ Finset.mem_insert_of_mem ht
              rcases Finset.mem_image.mp ht_mem with ⟨x, hxS, rfl⟩
              have hne_a : x / 2 ≠ a := fun h => ha (h ▸ ht)
              exact ⟨x, ⟨by omega, hxS⟩, rfl⟩
        · right; left
          have hm1 : 1 ≤ m := by
            have := Finset.card_pos.mpr ⟨2 * a + 1, h1⟩; omega
          refine ⟨h0, h1, hm1, ?_⟩
          rw [fiber, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨?_, by rw [Finset.card_erase_of_mem h1, hcard]⟩, ?_⟩
          · intro x hx
            rw [Finset.mem_erase] at hx
            rw [mem_doubleSet]
            have hxdiv : x / 2 ∈ insert a T := mem_doubleSet.mp (hsub hx.2)
            rcases Finset.mem_insert.mp hxdiv with heqa | hxT
            · have : x = 2 * a := by omega
              exact absurd (this ▸ hx.2) h0
            · exact hxT
          · ext t
            simp only [Finset.mem_image, Finset.mem_erase]
            constructor
            · rintro ⟨x, ⟨hx1, hxS⟩, rfl⟩
              have hxdiv : x / 2 ∈ insert a T := mem_doubleSet.mp (hsub hxS)
              rcases Finset.mem_insert.mp hxdiv with heqa | hxT
              · have : x = 2 * a := by omega
                exact absurd (this ▸ hxS) h0
              · exact hxT
            · intro ht
              have ht_mem : t ∈ S.image (· / 2) := himg ▸ Finset.mem_insert_of_mem ht
              rcases Finset.mem_image.mp ht_mem with ⟨x, hxS, rfl⟩
              have hne_a : x / 2 ≠ a := fun h => ha (h ▸ ht)
              exact ⟨x, ⟨by omega, hxS⟩, rfl⟩
        · exact absurd hne_pair (by tauto)
      rcases k with _ | _ | k'
      · have hempty : fiber (insert a T) 0 = ∅ := by
          ext S
          simp only [Finset.notMem_empty, iff_false]
          intro hS
          rcases hdecomp 0 S hS with ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h2, _⟩ <;> omega
        rw [hempty]; simp [wt]
      · let A0 := (fiber T 0).image (insert (2 * a))
        let A1 := (fiber T 0).image (insert (2 * a + 1))
        have hdisj : Disjoint A0 A1 := by
          rw [Finset.disjoint_left]
          intro S hS0 hS1
          rcases Finset.mem_image.mp hS0 with ⟨S', hS', rfl⟩
          rcases Finset.mem_image.mp hS1 with ⟨S'', _, heq⟩
          have hmem : 2 * a + 1 ∈ insert (2 * a) S' := heq ▸ Finset.mem_insert_self ..
          have hne : 2 * a + 1 ≠ 2 * a := by omega
          exact (notMem_of_mem_fiber ha hS').2 ((Finset.mem_insert.mp hmem).resolve_left hne)
        have hunion : fiber (insert a T) 1 = A0 ∪ A1 := by
          ext S
          simp only [Finset.mem_union, A0, A1, Finset.mem_image]
          constructor
          · intro hS
            rcases hdecomp 1 S hS with ⟨h0, _, _, h'⟩ | ⟨_, h1, _, h'⟩ | ⟨_, _, h2, _⟩
            · exact Or.inl ⟨S.erase (2 * a), h', Finset.insert_erase h0⟩
            · exact Or.inr ⟨S.erase (2 * a + 1), h', Finset.insert_erase h1⟩
            · omega
          · rintro (⟨S', hS', rfl⟩ | ⟨S', hS', rfl⟩)
            · exact insert_even_mem_fiber ha hS'
            · exact insert_odd_mem_fiber ha hS'
        rw [hunion, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injOn (hinj0 0), Finset.card_image_of_injOn (hinj1 0), ih 0]
        simp [wt, Nat.two_mul]
      · let A0 := (fiber T (k' + 1)).image (insert (2 * a))
        let A1 := (fiber T (k' + 1)).image (insert (2 * a + 1))
        let A2 := (fiber T k').image (fun S => insert (2 * a) (insert (2 * a + 1) S))
        have hdisj01 : Disjoint A0 A1 := by
          rw [Finset.disjoint_left]
          intro S hS0 hS1
          rcases Finset.mem_image.mp hS0 with ⟨S', hS', rfl⟩
          rcases Finset.mem_image.mp hS1 with ⟨S'', _, heq⟩
          have hmem : 2 * a + 1 ∈ insert (2 * a) S' := heq ▸ Finset.mem_insert_self ..
          have hne : 2 * a + 1 ≠ 2 * a := by omega
          exact (notMem_of_mem_fiber ha hS').2 ((Finset.mem_insert.mp hmem).resolve_left hne)
        have hdisj02 : Disjoint A0 A2 := by
          rw [Finset.disjoint_left]
          intro S hS0 hS2
          rcases Finset.mem_image.mp hS0 with ⟨S', hS', rfl⟩
          rcases Finset.mem_image.mp hS2 with ⟨S'', _, heq⟩
          have hmem : 2 * a + 1 ∈ insert (2 * a) S' :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
          have hne : 2 * a + 1 ≠ 2 * a := by omega
          exact (notMem_of_mem_fiber ha hS').2 ((Finset.mem_insert.mp hmem).resolve_left hne)
        have hdisj12 : Disjoint A1 A2 := by
          rw [Finset.disjoint_left]
          intro S hS1 hS2
          rcases Finset.mem_image.mp hS1 with ⟨S', hS', rfl⟩
          rcases Finset.mem_image.mp hS2 with ⟨S'', _, heq⟩
          have hmem : 2 * a ∈ insert (2 * a + 1) S' := heq ▸ Finset.mem_insert_self ..
          have hne : 2 * a ≠ 2 * a + 1 := by omega
          exact (notMem_of_mem_fiber ha hS').1 ((Finset.mem_insert.mp hmem).resolve_left hne)
        have hunion : fiber (insert a T) (k' + 2) = (A0 ∪ A1) ∪ A2 := by
          ext S
          simp only [Finset.mem_union, A0, A1, A2, Finset.mem_image]
          constructor
          · intro hS
            rcases hdecomp (k' + 2) S hS with ⟨h0, _, _, h'⟩ | ⟨_, h1, _, h'⟩ | ⟨h0, h1, _, h'⟩
            · exact Or.inl (Or.inl ⟨S.erase (2 * a), h', Finset.insert_erase h0⟩)
            · exact Or.inl (Or.inr ⟨S.erase (2 * a + 1), h', Finset.insert_erase h1⟩)
            · right
              refine ⟨(S.erase (2 * a)).erase (2 * a + 1), h', ?_⟩
              have h1' : 2 * a + 1 ∈ S.erase (2 * a) := Finset.mem_erase.mpr ⟨by omega, h1⟩
              rw [Finset.insert_erase h1', Finset.insert_erase h0]
          · rintro ((⟨S', hS', rfl⟩ | ⟨S', hS', rfl⟩) | ⟨S', hS', rfl⟩)
            · exact insert_even_mem_fiber ha hS'
            · exact insert_odd_mem_fiber ha hS'
            · exact insert_both_mem_fiber ha hS'
        rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
          Finset.card_union_of_disjoint hdisj01,
          Finset.card_image_of_injOn (hinj0 (k' + 1)),
          Finset.card_image_of_injOn (hinj1 (k' + 1)),
          Finset.card_image_of_injOn (hinj2 k'),
          ih (k' + 1), ih k']
        simp [wt, Nat.two_mul]

/-- The `Finset` of `k`-element subsets of `[0, 2^h)` with Octopus auth size `≤ b` over `h` levels. -/
private def goodSets (h k b : Nat) : Finset (Finset Nat) :=
  ((Finset.range (2 ^ h)).powersetCard k).filter (fun S => octSizeAux h (S.sort (· ≤ ·)) ≤ b)

private theorem card_goodSets_zero (k b : Nat) :
    (goodSets 0 k b).card = if k ≤ 1 then 1 else 0 := by
  have h1 : goodSets 0 k b = (Finset.range 1).powersetCard k := by
    ext S
    simp [goodSets, octSizeAux]
  rw [h1, Finset.card_powersetCard, Finset.card_range]
  rcases k with _ | _ | k
  · simp
  · simp
  · simp [Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega)]

private theorem card_goodSets_succ (h k b : Nat) (hk : k < 10) :
    (goodSets (h + 1) k b).card =
      ∑ m ∈ Finset.range 10,
        if 2 * m - k ≤ b then wt m k * (goodSets h m (b - (2 * m - k))).card else 0 := by
  let target : Finset (Finset Nat) :=
    (Finset.range 10).biUnion (fun m => (Finset.range (2 ^ h)).powersetCard m)
  have hmaps : Set.MapsTo (fun S : Finset Nat => S.image (· / 2))
      (goodSets (h + 1) k b : Set (Finset Nat)) (target : Set (Finset Nat)) := by
    intro S hS
    simp only [Finset.mem_coe, goodSets, Finset.mem_filter, Finset.mem_powersetCard] at hS
    rcases hS with ⟨⟨hsub, hcard⟩, _⟩
    simp only [Finset.mem_coe, target, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    refine ⟨(S.image (· / 2)).card, lt_of_le_of_lt (hcard ▸ Finset.card_image_le) hk, ?_, rfl⟩
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    have hxlt : x < 2 ^ (h + 1) := Finset.mem_range.mp (hsub hx)
    rw [Finset.mem_range, Nat.pow_succ] at *
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hpw_disj : Set.PairwiseDisjoint (Finset.range 10 : Set Nat)
      (fun m => (Finset.range (2 ^ h)).powersetCard m) := by
    intro m₁ _ m₂ _ hne
    change Disjoint ((Finset.range (2 ^ h)).powersetCard m₁) ((Finset.range (2 ^ h)).powersetCard m₂)
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    exact hne ((Finset.mem_powersetCard.mp hT1).2.symm.trans (Finset.mem_powersetCard.mp hT2).2)
  rw [Finset.sum_biUnion hpw_disj]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hdm : 2 * m - k ≤ b
  · rw [if_pos hdm]
    have hsplit : ∀ T ∈ (Finset.range (2 ^ h)).powersetCard m,
        ((goodSets (h + 1) k b).filter (fun S => S.image (· / 2) = T)).card =
          if T ∈ goodSets h m (b - (2 * m - k)) then wt m k else 0 := by
      intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      by_cases hTgood : T ∈ goodSets h m (b - (2 * m - k))
      · rw [if_pos hTgood]
        have hToct : octSizeAux h (T.sort (· ≤ ·)) ≤ b - (2 * m - k) :=
          (Finset.mem_filter.mp hTgood).2
        have hfib_eq :
            (goodSets (h + 1) k b).filter (fun S => S.image (· / 2) = T) = fiber T k := by
          ext S
          simp only [goodSets, fiber, Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨⟨_, hScard⟩, _⟩, himg⟩
            refine ⟨⟨?_, hScard⟩, himg⟩
            intro x hx
            rw [mem_doubleSet, ← himg]
            exact Finset.mem_image_of_mem (· / 2) hx
          · rintro ⟨⟨hSsub, hScard⟩, himg⟩
            refine ⟨⟨⟨?_, hScard⟩, ?_⟩, himg⟩
            · intro x hx
              have hxT : x / 2 ∈ T := mem_doubleSet.mp (hSsub hx)
              have hxlt : x / 2 < 2 ^ h := Finset.mem_range.mp (hTsub hxT)
              rw [Finset.mem_range, Nat.pow_succ]
              omega
            · rw [octSizeAux_sort_succ, himg, hTcard, hScard]
              omega
        rw [hfib_eq, card_fiber_eq_wt, hTcard]
      · rw [if_neg hTgood]
        have hempty : (goodSets (h + 1) k b).filter (fun S => S.image (· / 2) = T) = ∅ := by
          ext S
          simp only [Finset.notMem_empty, iff_false, Finset.mem_filter, goodSets,
            Finset.mem_powersetCard]
          rintro ⟨⟨⟨_, hScard⟩, hSoct⟩, himg⟩
          apply hTgood
          rw [goodSets, Finset.mem_filter]
          refine ⟨hT, ?_⟩
          rw [octSizeAux_sort_succ, himg, hTcard, hScard] at hSoct
          omega
        rw [hempty, Finset.card_empty]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite_mem]
    have hinter : (Finset.range (2 ^ h)).powersetCard m ∩ goodSets h m (b - (2 * m - k)) =
        goodSets h m (b - (2 * m - k)) :=
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
    rw [hinter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  · rw [if_neg hdm]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTcard : T.card = m := (Finset.mem_powersetCard.mp hT).2
    have hempty : (goodSets (h + 1) k b).filter (fun S => S.image (· / 2) = T) = ∅ := by
      ext S
      simp only [Finset.notMem_empty, iff_false, Finset.mem_filter, goodSets,
        Finset.mem_powersetCard]
      rintro ⟨⟨⟨_, hScard⟩, hSoct⟩, himg⟩
      rw [octSizeAux_sort_succ, himg, hTcard, hScard] at hSoct
      omega
    rw [hempty, Finset.card_empty]

private theorem card_goodSets_eq_tab : ∀ h : Nat, ∀ k < 10, ∀ b < 93,
    (goodSets h k b).card = ((tab h).getD k []).getD b 0
  | 0, k, _, b, hb => by
      rw [card_goodSets_zero, tab, getD_tab0 hb]
  | h + 1, k, hk, b, hb => by
      rw [card_goodSets_succ h k b hk, tab, getD_stepTab (tab h) hk, getD_rowAt (tab h) k hb]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm10 : m < 10 := Finset.mem_range.mp hm
      by_cases hdm : 2 * m - k ≤ b
      · rw [if_pos hdm, if_pos hdm, card_goodSets_eq_tab h m hm10 (b - (2 * m - k)) (by omega)]
      · rw [if_neg hdm, if_neg hdm]

private theorem card_goodSets_17_9_92 :
    (goodSets 17 9 92).card = 270345589169258030387987297963474944 := by
  rw [card_goodSets_eq_tab 17 9 (by omega) 92 (by omega), OctCount.tab_val]

/-! ### 4. Strictly ascending indices and ordered `9`-tuples -/

private theorem ascStrict_iff_pairwise_lt : ∀ l : List Nat,
    ascStrict l = true ↔ l.Pairwise (· < ·) := by
  intro l
  induction l using ascStrict.induct with
  | case1 => simp [ascStrict]
  | case2 x => simp [ascStrict]
  | case3 x y rest ih =>
      simp only [ascStrict, Bool.and_eq_true, decide_eq_true_eq, ih, List.pairwise_cons,
        List.mem_cons]
      constructor
      · rintro ⟨hxy, hy, hrest⟩
        exact ⟨fun z hz => hz.elim (fun h => h ▸ hxy) (fun h => Nat.lt_trans hxy (hy z h)),
          hy, hrest⟩
      · rintro ⟨hx, hy, hrest⟩
        exact ⟨hx y (Or.inl rfl), hy, hrest⟩

private def idxOf (fs : Fin 9 → BitVec 18) : Fin 9 → Fin (2 ^ 17) :=
  fun j => ⟨(fs j).toNat / 2, by have := (fs j).isLt; omega⟩

private def hOf (fs : Fin 9 → BitVec 18) : Fin 9 → Fin 2 :=
  fun j => ⟨(fs j).toNat % 2, by omega⟩

private def sortedIdxs (fs : Fin 9 → BitVec 18) : List Nat :=
  ((List.ofFn (fun j : Fin 9 => (fs j).toNat)).insertionSort (· ≤ ·)).map (· / 2)

private theorem sortedIdxs_perm (fs : Fin 9 → BitVec 18) :
    (sortedIdxs fs).Perm (List.ofFn (fun j : Fin 9 => (idxOf fs j).val)) := by
  unfold sortedIdxs
  have h1 := (List.perm_insertionSort (· ≤ ·)
    (List.ofFn (fun j : Fin 9 => (fs j).toNat))).map (· / 2)
  rwa [List.map_ofFn] at h1

private theorem sortedIdxs_pairwise_le (fs : Fin 9 → BitVec 18) :
    (sortedIdxs fs).Pairwise (· ≤ ·) := by
  unfold sortedIdxs
  exact (List.pairwise_insertionSort (· ≤ ·)
    (List.ofFn (fun j : Fin 9 => (fs j).toNat))).map (· / 2) (fun _ _ h => Nat.div_le_div_right h)

private theorem ascStrict_sortedIdxs_iff (fs : Fin 9 → BitVec 18) :
    ascStrict (sortedIdxs fs) = true ↔ Function.Injective (idxOf fs) := by
  rw [ascStrict_iff_pairwise_lt]
  have hnd_iff : (sortedIdxs fs).Pairwise (· < ·) ↔ (sortedIdxs fs).Nodup := by
    constructor
    · exact fun h => h.imp (fun hab => Nat.ne_of_lt hab)
    · exact fun h => pairwise_lt_of_pairwise_le_nodup (sortedIdxs_pairwise_le fs) h
  rw [hnd_iff, (sortedIdxs_perm fs).nodup_iff, List.nodup_ofFn]
  constructor
  · intro hinj a b hab
    exact hinj (congrArg Fin.val hab)
  · intro hinj a b hab
    exact hinj (Fin.ext hab)

private theorem sortedIdxs_eq_sort_of_inj {fs : Fin 9 → BitVec 18}
    (hinj : Function.Injective (idxOf fs)) :
    sortedIdxs fs = (Finset.univ.image (fun j : Fin 9 => (idxOf fs j).val)).sort (· ≤ ·) := by
  have hpw : (sortedIdxs fs).Pairwise (· < ·) :=
    (ascStrict_iff_pairwise_lt _).mp ((ascStrict_sortedIdxs_iff fs).mpr hinj)
  apply eq_sort_of_pairwise_lt_mem hpw
  intro x
  rw [(sortedIdxs_perm fs).mem_iff, List.mem_ofFn, Finset.mem_image]
  simp

private def equivFieldSplit : (Fin 9 → BitVec 18) ≃ (Fin 9 → Fin (2 ^ 17)) × (Fin 9 → Fin 2) where
  toFun fs := (idxOf fs, hOf fs)
  invFun p j := BitVec.ofNat 18 (2 * (p.1 j).val + (p.2 j).val)
  left_inv fs := by
    funext j
    apply BitVec.eq_of_toNat_eq
    have hlt := (fs j).isLt
    have heq : 2 * ((fs j).toNat / 2) + (fs j).toNat % 2 = (fs j).toNat := by omega
    simp only [idxOf, hOf, BitVec.toNat_ofNat, heq, Nat.mod_eq_of_lt hlt]
  right_inv p := by
    rcases p with ⟨idx, h⟩
    refine Prod.ext ?_ ?_ <;> funext j <;> apply Fin.ext
    · have h1 := (idx j).isLt; have h2 := (h j).isLt
      have hlt : 2 * (idx j).val + (h j).val < 2 ^ 18 := by omega
      simp only [idxOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      omega
    · have h1 := (idx j).isLt; have h2 := (h j).isLt
      have hlt : 2 * (idx j).val + (h j).val < 2 ^ 18 := by omega
      simp only [hOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      omega

private theorem card_fiber_idx {M k : Nat} (S : Finset Nat)
    (hS : S ∈ (Finset.range M).powersetCard k) :
    (Finset.univ.filter (fun idx : Fin k → Fin M =>
      Function.Injective idx ∧ Finset.univ.image (fun j => (idx j).val) = S)).card =
      Nat.factorial k := by
  rcases Finset.mem_powersetCard.mp hS with ⟨hSsub, hScard⟩
  rw [← Fintype.card_subtype]
  let e : {idx : Fin k → Fin M //
      Function.Injective idx ∧ Finset.univ.image (fun j => (idx j).val) = S} ≃
      (Fin k ≃ {x : Nat // x ∈ S}) := {
    toFun := fun ⟨idx, hinj, himg⟩ =>
      let f : Fin k → {x : Nat // x ∈ S} :=
        fun j => ⟨(idx j).val, himg ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
      have hfinj : Function.Injective f := fun a b hab =>
        hinj (Fin.ext (congrArg Subtype.val hab))
      have hcard_eq : Fintype.card (Fin k) = Fintype.card {x : Nat // x ∈ S} := by
        rw [Fintype.card_fin, Fintype.card_coe, hScard]
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard_eq⟩)
    invFun := fun g =>
      ⟨fun j => ⟨(g j).val, Finset.mem_range.mp (hSsub (g j).property)⟩,
       ⟨fun a b hab => g.injective (Subtype.ext (congrArg Fin.val hab)),
        by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j, rfl⟩; exact (g j).property
          · intro hx; exact ⟨g.symm ⟨x, hx⟩, congrArg Subtype.val (g.apply_symm_apply ⟨x, hx⟩)⟩⟩⟩
    left_inv := fun ⟨_, _, _⟩ => by
      apply Subtype.ext; funext j; apply Fin.ext; rfl
    right_inv := fun _ => by
      ext j; rfl
  }
  rw [Fintype.card_congr e]
  have eS : {x : Nat // x ∈ S} ≃ Fin k := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hScard])
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) eS)]
  rw [Fintype.card_perm, Fintype.card_fin]

private theorem card_goodIdxTuples {M k : Nat} (F : Finset (Finset Nat))
    (hF : F ⊆ (Finset.range M).powersetCard k) :
    (Finset.univ.filter (fun idx : Fin k → Fin M =>
      Function.Injective idx ∧ Finset.univ.image (fun j => (idx j).val) ∈ F)).card =
      Nat.factorial k * F.card := by
  have hmaps : Set.MapsTo (fun idx : Fin k → Fin M =>
      Finset.univ.image (fun j => (idx j).val))
      (Finset.univ.filter (fun idx : Fin k → Fin M =>
        Function.Injective idx ∧ Finset.univ.image (fun j => (idx j).val) ∈ F) :
        Set (Fin k → Fin M))
      (F : Set (Finset Nat)) := by
    intro idx hidx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    exact hidx.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ S ∈ F,
      ((Finset.univ.filter (fun idx : Fin k → Fin M =>
          Function.Injective idx ∧ Finset.univ.image (fun j => (idx j).val) ∈ F)).filter
        (fun idx => Finset.univ.image (fun j => (idx j).val) = S)).card = Nat.factorial k := by
    intro S hS
    have heq :
        (Finset.univ.filter (fun idx : Fin k → Fin M =>
            Function.Injective idx ∧ Finset.univ.image (fun j => (idx j).val) ∈ F)).filter
          (fun idx => Finset.univ.image (fun j => (idx j).val) = S) =
        Finset.univ.filter (fun idx : Fin k → Fin M =>
          Function.Injective idx ∧ Finset.univ.image (fun j => (idx j).val) = S) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hinj, _⟩, himg⟩; exact ⟨hinj, himg⟩
      · rintro ⟨hinj, himg⟩; exact ⟨⟨hinj, himg ▸ hS⟩, himg⟩
    rw [heq, card_fiber_idx S (hF hS)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

private theorem card_goodFields :
    (Finset.univ.filter (fun fs : Fin 9 → BitVec 18 =>
      ascStrict (sortedIdxs fs) && decide (octSize (sortedIdxs fs) ≤ CP_MMAX))).card =
      2 ^ 9 * (Nat.factorial 9 * (goodSets 17 9 92).card) := by
  have hpred : ∀ fs : Fin 9 → BitVec 18,
      (ascStrict (sortedIdxs fs) && decide (octSize (sortedIdxs fs) ≤ CP_MMAX)) = true ↔
        Function.Injective (idxOf fs) ∧
        Finset.univ.image (fun j => (idxOf fs j).val) ∈ goodSets 17 9 92 := by
    intro fs
    simp only [Bool.and_eq_true, decide_eq_true_eq, ascStrict_sortedIdxs_iff]
    constructor
    · rintro ⟨hinj, hoct⟩
      refine ⟨hinj, ?_⟩
      rw [goodSets, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact Finset.mem_range.mpr (idxOf fs j).isLt
      · rw [Finset.card_image_of_injective _ (fun a b h => hinj (Fin.ext h)), Finset.card_fin]
      · rw [← sortedIdxs_eq_sort_of_inj hinj]
        exact hoct
    · rintro ⟨hinj, hmem⟩
      refine ⟨hinj, ?_⟩
      rw [sortedIdxs_eq_sort_of_inj hinj]
      exact (Finset.mem_filter.mp hmem).2
  rw [← Fintype.card_subtype]
  let e : {fs : Fin 9 → BitVec 18 //
      (ascStrict (sortedIdxs fs) && decide (octSize (sortedIdxs fs) ≤ CP_MMAX)) = true} ≃
      {idx : Fin 9 → Fin (2 ^ 17) //
        Function.Injective idx ∧
        Finset.univ.image (fun j => (idx j).val) ∈ goodSets 17 9 92} × (Fin 9 → Fin 2) := {
    toFun := fun ⟨fs, hfs⟩ =>
      (⟨idxOf fs, (hpred fs).mp hfs⟩, hOf fs)
    invFun := fun ⟨⟨idx, hidx⟩, h⟩ =>
      ⟨equivFieldSplit.symm (idx, h), by
        rw [hpred]
        have h1 : idxOf (equivFieldSplit.symm (idx, h)) = idx :=
          congrArg Prod.fst (equivFieldSplit.apply_symm_apply (idx, h))
        rwa [h1]⟩
    left_inv := fun ⟨fs, _⟩ => Subtype.ext (equivFieldSplit.symm_apply_apply fs)
    right_inv := fun ⟨⟨idx, _⟩, h⟩ => by
      dsimp only
      have happ := equivFieldSplit.apply_symm_apply (idx, h)
      have h1 : idxOf (equivFieldSplit.symm (idx, h)) = idx := congrArg Prod.fst happ
      have h2 : hOf (equivFieldSplit.symm (idx, h)) = h := congrArg Prod.snd happ
      exact Prod.ext (Subtype.ext h1) h2
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype,
    card_goodIdxTuples (goodSets 17 9 92) (Finset.filter_subset _ _)]
  simp [Nat.mul_comm]

/-! ### 5. Bit-field equivalence on `BitVec 256` and exact `cpAccept` count -/

private abbrev FreeBits := BitVec 48 × BitVec 10 × BitVec 10 × BitVec 10

private def packFieldWord (a b c : BitVec 18) (p : BitVec 10) : BitVec 64 :=
  leCat a (leCat b (leCat c p))

private def packWords (w0 w1 w2 w3 : BitVec 64) : BitVec 256 :=
  leCat w0 (leCat w1 (leCat w2 w3))

private def packDigest (pow : BitVec 16) (fs : Fin 9 → BitVec 18) (free : FreeBits) : BitVec 256 :=
  packWords
    (leCat free.1 pow)
    (packFieldWord (fs 0) (fs 1) (fs 2) free.2.1)
    (packFieldWord (fs 3) (fs 4) (fs 5) free.2.2.1)
    (packFieldWord (fs 6) (fs 7) (fs 8) free.2.2.2)

private theorem getLsbD_packFieldWord (a b c : BitVec 18) (p : BitVec 10) (i : Nat) :
    (packFieldWord a b c p).getLsbD i =
      if i < 18 then a.getLsbD i
      else if i < 36 then b.getLsbD (i - 18)
      else if i < 54 then c.getLsbD (i - 36)
      else p.getLsbD (i - 54) := by
  unfold packFieldWord
  simp only [getLsbD_leCat]
  by_cases h1 : i < 18
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : i < 36
    · simp only [h1, h2, show i - 18 < 18 by omega, ↓reduceIte]
    · by_cases h3 : i < 54
      · simp only [h1, h2, h3, show ¬ (i - 18 < 18) by omega,
          show i - 36 < 18 by omega, show i - 18 - 18 = i - 36 by omega, ↓reduceIte]
      · simp only [h1, h2, h3, show ¬ (i - 18 < 18) by omega,
          show ¬ (i - 18 - 18 < 18) by omega, show i - 18 - 18 - 18 = i - 54 by omega, ↓reduceIte]

private theorem getLsbD_packWords (w0 w1 w2 w3 : BitVec 64) (i : Nat) :
    (packWords w0 w1 w2 w3).getLsbD i =
      if i < 64 then w0.getLsbD i
      else if i < 128 then w1.getLsbD (i - 64)
      else if i < 192 then w2.getLsbD (i - 128)
      else w3.getLsbD (i - 192) := by
  unfold packWords
  simp only [getLsbD_leCat]
  by_cases h1 : i < 64
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : i < 128
    · simp only [h1, h2, show i - 64 < 64 by omega, ↓reduceIte]
    · by_cases h3 : i < 192
      · simp only [h1, h2, h3, show ¬ (i - 64 < 64) by omega,
          show i - 128 < 64 by omega, show i - 64 - 64 = i - 128 by omega, ↓reduceIte]
      · simp only [h1, h2, h3, show ¬ (i - 64 < 64) by omega,
          show ¬ (i - 64 - 64 < 64) by omega, show i - 64 - 64 - 64 = i - 192 by omega, ↓reduceIte]

private theorem packFieldWord_extractLsb' (d : BitVec 256) (off : Nat) :
    packFieldWord (d.extractLsb' off 18) (d.extractLsb' (off + 18) 18)
      (d.extractLsb' (off + 36) 18) (d.extractLsb' (off + 54) 10) =
      d.extractLsb' off 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_packFieldWord]
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  split_ifs with h1 h2 h3
  · simp [h1]
  · have hlt : i - 18 < 18 := by omega
    have heq : off + 18 + (i - 18) = off + i := by omega
    simp [hlt, heq]
  · have hlt : i - 36 < 18 := by omega
    have heq : off + 36 + (i - 36) = off + i := by omega
    simp [hlt, heq]
  · have hlt : i - 54 < 10 := by omega
    have heq : off + 54 + (i - 54) = off + i := by omega
    simp [hlt, heq]

private theorem packWords_extractLsb' (d : BitVec 256) :
    packWords (d.extractLsb' 0 64) (d.extractLsb' 64 64)
      (d.extractLsb' 128 64) (d.extractLsb' 192 64) = d := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_packWords]
  simp only [BitVec.getLsbD_extractLsb']
  split_ifs with h1 h2 h3
  · simp [h1]
  · have hlt : i - 64 < 64 := by omega
    have heq : 64 + (i - 64) = i := by omega
    simp [hlt, heq]
  · have hlt : i - 128 < 64 := by omega
    have heq : 128 + (i - 128) = i := by omega
    simp [hlt, heq]
  · have hlt : i - 192 < 64 := by omega
    have heq : 192 + (i - 192) = i := by omega
    simp [hlt, heq]

private theorem extractLsb'_packFieldWord_0 (a b c : BitVec 18) (p : BitVec 10) :
    (packFieldWord a b c p).extractLsb' 0 18 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [getLsbD_packFieldWord, hi]

private theorem extractLsb'_packFieldWord_1 (a b c : BitVec 18) (p : BitVec 10) :
    (packFieldWord a b c p).extractLsb' 18 18 = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, getLsbD_packFieldWord,
    show ¬ (18 + i < 18) by omega, show 18 + i < 36 by omega, ite_false, ite_true,
    show 18 + i - 18 = i by omega]

private theorem extractLsb'_packFieldWord_2 (a b c : BitVec 18) (p : BitVec 10) :
    (packFieldWord a b c p).extractLsb' 36 18 = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, getLsbD_packFieldWord,
    show ¬ (36 + i < 18) by omega, show ¬ (36 + i < 36) by omega, show 36 + i < 54 by omega,
    ite_false, ite_true, show 36 + i - 36 = i by omega]

private theorem extractLsb'_packFieldWord_3 (a b c : BitVec 18) (p : BitVec 10) :
    (packFieldWord a b c p).extractLsb' 54 10 = p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, getLsbD_packFieldWord,
    show ¬ (54 + i < 18) by omega, show ¬ (54 + i < 36) by omega, show ¬ (54 + i < 54) by omega,
    ite_false, show 54 + i - 54 = i by omega]

private theorem extractLsb'_packWords_w0 (w0 w1 w2 w3 : BitVec 64) {s len : Nat} (h : s + len ≤ 64) :
    (packWords w0 w1 w2 w3).extractLsb' s len = w0.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, getLsbD_packWords,
    show s + i < 64 by omega, ite_true]

private theorem extractLsb'_packWords_w1 (w0 w1 w2 w3 : BitVec 64) {s len : Nat} (h : s + len ≤ 64) :
    (packWords w0 w1 w2 w3).extractLsb' (64 + s) len = w1.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, getLsbD_packWords,
    show ¬ (64 + s + i < 64) by omega, show 64 + s + i < 128 by omega, ite_false, ite_true,
    show 64 + s + i - 64 = s + i by omega]

private theorem extractLsb'_packWords_w2 (w0 w1 w2 w3 : BitVec 64) {s len : Nat} (h : s + len ≤ 64) :
    (packWords w0 w1 w2 w3).extractLsb' (128 + s) len = w2.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, getLsbD_packWords,
    show ¬ (128 + s + i < 64) by omega, show ¬ (128 + s + i < 128) by omega,
    show 128 + s + i < 192 by omega, ite_false, ite_true,
    show 128 + s + i - 128 = s + i by omega]

private theorem extractLsb'_packWords_w3 (w0 w1 w2 w3 : BitVec 64) (s len : Nat) :
    (packWords w0 w1 w2 w3).extractLsb' (192 + s) len = w3.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, getLsbD_packWords,
    show ¬ (192 + s + i < 64) by omega, show ¬ (192 + s + i < 128) by omega,
    show ¬ (192 + s + i < 192) by omega, ite_false,
    show 192 + s + i - 192 = s + i by omega]

private def equivDigest : BitVec 256 ≃ BitVec 16 × (Fin 9 → BitVec 18) × FreeBits where
  toFun d :=
    (powVal d, hmsgField d,
      (d.extractLsb' 0 48, d.extractLsb' 118 10, d.extractLsb' 182 10, d.extractLsb' 246 10))
  invFun p := packDigest p.1 p.2.1 p.2.2
  left_inv d := by
    change packWords
      (leCat (d.extractLsb' 0 48) (d.extractLsb' 48 16))
      (packFieldWord (d.extractLsb' 64 18) (d.extractLsb' 82 18)
        (d.extractLsb' 100 18) (d.extractLsb' 118 10))
      (packFieldWord (d.extractLsb' 128 18) (d.extractLsb' 146 18)
        (d.extractLsb' 164 18) (d.extractLsb' 182 10))
      (packFieldWord (d.extractLsb' 192 18) (d.extractLsb' 210 18)
        (d.extractLsb' 228 18) (d.extractLsb' 246 10)) = d
    have hw0 : leCat (d.extractLsb' 0 48) (d.extractLsb' 48 16) = d.extractLsb' 0 64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [getLsbD_leCat, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
      split_ifs with h1
      · simp [h1]
      · have hlt : i - 48 < 16 := by omega
        have heq : 48 + (i - 48) = i := by omega
        simp [hlt, heq]
    rw [hw0, packFieldWord_extractLsb' d 64, packFieldWord_extractLsb' d 128,
      packFieldWord_extractLsb' d 192, packWords_extractLsb']
  right_inv p := by
    rcases p with ⟨pow, fs, f0, f1, f2, f3⟩
    dsimp only
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
    · unfold powVal packDigest
      rw [extractLsb'_packWords_w0 _ _ _ _ (by omega), extractLsb'_leCat_right]
    · funext j
      unfold hmsgField packDigest
      fin_cases j
      · change (packWords _ _ _ _).extractLsb' (64 + 0) 18 = fs 0
        rw [extractLsb'_packWords_w1 _ _ _ _ (by omega), extractLsb'_packFieldWord_0]
      · change (packWords _ _ _ _).extractLsb' (64 + 18) 18 = fs 1
        rw [extractLsb'_packWords_w1 _ _ _ _ (by omega), extractLsb'_packFieldWord_1]
      · change (packWords _ _ _ _).extractLsb' (64 + 36) 18 = fs 2
        rw [extractLsb'_packWords_w1 _ _ _ _ (by omega), extractLsb'_packFieldWord_2]
      · change (packWords _ _ _ _).extractLsb' (128 + 0) 18 = fs 3
        rw [extractLsb'_packWords_w2 _ _ _ _ (by omega), extractLsb'_packFieldWord_0]
      · change (packWords _ _ _ _).extractLsb' (128 + 18) 18 = fs 4
        rw [extractLsb'_packWords_w2 _ _ _ _ (by omega), extractLsb'_packFieldWord_1]
      · change (packWords _ _ _ _).extractLsb' (128 + 36) 18 = fs 5
        rw [extractLsb'_packWords_w2 _ _ _ _ (by omega), extractLsb'_packFieldWord_2]
      · change (packWords _ _ _ _).extractLsb' (192 + 0) 18 = fs 6
        rw [extractLsb'_packWords_w3, extractLsb'_packFieldWord_0]
      · change (packWords _ _ _ _).extractLsb' (192 + 18) 18 = fs 7
        rw [extractLsb'_packWords_w3, extractLsb'_packFieldWord_1]
      · change (packWords _ _ _ _).extractLsb' (192 + 36) 18 = fs 8
        rw [extractLsb'_packWords_w3, extractLsb'_packFieldWord_2]
    · unfold packDigest
      rw [extractLsb'_packWords_w0 _ _ _ _ (by omega), extractLsb'_leCat_left]
    · unfold packDigest
      change (packWords _ _ _ _).extractLsb' (64 + 54) 10 = f1
      rw [extractLsb'_packWords_w1 _ _ _ _ (by omega), extractLsb'_packFieldWord_3]
    · unfold packDigest
      change (packWords _ _ _ _).extractLsb' (128 + 54) 10 = f2
      rw [extractLsb'_packWords_w2 _ _ _ _ (by omega), extractLsb'_packFieldWord_3]
    · unfold packDigest
      change (packWords _ _ _ _).extractLsb' (192 + 54) 10 = f3
      rw [extractLsb'_packWords_w3, extractLsb'_packFieldWord_3]

private theorem card_powBits :
    (Finset.univ.filter (fun p : BitVec 16 => decide (p.toNat < POW_THRESH))).card = 37500 := by
  rw [← Fintype.card_subtype]
  let e : {p : BitVec 16 // decide (p.toNat < POW_THRESH) = true} ≃ Fin 37500 := {
    toFun := fun ⟨p, hp⟩ => ⟨p.toNat, of_decide_eq_true hp⟩
    invFun := fun k =>
      ⟨BitVec.ofNat 16 k.val, by
        have hk : k.val < 37500 := k.isLt
        have hlt : k.val < 65536 := by omega
        simp only [BitVec.toNat_ofNat, POW_THRESH, decide_eq_true_eq]
        omega⟩
    left_inv := fun ⟨p, _⟩ => Subtype.ext (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt p.isLt]))
    right_inv := fun k => Fin.ext (by
      have hk : k.val < 37500 := k.isLt
      simp only [BitVec.toNat_ofNat]
      omega)
  }
  rw [Fintype.card_congr e, Fintype.card_fin]

private theorem cpIdxs_eq_sortedIdxs (d : BitVec 256) : cpIdxs d = sortedIdxs (hmsgField d) := rfl

/-- Exact number of `BitVec 256` digests accepted by Wave 3 `cpAccept`. -/
theorem card_cpAccept :
    (Finset.univ.filter (fun d : BitVec 256 => cpAccept d = true)).card =
      2 ^ 78 * 37500 * 2 ^ 9 * (Nat.factorial 9 * 270345589169258030387987297963474944) := by
  rw [← Fintype.card_subtype]
  let e : {d : BitVec 256 // cpAccept d = true} ≃
      {p : BitVec 16 // decide (p.toNat < POW_THRESH) = true} ×
      {fs : Fin 9 → BitVec 18 //
        (ascStrict (sortedIdxs fs) && decide (octSize (sortedIdxs fs) ≤ CP_MMAX)) = true} ×
      FreeBits := {
    toFun := fun ⟨d, hd⟩ =>
      have hd' : decide ((powVal d).toNat < POW_THRESH) = true ∧
          (ascStrict (sortedIdxs (hmsgField d)) &&
            decide (octSize (sortedIdxs (hmsgField d)) ≤ CP_MMAX)) = true := by
        unfold cpAccept powGood at hd
        rw [cpIdxs_eq_sortedIdxs] at hd
        simp only [Bool.and_eq_true] at hd ⊢
        exact ⟨hd.1.1, hd.1.2, hd.2⟩
      (⟨powVal d, hd'.1⟩, ⟨hmsgField d, hd'.2⟩, (equivDigest d).2.2)
    invFun := fun ⟨⟨pow, hpow⟩, ⟨fs, hfs⟩, free⟩ =>
      ⟨equivDigest.symm (pow, fs, free), by
        let d := equivDigest.symm (pow, fs, free)
        have happ : equivDigest d = (pow, fs, free) := equivDigest.apply_symm_apply (pow, fs, free)
        have h1 : powVal d = pow := congrArg Prod.fst happ
        have h2 : hmsgField d = fs := congrArg (fun x => x.2.1) happ
        change cpAccept d = true
        unfold cpAccept powGood
        rw [cpIdxs_eq_sortedIdxs, h1, h2]
        simp only [Bool.and_eq_true] at hfs ⊢
        exact ⟨⟨hpow, hfs.1⟩, hfs.2⟩⟩
    left_inv := fun ⟨d, _⟩ => Subtype.ext (equivDigest.symm_apply_apply d)
    right_inv := fun ⟨⟨pow, _⟩, ⟨fs, _⟩, free⟩ => by
      dsimp only
      have happ := equivDigest.apply_symm_apply (pow, fs, free)
      refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) ?_)
      · exact congrArg Prod.fst happ
      · exact congrArg (fun x => x.2.1) happ
      · exact congrArg (fun x => x.2.2) happ
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_subtype, Fintype.card_subtype, card_powBits, card_goodFields,
    card_goodSets_17_9_92]
  have hfree : Fintype.card FreeBits = 2 ^ 78 := by simp [FreeBits]
  rw [hfree]
  ring

/-- Certified lower bound (attained with equality) on the `cpAccept` acceptance count. -/
theorem card_cpAccept_ge :
    2 ^ 78 * 37500 * 2 ^ 9 * (Nat.factorial 9 * 270345589169258030387987297963474944) ≤
      (Finset.univ.filter (fun d : BitVec 256 => cpAccept d = true)).card :=
  le_of_eq card_cpAccept.symm

end ShrincsGolfCandidate.W3.Prob
