import ShrincsGolfCandidate.Match.BudCount
import ShrincsGolfCandidate.S2795.BudVSkip

/-!
# Counter answers at 2,769 (`BudCode.lean`)

From `S2795/WotsProof.lean` and `BudVSkip.lean`: how many counter answers the signer takes or skips.
-/

namespace ShrincsGolfCandidate.S2769.Bud

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind compBlocks_seqM eval_seqM)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono)
open scoped BigOperators ENNReal

open ShrincsGolfCandidate.S2795 (cntW splitFind unrankHalf digFind)
open ShrincsGolfCandidate.S2795.WotsCode (find digFind_eq splitFind_eq find_spec find_eq find_succ sum_prefix_lt find_bij HalfOK unrankHalf_bij split_bij)
open ShrincsGolfCandidate.S2795.Budgets.SignV (wF mem_wF wG wG_succ wG_eq row_getD card_low card_carry card_low_carry)

theorem N_HTX_eq {l : Nat} (hl : l < 4) :
    N_HTX l = ∑ j ∈ Finset.range (htV l + 1), cntW (htW l) (htLeft l) j * cntW (htW l) (htRight l) (htV l - j) := by
  rw [totRow_all l hl, totRow_eq (by interval_cases l <;> decide)]

/-- `unrankWots` numbers the words: each rank below `N_HTX l` gives a word, each word has one rank. -/
theorem unrankWots_bij {l : Nat} (hl : l < 4) : Set.BijOn (unrankWots l) (Set.Iio (N_HTX l)) {v | WotsOK l v} := by
  have h := split_bij (htW l) (htLeft l) (htRight l) (htV l)
  rw [← N_HTX_eq hl, show htLeft l + htRight l = htL l by unfold htLeft htRight; omega] at h
  exact h

theorem unrankWots_ok {l r : Nat} (hl : l < 4) (hr : r < N_HTX l) : WotsOK l (unrankWots l r) := (unrankWots_bij hl).1 hr

theorem unrankWots_inj {l r r' : Nat} (hl : l < 4) (hr : r < N_HTX l) (hr' : r' < N_HTX l) (h : unrankWots l r = unrankWots l r') : r = r' :=
  (unrankWots_bij hl).2.1 hr hr' h

theorem skipOK_iff (l : Nat) (v : List Nat) : skipOK l v = true ↔ v.count (htW l - 1) ≤ 2 ∧ Fold.FoldOK l v := by
  unfold skipOK startsOf; exact decide_eq_true_iff

/-! ### Words that the signer takes

`Match2769.rule_counts`: the words with at most 2 largest digits, without those whose 3 absorbing digits fail `FoldOK` (`midout_1blk`). -/

theorem sum_range_eq_list_sum (m : Nat) (f : Nat → Nat) :
    ∑ i ∈ Finset.range m, f i = ((List.range m).map f).sum := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih]

theorem eq_triple_of_length {α : Type} {q : List α} (h : q.length = 3) : ∃ a b c, q = [a, b, c] := by
  rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨a, b, c, rfl⟩
  · simp at h

theorem bad3_lt {m d0 d1 d2 : Nat} (h : ¬ Fold.foldCov m d0 d1 d2) : d0 < m ∧ d1 < m ∧ d2 < m ∧ d0 + d1 + d2 < 2 * m := by
  unfold Fold.foldCov at h
  push Not at h
  obtain ⟨p, hp, h0, h1, h2⟩ := h
  have hr := Fold.midRank_lt hp
  omega

/-- Number of triples `(d0, d1, d2)` in `[0, m)^3` with sum `a` failing `foldCov m`. -/
def bad3Cnt (m a : Nat) : Nat :=
  ((List.range m).map fun d0 =>
    ((List.range m).map fun d1 =>
      if d0 + d1 ≤ a ∧ a - (d0 + d1) < m ∧ ¬ Fold.foldCov m d0 d1 (a - (d0 + d1)) then 1 else 0).sum).sum

theorem bad3Cnt_zero {m a : Nat} (ha : 2 * m ≤ a) : bad3Cnt m a = 0 := by
  rw [bad3Cnt, ← sum_range_eq_list_sum]
  refine Finset.sum_eq_zero fun d0 _ => ?_
  rw [← sum_range_eq_list_sum]
  refine Finset.sum_eq_zero fun d1 _ => ?_
  rw [if_neg]
  rintro ⟨h1, _, h3⟩
  have := (bad3_lt h3).2.2.2
  omega

/-- Bad absorbing triples of sum `a`. -/
def bad3Set (m a : Nat) : Finset (List Nat) :=
  (wF m 3 a).filter fun q => ¬ Fold.foldCov m (q.getD 0 0) (q.getD 1 0) (q.getD 2 0)

theorem card_bad3 (m a : Nat) : (bad3Set m a).card = bad3Cnt m a := by
  let S := (Finset.range m ×ˢ Finset.range m).filter fun p => p.1 + p.2 ≤ a ∧ a - (p.1 + p.2) < m ∧ ¬ Fold.foldCov m p.1 p.2 (a - (p.1 + p.2))
  have hbij : (bad3Set m a).card = S.card := by
    refine Finset.card_bij' (fun q _ => (q.getD 0 0, q.getD 1 0)) (fun p _ => [p.1, p.2, a - (p.1 + p.2)]) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [bad3Set, Finset.mem_filter, mem_wF, HalfOK] at hq
      obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hq
      obtain ⟨d0, d1, d2, rfl⟩ := eq_triple_of_length h1
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at h3
      simp only [List.getD_cons_zero, List.getD_cons_succ] at h4 ⊢
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have hd0 : d0 < m := h2 d0 (by simp)
      have hd1 : d1 < m := h2 d1 (by simp)
      have hd2 : d2 < m := h2 d2 (by simp)
      have ed2 : a - (d0 + d1) = d2 := by omega
      exact ⟨⟨hd0, hd1⟩, by omega, by omega, by rw [ed2]; exact h4⟩
    · rintro ⟨d0, d1⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨hd0, hd1⟩, hle, hd2, hcov⟩ := hp
      simp only [bad3Set, Finset.mem_filter, mem_wF, HalfOK]
      refine ⟨⟨rfl, fun d hd => ?_, by simp only [List.sum_cons, List.sum_nil]; omega⟩, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> assumption
      · simpa only [List.getD_cons_zero, List.getD_cons_succ] using hcov
    · intro q hq
      simp only [bad3Set, Finset.mem_filter, mem_wF, HalfOK] at hq
      obtain ⟨⟨h1, -, h3⟩, -⟩ := hq
      obtain ⟨d0, d1, d2, rfl⟩ := eq_triple_of_length h1
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at h3
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true, true_and]
      omega
    · rintro ⟨d0, d1⟩ _; simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [hbij]
  dsimp only [S]
  rw [Finset.card_filter, Finset.sum_product, bad3Cnt, ← sum_range_eq_list_sum]
  refine Finset.sum_congr rfl fun d0 _ => ?_
  rw [sum_range_eq_list_sum]

/-- Words of `k` digits below `u` and 3 absorbing digits failing `foldCov m`, with total sum `V`. -/
def foldRow (m u V k : Nat) : Nat :=
  let r := cntRow u V k
  ((List.range (min (V + 1) (2 * m))).map fun a => bad3Cnt m a * r.getD (V - a) 0).sum

theorem foldRow_eq {u : Nat} (hu : 0 < u) (m V k : Nat) : foldRow m u V k = ∑ a ∈ Finset.range (V + 1), bad3Cnt m a * cntW u k (V - a) := by
  rw [foldRow, ← sum_range_eq_list_sum]
  refine (Finset.sum_congr rfl fun a ha => ?_).trans (Finset.sum_subset (Finset.range_mono (Nat.min_le_left _ _)) fun a ha hb => ?_)
  · have ha := Finset.mem_range.mp ha
    rw [row_getD hu V k (V - a) (Nat.sub_le _ _)]
  · have ha := Finset.mem_range.mp ha
    have hb : ¬ a < min (V + 1) (2 * m) := fun h => hb (Finset.mem_range.mpr h)
    rw [bad3Cnt_zero (by omega), Nat.zero_mul]

/-- The sheet's numbers, from rows of `cntW` and `bad3Cnt`. -/
theorem skip_rows : ∀ l < 4, N_SKIP l + ∑ j ∈ Finset.range 3, (Fold.foldA l).choose j * foldRow (Fold.foldM l) (htW l - 1) (htV l - j * (htW l - 1)) (Fold.foldA l - j) =
    ∑ j ∈ Finset.range 3, (htL l).choose j * (cntRow (htW l - 1) (htV l) (htL l - j)).getD (htV l - j * (htW l - 1)) 0 := by
  decide +kernel

/-- Words of `k + 3` digits with `j` largest digits `u` and the last 3 digits failing `foldCov m`. -/
theorem card_bad {m u : Nat} (hm : m ≤ u) (j k V : Nat) :
    ((wF (u + 1) (k + 3) V).filter fun v => v.count u = j ∧ ¬ Fold.foldCov m (v.getD k 0) (v.getD (k + 1) 0) (v.getD (k + 2) 0)).card =
      ∑ a ∈ Finset.range (V + 1), bad3Cnt m a * wG u j k (V - a) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v : List Nat => (v.drop k).sum) (t := Finset.range (V + 1))]
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha := Finset.mem_range.mp ha
    rw [← card_bad3, wG, ← Finset.card_product]
    refine Finset.card_bij' (fun v _ => (v.drop k, v.take k)) (fun x _ => x.2 ++ x.1) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, mem_wF, HalfOK] at hv
      obtain ⟨⟨⟨h1, h2, h3⟩, h4, h5⟩, h6⟩ := hv
      have l3 : (v.drop k).length = 3 := by rw [List.length_drop]; omega
      have gd : ∀ i, (v.drop k).getD i 0 = v.getD (k + i) 0 := fun i => by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
      have h5' : ¬ Fold.foldCov m ((v.drop k).getD 0 0) ((v.drop k).getD 1 0) ((v.drop k).getD 2 0) := by
        simpa only [gd, Nat.add_zero] using h5
      obtain ⟨d0, d1, d2, hq⟩ := eq_triple_of_length l3
      have h5'' : ¬ Fold.foldCov m d0 d1 d2 := by
        simpa only [hq, List.getD_cons_zero, List.getD_cons_succ] using h5'
      have hlt := bad3_lt h5''
      have lo : ∀ d ∈ v.drop k, d < m := fun d hd => by
        rw [hq] at hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> omega
      have e := List.take_append_drop k v
      have es : (v.take k).sum + (v.drop k).sum = V := by rw [← List.sum_append, e, h3]
      have ec : (v.take k).count u + (v.drop k).count u = j := by rw [← List.count_append, e, h4]
      have c0 : (v.drop k).count u = 0 := List.count_eq_zero.mpr fun h => by have := lo _ h; omega
      simp only [Finset.mem_product, bad3Set, Finset.mem_filter, mem_wF, HalfOK]
      exact ⟨⟨⟨l3, lo, h6⟩, h5'⟩, ⟨by rw [List.length_take]; omega, fun d hd => h2 d (List.mem_of_mem_take hd), by omega⟩, by omega⟩
    · rintro ⟨q, p⟩ hx
      simp only [Finset.mem_product, bad3Set, Finset.mem_filter, mem_wF, HalfOK] at hx
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, ⟨h5, h6, h7⟩, h8⟩ := hx
      have gda0 : (p ++ q).getD k 0 = q.getD 0 0 := by rw [List.getD_append_right _ _ _ _ (by omega), h5, Nat.sub_self]
      have gda1 : (p ++ q).getD (k + 1) 0 = q.getD 1 0 := by rw [List.getD_append_right _ _ _ _ (by omega), h5, Nat.add_sub_cancel_left]
      have gda2 : (p ++ q).getD (k + 2) 0 = q.getD 2 0 := by rw [List.getD_append_right _ _ _ _ (by omega), h5, Nat.add_sub_cancel_left]
      simp only [Finset.mem_filter, mem_wF, HalfOK]
      refine ⟨⟨⟨by rw [List.length_append]; omega, fun d hd => ?_, by rw [List.sum_append]; omega⟩, ?_, ?_⟩, ?_⟩
      · rcases List.mem_append.mp hd with h | h
        · exact h6 d h
        · have := h2 d h; omega
      · rw [List.count_append, h8, List.count_eq_zero.mpr fun h => by have := h2 _ h; omega, Nat.add_zero]
      · rw [gda0, gda1, gda2]; exact h4
      · rw [← h5, List.drop_left]; exact h3
    · intro v _; exact List.take_append_drop k v
    · rintro ⟨q, p⟩ hx
      simp only [Finset.mem_product, bad3Set, Finset.mem_filter, mem_wF, HalfOK] at hx
      obtain ⟨-, ⟨h5, -, -⟩, -⟩ := hx
      simp only [← h5, List.drop_left, List.take_left]
  · intro v hv
    have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).1
    rw [mem_wF, HalfOK] at h
    have es : (v.take k).sum + (v.drop k).sum = V := by rw [← List.sum_append, List.take_append_drop, h.2.2]
    simp only [Finset.coe_range, Set.mem_Iio]; omega

theorem sum_bad {m u j k V : Nat} (hu : 0 < u) (hj : j * u ≤ V) :
    ∑ a ∈ Finset.range (V + 1), bad3Cnt m a * wG u j k (V - a) = k.choose j * foldRow m u (V - j * u) (k - j) := by
  rw [foldRow_eq hu, Finset.mul_sum]
  symm
  refine (Finset.sum_congr rfl fun a ha => ?_).trans (Finset.sum_subset (Finset.range_mono (by omega)) fun a ha hb => ?_)
  · have ha := Finset.mem_range.mp ha
    rw [wG_eq, if_pos (by omega), Nat.sub_right_comm]
    ring
  · have ha := Finset.mem_range.mp ha
    have hb : ¬ a < V - j * u + 1 := fun h => hb (Finset.mem_range.mpr h)
    rw [wG_eq u, if_neg (by omega), Nat.mul_zero]

/-- A class of words by its number of largest digits. -/
theorem card_le2 {S : Finset (List Nat)} {u : Nat} (P : List Nat → Prop) [DecidablePred P] :
    (S.filter fun v => v.count u ≤ 2 ∧ P v).card = ∑ j ∈ Finset.range 3, (S.filter fun v => v.count u = j ∧ P v).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v : List Nat => v.count u) (t := Finset.range 3)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    rw [Finset.filter_filter]
    exact congrArg Finset.card (Finset.filter_congr fun v _ => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by omega, h.2⟩, h.1⟩⟩)
  · intro v hv
    have := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.1
    simp only [Finset.coe_range, Set.mem_Iio]; omega

/-- Words that the signer takes. -/
theorem words_skip {l : Nat} (hl : l < 4) : ((wF (htW l) (htL l) (htV l)).filter fun v => skipOK l v = true).card = N_SKIP l := by
  have hw : 2 ≤ htW l ∧ 2 * (htW l - 1) ≤ htV l ∧ 0 < Fold.foldM l ∧ Fold.foldM l ≤ htW l - 1 ∧ Fold.foldA l + 3 = htL l := by interval_cases l <;> decide
  obtain ⟨w1, w2, w3, w4, w5⟩ := hw
  have jl : ∀ j ∈ Finset.range 3, j * (htW l - 1) ≤ htV l := fun j hj => (Nat.mul_le_mul_right _ (by have := Finset.mem_range.mp hj; omega)).trans w2
  have e1 : ((wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ True).card =
      ∑ j ∈ Finset.range 3, (htL l).choose j * (cntRow (htW l - 1) (htV l) (htL l - j)).getD (htV l - j * (htW l - 1)) 0 := by
    rw [card_le2]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [row_getD (by omega) _ _ _ (Nat.sub_le _ _), ← (wG_eq (htW l - 1) (htL l) j (htV l)).trans (if_pos (jl j hj)), wG, Nat.sub_add_cancel (by omega)]
    simp only [and_true]
  have e2 : ((wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ ¬ Fold.FoldOK l v).card =
      ∑ j ∈ Finset.range 3, (Fold.foldA l).choose j * foldRow (Fold.foldM l) (htW l - 1) (htV l - j * (htW l - 1)) (Fold.foldA l - j) := by
    rw [card_le2]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← sum_bad (by omega) (jl j hj), ← card_bad w4, Nat.sub_add_cancel (by omega), w5]
    exact congrArg Finset.card (Finset.filter_congr fun v _ => Iff.rfl)
  have e3 := Finset.card_filter_add_card_filter_not (s := (wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ True) (fun v => Fold.FoldOK l v)
  rw [Finset.filter_filter, Finset.filter_filter] at e3
  simp only [and_true] at e1 e3
  have e4 : ((wF (htW l) (htL l) (htV l)).filter fun v => skipOK l v = true) = (wF (htW l) (htL l) (htV l)).filter fun v => v.count (htW l - 1) ≤ 2 ∧ Fold.FoldOK l v :=
    Finset.filter_congr fun v _ => skipOK_iff l v
  have := skip_rows l hl
  rw [e4]; omega

/-- Word numbers that the signer takes. -/
theorem ranks_skip {l : Nat} (hl : l < 4) : ((Finset.range (N_HTX l)).filter fun r => skipOK l (unrankWots l r) = true).card = N_SKIP l := by
  rw [← words_skip hl]
  have hb := unrankWots_bij hl
  refine Finset.card_bij (fun r _ => unrankWots l r) (fun r hr => ?_) (fun r hr r' hr' h => ?_) (fun v hv => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨(mem_wF _ _ _ _).mpr (hb.1 (Finset.mem_range.mp h1)), h2⟩
  · exact hb.2.1 (Finset.mem_range.mp (Finset.mem_filter.mp hr).1) (Finset.mem_range.mp (Finset.mem_filter.mp hr').1) h
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
    obtain ⟨r, hr, rfl⟩ := hb.2.2 ((mem_wF _ _ _ _).mp h1)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, h2⟩, rfl⟩

theorem hWotsX_eq (u : BitVec 256) : hWotsX u = u.toNat % 2 ^ 144 := by rw [hWotsX, BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

theorem carry_room : ∀ l < 4, K_HIT_144 * htCarryT l * N_HTX l ≤ 2 ^ 144 := by decide +kernel

theorem target_iff (l t : Nat) (u : BitVec 256) (v : List Nat) : decodeHWotsTarget l t u = some v ↔
    hWotsX u < K_HIT_144 * htCarryT l * N_HTX l ∧ hWotsX u / N_HTX l % htCarryT l = t ∧ unrankWots l (hWotsX u % N_HTX l) = v := by
  unfold decodeHWotsTarget decodeHWots
  dsimp only
  split_ifs with h
  · dsimp only; split_ifs with h' <;> simp [h, h']
  · simp [h]

theorem target_ok {l t : Nat} (hl : l < 4) {u : BitVec 256} {v : List Nat} (h : decodeHWotsTarget l t u = some v) : WotsOK l v := by
  obtain ⟨h1, -, rfl⟩ := (target_iff l t u v).mp h
  exact unrankWots_ok hl (Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1))

/-- Answers that decode, for the signer's carry, to a word with property `p`. -/
theorem card_target {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) (p : List Nat → Prop) [DecidablePred p]
    [DecidablePred fun u : BitVec 256 => ∃ v, decodeHWotsTarget l t u = some v ∧ p v] :
    (Finset.univ.filter fun u : BitVec 256 => ∃ v, decodeHWotsTarget l t u = some v ∧ p v).card =
      K_HIT_144 * ((Finset.range (N_HTX l)).filter fun r => p (unrankWots l r)).card * 2 ^ 112 := by
  rw [← card_low_carry (carry_room l hl) ht fun r => p (unrankWots l r)]
  refine congrArg Finset.card (Finset.filter_congr fun u _ => ?_)
  simp only [target_iff]
  constructor
  · rintro ⟨v, ⟨h1, h2, rfl⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨_, ⟨h1, h2, rfl⟩, h3⟩

end ShrincsGolfCandidate.S2769.Bud
