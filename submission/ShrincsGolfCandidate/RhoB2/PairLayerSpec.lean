import ShrincsGolfCandidate.RhoB2.PairListSpec
import ShrincsGolfCandidate.RhoB2.PairKernel

/-!
# RHO-B2 · entrywise meaning of one `PairDP.layer` call

`layer_vs_*` / `layer_vt_*`: every entry of the output arrays of `PairDP.layer T q cap Vs Vt` is the
corresponding formula `63·B·fSame`, `63·fTwo`, `63·B·fOneA`, `63·B·fOneB`, `63·B²·fSat` evaluated on
the clamped function views of the input arrays.  Needs only the outer list lengths `TKShape`.
-/

namespace ShrincsGolfCandidate.RhoB2

open scoped BigOperators
open Finset
open ShrincsGolfCandidate.Fable.T1.PairDP

/-- Outer list lengths of the kernels that fix the row layout of `PairDP.layer` (decidable). -/
structure TKShape (T : TK) : Prop where
  mc2_le : T.mc2 ≤ 10
  S2_len : T.S2.length = 11
  SJ_len : T.SJ.length = 11
  S1_len : 11 ≤ T.S1.length
  M_len : 11 ≤ T.M.length
  X_len : 11 ≤ T.X.length
  XA_len : 11 ≤ T.XA.length
  XB_len : 11 ≤ T.XB.length
  M_row : ∀ n, n < 11 → 1 ≤ n → 11 ≤ (T.M.getD n []).length
  X_row : ∀ n, n < 11 → 1 ≤ n → 11 ≤ (T.X.getD n []).length

section Windows

variable (T : TK) (q : ℕ) (Vs : List ℕ) (Vt : List (List ℕ))

abbrev w1 : List (List ℕ) := wins (step1 63) q 20 Vs
abbrev w2 : List (List (List ℕ)) := wins (step2 62) q 20 Vt

theorem w1_len : (w1 q Vs).length = min q 20 + 1 := length_wins _ _ _ _

theorem w2_len : (w2 q Vt).length = min q 20 + 1 := length_wins _ _ _ _

theorem w1_get (n : ℕ) (hn : n ≤ min q 20) : (w1 q Vs).getD n [] = iter (step1 63) (q - n) Vs :=
  getD_wins _ _ _ _ _ n hn

theorem w2_get (n : ℕ) (hn : n ≤ min q 20) : (w2 q Vt).getD n [] = iter (step2 62) (q - n) Vt :=
  getD_wins _ _ _ _ _ n hn

theorem dot_w1 (hVs : Vs.length = 12) (row : List ℕ) (n : ℕ) (hn : n ≤ min q 20) :
    ((dot row ((w1 q Vs).getD n [])) : ℚ) =
      ∑ v ∈ range 12, ((row.getD v 0 : ℕ) : ℚ) * (op1 63)^[q - n] (vfun Vs) v := by
  have hne : Vs ≠ [] := by intro h; rw [h] at hVs; simp at hVs
  obtain ⟨hl, he⟩ := iter_step1_spec 63 (q - n) Vs hne
  rw [w1_get q Vs n hn, dot_eq_range _ _ 12 (by rw [hl, hVs])]
  push_cast
  apply Finset.sum_congr rfl; intro v hv
  rw [he v (by rw [hVs]; exact Finset.mem_range.mp hv)]
  norm_num

theorem dot2_w2 (hVt : Sq (T.mc2 + 1) Vt) (rows : List (List ℕ)) (n : ℕ) (hn : n ≤ min q 20) :
    ((dot2 rows ((w2 q Vt).getD n [])) : ℚ) =
      ∑ p ∈ range (T.mc2 + 2), ∑ r ∈ range (T.mc2 + 2),
        (((rows.getD p []).getD r 0 : ℕ) : ℚ) * (op2 62)^[q - n] (mfun (T.mc2 + 1) Vt) p r := by
  obtain ⟨hS, he⟩ := iter_step2_spec 62 (T.mc2 + 1) (q - n) Vt hVt
  rw [w2_get q Vt n hn, dot2_eq_range _ _ (T.mc2 + 2) hS.1 (fun p hp => hS.2 p (by omega))]
  push_cast
  apply Finset.sum_congr rfl; intro p hp
  apply Finset.sum_congr rfl; intro r hr
  rw [he p r (by have := Finset.mem_range.mp hp; omega) (by have := Finset.mem_range.mp hr; omega)]
  norm_num

end Windows

section Layer

variable (T : TK) (hS : TKShape T) (q cap : ℕ) (Vs : List ℕ) (Vt : List (List ℕ))

theorem layer_fst :
    (layer T q cap Vs Vt).1 = 0 :: (sameRow (2 ^ T.K) T.S2.tail T.SJ.tail (w1 q Vs).tail (w2 q Vt).tail ++
      [63 * 2 ^ T.K * 2 ^ T.K * (hd1 ((w1 q Vs).headD []) + 63 * hd2 ((w2 q Vt).headD []))]) := rfl

theorem layer_snd :
    (layer T q cap Vs Vt).2 = List.replicate (cap + 2) 0 ::
      (pairRows (2 ^ T.K) cap cap T.M.tail T.X.tail T.S1.tail T.XA.tail (w1 q Vs).tail (w2 q Vt).tail ++
        [0 :: (satRow (2 ^ T.K) cap T.S1.tail T.XB.tail (w1 q Vs).tail (w2 q Vt).tail ++
          [63 * 2 ^ T.K * 2 ^ T.K * (hd1 ((w1 q Vs).headD []) + 63 * hd2 ((w2 q Vt).headD []))])]) := rfl

/-- The saturated value. -/
theorem sat_val (hVs : Vs.length = 12) (hVt : Sq (T.mc2 + 1) Vt) :
    (((63 * 2 ^ T.K * 2 ^ T.K * (hd1 ((w1 q Vs).headD []) + 63 * hd2 ((w2 q Vt).headD []))) : ℕ) : ℚ) =
      63 * scB T ^ 2 * fSat q (vfun Vs) (mfun (T.mc2 + 1) Vt) := by
  have hne : Vs ≠ [] := by intro h; rw [h] at hVs; simp at hVs
  obtain ⟨_, he1⟩ := iter_step1_spec 63 q Vs hne
  obtain ⟨_, he2⟩ := iter_step2_spec 62 (T.mc2 + 1) q Vt hVt
  have h1 : (w1 q Vs).headD [] = iter (step1 63) q Vs := by
    rw [List.headD_eq_getD, w1_get q Vs 0 (by omega)]; rfl
  have h2 : (w2 q Vt).headD [] = iter (step2 62) q Vt := by
    rw [List.headD_eq_getD, w2_get q Vt 0 (by omega)]; rfl
  rw [h1, h2]
  unfold hd1 hd2 fSat scB
  rw [List.headD_eq_getD, List.headD_eq_getD, List.headD_eq_getD]
  push_cast
  rw [he1 0 (by omega), he2 0 0 (by omega) (by omega)]
  simp only [Nat.cast_ofNat]; ring

theorem layer_vs_len (hS : TKShape T) : (layer T q cap Vs Vt).1.length = 12 := by
  rw [layer_fst]
  simp only [List.length_cons, List.length_append]
  rw [length_sameRow, List.length_tail, List.length_tail, hS.S2_len, hS.SJ_len]
  simp

theorem layer_vs_zero : (layer T q cap Vs Vt).1.getD 0 0 = 0 := by
  rw [layer_fst]; rfl

theorem layer_vs_mid (hS : TKShape T) (hVs : Vs.length = 12) (hVt : Sq (T.mc2 + 1) Vt) (n : ℕ)
    (hn1 : 1 ≤ n) (hn10 : n ≤ 10) :
    (((layer T q cap Vs Vt).1.getD n 0 : ℕ) : ℚ) =
      if n ≤ q then 63 * scB T * fSame T (q - n) n (vfun Vs) (mfun (T.mc2 + 1) Vt) else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [layer_fst, List.getD_cons_succ]
  have hlen : (sameRow (2 ^ T.K) T.S2.tail T.SJ.tail (w1 q Vs).tail (w2 q Vt).tail).length = 10 := by
    rw [length_sameRow, List.length_tail, List.length_tail, hS.S2_len, hS.SJ_len]; norm_num
  rw [getD_append_lt _ _ _ _ (by omega)]
  rw [sameRow_spec _ _ _ _ _ k (by rw [List.length_tail, hS.S2_len]; omega)
    (by rw [List.length_tail, hS.SJ_len]; omega)]
  rw [List.length_tail, List.length_tail, w1_len, w2_len]
  by_cases hq : k + 1 ≤ q
  · rw [if_pos ⟨by omega, by omega⟩, if_pos hq]
    rw [getD_tail, getD_tail, getD_tail, getD_tail]
    push_cast
    rw [dot_w1 q Vs hVs _ (k + 1) (by omega), dot2_w2 T q Vt hVt _ (k + 1) (by omega)]
    unfold fSame kS2 kSJ scB
    push_cast; ring
  · rw [if_neg (by omega), if_neg hq]; simp

theorem layer_vs_sat (hS : TKShape T) (hVs : Vs.length = 12) (hVt : Sq (T.mc2 + 1) Vt) :
    (((layer T q cap Vs Vt).1.getD 11 0 : ℕ) : ℚ) = 63 * scB T ^ 2 * fSat q (vfun Vs) (mfun (T.mc2 + 1) Vt) := by
  rw [layer_fst, List.getD_cons_succ]
  have hlen : (sameRow (2 ^ T.K) T.S2.tail T.SJ.tail (w1 q Vs).tail (w2 q Vt).tail).length = 10 := by
    rw [length_sameRow, List.length_tail, List.length_tail, hS.S2_len, hS.SJ_len]; norm_num
  rw [getD_append_ge _ _ _ _ (by omega), hlen]
  simp only [Nat.sub_self, List.getD_cons_zero]
  exact sat_val T q Vs Vt hVs hVt

theorem pairRows_len (hS : TKShape T) (hcap : cap ≤ 10) :
    (pairRows (2 ^ T.K) cap cap T.M.tail T.X.tail T.S1.tail T.XA.tail (w1 q Vs).tail (w2 q Vt).tail).length
      = cap := by
  apply length_pairRows
  · rw [List.length_tail]; have := hS.M_len; omega
  · rw [List.length_tail]; have := hS.X_len; omega
  · rw [List.length_tail]; have := hS.S1_len; omega
  · rw [List.length_tail]; have := hS.XA_len; omega

theorem drop_tail_eq {α : Type} (l : List α) (k : ℕ) : l.tail.drop k = l.drop (k + 1) := by
  rw [← List.drop_one, List.drop_drop]; congr 1; omega

theorem layer_vt_row (hS : TKShape T) (hcap : cap ≤ 10) (n1 : ℕ) (h1 : 1 ≤ n1) (hc : n1 ≤ cap) :
    (layer T q cap Vs Vt).2.getD n1 [] =
      0 :: (pairRow cap (T.M.getD n1 []).tail (T.X.getD n1 []).tail ((w1 q Vs).drop (n1 + 1))
          ((w2 q Vt).drop (n1 + 1)) ++
        [oneSided (2 ^ T.K) (T.S1.getD n1 []) (T.XA.getD n1 []) ((w1 q Vs).drop n1) ((w2 q Vt).drop n1)]) := by
  obtain ⟨k, rfl⟩ : ∃ k, n1 = k + 1 := ⟨n1 - 1, by omega⟩
  rw [layer_snd, List.getD_cons_succ, getD_append_lt _ _ _ _ (by rw [pairRows_len T q cap Vs Vt hS hcap]; omega)]
  rw [pairRows_spec _ _ _ _ _ _ _ _ _ k (by omega)
    (by rw [List.length_tail]; have := hS.M_len; omega) (by rw [List.length_tail]; have := hS.X_len; omega)
    (by rw [List.length_tail]; have := hS.S1_len; omega) (by rw [List.length_tail]; have := hS.XA_len; omega)]
  rw [getD_tail, getD_tail, getD_tail, getD_tail, drop_tail_eq, drop_tail_eq, drop_tail_eq, drop_tail_eq]

theorem layer_vt_satrow (hS : TKShape T) (hcap : cap ≤ 10) :
    (layer T q cap Vs Vt).2.getD (cap + 1) [] =
      0 :: (satRow (2 ^ T.K) cap T.S1.tail T.XB.tail (w1 q Vs).tail (w2 q Vt).tail ++
          [63 * 2 ^ T.K * 2 ^ T.K * (hd1 ((w1 q Vs).headD []) + 63 * hd2 ((w2 q Vt).headD []))]) := by
  rw [layer_snd, List.getD_cons_succ, getD_append_ge _ _ _ _ (by rw [pairRows_len T q cap Vs Vt hS hcap]),
    pairRows_len T q cap Vs Vt hS hcap]
  simp

theorem len_pairRow_row (hS : TKShape T) (hcap : cap ≤ 10) (n1 : ℕ) (h1 : 1 ≤ n1) (hc : n1 ≤ cap) :
    (pairRow cap (T.M.getD n1 []).tail (T.X.getD n1 []).tail ((w1 q Vs).drop (n1 + 1))
      ((w2 q Vt).drop (n1 + 1))).length = cap := by
  apply length_pairRow
  · rw [List.length_tail]; have := hS.M_row n1 (by omega) h1; omega
  · rw [List.length_tail]; have := hS.X_row n1 (by omega) h1; omega

theorem len_satRow_row (hS : TKShape T) (hcap : cap ≤ 10) :
    (satRow (2 ^ T.K) cap T.S1.tail T.XB.tail (w1 q Vs).tail (w2 q Vt).tail).length = cap := by
  apply length_satRow
  · rw [List.length_tail]; have := hS.S1_len; omega
  · rw [List.length_tail]; have := hS.XB_len; omega

theorem layer_vt_sq (hS : TKShape T) (hcap : cap ≤ 10) : Sq (cap + 1) (layer T q cap Vs Vt).2 := by
  refine ⟨?_, fun i hi => ?_⟩
  · rw [layer_snd]
    simp only [List.length_cons, List.length_append]
    rw [pairRows_len T q cap Vs Vt hS hcap]; simp
  · rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; rw [layer_snd]; simp
    · rcases Nat.lt_or_ge i (cap + 1) with hlt | hge
      · rw [layer_vt_row T q cap Vs Vt hS hcap i hpos (by omega)]
        simp only [List.length_cons, List.length_append]
        rw [len_pairRow_row T q cap Vs Vt hS hcap i hpos (by omega)]; simp
      · have : i = cap + 1 := by omega
        subst this
        rw [layer_vt_satrow T q cap Vs Vt hS hcap]
        simp only [List.length_cons, List.length_append]
        rw [len_satRow_row T q cap Vs Vt hS hcap]; simp

theorem layer_vt_zero_row (j : ℕ) : ((layer T q cap Vs Vt).2.getD 0 []).getD j 0 = 0 := by
  rw [layer_snd, List.getD_cons_zero, getD_replicate0]

theorem layer_vt_zero_col (hS : TKShape T) (hcap : cap ≤ 10) (i : ℕ) (hi : i ≤ cap + 1) :
    ((layer T q cap Vs Vt).2.getD i []).getD 0 0 = 0 := by
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0; exact layer_vt_zero_row T q cap Vs Vt 0
  · rcases Nat.lt_or_ge i (cap + 1) with hlt | hge
    · rw [layer_vt_row T q cap Vs Vt hS hcap i hpos (by omega)]; rfl
    · have : i = cap + 1 := by omega
      subst this
      rw [layer_vt_satrow T q cap Vs Vt hS hcap]; rfl

theorem layer_vt_mid (hS : TKShape T) (hcap : cap ≤ 10) (hVs : Vs.length = 12) (hVt : Sq (T.mc2 + 1) Vt)
    (n1 n2 : ℕ) (h1 : 1 ≤ n1) (hc1 : n1 ≤ cap) (h2 : 1 ≤ n2) (hc2 : n2 ≤ cap) :
    ((((layer T q cap Vs Vt).2.getD n1 []).getD n2 0 : ℕ) : ℚ) =
      if n1 + n2 ≤ q then 63 * fTwo T (q - n1 - n2) n1 n2 (vfun Vs) (mfun (T.mc2 + 1) Vt) else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n2 = k + 1 := ⟨n2 - 1, by omega⟩
  rw [layer_vt_row T q cap Vs Vt hS hcap n1 h1 hc1, List.getD_cons_succ,
    getD_append_lt _ _ _ _ (by rw [len_pairRow_row T q cap Vs Vt hS hcap n1 h1 hc1]; omega)]
  rw [pairRow_spec _ _ _ _ _ k (by omega)
    (by rw [List.length_tail]; have := hS.M_row n1 (by omega) h1; omega)
    (by rw [List.length_tail]; have := hS.X_row n1 (by omega) h1; omega)]
  rw [List.length_drop, List.length_drop, w1_len, w2_len]
  by_cases hq : n1 + (k + 1) ≤ q
  · rw [if_pos ⟨by omega, by omega⟩, if_pos hq]
    rw [getD_tail, getD_tail, getD_drop, getD_drop]
    push_cast
    rw [show n1 + 1 + k = n1 + (k + 1) by omega]
    rw [dot_w1 q Vs hVs _ (n1 + (k + 1)) (by omega), dot2_w2 T q Vt hVt _ (n1 + (k + 1)) (by omega)]
    unfold fTwo kM kX
    rw [show q - n1 - (k + 1) = q - (n1 + (k + 1)) by omega]
  · rw [if_neg (by omega), if_neg hq]; simp

theorem layer_vt_oneA (hS : TKShape T) (hcap : cap ≤ 10) (hVs : Vs.length = 12) (hVt : Sq (T.mc2 + 1) Vt)
    (n1 : ℕ) (h1 : 1 ≤ n1) (hc1 : n1 ≤ cap) :
    ((((layer T q cap Vs Vt).2.getD n1 []).getD (cap + 1) 0 : ℕ) : ℚ) =
      if n1 ≤ q then 63 * scB T * fOneA T (q - n1) n1 (vfun Vs) (mfun (T.mc2 + 1) Vt) else 0 := by
  rw [layer_vt_row T q cap Vs Vt hS hcap n1 h1 hc1, List.getD_cons_succ,
    getD_append_ge _ _ _ _ (by rw [len_pairRow_row T q cap Vs Vt hS hcap n1 h1 hc1]),
    len_pairRow_row T q cap Vs Vt hS hcap n1 h1 hc1, Nat.sub_self, List.getD_cons_zero, oneSided_spec]
  rw [List.length_drop, List.length_drop, w1_len, w2_len]
  by_cases hq : n1 ≤ q
  · rw [if_pos ⟨by omega, by omega⟩, if_pos hq]
    rw [getD_drop, getD_drop, Nat.add_zero, Nat.add_zero]
    push_cast
    rw [dot_w1 q Vs hVs _ n1 (by omega), dot2_w2 T q Vt hVt _ n1 (by omega)]
    unfold fOneA kS1 kXA scB
    push_cast; ring
  · rw [if_neg (by omega), if_neg hq]; simp

theorem layer_vt_oneB (hS : TKShape T) (hcap : cap ≤ 10) (hVs : Vs.length = 12) (hVt : Sq (T.mc2 + 1) Vt)
    (n2 : ℕ) (h2 : 1 ≤ n2) (hc2 : n2 ≤ cap) :
    ((((layer T q cap Vs Vt).2.getD (cap + 1) []).getD n2 0 : ℕ) : ℚ) =
      if n2 ≤ q then 63 * scB T * fOneB T (q - n2) n2 (vfun Vs) (mfun (T.mc2 + 1) Vt) else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n2 = k + 1 := ⟨n2 - 1, by omega⟩
  rw [layer_vt_satrow T q cap Vs Vt hS hcap, List.getD_cons_succ,
    getD_append_lt _ _ _ _ (by rw [len_satRow_row T q cap Vs Vt hS hcap]; omega)]
  rw [satRow_spec _ _ _ _ _ _ k (by omega) (by rw [List.length_tail]; have := hS.S1_len; omega)
    (by rw [List.length_tail]; have := hS.XB_len; omega)]
  rw [List.length_tail, List.length_tail, w1_len, w2_len]
  by_cases hq : k + 1 ≤ q
  · rw [if_pos ⟨by omega, by omega⟩, if_pos hq]
    rw [getD_tail, getD_tail, getD_tail, getD_tail]
    push_cast
    rw [dot_w1 q Vs hVs _ (k + 1) (by omega), dot2_w2 T q Vt hVt _ (k + 1) (by omega)]
    unfold fOneB kS1 kXB scB
    push_cast; ring
  · rw [if_neg (by omega), if_neg hq]; simp

theorem layer_vt_sat (hS : TKShape T) (hcap : cap ≤ 10) (hVs : Vs.length = 12) (hVt : Sq (T.mc2 + 1) Vt) :
    ((((layer T q cap Vs Vt).2.getD (cap + 1) []).getD (cap + 1) 0 : ℕ) : ℚ) =
      63 * scB T ^ 2 * fSat q (vfun Vs) (mfun (T.mc2 + 1) Vt) := by
  rw [layer_vt_satrow T q cap Vs Vt hS hcap, List.getD_cons_succ,
    getD_append_ge _ _ _ _ (by rw [len_satRow_row T q cap Vs Vt hS hcap]),
    len_satRow_row T q cap Vs Vt hS hcap, Nat.sub_self, List.getD_cons_zero]
  exact sat_val T q Vs Vt hVs hVt

end Layer

end ShrincsGolfCandidate.RhoB2
