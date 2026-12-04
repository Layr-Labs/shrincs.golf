import ShrincsGolfCandidate.Wct5.Params
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# WCT5-H42 Codebooks: Method-B WOTS+C, H_msg Digest, and WCT Child Unranking

Fast, zero-`sorry`, zero-`native_decide` proofs for:
1. Shared 1D sliding-window convolution `convWin` and bounded-radix cardinality `card_fin_sum_eq`.
2. Method-B WOTS+C (`L = 20, w = 72, V = 504`): `decodeWots`, `encodeWots`, incomparability,
   and exact cardinality `N_HT = 5191276401416281133349136497102760`.
3. `H_msg` digest bijection `splitHMsg : BitVec 256 ≃ BitVec 14 × RawDigest × BitVec 70`
   and exact `GoodDigest` acceptance cardinality `2^157 * 82076^5`.
4. WCT child unranking `wctUnrank : Fin 82076 → WctDigits` (`wctUnrank_sum`, `wctUnrank_inj`).
-/

namespace ShrincsGolfCandidate.Wct5.Codebook

open ShrincsGolf ShrincsGolfCandidate.Wct5
open scoped BigOperators

/-! ### Shared 1D Sliding-Window Convolution Engine -/

def convWinGo (rem pref : Nat) (front back : List Nat) (lag : Nat) (acc : List Nat) : List Nat :=
  match rem with
  | 0 => acc.reverse
  | rem + 1 =>
    let x := front.headD 0
    let front' := front.tail
    let p1 := pref + x
    if lag > 0 then
      convWinGo rem p1 front' back (lag - 1) (p1 :: acc)
    else
      let y := back.headD 0
      let p2 := p1 - y
      convWinGo rem p2 front' back.tail 0 (p2 :: acc)

def convWin (w maxS : Nat) (cur : List Nat) : List Nat :=
  convWinGo (maxS + 1) 0 cur cur w []

def convSpec (w : Nat) (f : Nat → Nat) (s : Nat) : Nat :=
  ∑ d ∈ Finset.range w, if d ≤ s then f (s - d) else 0

theorem convSpec_zero (w : Nat) (f : Nat → Nat) :
    convSpec w f 0 = if w = 0 then 0 else f 0 := by
  cases w with
  | zero => simp [convSpec]
  | succ w =>
    unfold convSpec
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    have h0 : ∑ k ∈ Finset.range w, (if k + 1 ≤ 0 then f (0 - (k + 1)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro k _; simp
    rw [h0, Nat.zero_add]; rfl

theorem convSpec_succ (w : Nat) (f : Nat → Nat) (s : Nat) :
    convSpec w f (s + 1) =
      if w = 0 then 0
      else convSpec w f s + f (s + 1) - (if w ≤ s + 1 then f (s + 1 - w) else 0) := by
  cases w with
  | zero => simp [convSpec]
  | succ w =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, convSpec]
    have hbal :
        (∑ d ∈ Finset.range (w + 1), if d ≤ s + 1 then f (s + 1 - d) else 0) +
          (if w + 1 ≤ s + 1 then f (s + 1 - (w + 1)) else 0) =
        (∑ d ∈ Finset.range (w + 1), if d ≤ s then f (s - d) else 0) + f (s + 1) := by
      rw [← Finset.sum_range_succ (fun d => if d ≤ s + 1 then f (s + 1 - d) else 0) (w + 1)]
      rw [Finset.sum_range_succ']
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro d _
      by_cases hd : d ≤ s
      · simp [hd, show d + 1 ≤ s + 1 by omega, show s + 1 - (d + 1) = s - d by omega]
      · simp [hd, show ¬ (d + 1 ≤ s + 1) by omega]
    omega

private theorem getD_drop (l : List Nat) (k i : Nat) :
    (l.drop k).getD i 0 = l.getD (k + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem headD_drop (l : List Nat) (k : Nat) :
    (l.drop k).headD 0 = l.getD k 0 := by
  have h := getD_drop l k 0
  rw [Nat.add_zero] at h
  rw [← h]
  cases l.drop k <;> rfl

private theorem tail_drop (l : List Nat) (k : Nat) :
    (l.drop k).tail = l.drop (k + 1) := by
  rw [List.tail_drop]

private theorem convWinGo_spec (w : Nat) (hw : 0 < w) (cur : List Nat) (f : Nat → Nat)
    (hcur : ∀ s, cur.getD s 0 = f s) :
    ∀ (rem k : Nat) (acc : List Nat),
      acc.length = k →
      (∀ i < k, acc.reverse.getD i 0 = convSpec w f i) →
      ∀ (pref : Nat),
      (if k = 0 then pref = 0 else pref = convSpec w f (k - 1)) →
      let res := convWinGo rem pref (cur.drop k) (cur.drop (k - w)) (w - k) acc
      res.length = k + rem ∧ ∀ i < k + rem, res.getD i 0 = convSpec w f i := by
  intro rem
  induction rem with
  | zero =>
    intro k acc hlen hacc pref _
    simp only [convWinGo, List.length_reverse, Nat.add_zero]
    exact ⟨hlen, hacc⟩
  | succ rem ih =>
    intro k acc hlen hacc pref hpref
    simp only [convWinGo, headD_drop, tail_drop, hcur]
    have hstep_val :
        (if w - k > 0 then pref + f k else pref + f k - f (k - w)) = convSpec w f k := by
      cases k with
      | zero =>
        simp only [↓reduceIte] at hpref
        have hpos : w - 0 > 0 := by omega
        simp only [hpos, ↓reduceIte, hpref, Nat.zero_add, convSpec_zero, show w ≠ 0 by omega]
      | succ k' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at hpref
        rw [hpref, convSpec_succ w f k']
        simp only [show w ≠ 0 by omega, ↓reduceIte]
        by_cases hlt : k' + 1 < w
        · simp [show w - (k' + 1) > 0 by omega, show ¬ (w ≤ k' + 1) by omega]
        · simp [show w ≤ k' + 1 by omega]
    have hacc' : ∀ (v : Nat), v = convSpec w f k →
        ∀ i < k + 1, (v :: acc).reverse.getD i 0 = convSpec w f i := by
      intro v hv i hi
      rw [List.reverse_cons]
      by_cases hlt : i < k
      · have hlenr : acc.reverse.length = k := by simp [hlen]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < acc.reverse.length)]
        simpa [List.getD_eq_getElem?_getD] using hacc i hlt
      · have heq : i = k := by omega
        have hlenr : acc.reverse.length = k := by simp [hlen]
        subst heq
        simp [List.getD_eq_getElem?_getD, hlenr, hv]
    by_cases hlag : w - k > 0
    · simp only [hlag, ↓reduceIte] at hstep_val ⊢
      have hback : cur.drop (k - w) = cur.drop (k + 1 - w) := by
        rw [show k - w = 0 by omega, show k + 1 - w = 0 by omega]
      have hlag' : w - k - 1 = w - (k + 1) := by omega
      rw [hback, hlag']
      have hres := ih (k + 1) ((pref + f k) :: acc) (by simp [hlen])
        (hacc' _ hstep_val) (pref + f k) (by simp [hstep_val])
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres
    · simp only [hlag, ↓reduceIte] at hstep_val ⊢
      have hback : cur.drop (k - w + 1) = cur.drop (k + 1 - w) := by
        rw [show k - w + 1 = k + 1 - w by omega]
      have hres := ih (k + 1) ((pref + f k - f (k - w)) :: acc) (by simp [hlen])
        (hacc' _ hstep_val) (pref + f k - f (k - w)) (by simp [hstep_val])
      rw [show w - (k + 1) = 0 by omega] at hres
      rw [hback]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

theorem convWin_spec (w maxS : Nat) (hw : 0 < w) (cur : List Nat) (f : Nat → Nat)
    (hcur : ∀ s ≤ maxS, cur.getD s 0 = f s) (hcur0 : ∀ s > maxS, cur.getD s 0 = 0) :
    (convWin w maxS cur).length = maxS + 1 ∧
      ∀ s ≤ maxS, (convWin w maxS cur).getD s 0 = convSpec w f s := by
  let g : Nat → Nat := fun s => if s ≤ maxS then f s else 0
  have hg : ∀ s, cur.getD s 0 = g s := by
    intro s; by_cases hs : s ≤ maxS
    · simp only [g, hs, ↓reduceIte]; exact hcur s hs
    · simp only [g, hs, ↓reduceIte]; exact hcur0 s (by omega)
  have hgo := convWinGo_spec w hw cur g hg (maxS + 1) 0 [] rfl (by intro i hi; cases hi) 0 rfl
  simp only [Nat.zero_add, Nat.sub_zero, Nat.zero_sub, List.drop_zero] at hgo
  refine ⟨hgo.1, fun s hs => ?_⟩
  rw [convWin, hgo.2 s (by omega)]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d ≤ s
  · simp [hd, g, show s - d ≤ maxS by omega]
  · simp [hd]

def dpBounded (w : Nat) : Nat → Nat → Nat
  | 0, s => if s = 0 then 1 else 0
  | k + 1, s => convSpec w (dpBounded w k) s

theorem card_fin_sum_eq (w : Nat) (_hw : 0 < w) : ∀ (k s : Nat),
    (Finset.univ.filter (fun v : Fin k → Fin w => ∑ i : Fin k, (v i).val = s)).card =
      dpBounded w k s := by
  intro k
  induction k with
  | zero =>
    intro s; cases s <;> simp [dpBounded]
  | succ k ih =>
    intro s
    simp only [dpBounded, convSpec]
    let lastVal : (Fin (k + 1) → Fin w) → Nat := fun v => (v (Fin.last k)).val
    have hmaps : ∀ v ∈ Finset.univ.filter (fun v : Fin (k + 1) → Fin w => ∑ i, (v i).val = s),
        lastVal v ∈ Finset.range w := fun v _ => Finset.mem_range.mpr (v (Fin.last k)).isLt
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro d hd
    have hdw : d < w := Finset.mem_range.mp hd
    by_cases hds : d ≤ s
    · simp only [hds, ↓reduceIte, ← ih (s - d)]
      apply Finset.card_bij (fun (v : Fin (k + 1) → Fin w) _ => fun i : Fin k => v i.castSucc)
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [Fin.sum_univ_castSucc] at hv
        change (∑ i : Fin k, (v i.castSucc).val) + (v (Fin.last k)).val = s ∧ (v (Fin.last k)).val = d at hv
        omega
      · intro v1 hv1 v2 hv2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun heq j) i
        exact Fin.ext (hv1.2.trans hv2.2.symm)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨Fin.snoc u ⟨d, hdw⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_castSucc,
            Fin.snoc_castSucc, Fin.snoc_last, lastVal]
          exact ⟨by omega, trivial⟩
        · funext j; simp
    · simp only [hds, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv hlast
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Fin.sum_univ_castSucc] at hv
      change (∑ i : Fin k, (v i.castSucc).val) + (v (Fin.last k)).val = s at hv
      change (v (Fin.last k)).val = d at hlast
      omega

theorem convWin_iter_spec (w maxS : Nat) (hw : 0 < w) :
    ∀ k, let l := Nat.iterate (convWin w maxS) k (1 :: List.replicate maxS 0)
         l.length = maxS + 1 ∧ ∀ s ≤ maxS, l.getD s 0 = dpBounded w k s := by
  intro k
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, List.length_cons, List.length_replicate, dpBounded]
    refine ⟨trivial, fun s hs => ?_⟩
    cases s with
    | zero => rfl
    | succ s' =>
      simp [List.getD_eq_getElem?_getD, show s' < maxS by omega]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h0 : ∀ s > maxS, (Nat.iterate (convWin w maxS) k (1 :: List.replicate maxS 0)).getD s 0 = 0 := by
      intro s hs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : _ ≤ s)]; rfl
    exact convWin_spec w maxS hw _ (dpBounded w k) ih.2 h0

/-! ### 1. Method-B WOTS+C (`L = 20, w = 72, V = 504`, two 64-bit words `< 72^10`) -/

abbrev WotsDigits := Fin 20 → Fin 72

def WOTS_WORD_CAP : Nat := 72 ^ 10

def wotsSum (v : WotsDigits) : Nat := ∑ i : Fin 20, (v i).val

def extractWotsDigit (ans : BitVec 256) (i : Fin 20) : Fin 72 :=
  if h : i.val < 10 then
    ⟨((ans.extractLsb' 0 64).toNat / 72 ^ i.val) % 72, Nat.mod_lt _ (by decide)⟩
  else
    ⟨((ans.extractLsb' 64 64).toNat / 72 ^ (i.val - 10)) % 72, Nat.mod_lt _ (by decide)⟩

def decodeWots (ans : BitVec 256) : Option WotsDigits :=
  let w0 := ans.extractLsb' 0 64
  let w1 := ans.extractLsb' 64 64
  if w0.toNat < 72 ^ 10 ∧ w1.toNat < 72 ^ 10 then
    let v : WotsDigits := extractWotsDigit ans
    if wotsSum v = HT_V then some v else none
  else none

def encodeWotsWord (v : Fin 10 → Fin 72) : BitVec 64 :=
  BitVec.ofNat 64 (∑ i : Fin 10, (v i).val * 72 ^ i.val)

def encodeWots (v : WotsDigits) : BitVec 128 :=
  encodeWotsWord (fun i => v ⟨10 + i.val, by omega⟩) ++
    encodeWotsWord (fun i => v ⟨i.val, by omega⟩)

private theorem sum_base72_lt (k : Nat) (f : Nat → Nat) (hf : ∀ i < k, f i < 72) :
    (∑ i ∈ Finset.range k, f i * 72 ^ i) < 72 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hk : f k + 1 ≤ 72 := hf k (Nat.lt_succ_self k)
    have ih' := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    calc
      (∑ i ∈ Finset.range k, f i * 72 ^ i) + f k * 72 ^ k
        < 72 ^ k + f k * 72 ^ k := Nat.add_lt_add_right ih' _
      _ = (f k + 1) * 72 ^ k := by ring
      _ ≤ 72 * 72 ^ k := Nat.mul_le_mul_right _ hk
      _ = 72 ^ k * 72 := Nat.mul_comm _ _

private theorem sum_base72_digit (k : Nat) (f : Nat → Nat) (hf : ∀ i < k, f i < 72)
    {j : Nat} (hj : j < k) :
    ((∑ i ∈ Finset.range k, f i * 72 ^ i) / 72 ^ j) % 72 = f j := by
  have hsplit : (∑ i ∈ Finset.range k, f i * 72 ^ i) =
      (∑ i ∈ Finset.range j, f i * 72 ^ i) + f j * 72 ^ j +
      (∑ i ∈ Finset.range (k - (j + 1)), f (j + 1 + i) * 72 ^ (j + 1 + i)) := by
    have h1 : k = (j + 1) + (k - (j + 1)) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
  rw [hsplit]
  have hlo : (∑ i ∈ Finset.range j, f i * 72 ^ i) < 72 ^ j :=
    sum_base72_lt j f (fun i hi => hf i (by omega))
  have hhi : ∃ q, (∑ i ∈ Finset.range (k - (j + 1)), f (j + 1 + i) * 72 ^ (j + 1 + i)) =
      q * 72 * 72 ^ j := by
    refine ⟨∑ i ∈ Finset.range (k - (j + 1)), f (j + 1 + i) * 72 ^ i, ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hexp : j + 1 + i = i + 1 + j := by omega
    rw [hexp, pow_add, pow_add, pow_one]; ring
  rcases hhi with ⟨q, hq⟩
  rw [hq]
  have hcomb : (∑ i ∈ Finset.range j, f i * 72 ^ i) + f j * 72 ^ j + q * 72 * 72 ^ j =
      (∑ i ∈ Finset.range j, f i * 72 ^ i) + (f j + q * 72) * 72 ^ j := by ring
  rw [hcomb, Nat.add_mul_div_right _ _ (by positivity : 0 < 72 ^ j),
      Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (hf j hj)

private theorem base72_reconstruct (n : Nat) (hn : n < 72 ^ 10) :
    (∑ i ∈ Finset.range 10, ((n / 72 ^ i) % 72) * 72 ^ i) = n := by
  have aux : ∀ k m, m < 72 ^ k →
      (∑ i ∈ Finset.range k, ((m / 72 ^ i) % 72) * 72 ^ i) = m := by
    intro k
    induction k with
    | zero => intro m hm; simp at hm ⊢; omega
    | succ k ih =>
      intro m hm
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.div_one, Nat.mul_one]
      have hdiv : m / 72 < 72 ^ k := by
        rw [pow_succ] at hm
        exact Nat.div_lt_of_lt_mul (by linarith)
      have hshift : ∀ i ∈ Finset.range k,
          ((m / 72 ^ (i + 1)) % 72) * 72 ^ (i + 1) =
          (((m / 72) / 72 ^ i) % 72) * 72 ^ i * 72 := by
        intro i _
        have h1 : 72 ^ (i + 1) = 72 * 72 ^ i := by rw [pow_succ]; ring
        rw [h1, ← Nat.div_div_eq_div_mul]
        ring
      rw [Finset.sum_congr rfl hshift, ← Finset.sum_mul, ih (m / 72) hdiv]
      omega
  exact aux 10 n hn

private theorem sum_fin10_eq_range (v : Fin 10 → Fin 72) :
    (∑ i : Fin 10, (v i).val * 72 ^ i.val) =
      ∑ i ∈ Finset.range 10, (if h : i < 10 then (v ⟨i, h⟩).val else 0) * 72 ^ i := by
  have h1 : (∑ i : Fin 10, (v i).val * 72 ^ i.val) =
      ∑ i : Fin 10, (if h : i.val < 10 then (v ⟨i.val, h⟩).val else 0) * 72 ^ i.val :=
    Finset.sum_congr rfl (fun i _ => by simp)
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => (if h : i < 10 then (v ⟨i, h⟩).val else 0) * 72 ^ i) 10]

theorem encodeWotsWord_toNat_lt (v : Fin 10 → Fin 72) :
    (encodeWotsWord v).toNat < 72 ^ 10 := by
  simp only [encodeWotsWord, BitVec.toNat_ofNat, sum_fin10_eq_range]
  have hlt := sum_base72_lt 10 (fun i => if h : i < 10 then (v ⟨i, h⟩).val else 0)
    (fun i hi => by simp [hi])
  rw [Nat.mod_eq_of_lt (lt_trans hlt (by norm_num))]
  exact hlt

private theorem bv128_eq_append {a : BitVec 128} {w0 w1 : BitVec 64}
    (h0 : a.extractLsb' 0 64 = w0) (h1 : a.extractLsb' 64 64 = w1) :
    a = w1 ++ w0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases hlt : i < 64
  · rw [← h0]; simp [hlt]
  · rw [← h1]; simp [hlt, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

private theorem extract0_encodeWots (v : WotsDigits) :
    (encodeWots v).extractLsb' 0 64 = encodeWotsWord (fun i => v ⟨i.val, by omega⟩) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeWots, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
  simp [hi]

private theorem extract64_encodeWots (v : WotsDigits) :
    (encodeWots v).extractLsb' 64 64 = encodeWotsWord (fun i => v ⟨10 + i.val, by omega⟩) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeWots, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show ¬ (64 + i < 64) by omega, show 64 + i - 64 = i by omega]

theorem encodeWotsWord_digit (v : Fin 10 → Fin 72) (j : Fin 10) :
    ((encodeWotsWord v).toNat / 72 ^ j.val) % 72 = (v j).val := by
  simp only [encodeWotsWord, BitVec.toNat_ofNat, sum_fin10_eq_range]
  have hlt := sum_base72_lt 10 (fun k => if hk : k < 10 then (v ⟨k, hk⟩).val else 0)
    (fun k hk => by simp [hk])
  rw [Nat.mod_eq_of_lt (lt_trans hlt (by norm_num))]
  rw [sum_base72_digit 10 _ (fun k hk => by simp [hk]) j.isLt]
  simp [j.isLt]

theorem encodeWots_digit (v : WotsDigits) (hi128 : BitVec 128) (i : Fin 20) :
    extractWotsDigit (hi128 ++ encodeWots v) i = v i := by
  have hext0 : (hi128 ++ encodeWots v).extractLsb' 0 64 =
      encodeWotsWord (fun k => v ⟨k.val, by omega⟩) := by
    rw [← extract0_encodeWots v]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
    simp [hj, show j < 128 by omega]
  have hext1 : (hi128 ++ encodeWots v).extractLsb' 64 64 =
      encodeWotsWord (fun k => v ⟨10 + k.val, by omega⟩) := by
    rw [← extract64_encodeWots v]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hj, show 64 + j < 128 by omega]
  apply Fin.ext
  unfold extractWotsDigit
  split_ifs with hi
  · dsimp only
    rw [hext0, encodeWotsWord_digit _ ⟨i.val, hi⟩]
  · dsimp only
    rw [hext1, encodeWotsWord_digit _ ⟨i.val - 10, by omega⟩]
    simp [show 10 + (i.val - 10) = i.val by omega]

theorem encodeWots_inj : Function.Injective encodeWots := by
  intro v1 v2 h
  funext i
  rw [← encodeWots_digit v1 (0 : BitVec 128) i, ← encodeWots_digit v2 (0 : BitVec 128) i, h]

theorem decodeWots_some_iff (ans : BitVec 256) (v : WotsDigits) :
    decodeWots ans = some v ↔ ans.extractLsb' 0 128 = encodeWots v ∧ wotsSum v = HT_V := by
  unfold decodeWots
  dsimp only
  constructor
  · intro h
    split_ifs at h with htop hsum
    injection h with hv
    subst hv
    refine ⟨?_, hsum⟩
    have hw0lt : (ans.extractLsb' 0 64).toNat < 72 ^ 10 := htop.1
    have hw1lt : (ans.extractLsb' 64 64).toNat < 72 ^ 10 := htop.2
    have h0 : (ans.extractLsb' 0 128).extractLsb' 0 64 =
        encodeWotsWord (fun i => extractWotsDigit ans ⟨i.val, by omega⟩) := by
      have hsame : (ans.extractLsb' 0 128).extractLsb' 0 64 = ans.extractLsb' 0 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      rw [hsame]; apply BitVec.eq_of_toNat_eq
      simp only [encodeWotsWord, BitVec.toNat_ofNat]
      have hsum0 : (∑ i : Fin 10, (extractWotsDigit ans ⟨i.val, by omega⟩).val * 72 ^ i.val) =
          (ans.extractLsb' 0 64).toNat := by
        rw [← base72_reconstruct _ hw0lt, sum_fin10_eq_range]
        apply Finset.sum_congr rfl; intro i hi
        have hi' : i < 10 := Finset.mem_range.mp hi
        simp [extractWotsDigit, hi']
      rw [hsum0, Nat.mod_eq_of_lt (lt_trans hw0lt (by norm_num))]
    have h1 : (ans.extractLsb' 0 128).extractLsb' 64 64 =
        encodeWotsWord (fun i => extractWotsDigit ans ⟨10 + i.val, by omega⟩) := by
      have hsame : (ans.extractLsb' 0 128).extractLsb' 64 64 = ans.extractLsb' 64 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      rw [hsame]; apply BitVec.eq_of_toNat_eq
      simp only [encodeWotsWord, BitVec.toNat_ofNat]
      have hsum1 : (∑ i : Fin 10, (extractWotsDigit ans ⟨10 + i.val, by omega⟩).val * 72 ^ i.val) =
          (ans.extractLsb' 64 64).toNat := by
        rw [← base72_reconstruct _ hw1lt, sum_fin10_eq_range]
        apply Finset.sum_congr rfl; intro i hi
        have hi' : i < 10 := Finset.mem_range.mp hi
        have hge : ¬ (10 + i < 10) := by omega
        simp [extractWotsDigit, hi', hge]
      rw [hsum1, Nat.mod_eq_of_lt (lt_trans hw1lt (by norm_num))]
    exact bv128_eq_append h0 h1
  · rintro ⟨henc, hsum⟩
    have hw0 : ans.extractLsb' 0 64 = encodeWotsWord (fun i => v ⟨i.val, by omega⟩) := by
      rw [← extract0_encodeWots v, ← henc]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have hw1 : ans.extractLsb' 64 64 = encodeWotsWord (fun i => v ⟨10 + i.val, by omega⟩) := by
      rw [← extract64_encodeWots v, ← henc]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have htop0 : (ans.extractLsb' 0 64).toNat < 72 ^ 10 := by
      rw [hw0]; exact encodeWotsWord_toNat_lt _
    have htop1 : (ans.extractLsb' 64 64).toNat < 72 ^ 10 := by
      rw [hw1]; exact encodeWotsWord_toNat_lt _
    have hex : extractWotsDigit ans = v := by
      funext i
      apply Fin.ext
      unfold extractWotsDigit
      split_ifs with hi
      · dsimp only
        rw [hw0, encodeWotsWord_digit _ ⟨i.val, hi⟩]
      · dsimp only
        rw [hw1, encodeWotsWord_digit _ ⟨i.val - 10, by omega⟩]
        simp [show 10 + (i.val - 10) = i.val by omega]
    simp only [htop0, htop1, and_self, ↓reduceIte, hex, hsum]

theorem wots_incomparable {v1 v2 : WotsDigits} (h1 : wotsSum v1 = HT_V) (h2 : wotsSum v2 = HT_V)
    (hle : ∀ i : Fin 20, (v2 i).val ≤ (v1 i).val) : v1 = v2 := by
  have heq : ∑ i ∈ (Finset.univ : Finset (Fin 20)), (v2 i).val =
             ∑ i ∈ (Finset.univ : Finset (Fin 20)), (v1 i).val := h2.trans h1.symm
  have hpt := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp heq
  funext i
  exact Fin.ext (hpt i (Finset.mem_univ i)).symm

def N_HT : Nat := 5191276401416281133349136497102760

def dpWotsFast : Nat → List Nat
  | 0 => 1 :: List.replicate HT_V 0
  | k + 1 => convWin 72 HT_V (dpWotsFast k)

private theorem dpWotsFast_eq_iter (k : Nat) :
    dpWotsFast k = Nat.iterate (convWin 72 HT_V) k (1 :: List.replicate HT_V 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dpWotsFast, ih, Function.iterate_succ_apply']

set_option maxRecDepth 20000 in
private theorem dpWotsFast_20_504 : (dpWotsFast 20).getD HT_V 0 = N_HT := rfl

theorem card_validWots :
    (Finset.univ.filter (fun v : WotsDigits => wotsSum v = HT_V)).card = N_HT := by
  have h1 := card_fin_sum_eq 72 (by decide) 20 HT_V
  have h2 := (convWin_iter_spec 72 HT_V (by decide) 20).2 HT_V le_rfl
  rw [← dpWotsFast_eq_iter 20, dpWotsFast_20_504] at h2
  exact h1.trans h2.symm

theorem card_bitVec_any (n : Nat) [inst : Fintype (BitVec n)] :
    @Fintype.card (BitVec n) inst = 2 ^ n := by
  rw [Subsingleton.elim inst (@FinEnum.instFintype (BitVec n) (FinEnum.instBitVec n))]
  exact Fintype.card_bitVec n

theorem card_decodeWots_some :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeWots a).isSome)).card = N_HT * 2 ^ 128 := by
  rw [← Fintype.card_subtype]
  let e : {a : BitVec 256 // (decodeWots a).isSome = true} ≃
      {v : WotsDigits // wotsSum v = HT_V} × BitVec 128 := {
    toFun := fun ⟨a, ha⟩ =>
      (⟨Option.get _ ha, ((decodeWots_some_iff a _).mp (Option.some_get ha).symm).2⟩,
       a.extractLsb' 128 128)
    invFun := fun ⟨⟨v, hv⟩, hi128⟩ =>
      ⟨hi128 ++ encodeWots v, by
        have hlo : (hi128 ++ encodeWots v).extractLsb' 0 128 = encodeWots v := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]; simp [hi]
        rw [(decodeWots_some_iff _ v).mpr ⟨hlo, hv⟩]; rfl⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      have h1 := (decodeWots_some_iff a _).mp (Option.some_get ha).symm
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append]
      by_cases hlt : i < 128
      · simp only [hlt, ↓reduceIte, ← h1.1, BitVec.getLsbD_extractLsb', Nat.zero_add,
          decide_true, Bool.true_and]
      · simp only [hlt, ↓reduceIte, BitVec.getLsbD_extractLsb',
          show i - 128 < 128 by omega, decide_true, Bool.true_and,
          show 128 + (i - 128) = i by omega]
    right_inv := fun ⟨⟨v, hv⟩, hi128⟩ => by
      dsimp only
      have hlo : (hi128 ++ encodeWots v).extractLsb' 0 128 = encodeWots v := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]; simp [hi]
      have hdec : decodeWots (hi128 ++ encodeWots v) = some v :=
        (decodeWots_some_iff _ v).mpr ⟨hlo, hv⟩
      have hhi : (hi128 ++ encodeWots v).extractLsb' 128 128 = hi128 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        simp [hi, show ¬ (128 + i < 128) by omega, show 128 + i - 128 = i by omega]
      apply Prod.ext
      · apply Subtype.ext; dsimp only; simp [hdec]
      · exact hhi
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype, card_validWots, card_bitVec_any]

/-! ### 2. `H_msg` Digest and Exact Bijection `BitVec 256 ≃ BitVec 14 × RawDigest × BitVec 70` -/

abbrev RawDigest  := BitVec 42 × (Fin 5 → Fin 512 × Fin (2 ^ 17))
abbrev GoodDigest := BitVec 42 × (Fin 5 → Fin 512 × Fin WCT_M)

def embedGoodDigest (d : GoodDigest) : RawDigest :=
  (d.1, fun j => ((d.2 j).1, ⟨(d.2 j).2.val, lt_trans (d.2 j).2.isLt (by decide)⟩))

theorem embedGoodDigest_inj : Function.Injective embedGoodDigest := by
  intro d1 d2 h
  rcases d1 with ⟨p1, c1⟩
  rcases d2 with ⟨p2, c2⟩
  simp only [embedGoodDigest, Prod.mk.injEq] at h
  rcases h with ⟨hp, hc⟩
  subst hp
  congr 1
  funext j
  have hj := congrFun hc j
  simp only [Prod.mk.injEq, Fin.mk.injEq] at hj
  exact Prod.ext hj.1 (Fin.ext hj.2)

def bitVecOfFn : (n : Nat) → (Nat → Bool) → BitVec n
  | 0, _ => 0#0
  | n + 1, f => BitVec.cons (f n) (bitVecOfFn n f)

theorem getLsbD_bitVecOfFn (n : Nat) (f : Nat → Bool) (i : Nat) (hi : i < n) :
    (bitVecOfFn n f).getLsbD i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [bitVecOfFn, BitVec.getLsbD_cons]
    by_cases h : i = n
    · subst h; simp
    · simp [h, ih (by omega)]

/-- Extract raw `(idx_j : 9b, cw_j : 17b)` from 32-bit aligned slot `j` at bit `64 + 32 * j`. -/
def extractRawCoord (ans : BitVec 256) (j : Fin 5) : Fin 512 × Fin (2 ^ 17) :=
  let base := 64 + 32 * j.val
  (⟨(ans.extractLsb' base 9).toNat, (ans.extractLsb' base 9).isLt⟩,
   ⟨(ans.extractLsb' (base + 9) 17).toNat, (ans.extractLsb' (base + 9) 17).isLt⟩)

def decodeHMsg (ans : BitVec 256) : Option GoodDigest :=
  if h : ans.extractLsb' 0 14 = 0 ∧ ∀ j : Fin 5, (extractRawCoord ans j).2.val < WCT_M then
    some (ans.extractLsb' 14 42,
      fun j => ((extractRawCoord ans j).1, ⟨(extractRawCoord ans j).2.val, h.2 j⟩))
  else none

/-- Unused 70 bits of `H_msg`:
    `w0[56..63]` (8), `w1[26..31]` (6), `w1[58..63]` (6), `w2[26..31]` (6), `w2[58..63]` (6), `w3[26..63]` (38). -/
def extractHMsgRest (ans : BitVec 256) : BitVec 70 :=
  bitVecOfFn 70 fun i =>
    if i < 8 then ans.getLsbD (56 + i)
    else if i < 14 then ans.getLsbD (90 + (i - 8))
    else if i < 20 then ans.getLsbD (122 + (i - 14))
    else if i < 26 then ans.getLsbD (154 + (i - 20))
    else if i < 32 then ans.getLsbD (186 + (i - 26))
    else ans.getLsbD (218 + (i - 32))

def assembleHMsgBit (gate : BitVec 14) (d : RawDigest) (rest : BitVec 70) (i : Nat) : Bool :=
  if i < 14 then gate.getLsbD i
  else if i < 56 then d.1.getLsbD (i - 14)
  else if i < 64 then rest.getLsbD (i - 56)
  else if i < 73 then (BitVec.ofNat 9 (d.2 0).1.val).getLsbD (i - 64)
  else if i < 90 then (BitVec.ofNat 17 (d.2 0).2.val).getLsbD (i - 73)
  else if i < 96 then rest.getLsbD (8 + (i - 90))
  else if i < 105 then (BitVec.ofNat 9 (d.2 1).1.val).getLsbD (i - 96)
  else if i < 122 then (BitVec.ofNat 17 (d.2 1).2.val).getLsbD (i - 105)
  else if i < 128 then rest.getLsbD (14 + (i - 122))
  else if i < 137 then (BitVec.ofNat 9 (d.2 2).1.val).getLsbD (i - 128)
  else if i < 154 then (BitVec.ofNat 17 (d.2 2).2.val).getLsbD (i - 137)
  else if i < 160 then rest.getLsbD (20 + (i - 154))
  else if i < 169 then (BitVec.ofNat 9 (d.2 3).1.val).getLsbD (i - 160)
  else if i < 186 then (BitVec.ofNat 17 (d.2 3).2.val).getLsbD (i - 169)
  else if i < 192 then rest.getLsbD (26 + (i - 186))
  else if i < 201 then (BitVec.ofNat 9 (d.2 4).1.val).getLsbD (i - 192)
  else if i < 218 then (BitVec.ofNat 17 (d.2 4).2.val).getLsbD (i - 201)
  else rest.getLsbD (32 + (i - 218))

def assembleHMsg (gate : BitVec 14) (d : RawDigest) (rest : BitVec 70) : BitVec 256 :=
  bitVecOfFn 256 (assembleHMsgBit gate d rest)

private theorem getLsbD_ofNat_extract (ans : BitVec 256) (base len k : Nat) (hk : k < len) :
    (BitVec.ofNat len (ans.extractLsb' base len).toNat).getLsbD k = ans.getLsbD (base + k) := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.getLsbD_extractLsb']
  simp [hk]

theorem splitHMsg_left_inv (ans : BitVec 256) :
    assembleHMsg (ans.extractLsb' 0 14) (ans.extractLsb' 14 42, extractRawCoord ans)
      (extractHMsgRest ans) = ans := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [assembleHMsg, getLsbD_bitVecOfFn 256 _ i hi]
  unfold assembleHMsgBit
  by_cases h0 : i < 14
  · simp [h0]
  rw [if_neg h0]; by_cases h1 : i < 56
  · simp [h1, show i - 14 < 42 by omega, show 14 + (i - 14) = i by omega]
  rw [if_neg h1]; by_cases h2 : i < 64
  · rw [if_pos h2, extractHMsgRest, getLsbD_bitVecOfFn 70 _ _ (by omega)]
    simp [show i - 56 < 8 by omega, show 56 + (i - 56) = i by omega]
  rw [if_neg h2]; by_cases h3 : i < 73
  · rw [if_pos h3]; dsimp only [extractRawCoord]
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; congr 1; simp only [Fin.val_zero]; omega
  rw [if_neg h3]; by_cases h4 : i < 90
  · rw [if_pos h4]; dsimp only [extractRawCoord]
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; congr 1; simp only [Fin.val_zero]; omega
  rw [if_neg h4]; by_cases h5 : i < 96
  · rw [if_pos h5, extractHMsgRest, getLsbD_bitVecOfFn 70 _ _ (by omega)]
    simp only [show ¬ (8 + (i - 90) < 8) by omega, show 8 + (i - 90) < 14 by omega, ↓reduceIte]
    rw [show 90 + (8 + (i - 90) - 8) = i by omega]
  rw [if_neg h5]; by_cases h6 : i < 105
  · rw [if_pos h6]; dsimp only [extractRawCoord]
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; congr 1; simp only [Fin.val_one]; omega
  rw [if_neg h6]; by_cases h7 : i < 122
  · rw [if_pos h7]; dsimp only [extractRawCoord]
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; congr 1; simp only [Fin.val_one]; omega
  rw [if_neg h7]; by_cases h8 : i < 128
  · rw [if_pos h8, extractHMsgRest, getLsbD_bitVecOfFn 70 _ _ (by omega)]
    simp only [show ¬ (14 + (i - 122) < 8) by omega, show ¬ (14 + (i - 122) < 14) by omega,
               show 14 + (i - 122) < 20 by omega, ↓reduceIte]
    rw [show 122 + (14 + (i - 122) - 14) = i by omega]
  rw [if_neg h8]; by_cases h9 : i < 137
  · rw [if_pos h9]; dsimp only [extractRawCoord]
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; exact congrArg ans.getLsbD (by change 128 + (i - 128) = i; omega)
  rw [if_neg h9]; by_cases h10 : i < 154
  · rw [if_pos h10]; dsimp only [extractRawCoord]
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; exact congrArg ans.getLsbD (by change 137 + (i - 137) = i; omega)
  rw [if_neg h10]; by_cases h11 : i < 160
  · rw [if_pos h11, extractHMsgRest, getLsbD_bitVecOfFn 70 _ _ (by omega)]
    simp only [show ¬ (20 + (i - 154) < 8) by omega, show ¬ (20 + (i - 154) < 14) by omega,
               show ¬ (20 + (i - 154) < 20) by omega, show 20 + (i - 154) < 26 by omega, ↓reduceIte]
    rw [show 154 + (20 + (i - 154) - 20) = i by omega]
  rw [if_neg h11]; by_cases h12 : i < 169
  · rw [if_pos h12]; dsimp only [extractRawCoord]
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; exact congrArg ans.getLsbD (by change 160 + (i - 160) = i; omega)
  rw [if_neg h12]; by_cases h13 : i < 186
  · rw [if_pos h13]; dsimp only [extractRawCoord]
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; exact congrArg ans.getLsbD (by change 169 + (i - 169) = i; omega)
  rw [if_neg h13]; by_cases h14 : i < 192
  · rw [if_pos h14, extractHMsgRest, getLsbD_bitVecOfFn 70 _ _ (by omega)]
    simp only [show ¬ (26 + (i - 186) < 8) by omega, show ¬ (26 + (i - 186) < 14) by omega,
               show ¬ (26 + (i - 186) < 20) by omega, show ¬ (26 + (i - 186) < 26) by omega,
               show 26 + (i - 186) < 32 by omega, ↓reduceIte]
    rw [show 186 + (26 + (i - 186) - 26) = i by omega]
  rw [if_neg h14]; by_cases h15 : i < 201
  · rw [if_pos h15]; dsimp only [extractRawCoord]
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; exact congrArg ans.getLsbD (by change 192 + (i - 192) = i; omega)
  rw [if_neg h15]; by_cases h16 : i < 218
  · rw [if_pos h16]; dsimp only [extractRawCoord]
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; exact congrArg ans.getLsbD (by change 201 + (i - 201) = i; omega)
  rw [if_neg h16, extractHMsgRest, getLsbD_bitVecOfFn 70 _ _ (by omega)]
  simp only [show ¬ (32 + (i - 218) < 8) by omega, show ¬ (32 + (i - 218) < 14) by omega,
             show ¬ (32 + (i - 218) < 20) by omega, show ¬ (32 + (i - 218) < 26) by omega,
             show ¬ (32 + (i - 218) < 32) by omega, ↓reduceIte]
  rw [show 218 + (32 + (i - 218) - 32) = i by omega]

theorem card_rawDigest : Fintype.card RawDigest = 2 ^ 172 := by
  change Fintype.card (BitVec 42 × (Fin 5 → Fin 512 × Fin (2 ^ 17))) = 2 ^ 172
  rw [Fintype.card_prod, card_bitVec_any, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  norm_num

theorem card_goodDigest : Fintype.card GoodDigest = 2 ^ 87 * WCT_M ^ 5 := by
  change Fintype.card (BitVec 42 × (Fin 5 → Fin 512 × Fin WCT_M)) = 2 ^ 87 * WCT_M ^ 5
  rw [Fintype.card_prod, card_bitVec_any, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  rw [mul_pow]
  have h512 : (512 : Nat) ^ 5 = 2 ^ 45 := by norm_num
  rw [h512, ← mul_assoc, ← pow_add]

noncomputable def splitHMsg : BitVec 256 ≃ BitVec 14 × RawDigest × BitVec 70 :=
  Equiv.ofBijective
    (fun ans => (ans.extractLsb' 0 14, (ans.extractLsb' 14 42, extractRawCoord ans), extractHMsgRest ans))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
      fun a b hab => by
        have h1 : a.extractLsb' 0 14 = b.extractLsb' 0 14 := congrArg Prod.fst hab
        have h2 : (a.extractLsb' 14 42, extractRawCoord a) = (b.extractLsb' 14 42, extractRawCoord b) :=
          congrArg (fun x => x.2.1) hab
        have h3 : extractHMsgRest a = extractHMsgRest b := congrArg (fun x => x.2.2) hab
        rw [← splitHMsg_left_inv a, ← splitHMsg_left_inv b, h1, h2, h3],
      by
        rw [card_bitVec_any, Fintype.card_prod, Fintype.card_prod, card_bitVec_any,
            card_rawDigest, card_bitVec_any, ← pow_add, ← pow_add]⟩)

theorem splitHMsg_apply (ans : BitVec 256) :
    splitHMsg ans = (ans.extractLsb' 0 14, (ans.extractLsb' 14 42, extractRawCoord ans), extractHMsgRest ans) := rfl

theorem decodeHMsg_some_iff (ans : BitVec 256) (d : GoodDigest) :
    decodeHMsg ans = some d ↔ (splitHMsg ans).1 = 0 ∧ (splitHMsg ans).2.1 = embedGoodDigest d := by
  unfold decodeHMsg
  rw [splitHMsg_apply]
  dsimp only
  constructor
  · intro h
    split_ifs at h with hcond
    injection h with hd
    subst hd
    refine ⟨hcond.1, ?_⟩
    simp only [embedGoodDigest]
  · rintro ⟨hg, hraw⟩
    have hlt : ∀ j : Fin 5, (extractRawCoord ans j).2.val < WCT_M := by
      intro j
      have hj := congrFun (congrArg Prod.snd hraw) j
      have hval : (extractRawCoord ans j).2.val = (d.2 j).2.val := congrArg (fun p => p.2.val) hj
      rw [hval]
      exact (d.2 j).2.isLt
    rw [dif_pos ⟨hg, hlt⟩]
    congr 1
    apply Prod.ext
    · simpa [embedGoodDigest] using congrArg Prod.fst hraw
    · funext j
      have hj := congrFun (congrArg Prod.snd hraw) j
      exact Prod.ext (by simpa [embedGoodDigest] using congrArg Prod.fst hj)
        (Fin.ext (by simpa [embedGoodDigest] using congrArg (fun p => p.2.val) hj))

theorem decodeHMsg_splitHMsg_symm (d : GoodDigest) (rest : BitVec 70) :
    decodeHMsg (splitHMsg.symm (0, embedGoodDigest d, rest)) = some d := by
  rw [decodeHMsg_some_iff, splitHMsg.apply_symm_apply]
  exact ⟨rfl, rfl⟩

theorem card_decodeHMsg_some :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHMsg a).isSome)).card = 2 ^ 157 * WCT_M ^ 5 := by
  rw [← Fintype.card_subtype]
  let e : {a : BitVec 256 // (decodeHMsg a).isSome = true} ≃ GoodDigest × BitVec 70 := {
    toFun := fun a => (Option.get _ a.2, (splitHMsg a.1).2.2)
    invFun := fun y => ⟨splitHMsg.symm (0, embedGoodDigest y.1, y.2), by
      rw [decodeHMsg_splitHMsg_symm]; rfl⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      have hdec : decodeHMsg a = some (Option.get _ ha) := (Option.some_get ha).symm
      obtain ⟨hg, hraw⟩ := (decodeHMsg_some_iff a _).mp hdec
      have hpair : (0, embedGoodDigest (Option.get _ ha), (splitHMsg a).2.2) = splitHMsg a :=
        Prod.ext hg.symm (Prod.ext hraw.symm rfl)
      rw [hpair, splitHMsg.symm_apply_apply]
    right_inv := fun ⟨d, rest⟩ => by
      dsimp only
      apply Prod.ext
      · have hd := decodeHMsg_splitHMsg_symm d rest
        exact Option.some.inj ((Option.some_get _).trans hd)
      · rw [splitHMsg.apply_symm_apply]
  }
  rw [Fintype.card_congr e, Fintype.card_prod, card_goodDigest, card_bitVec_any]
  have h157 : 2 ^ 87 * WCT_M ^ 5 * 2 ^ 70 = 2 ^ 157 * WCT_M ^ 5 := by
    rw [mul_right_comm, ← pow_add]
  exact h157

/-! ### 3. WCT Child Unranking (`L_c = 5, w_c = 32, V_c = 35, M = 82076`) -/

abbrev WctDigits := Fin 5 → Fin 32

def wctSum (v : WctDigits) : Nat := ∑ i : Fin 5, (v i).val

def wctCntFast : Nat → List Nat
  | 0 => 1 :: List.replicate WCT_VC 0
  | m + 1 => convWin WCT_WC WCT_VC (wctCntFast m)

private theorem wctCntFast_eq_iter (m : Nat) :
    wctCntFast m = Nat.iterate (convWin WCT_WC WCT_VC) m (1 :: List.replicate WCT_VC 0) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [wctCntFast, ih, Function.iterate_succ_apply']

theorem wctCntFast_spec (m s : Nat) (hs : s ≤ WCT_VC) :
    (wctCntFast m).getD s 0 = dpBounded WCT_WC m s := by
  rw [wctCntFast_eq_iter]
  exact (convWin_iter_spec WCT_WC WCT_VC (by decide) m).2 s hs

theorem wctCntFast_length (m : Nat) : (wctCntFast m).length = WCT_VC + 1 := by
  rw [wctCntFast_eq_iter]
  exact (convWin_iter_spec WCT_WC WCT_VC (by decide) m).1

theorem wctCnt_5_35 : dpBounded WCT_WC 5 WCT_VC = 82076 := by
  rw [← wctCntFast_spec 5 WCT_VC le_rfl]; rfl

def wctUnrankStep (m_rem rem r d : Nat) : Nat → Nat × Nat
  | 0 => (d, r)
  | fuel + 1 =>
    let c := if d ≤ rem then dpBounded WCT_WC m_rem (rem - d) else 0
    if r < c then (d, r)
    else wctUnrankStep m_rem rem (r - c) (d + 1) fuel

private theorem wctUnrankStep_spec (m rem : Nat) :
    ∀ (fuel d r : Nat), d + fuel = WCT_WC →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then dpBounded WCT_WC m (rem - (d + k)) else 0) →
      let p := wctUnrankStep m rem r d fuel
      d ≤ p.1 ∧ p.1 < WCT_WC ∧ p.1 ≤ rem ∧ p.2 < dpBounded WCT_WC m (rem - p.1) ∧
        r = p.2 + ∑ k ∈ Finset.range (p.1 - d), dpBounded WCT_WC m (rem - (d + k)) := by
  intro fuel
  induction fuel with
  | zero => intro d r _ hr; simp at hr
  | succ fuel ih =>
    intro d r hdf hr
    rw [Finset.sum_range_succ'] at hr
    simp only [Nat.add_zero] at hr
    unfold wctUnrankStep
    by_cases hlt : r < (if d ≤ rem then dpBounded WCT_WC m (rem - d) else 0)
    · simp only [hlt, ↓reduceIte]
      have hdrem : d ≤ rem := by by_contra h; simp [h] at hlt
      simp only [hdrem, ↓reduceIte] at hlt
      exact ⟨le_rfl, by omega, hdrem, hlt, by simp⟩
    · simp only [hlt, ↓reduceIte]
      set c := if d ≤ rem then dpBounded WCT_WC m (rem - d) else 0
      have hrc : r - c < ∑ k ∈ Finset.range fuel,
          if d + 1 + k ≤ rem then dpBounded WCT_WC m (rem - (d + 1 + k)) else 0 := by
        have hsum : (∑ k ∈ Finset.range fuel, if d + (k + 1) ≤ rem then dpBounded WCT_WC m (rem - (d + (k + 1))) else 0) =
            ∑ k ∈ Finset.range fuel, if d + 1 + k ≤ rem then dpBounded WCT_WC m (rem - (d + 1 + k)) else 0 := by
          apply Finset.sum_congr rfl; intro k _; rw [show d + (k + 1) = d + 1 + k by omega]
        omega
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (d + 1) (r - c) (by omega) hrc
      refine ⟨by omega, h2, h3, h4, ?_⟩
      have hdrem : d ≤ rem := by omega
      have hc : c = dpBounded WCT_WC m (rem - d) := by simp [c, hdrem]
      have hsub : (wctUnrankStep m rem (r - c) (d + 1) fuel).1 - d =
          ((wctUnrankStep m rem (r - c) (d + 1) fuel).1 - (d + 1)) + 1 := by omega
      rw [hsub, Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hshift : (∑ k ∈ Finset.range ((wctUnrankStep m rem (r - c) (d + 1) fuel).1 - (d + 1)),
          dpBounded WCT_WC m (rem - (d + (k + 1)))) =
          ∑ k ∈ Finset.range ((wctUnrankStep m rem (r - c) (d + 1) fuel).1 - (d + 1)),
            dpBounded WCT_WC m (rem - (d + 1 + k)) := by
        apply Finset.sum_congr rfl; intro k _; rw [show d + (k + 1) = d + 1 + k by omega]
      rw [hshift]; omega

def wctUnrankRec : (m : Nat) → (rem r : Nat) → Fin m → Nat
  | 0, _, _, i => Fin.elim0 i
  | 1, rem, _, _ => rem
  | m + 2, rem, r, i =>
    let (d, r') := wctUnrankStep (m + 1) rem r 0 WCT_WC
    if h : i.val = 0 then d
    else wctUnrankRec (m + 1) (rem - d) r' ⟨i.val - 1, by omega⟩

def wctRankRec : (m : Nat) → (rem : Nat) → (Fin m → Nat) → Nat
  | 0, _, _ => 0
  | 1, _, _ => 0
  | m + 2, rem, v =>
    let d := v 0
    (∑ k ∈ Finset.range d, dpBounded WCT_WC (m + 1) (rem - k)) +
      wctRankRec (m + 1) (rem - d) (fun j => v j.succ)

private theorem wctUnrankRec_spec : ∀ (m rem r : Nat),
    r < dpBounded WCT_WC m rem →
    (∀ i : Fin m, wctUnrankRec m rem r i < WCT_WC) ∧
    (∑ i : Fin m, wctUnrankRec m rem r i) = rem ∧
    wctRankRec m rem (wctUnrankRec m rem r) = r := by
  intro m
  induction m with
  | zero =>
    intro rem r hr
    cases rem with
    | zero => simp [dpBounded] at hr; exact ⟨fun i => Fin.elim0 i, by simp, by simp [wctRankRec, hr]⟩
    | succ rem => simp [dpBounded] at hr
  | succ m ih =>
    cases m with
    | zero =>
      intro rem r hr
      have hdp : dpBounded WCT_WC 1 rem = if rem < WCT_WC then 1 else 0 := by
        simp only [dpBounded, convSpec]
        by_cases h : rem < WCT_WC
        · rw [Finset.sum_eq_single rem]
          · simp [h]
          · intro b hb hne; by_cases hle : b ≤ rem
            · simp [hle, show rem - b ≠ 0 by omega]
            · simp [hle]
          · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr h)
        · simp only [h, ↓reduceIte]
          apply Finset.sum_eq_zero; intro b hb
          have hbw : b < WCT_WC := Finset.mem_range.mp hb
          simp [show b ≤ rem by omega, show rem - b ≠ 0 by omega]
      rw [hdp] at hr
      have hlt : rem < WCT_WC := by by_contra hc; simp [hc] at hr
      simp only [hlt, ↓reduceIte] at hr
      have hr0 : r = 0 := by omega
      exact ⟨fun _ => hlt, by simp [wctUnrankRec], by simp [wctRankRec, hr0]⟩
    | succ m' =>
      intro rem r hr
      have hst := wctUnrankStep_spec (m' + 1) rem WCT_WC 0 r (by omega)
        (by simpa [dpBounded, convSpec] using hr)
      set p := wctUnrankStep (m' + 1) rem r 0 WCT_WC
      obtain ⟨_, hp1w, hp1rem, hp2, hreq⟩ := hst
      obtain ⟨ih_lt, ih_sum, ih_rank⟩ := ih (rem - p.1) p.2 hp2
      have h0 : wctUnrankRec (m' + 2) rem r 0 = p.1 := by simp [wctUnrankRec, p]
      have hsucc : ∀ j : Fin (m' + 1), wctUnrankRec (m' + 2) rem r j.succ =
          wctUnrankRec (m' + 1) (rem - p.1) p.2 j := by
        intro j; simp [wctUnrankRec, p]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => by rw [hsucc j]; exact ih_lt j) i
        rw [h0]; exact hp1w
      · rw [Fin.sum_univ_succ, h0]
        simp_rw [hsucc]
        rw [ih_sum]; omega
      · simp only [wctRankRec, h0]
        simp_rw [hsucc]
        rw [ih_rank]
        simp only [Nat.sub_zero, Nat.zero_add] at hreq
        omega

def wctUnrank (r : Fin WCT_M) : WctDigits :=
  fun i => ⟨wctUnrankRec 5 WCT_VC r.val i,
    (wctUnrankRec_spec 5 WCT_VC r.val (by rw [wctCnt_5_35]; exact r.isLt)).1 i⟩

theorem wctUnrank_sum (r : Fin WCT_M) : wctSum (wctUnrank r) = WCT_VC :=
  (wctUnrankRec_spec 5 WCT_VC r.val (by rw [wctCnt_5_35]; exact r.isLt)).2.1

theorem wctUnrank_inj : Function.Injective wctUnrank := by
  intro r1 r2 h
  apply Fin.ext
  have h1 := (wctUnrankRec_spec 5 WCT_VC r1.val (by rw [wctCnt_5_35]; exact r1.isLt)).2.2
  have h2 := (wctUnrankRec_spec 5 WCT_VC r2.val (by rw [wctCnt_5_35]; exact r2.isLt)).2.2
  have hfun : wctUnrankRec 5 WCT_VC r1.val = wctUnrankRec 5 WCT_VC r2.val := by
    funext i; exact congrArg Fin.val (congrFun h i)
  rw [← h1, ← h2, hfun]

end ShrincsGolfCandidate.Wct5.Codebook
