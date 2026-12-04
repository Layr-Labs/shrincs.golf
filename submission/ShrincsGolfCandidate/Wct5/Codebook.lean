import ShrincsGolfCandidate.Wct5.Params
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# het_3437 Codebooks: two-kind WOTS+C, mixed-height H_msg Digest, and WCT Child Unranking

Zero-`sorry`, zero-`native_decide` proofs for:
1. Shared 1D sliding-window convolution `convWin` and bounded-radix cardinality `card_fin_sum_eq`.
2. Per-layer two-word WOTS+C: layers `l < 2` use `(L, w, V) = (21, 56, 446)` (11 + 10 base-56
   digits), layers `l ≥ 2` use `(20, 72, 508)` (10 + 10 base-72).  One digit type
   `WotsDigits := Fin 21 → Fin 72`; `decodeWots l`, `encodeWots l`, incomparability, and exact
   cardinalities `N_HT l`.
3. `H_msg` digest bijection `splitHMsg : BitVec 256 ≃ BitVec 15 × RawDigest × BitVec 77` with
   mixed WCT heights `[10, 9, 9, 9, 9]` and exact acceptance cardinality `2^166 * 24144^5`.
4. WCT child unranking `wctUnrank : Fin 24144 → WctDigits` (`L_c = 4, w_c = 43, V_c = 51`).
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

/-! ### 1. Two-word WOTS+C, per layer kind

Layers `l < 2`: the low word `w0 = ans[0, 64)` carries 11 base-56 digits (`56^11 < 2^64`) and the
high word `w1 = ans[64, 128)` carries 10.  Layers `l ≥ 2`: Arthur's 10 + 10 base-72 digits
(`72^10 < 2^64`).  One digit type `WotsDigits := Fin 21 → Fin 72` serves both kinds; digit 20 is
always 0 on the `L = 20` layers. -/

abbrev WotsDigits := Fin 21 → Fin 72

def wotsSum (v : WotsDigits) : Nat := ∑ i : Fin 21, (v i).val

/-- Digits carried by the low word `w0`; the high word carries `wotsN1 l = 10`. -/
def wotsN0 (l : Nat) : Nat := if l < 2 then 11 else 10
def wotsN1 (_l : Nat) : Nat := 10

theorem htL_eq_n0_add_n1 (l : Nat) : htL l = wotsN0 l + wotsN1 l := by
  by_cases hl : l < 2 <;> simp [htL, wotsN0, wotsN1, hl]

theorem htL_le_21 (l : Nat) : htL l ≤ 21 := by
  by_cases hl : l < 2 <;> simp [htL, hl]
theorem htW_pos (l : Nat) : 0 < htW l := by
  by_cases hl : l < 2 <;> simp [htW, hl]
theorem htW_le_72 (l : Nat) : htW l ≤ 72 := by
  by_cases hl : l < 2 <;> simp [htW, hl]
theorem wots_cap0 (l : Nat) : htW l ^ wotsN0 l ≤ 2 ^ 64 := by
  by_cases hl : l < 2 <;> simp [htW, wotsN0, hl]
theorem wots_cap1 (l : Nat) : htW l ^ wotsN1 l ≤ 2 ^ 64 := by
  by_cases hl : l < 2 <;> simp [htW, wotsN1, hl]

/-- Valid layer-`l` codewords: digits `< htW l`, zero beyond `htL l`, digit sum `htV l`. -/
def wotsValid (l : Nat) (v : WotsDigits) : Prop :=
  (∀ i : Fin 21, (v i).val < htW l) ∧ (∀ i : Fin 21, htL l ≤ i.val → (v i).val = 0) ∧
    wotsSum v = htV l

instance (l : Nat) : DecidablePred (wotsValid l) := fun v => by
  unfold wotsValid; infer_instance

/-- Little-endian base-`b` value of the digits `f 0, …, f (n - 1)`. -/
def wordNat (b n : Nat) (f : Nat → Nat) : Nat := ∑ i ∈ Finset.range n, f i * b ^ i

theorem wordNat_lt (b n : Nat) (f : Nat → Nat) (hf : ∀ i < n, f i < b) :
    wordNat b n f < b ^ n := by
  unfold wordNat
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hk : f k + 1 ≤ b := hf k (Nat.lt_succ_self k)
    have ih' := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    calc
      (∑ i ∈ Finset.range k, f i * b ^ i) + f k * b ^ k
        < b ^ k + f k * b ^ k := Nat.add_lt_add_right ih' _
      _ = (f k + 1) * b ^ k := by ring
      _ ≤ b * b ^ k := Nat.mul_le_mul_right _ hk
      _ = b ^ k * b := Nat.mul_comm _ _

theorem wordNat_digit (b n : Nat) (hb : 0 < b) (f : Nat → Nat) (hf : ∀ i < n, f i < b)
    {j : Nat} (hj : j < n) : (wordNat b n f / b ^ j) % b = f j := by
  unfold wordNat
  have hsplit : (∑ i ∈ Finset.range n, f i * b ^ i) =
      (∑ i ∈ Finset.range j, f i * b ^ i) + f j * b ^ j +
      (∑ i ∈ Finset.range (n - (j + 1)), f (j + 1 + i) * b ^ (j + 1 + i)) := by
    have h1 : n = (j + 1) + (n - (j + 1)) := by omega
    conv_lhs => rw [h1, Finset.sum_range_add, Finset.sum_range_succ]
  rw [hsplit]
  have hlo : (∑ i ∈ Finset.range j, f i * b ^ i) < b ^ j :=
    wordNat_lt b j f (fun i hi => hf i (by omega))
  have hhi : ∃ q, (∑ i ∈ Finset.range (n - (j + 1)), f (j + 1 + i) * b ^ (j + 1 + i)) =
      q * b * b ^ j := by
    refine ⟨∑ i ∈ Finset.range (n - (j + 1)), f (j + 1 + i) * b ^ i, ?_⟩
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hexp : j + 1 + i = i + 1 + j := by omega
    rw [hexp, pow_add, pow_add, pow_one]; ring
  rcases hhi with ⟨q, hq⟩
  rw [hq]
  have hcomb : (∑ i ∈ Finset.range j, f i * b ^ i) + f j * b ^ j + q * b * b ^ j =
      (∑ i ∈ Finset.range j, f i * b ^ i) + (f j + q * b) * b ^ j := by ring
  rw [hcomb, Nat.add_mul_div_right _ _ (pow_pos hb j),
      Nat.div_eq_of_lt hlo, Nat.zero_add, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (hf j hj)

theorem wordNat_reconstruct (b n m : Nat) (_hb : 0 < b) (hm : m < b ^ n) :
    wordNat b n (fun i => (m / b ^ i) % b) = m := by
  unfold wordNat
  induction n generalizing m with
  | zero => simp at hm ⊢; omega
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, Nat.mul_one]
    have hdiv : m / b < b ^ k := by
      rw [pow_succ] at hm
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hm)
    have hshift : ∀ i ∈ Finset.range k,
        ((m / b ^ (i + 1)) % b) * b ^ (i + 1) =
        (((m / b) / b ^ i) % b) * b ^ i * b := by
      intro i _
      have h1 : b ^ (i + 1) = b * b ^ i := by rw [pow_succ]; ring
      rw [h1, ← Nat.div_div_eq_div_mul]
      ring
    rw [Finset.sum_congr rfl hshift, ← Finset.sum_mul, ih (m / b) hdiv]
    exact Nat.div_add_mod' m b

/-- Digit `i` of the layer-`l` decode of `ans` (0 at and beyond `htL l`). -/
def wotsDigitNat (l : Nat) (ans : BitVec 256) (i : Nat) : Nat :=
  if i < wotsN0 l then ((ans.extractLsb' 0 64).toNat / htW l ^ i) % htW l
  else if i < htL l then ((ans.extractLsb' 64 64).toNat / htW l ^ (i - wotsN0 l)) % htW l
  else 0

theorem wotsDigitNat_lt (l : Nat) (ans : BitVec 256) (i : Nat) : wotsDigitNat l ans i < htW l := by
  unfold wotsDigitNat
  split_ifs
  · exact Nat.mod_lt _ (htW_pos l)
  · exact Nat.mod_lt _ (htW_pos l)
  · exact htW_pos l

def extractWotsDigit (l : Nat) (ans : BitVec 256) (i : Fin 21) : Fin 72 :=
  ⟨wotsDigitNat l ans i.val, lt_of_lt_of_le (wotsDigitNat_lt l ans i.val) (htW_le_72 l)⟩

def decodeWots (l : Nat) (ans : BitVec 256) : Option WotsDigits :=
  if (ans.extractLsb' 0 64).toNat < htW l ^ wotsN0 l ∧
      (ans.extractLsb' 64 64).toNat < htW l ^ wotsN1 l then
    let v : WotsDigits := extractWotsDigit l ans
    if wotsSum v = htV l then some v else none
  else none

/-- Natural-number view of a digit vector (0 outside `Fin 21`). -/
def wotsNat (v : WotsDigits) (i : Nat) : Nat := if h : i < 21 then (v ⟨i, h⟩).val else 0

def encodeWotsLo (l : Nat) (v : WotsDigits) : BitVec 64 :=
  BitVec.ofNat 64 (wordNat (htW l) (wotsN0 l) (wotsNat v))

def encodeWotsHi (l : Nat) (v : WotsDigits) : BitVec 64 :=
  BitVec.ofNat 64 (wordNat (htW l) (wotsN1 l) (fun i => wotsNat v (wotsN0 l + i)))

def encodeWots (l : Nat) (v : WotsDigits) : BitVec 128 := encodeWotsHi l v ++ encodeWotsLo l v

private theorem bv128_eq_append {a : BitVec 128} {w0 w1 : BitVec 64}
    (h0 : a.extractLsb' 0 64 = w0) (h1 : a.extractLsb' 64 64 = w1) :
    a = w1 ++ w0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases hlt : i < 64
  · rw [← h0]; simp [hlt]
  · rw [← h1]; simp [hlt, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

private theorem lo64_of_lo128 (ans : BitVec 256) :
    (ans.extractLsb' 0 128).extractLsb' 0 64 = ans.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem hi64_of_lo128 (ans : BitVec 256) :
    (ans.extractLsb' 0 128).extractLsb' 64 64 = ans.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem encodeWots_extract_lo (l : Nat) (v : WotsDigits) :
    (encodeWots l v).extractLsb' 0 64 = encodeWotsLo l v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeWots, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
  simp [hi]

private theorem encodeWots_extract_hi (l : Nat) (v : WotsDigits) :
    (encodeWots l v).extractLsb' 64 64 = encodeWotsHi l v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeWots, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show ¬ (64 + i < 64) by omega, show 64 + i - 64 = i by omega]

private theorem n0_lt_21 (l : Nat) {i : Nat} (hi : i < wotsN0 l) : i < 21 := by
  have h := htL_le_21 l; rw [htL_eq_n0_add_n1] at h; omega

private theorem n0n1_lt_21 (l : Nat) {i : Nat} (hi : i < wotsN1 l) : wotsN0 l + i < 21 := by
  have h := htL_le_21 l; rw [htL_eq_n0_add_n1] at h; omega

theorem decodeWots_some_iff (l : Nat) (ans : BitVec 256) (v : WotsDigits) :
    decodeWots l ans = some v ↔ ans.extractLsb' 0 128 = encodeWots l v ∧ wotsValid l v := by
  have hb := htW_pos l
  have hL := htL_eq_n0_add_n1 l
  unfold decodeWots
  dsimp only
  constructor
  · intro h
    split_ifs at h with htop hsum
    injection h with hv
    subst hv
    refine ⟨?_, fun i => wotsDigitNat_lt l ans i.val, ?_, hsum⟩
    · apply bv128_eq_append
      · rw [lo64_of_lo128]; apply BitVec.eq_of_toNat_eq
        rw [encodeWotsLo, BitVec.toNat_ofNat]
        have hsum0 : wordNat (htW l) (wotsN0 l) (wotsNat (extractWotsDigit l ans)) =
            (ans.extractLsb' 0 64).toNat := by
          conv_rhs => rw [← wordNat_reconstruct (htW l) (wotsN0 l) _ hb htop.1]
          unfold wordNat
          apply Finset.sum_congr rfl; intro i hi
          have hi' : i < wotsN0 l := Finset.mem_range.mp hi
          simp [wotsNat, n0_lt_21 l hi', extractWotsDigit, wotsDigitNat, hi']
        rw [hsum0, Nat.mod_eq_of_lt (BitVec.isLt _)]
      · rw [hi64_of_lo128]; apply BitVec.eq_of_toNat_eq
        rw [encodeWotsHi, BitVec.toNat_ofNat]
        have hsum1 : wordNat (htW l) (wotsN1 l)
            (fun i => wotsNat (extractWotsDigit l ans) (wotsN0 l + i)) =
            (ans.extractLsb' 64 64).toNat := by
          conv_rhs => rw [← wordNat_reconstruct (htW l) (wotsN1 l) _ hb htop.2]
          unfold wordNat
          apply Finset.sum_congr rfl; intro i hi
          have hi' : i < wotsN1 l := Finset.mem_range.mp hi
          have hge : ¬ (wotsN0 l + i < wotsN0 l) := by omega
          have hlt : wotsN0 l + i < htL l := by omega
          simp [wotsNat, n0n1_lt_21 l hi', extractWotsDigit, wotsDigitNat, hge, hlt]
        rw [hsum1, Nat.mod_eq_of_lt (BitVec.isLt _)]
    · intro i hi
      show wotsDigitNat l ans i.val = 0
      unfold wotsDigitNat
      rw [if_neg (by omega), if_neg (by omega)]
  · rintro ⟨henc, hval⟩
    have hf0 : ∀ i < wotsN0 l, wotsNat v i < htW l := by
      intro i hi; simp only [wotsNat, n0_lt_21 l hi, dif_pos]; exact hval.1 _
    have hf1 : ∀ i < wotsN1 l, wotsNat v (wotsN0 l + i) < htW l := by
      intro i hi; simp only [wotsNat, n0n1_lt_21 l hi, dif_pos]; exact hval.1 _
    have hlt0 := wordNat_lt (htW l) (wotsN0 l) (wotsNat v) hf0
    have hlt1 := wordNat_lt (htW l) (wotsN1 l) _ hf1
    have hw0 : (ans.extractLsb' 0 64).toNat = wordNat (htW l) (wotsN0 l) (wotsNat v) := by
      rw [← lo64_of_lo128, henc, encodeWots_extract_lo, encodeWotsLo, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt_of_lt_of_le hlt0 (wots_cap0 l))]
    have hw1 : (ans.extractLsb' 64 64).toNat =
        wordNat (htW l) (wotsN1 l) (fun i => wotsNat v (wotsN0 l + i)) := by
      rw [← hi64_of_lo128, henc, encodeWots_extract_hi, encodeWotsHi, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt_of_lt_of_le hlt1 (wots_cap1 l))]
    have htop0 : (ans.extractLsb' 0 64).toNat < htW l ^ wotsN0 l := by rw [hw0]; exact hlt0
    have htop1 : (ans.extractLsb' 64 64).toNat < htW l ^ wotsN1 l := by rw [hw1]; exact hlt1
    have hex : extractWotsDigit l ans = v := by
      funext i
      apply Fin.ext
      show wotsDigitNat l ans i.val = (v i).val
      unfold wotsDigitNat
      split_ifs with h0 h1
      · rw [hw0, wordNat_digit _ _ hb _ hf0 h0]
        simp [wotsNat, i.isLt]
      · rw [hw1, wordNat_digit _ _ hb _ hf1 (by omega : i.val - wotsN0 l < wotsN1 l)]
        simp [wotsNat, show wotsN0 l + (i.val - wotsN0 l) = i.val by omega, i.isLt]
      · exact (hval.2.1 i (by omega)).symm
    rw [if_pos ⟨htop0, htop1⟩, hex, if_pos hval.2.2]

theorem decodeWots_encode (l : Nat) (hi128 : BitVec 128) {v : WotsDigits} (hv : wotsValid l v) :
    decodeWots l (hi128 ++ encodeWots l v) = some v :=
  (decodeWots_some_iff l _ v).mpr
    ⟨by apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]; simp [hi], hv⟩

theorem encodeWots_inj (l : Nat) {v1 v2 : WotsDigits} (h1 : wotsValid l v1) (h2 : wotsValid l v2)
    (h : encodeWots l v1 = encodeWots l v2) : v1 = v2 := by
  have e1 := decodeWots_encode l 0 h1
  rw [h, decodeWots_encode l 0 h2] at e1
  exact (Option.some.inj e1).symm

theorem decodeWots_valid {l : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeWots l ans = some v) : wotsValid l v :=
  ((decodeWots_some_iff l ans v).mp h).2

theorem wots_incomparable (l : Nat) {v1 v2 : WotsDigits} (h1 : wotsValid l v1)
    (h2 : wotsValid l v2) (hle : ∀ i : Fin 21, (v2 i).val ≤ (v1 i).val) : v1 = v2 := by
  have heq : ∑ i ∈ (Finset.univ : Finset (Fin 21)), (v2 i).val =
             ∑ i ∈ (Finset.univ : Finset (Fin 21)), (v1 i).val := h2.2.2.trans h1.2.2.symm
  have hpt := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp heq
  funext i
  exact Fin.ext (hpt i (Finset.mem_univ i)).symm

/-- Exact codeword counts: `(21, 56, 446)` on layers 0–1, `(20, 72, 508)` on layers 2–4. -/
def N_HT_B : Nat := 5822778653595420617011154045349960
def N_HT_A : Nat := 5715744281608538208833097637837400
def N_HT (l : Nat) : Nat := if l < 2 then N_HT_B else N_HT_A

def dpWotsFast (w V : Nat) : Nat → List Nat
  | 0 => 1 :: List.replicate V 0
  | k + 1 => convWin w V (dpWotsFast w V k)

private theorem dpWotsFast_eq_iter (w V k : Nat) :
    dpWotsFast w V k = Nat.iterate (convWin w V) k (1 :: List.replicate V 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dpWotsFast, ih, Function.iterate_succ_apply']

set_option maxRecDepth 20000 in
private theorem dpWotsFast_B : (dpWotsFast 56 446 21).getD 446 0 = N_HT_B := rfl

set_option maxRecDepth 20000 in
private theorem dpWotsFast_A : (dpWotsFast 72 508 20).getD 508 0 = N_HT_A := rfl

theorem dpBounded_B : dpBounded 56 21 446 = N_HT_B := by
  have h2 := (convWin_iter_spec 56 446 (by decide) 21).2 446 le_rfl
  rw [← dpWotsFast_eq_iter 56 446 21, dpWotsFast_B] at h2
  exact h2.symm

theorem dpBounded_A : dpBounded 72 20 508 = N_HT_A := by
  have h2 := (convWin_iter_spec 72 508 (by decide) 20).2 508 le_rfl
  rw [← dpWotsFast_eq_iter 72 508 20, dpWotsFast_A] at h2
  exact h2.symm

set_option maxRecDepth 2000 in
private theorem card_valid_B :
    (Finset.univ.filter (fun v : WotsDigits =>
      (∀ i : Fin 21, (v i).val < 56) ∧ (∀ i : Fin 21, 21 ≤ i.val → (v i).val = 0) ∧
        wotsSum v = 446)).card = N_HT_B := by
  rw [← dpBounded_B, ← card_fin_sum_eq 56 (by decide) 21 446]
  apply Finset.card_bij (fun (v : WotsDigits) _ => fun i : Fin 21 => (⟨(v i).val % 56,
      Nat.mod_lt _ (by decide)⟩ : Fin 56))
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [← hv.2.2]; unfold wotsSum
    apply Finset.sum_congr rfl; intro i _
    exact Nat.mod_eq_of_lt (hv.1 i)
  · intro v1 hv1 v2 hv2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    funext i
    have := congrArg Fin.val (congrFun heq i)
    simp only at this
    rw [Nat.mod_eq_of_lt (hv1.1 i), Nat.mod_eq_of_lt (hv2.1 i)] at this
    exact Fin.ext this
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨fun i => ⟨(u i).val, lt_trans (u i).isLt (by decide)⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i => (u i).isLt, fun i hi => absurd i.isLt (by omega), ?_⟩
      unfold wotsSum; exact hu
    · funext i; apply Fin.ext; simp [Nat.mod_eq_of_lt (u i).isLt]

set_option maxRecDepth 2000 in
private theorem card_valid_A :
    (Finset.univ.filter (fun v : WotsDigits =>
      (∀ i : Fin 21, (v i).val < 72) ∧ (∀ i : Fin 21, 20 ≤ i.val → (v i).val = 0) ∧
        wotsSum v = 508)).card = N_HT_A := by
  rw [← dpBounded_A, ← card_fin_sum_eq 72 (by decide) 20 508]
  apply Finset.card_bij (fun (v : WotsDigits) _ => fun i : Fin 20 => v i.castSucc)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [← hv.2.2]; unfold wotsSum
    conv_rhs => rw [Fin.sum_univ_castSucc]
    rw [hv.2.1 (Fin.last 20) (by simp), Nat.add_zero]
  · intro v1 hv1 v2 hv2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    funext i
    refine Fin.lastCases ?_ (fun j => congrFun heq j) i
    exact Fin.ext ((hv1.2.1 _ (by simp)).trans (hv2.2.1 _ (by simp)).symm)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    let v : WotsDigits := Fin.snoc (α := fun _ => Fin 72) u (0 : Fin 72)
    refine ⟨v, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i => (v i).isLt, fun i hi => ?_, ?_⟩
      · have hi20 : i = Fin.last 20 := Fin.ext (by have := i.isLt; simp; omega)
        subst hi20
        dsimp only [v]
        rw [Fin.snoc_last]; rfl
      · unfold wotsSum
        rw [Fin.sum_univ_castSucc]
        simp only [v, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_zero, Nat.add_zero]
        exact hu
    · funext j; simp only [v, Fin.snoc_castSucc]

theorem card_validWots (l : Nat) : (Finset.univ.filter (wotsValid l)).card = N_HT l := by
  unfold wotsValid N_HT htW htL htV
  by_cases hl : l < 2
  · simp only [hl, ↓reduceIte]; exact card_valid_B
  · simp only [hl, ↓reduceIte]; exact card_valid_A

theorem card_bitVec_any (n : Nat) [inst : Fintype (BitVec n)] :
    @Fintype.card (BitVec n) inst = 2 ^ n := by
  rw [Subsingleton.elim inst (@FinEnum.instFintype (BitVec n) (FinEnum.instBitVec n))]
  exact Fintype.card_bitVec n

theorem card_decodeWots_some (l : Nat) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeWots l a).isSome)).card =
      N_HT l * 2 ^ 128 := by
  rw [← Fintype.card_subtype]
  let e : {a : BitVec 256 // (decodeWots l a).isSome = true} ≃
      {v : WotsDigits // wotsValid l v} × BitVec 128 := {
    toFun := fun ⟨a, ha⟩ =>
      (⟨Option.get _ ha, ((decodeWots_some_iff l a _).mp (Option.some_get ha).symm).2⟩,
       a.extractLsb' 128 128)
    invFun := fun ⟨⟨v, hv⟩, hi128⟩ =>
      ⟨hi128 ++ encodeWots l v, by rw [decodeWots_encode l hi128 hv]; rfl⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      have h1 := (decodeWots_some_iff l a _).mp (Option.some_get ha).symm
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
      have hdec : decodeWots l (hi128 ++ encodeWots l v) = some v := decodeWots_encode l hi128 hv
      have hhi : (hi128 ++ encodeWots l v).extractLsb' 128 128 = hi128 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        simp [hi, show ¬ (128 + i < 128) by omega, show 128 + i - 128 = i by omega]
      apply Prod.ext
      · apply Subtype.ext; dsimp only; simp [hdec]
      · exact hhi
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_subtype, card_validWots,
    card_bitVec_any]

/-! ### 2. `H_msg` Digest with mixed WCT heights `[10, 9, 9, 9, 9]`

Bit layout of the 256-bit answer (LSB first):
* `[0, 15)` zero gate; `[15, 58)` 43-bit hypertree position; `[58, 64)` unused;
* slot `j` at `slotBase j = 64 + 32 j`: leaf index in `[base, base + wctH j)`, codeword rank in
  `[base + wctH j, base + wctH j + 15)` (accepted iff `< WCT_M`), rest of the slot unused;
* `[224, 256)` unused.  In total 179 bits are used and 77 are unused (`extractHMsgRest`). -/

/-- Leaf-index width of WCT tree `j`. -/
abbrev wctH (j : Fin 5) : Nat := wctHeight j.val

abbrev RawCoords := (j : Fin 5) → Fin (2 ^ wctH j) × Fin (2 ^ 15)
abbrev WctCoords := (j : Fin 5) → Fin (2 ^ wctH j) × Fin WCT_M
abbrev RawDigest  := BitVec 43 × RawCoords
abbrev GoodDigest := BitVec 43 × WctCoords

theorem wctM_lt_pow15 : WCT_M < 2 ^ 15 := by decide

def embedGoodDigest (d : GoodDigest) : RawDigest :=
  (d.1, fun j => ((d.2 j).1, ⟨(d.2 j).2.val, lt_trans (d.2 j).2.isLt wctM_lt_pow15⟩))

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

def slotBase (j : Fin 5) : Nat := 64 + 32 * j.val

/-- Extract raw `(idx_j, cw_j)` from slot `j`. -/
def extractRawCoord (ans : BitVec 256) (j : Fin 5) : Fin (2 ^ wctH j) × Fin (2 ^ 15) :=
  (⟨(ans.extractLsb' (slotBase j) (wctH j)).toNat, (ans.extractLsb' (slotBase j) (wctH j)).isLt⟩,
   ⟨(ans.extractLsb' (slotBase j + wctH j) 15).toNat,
    (ans.extractLsb' (slotBase j + wctH j) 15).isLt⟩)

def decodeHMsg (ans : BitVec 256) : Option GoodDigest :=
  if h : ans.extractLsb' 0 15 = 0 ∧ ∀ j : Fin 5, (extractRawCoord ans j).2.val < WCT_M then
    some (ans.extractLsb' 15 43,
      fun j => ((extractRawCoord ans j).1, ⟨(extractRawCoord ans j).2.val, h.2 j⟩))
  else none

/-- Unused 77 bits of `H_msg`: `[58,64)` (6), `[89,96)` (7), `[120,128)`, `[152,160)`,
`[184,192)` (8 each), `[216,256)` (40). -/
def extractHMsgRest (ans : BitVec 256) : BitVec 77 :=
  bitVecOfFn 77 fun i =>
    if i < 6 then ans.getLsbD (58 + i)
    else if i < 13 then ans.getLsbD (89 + (i - 6))
    else if i < 21 then ans.getLsbD (120 + (i - 13))
    else if i < 29 then ans.getLsbD (152 + (i - 21))
    else if i < 37 then ans.getLsbD (184 + (i - 29))
    else ans.getLsbD (216 + (i - 37))

def restSlotOff (j : Fin 5) (off : Nat) : Nat :=
  if j.val = 0 then 6 + (off - 25)
  else 13 + 8 * (j.val - 1) + (off - 24)

def assembleHMsgBit (gate : BitVec 15) (d : RawDigest) (rest : BitVec 77) (i : Nat) : Bool :=
  if i < 15 then gate.getLsbD i
  else if i < 58 then d.1.getLsbD (i - 15)
  else if i < 64 then rest.getLsbD (i - 58)
  else if h : i < 224 then
    let j : Fin 5 := ⟨(i - 64) / 32, by omega⟩
    let off := (i - 64) % 32
    if off < wctH j then (d.2 j).1.val.testBit off
    else if off < wctH j + 15 then (d.2 j).2.val.testBit (off - wctH j)
    else rest.getLsbD (restSlotOff j off)
  else rest.getLsbD (45 + (i - 224))

def assembleHMsg (gate : BitVec 15) (d : RawDigest) (rest : BitVec 77) : BitVec 256 :=
  bitVecOfFn 256 (assembleHMsgBit gate d rest)

private theorem testBit_extract (ans : BitVec 256) (base len k : Nat) (hk : k < len) :
    (ans.extractLsb' base len).toNat.testBit k = ans.getLsbD (base + k) := by
  show (ans.extractLsb' base len).getLsbD k = _
  rw [BitVec.getLsbD_extractLsb']; simp [hk]

private theorem rest_bit (ans : BitVec 256) (k : Nat) (hk : k < 77) :
    (extractHMsgRest ans).getLsbD k =
      if k < 6 then ans.getLsbD (58 + k)
      else if k < 13 then ans.getLsbD (89 + (k - 6))
      else if k < 21 then ans.getLsbD (120 + (k - 13))
      else if k < 29 then ans.getLsbD (152 + (k - 21))
      else if k < 37 then ans.getLsbD (184 + (k - 29))
      else ans.getLsbD (216 + (k - 37)) := by
  rw [extractHMsgRest, getLsbD_bitVecOfFn 77 _ k hk]

private theorem wctH0 : wctH 0 = 10 := rfl
private theorem wctH1 : wctH 1 = 9 := rfl
private theorem wctH2 : wctH 2 = 9 := rfl
private theorem wctH3 : wctH 3 = 9 := rfl
private theorem wctH4 : wctH 4 = 9 := rfl

theorem splitHMsg_left_inv (ans : BitVec 256) :
    assembleHMsg (ans.extractLsb' 0 15) (ans.extractLsb' 15 43, extractRawCoord ans)
      (extractHMsgRest ans) = ans := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [assembleHMsg, getLsbD_bitVecOfFn 256 _ i hi]
  unfold assembleHMsgBit
  by_cases h15 : i < 15
  · simp [h15]
  rw [if_neg h15]
  by_cases h58 : i < 58
  · simp [h58, show i - 15 < 43 by omega, show 15 + (i - 15) = i by omega]
  rw [if_neg h58]
  by_cases h64 : i < 64
  · rw [if_pos h64, rest_bit _ _ (by omega)]
    simp [show i - 58 < 6 by omega, show 58 + (i - 58) = i by omega]
  rw [if_neg h64]
  by_cases h224 : i < 224
  · rw [dif_pos h224]
    dsimp only
    set j : Fin 5 := ⟨(i - 64) / 32, by omega⟩
    set off : Nat := (i - 64) % 32
    have hdecomp : slotBase j + off = i := by
      simp only [slotBase, j, off]; omega
    by_cases hoff1 : off < wctH j
    · rw [if_pos hoff1]; dsimp only [extractRawCoord]
      rw [testBit_extract _ _ _ _ hoff1, hdecomp]
    · rw [if_neg hoff1]
      by_cases hoff2 : off < wctH j + 15
      · rw [if_pos hoff2]; dsimp only [extractRawCoord]
        rw [testBit_extract _ _ _ _ (by omega)]
        congr 1; omega
      · rw [if_neg hoff2]
        have hofflt : off < 32 := Nat.mod_lt _ (by decide)
        clear_value j
        fin_cases j
        · dsimp only at hoff2 hdecomp ⊢
          simp only [wctH, wctHeight, restSlotOff, slotBase, ↓reduceIte] at hoff2 hdecomp ⊢
          rw [rest_bit _ _ (by omega)]
          simp only [show ¬ (6 + (off - 25) < 6) by omega, show 6 + (off - 25) < 13 by omega, ↓reduceIte]
          congr 1; omega
        · dsimp only at hoff2 hdecomp ⊢
          simp only [wctH, wctHeight, restSlotOff, slotBase, Nat.one_ne_zero, ↓reduceIte] at hoff2 hdecomp ⊢
          rw [rest_bit _ _ (by omega)]
          simp only [show ¬ (13 + 8 * (1 - 1) + (off - 24) < 6) by omega,
            show ¬ (13 + 8 * (1 - 1) + (off - 24) < 13) by omega,
            show 13 + 8 * (1 - 1) + (off - 24) < 21 by omega, ↓reduceIte]
          congr 1; omega
        · dsimp only at hoff2 hdecomp ⊢
          simp only [wctH, wctHeight, restSlotOff, slotBase, OfNat.ofNat_ne_zero, ↓reduceIte] at hoff2 hdecomp ⊢
          rw [rest_bit _ _ (by omega)]
          simp only [show ¬ (13 + 8 * (2 - 1) + (off - 24) < 6) by omega,
            show ¬ (13 + 8 * (2 - 1) + (off - 24) < 13) by omega,
            show ¬ (13 + 8 * (2 - 1) + (off - 24) < 21) by omega,
            show 13 + 8 * (2 - 1) + (off - 24) < 29 by omega, ↓reduceIte]
          congr 1; omega
        · dsimp only at hoff2 hdecomp ⊢
          simp only [wctH, wctHeight, restSlotOff, slotBase, OfNat.ofNat_ne_zero, ↓reduceIte] at hoff2 hdecomp ⊢
          rw [rest_bit _ _ (by omega)]
          simp only [show ¬ (13 + 8 * (3 - 1) + (off - 24) < 6) by omega,
            show ¬ (13 + 8 * (3 - 1) + (off - 24) < 13) by omega,
            show ¬ (13 + 8 * (3 - 1) + (off - 24) < 21) by omega,
            show ¬ (13 + 8 * (3 - 1) + (off - 24) < 29) by omega,
            show 13 + 8 * (3 - 1) + (off - 24) < 37 by omega, ↓reduceIte]
          congr 1; omega
        · dsimp only at hoff2 hdecomp ⊢
          simp only [wctH, wctHeight, restSlotOff, slotBase, OfNat.ofNat_ne_zero, ↓reduceIte] at hoff2 hdecomp ⊢
          rw [rest_bit _ _ (by omega)]
          simp only [show ¬ (13 + 8 * (4 - 1) + (off - 24) < 6) by omega,
            show ¬ (13 + 8 * (4 - 1) + (off - 24) < 13) by omega,
            show ¬ (13 + 8 * (4 - 1) + (off - 24) < 21) by omega,
            show ¬ (13 + 8 * (4 - 1) + (off - 24) < 29) by omega,
            show ¬ (13 + 8 * (4 - 1) + (off - 24) < 37) by omega, ↓reduceIte]
          exact congrArg ans.getLsbD (by omega)
  · rw [dif_neg h224, rest_bit _ _ (by omega)]
    simp only [show ¬ (45 + (i - 224) < 6) by omega, show ¬ (45 + (i - 224) < 13) by omega,
      show ¬ (45 + (i - 224) < 21) by omega, show ¬ (45 + (i - 224) < 29) by omega,
      show ¬ (45 + (i - 224) < 37) by omega, ↓reduceIte]
    rw [show 216 + (45 + (i - 224) - 37) = i by omega]

theorem card_rawCoords [inst : Fintype RawCoords] : @Fintype.card RawCoords inst = 2 ^ 121 := by
  let instPi : Fintype RawCoords :=
    @Pi.instFintype (Fin 5) (fun j => Fin (2 ^ wctH j) × Fin (2 ^ 15))
      inferInstance (Fin.fintype 5) (fun _ => @instFintypeProd _ _ (Fin.fintype _) (Fin.fintype _))
  have heq : @Fintype.card RawCoords inst = @Fintype.card RawCoords instPi :=
    congrArg (@Fintype.card RawCoords) (Subsingleton.elim inst instPi)
  have hpi : @Fintype.card RawCoords instPi =
      ∏ j : Fin 5, @Fintype.card (Fin (2 ^ wctH j) × Fin (2 ^ 15)) (@instFintypeProd _ _ (Fin.fintype _) (Fin.fintype _)) :=
    Fintype.card_pi
  have hf : ∀ j : Fin 5,
      @Fintype.card (Fin (2 ^ wctH j) × Fin (2 ^ 15)) (@instFintypeProd _ _ (Fin.fintype _) (Fin.fintype _)) =
      2 ^ wctH j * 2 ^ 15 := fun j => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [heq, hpi]
  simp_rw [hf]
  rw [Fin.prod_univ_five, wctH0, wctH1, wctH2, wctH3, wctH4]
  norm_num

theorem card_wctCoords [inst : Fintype WctCoords] : @Fintype.card WctCoords inst = 2 ^ 46 * WCT_M ^ 5 := by
  let instPi : Fintype WctCoords :=
    @Pi.instFintype (Fin 5) (fun j => Fin (2 ^ wctH j) × Fin WCT_M)
      inferInstance (Fin.fintype 5) (fun _ => @instFintypeProd _ _ (Fin.fintype _) (Fin.fintype _))
  have heq : @Fintype.card WctCoords inst = @Fintype.card WctCoords instPi :=
    congrArg (@Fintype.card WctCoords) (Subsingleton.elim inst instPi)
  have hpi : @Fintype.card WctCoords instPi =
      ∏ j : Fin 5, @Fintype.card (Fin (2 ^ wctH j) × Fin WCT_M) (@instFintypeProd _ _ (Fin.fintype _) (Fin.fintype _)) :=
    Fintype.card_pi
  have hf : ∀ j : Fin 5,
      @Fintype.card (Fin (2 ^ wctH j) × Fin WCT_M) (@instFintypeProd _ _ (Fin.fintype _) (Fin.fintype _)) =
      2 ^ wctH j * WCT_M := fun j => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [heq, hpi]
  simp_rw [hf]
  rw [Fin.prod_univ_five, wctH0, wctH1, wctH2, wctH3, wctH4]
  ring

theorem card_rawDigest [inst : Fintype RawDigest] : @Fintype.card RawDigest inst = 2 ^ 164 := by
  let i1 : Fintype (BitVec 43) := inferInstance
  let i2 : Fintype RawCoords := inferInstance
  let instP : Fintype RawDigest := @instFintypeProd _ _ i1 i2
  have heq : @Fintype.card RawDigest inst = @Fintype.card RawDigest instP :=
    congrArg (@Fintype.card RawDigest) (Subsingleton.elim inst instP)
  have hp : @Fintype.card RawDigest instP = @Fintype.card (BitVec 43) i1 * @Fintype.card RawCoords i2 :=
    @Fintype.card_prod _ _ i1 i2
  rw [heq, hp, card_bitVec_any, card_rawCoords, ← pow_add]

theorem card_goodDigest [inst : Fintype GoodDigest] : @Fintype.card GoodDigest inst = 2 ^ 89 * WCT_M ^ 5 := by
  let i1 : Fintype (BitVec 43) := inferInstance
  let i2 : Fintype WctCoords := inferInstance
  let instP : Fintype GoodDigest := @instFintypeProd _ _ i1 i2
  have heq : @Fintype.card GoodDigest inst = @Fintype.card GoodDigest instP :=
    congrArg (@Fintype.card GoodDigest) (Subsingleton.elim inst instP)
  have hp : @Fintype.card GoodDigest instP = @Fintype.card (BitVec 43) i1 * @Fintype.card WctCoords i2 :=
    @Fintype.card_prod _ _ i1 i2
  rw [heq, hp, card_bitVec_any, card_wctCoords, ← mul_assoc, ← pow_add]

noncomputable def splitHMsg : BitVec 256 ≃ BitVec 15 × RawDigest × BitVec 77 :=
  Equiv.ofBijective
    (fun ans => (ans.extractLsb' 0 15, (ans.extractLsb' 15 43, extractRawCoord ans), extractHMsgRest ans))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
      fun a b hab => by
        have h1 : a.extractLsb' 0 15 = b.extractLsb' 0 15 := congrArg Prod.fst hab
        have h2 : (a.extractLsb' 15 43, extractRawCoord a) = (b.extractLsb' 15 43, extractRawCoord b) :=
          congrArg (fun x => x.2.1) hab
        have h3 : extractHMsgRest a = extractHMsgRest b := congrArg (fun x => x.2.2) hab
        rw [← splitHMsg_left_inv a, ← splitHMsg_left_inv b, h1, h2, h3],
      by
        let i1 : Fintype (BitVec 15) := inferInstance
        let i2 : Fintype RawDigest := inferInstance
        let i3 : Fintype (BitVec 77) := inferInstance
        let i23 : Fintype (RawDigest × BitVec 77) := @instFintypeProd _ _ i2 i3
        let i123 : Fintype (BitVec 15 × RawDigest × BitVec 77) := @instFintypeProd _ _ i1 i23
        have heq : Fintype.card (BitVec 15 × RawDigest × BitVec 77) =
            @Fintype.card (BitVec 15 × RawDigest × BitVec 77) i123 :=
          congrArg (@Fintype.card _) (Subsingleton.elim _ i123)
        have hp1 : @Fintype.card (BitVec 15 × RawDigest × BitVec 77) i123 =
            @Fintype.card (BitVec 15) i1 * @Fintype.card (RawDigest × BitVec 77) i23 :=
          @Fintype.card_prod _ _ i1 i23
        have hp2 : @Fintype.card (RawDigest × BitVec 77) i23 =
            @Fintype.card RawDigest i2 * @Fintype.card (BitVec 77) i3 :=
          @Fintype.card_prod _ _ i2 i3
        rw [card_bitVec_any, heq, hp1, hp2, card_bitVec_any, card_rawDigest, card_bitVec_any, ← pow_add, ← pow_add]⟩)

theorem splitHMsg_apply (ans : BitVec 256) :
    splitHMsg ans = (ans.extractLsb' 0 15, (ans.extractLsb' 15 43, extractRawCoord ans), extractHMsgRest ans) := rfl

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

theorem decodeHMsg_splitHMsg_symm (d : GoodDigest) (rest : BitVec 77) :
    decodeHMsg (splitHMsg.symm (0, embedGoodDigest d, rest)) = some d := by
  rw [decodeHMsg_some_iff, splitHMsg.apply_symm_apply]
  exact ⟨rfl, rfl⟩

theorem card_decodeHMsg_some :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHMsg a).isSome)).card = 2 ^ 166 * WCT_M ^ 5 := by
  rw [← Fintype.card_subtype]
  let e : {a : BitVec 256 // (decodeHMsg a).isSome = true} ≃ GoodDigest × BitVec 77 := {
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
  let i1 : Fintype GoodDigest := inferInstance
  let i2 : Fintype (BitVec 77) := inferInstance
  let instP : Fintype (GoodDigest × BitVec 77) := @instFintypeProd _ _ i1 i2
  have hprod : @Fintype.card (GoodDigest × BitVec 77) instP =
      @Fintype.card GoodDigest i1 * @Fintype.card (BitVec 77) i2 :=
    @Fintype.card_prod _ _ i1 i2
  rw [@Fintype.card_congr _ _ _ instP e, hprod, card_goodDigest, card_bitVec_any]
  have h166 : 2 ^ 89 * WCT_M ^ 5 * 2 ^ 77 = 2 ^ 166 * WCT_M ^ 5 := by
    rw [mul_right_comm, ← pow_add]
  exact h166

/-! ### 3. WCT Child Unranking (`L_c = 4, w_c = 43, V_c = 51, M = 24144`) -/

abbrev WctDigits := Fin 4 → Fin 43

def wctSum (v : WctDigits) : Nat := ∑ i : Fin 4, (v i).val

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

theorem wctCnt_4_51 : dpBounded WCT_WC 4 WCT_VC = 24144 := by
  rw [← wctCntFast_spec 4 WCT_VC le_rfl]; rfl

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
  fun i => ⟨wctUnrankRec 4 WCT_VC r.val i,
    (wctUnrankRec_spec 4 WCT_VC r.val (by rw [wctCnt_4_51]; exact r.isLt)).1 i⟩

theorem wctUnrank_sum (r : Fin WCT_M) : wctSum (wctUnrank r) = WCT_VC :=
  (wctUnrankRec_spec 4 WCT_VC r.val (by rw [wctCnt_4_51]; exact r.isLt)).2.1

theorem wctUnrank_inj : Function.Injective wctUnrank := by
  intro r1 r2 h
  apply Fin.ext
  have h1 := (wctUnrankRec_spec 4 WCT_VC r1.val (by rw [wctCnt_4_51]; exact r1.isLt)).2.2
  have h2 := (wctUnrankRec_spec 4 WCT_VC r2.val (by rw [wctCnt_4_51]; exact r2.isLt)).2.2
  have hfun : wctUnrankRec 4 WCT_VC r1.val = wctUnrankRec 4 WCT_VC r2.val := by
    funext i; exact congrArg Fin.val (congrFun h i)
  rw [← h1, ← h2, hfun]

end ShrincsGolfCandidate.Wct5.Codebook
