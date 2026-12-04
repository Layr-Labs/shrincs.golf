import ShrincsGolfCandidate.Wct5.Params
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# WCT5-H43 (`M2-3424`) Codebooks: Mode-2 WOTS+C, 2-Shape H_msg Digest, and WCT Unranking

Fast, zero-`sorry`, zero-`native_decide` proofs for:
1. Shared 1D sliding-window convolution `convWin` and bounded-radix cardinality `card_fin_sum_eq`.
2. Mode-2 WOTS+C (`L = 20, w = 72`, `htV = [496, 496, 496, 497, 495]`, `wotsOddCount ≤ 12`):
   `decodeWots`, `encodeWotsQ`, exact per-codeword fiber `3 * (2^127 - 1)`, incomparability,
   parity bound `wotsOddCount ≤ htHiCap l`, and exact cardinalities `N_HT_496`, `N_HT_497`,
   `N_HT_495` proved via the 1D `dpBounded 36 20` identity (0.3s kernel check).
3. `H_msg` digest bijection `splitHMsg : BitVec 256 ≃ BitVec 19 × RawDigest × BitVec 70`
   with 2-shape coordinates and exact acceptance cardinality `39 * 2^158 * M_A^2 * M_B^3`.
4. 2-Shape WCT child unranking:
   - Shape A (`4, 32, 43, M_A = 13,724`): `wctUnrankA`, `wctUnrankA_sum`, `wctUnrankA_inj`, `wctUnrankA_odd_le` (`≤ 3`)
   - Shape B (`5, 24, 35, M_B = 75,426`): `wctUnrankB`, `wctUnrankB_sum`, `wctUnrankB_inj`, `wctUnrankB_odd_le` (`≤ 4`)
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

theorem card_bitVec_any (n : Nat) [inst : Fintype (BitVec n)] :
    @Fintype.card (BitVec n) inst = 2 ^ n := by
  rw [Subsingleton.elim inst (@FinEnum.instFintype (BitVec n) (FinEnum.instBitVec n))]
  exact Fintype.card_bitVec n

private theorem card_filter_add_not {α : Type} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

/-! ### 1. Mode-2 WOTS+C (`L = 20, w = 72`, `htV l`, `wotsOddCount ≤ 12`) -/

abbrev WotsDigits := Fin 20 → Fin 72

def WOTS_WORD_CAP : Nat := 72 ^ 10

def wotsSum (v : WotsDigits) : Nat := ∑ i : Fin 20, (v i).val

/-- Number of chains starting at an odd step `u_i = 71 - v_i` (equivalently `v_i` even). -/
def wotsOddCount (v : WotsDigits) : Nat :=
  (Finset.univ.filter fun i : Fin 20 => (v i).val % 2 = 0).card

def extractWotsDigit (ans : BitVec 256) (i : Fin 20) : Fin 72 :=
  if h : i.val < 10 then
    ⟨((ans.extractLsb' 0 64).toNat / 72 ^ i.val) % 72, Nat.mod_lt _ (by decide)⟩
  else
    ⟨((ans.extractLsb' 64 64).toNat / 72 ^ (i.val - 10)) % 72, Nat.mod_lt _ (by decide)⟩

/-- Mode-2 WOTS+C decoder: accepts iff `w0 < 3 * 72^10`, `w1 < 72^10`, `w2[0] = 0`,
    `w2 ||| w3 ≠ 0`, `wotsSum v = htV l`, and `wotsOddCount v ≤ 12`. -/
def decodeWots (l : Nat) (ans : BitVec 256) : Option WotsDigits :=
  let w0 := ans.extractLsb' 0 64
  let w1 := ans.extractLsb' 64 64
  let w2 := ans.extractLsb' 128 64
  let w3 := ans.extractLsb' 192 64
  if w0.toNat < 3 * 72 ^ 10 ∧ w1.toNat < 72 ^ 10 ∧ w2.getLsbD 0 = false ∧ (w2 ||| w3) ≠ 0 then
    let v : WotsDigits := extractWotsDigit ans
    if wotsSum v = htV l ∧ wotsOddCount v ≤ WOTS_MAX_OC then some v else none
  else none

def encodeWotsWord (v : Fin 10 → Fin 72) : BitVec 64 :=
  BitVec.ofNat 64 (∑ i : Fin 10, (v i).val * 72 ^ i.val)

def encodeWotsQ (q : Fin 3) (v : WotsDigits) : BitVec 128 :=
  encodeWotsWord (fun i => v ⟨10 + i.val, by omega⟩) ++
    BitVec.ofNat 64 (q.val * 72 ^ 10 + (encodeWotsWord (fun i => v ⟨i.val, by omega⟩)).toNat)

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
      (∑ i ∈ Finset.range j, f i * 72 ^ i) + (f j + q * 72) * 2 ^ 0 * 72 ^ j := by ring
  have hcomb' : (∑ i ∈ Finset.range j, f i * 72 ^ i) + f j * 72 ^ j + q * 72 * 72 ^ j =
      (∑ i ∈ Finset.range j, f i * 72 ^ i) + (f j + q * 72) * 72 ^ j := by ring
  rw [hcomb', Nat.add_mul_div_right _ _ (by positivity : 0 < 72 ^ j),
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

private theorem base72_digit_add_mul (q r i : Nat) (hi : i < 10) :
    ((q * 72 ^ 10 + r) / 72 ^ i) % 72 = (r / 72 ^ i) % 72 := by
  have hexp : 72 ^ 10 = (72 * 72 ^ (9 - i)) * 72 ^ i := by
    rw [← pow_succ', ← pow_add]
    congr 1; omega
  have hre : q * 72 ^ 10 + r = r + (q * 72 * 72 ^ (9 - i)) * 72 ^ i := by
    rw [hexp]; ring
  rw [hre, Nat.add_mul_div_right _ _ (by positivity : 0 < 72 ^ i)]
  have hre2 : r / 72 ^ i + q * 72 * 72 ^ (9 - i) = r / 72 ^ i + (q * 72 ^ (9 - i)) * 72 := by ring
  rw [hre2, Nat.add_mul_mod_self_right]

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

private theorem extract0_encodeWotsQ (q : Fin 3) (v : WotsDigits) :
    (encodeWotsQ q v).extractLsb' 0 64 =
      BitVec.ofNat 64 (q.val * 72 ^ 10 + (encodeWotsWord (fun i => v ⟨i.val, by omega⟩)).toNat) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeWotsQ, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
  simp [hi]

private theorem extract64_encodeWotsQ (q : Fin 3) (v : WotsDigits) :
    (encodeWotsQ q v).extractLsb' 64 64 = encodeWotsWord (fun i => v ⟨10 + i.val, by omega⟩) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encodeWotsQ, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi, show ¬ (64 + i < 64) by omega, show 64 + i - 64 = i by omega]

theorem encodeWotsWord_digit (v : Fin 10 → Fin 72) (j : Fin 10) :
    ((encodeWotsWord v).toNat / 72 ^ j.val) % 72 = (v j).val := by
  simp only [encodeWotsWord, BitVec.toNat_ofNat, sum_fin10_eq_range]
  have hlt := sum_base72_lt 10 (fun k => if hk : k < 10 then (v ⟨k, hk⟩).val else 0)
    (fun k hk => by simp [hk])
  rw [Nat.mod_eq_of_lt (lt_trans hlt (by norm_num))]
  rw [sum_base72_digit 10 _ (fun k hk => by simp [hk]) j.isLt]
  simp [j.isLt]

theorem encodeWotsQ_w0_toNat (q : Fin 3) (v : WotsDigits) :
    ((encodeWotsQ q v).extractLsb' 0 64).toNat =
      q.val * 72 ^ 10 + (encodeWotsWord (fun i => v ⟨i.val, by omega⟩)).toNat := by
  rw [extract0_encodeWotsQ, BitVec.toNat_ofNat]
  have hq : q.val ≤ 2 := Nat.le_pred_of_lt q.isLt
  have hv := encodeWotsWord_toNat_lt (fun i : Fin 10 => v ⟨i.val, by omega⟩)
  have hlt : q.val * 72 ^ 10 + (encodeWotsWord (fun i => v ⟨i.val, by omega⟩)).toNat < 2 ^ 64 := by
    have : q.val * 72 ^ 10 + (encodeWotsWord (fun i => v ⟨i.val, by omega⟩)).toNat < 3 * 72 ^ 10 := by
      have : q.val * 72 ^ 10 ≤ 2 * 72 ^ 10 := Nat.mul_le_mul_right _ hq
      omega
    exact lt_trans this (by norm_num)
  exact Nat.mod_eq_of_lt hlt

theorem encodeWotsQ_digit (q : Fin 3) (v : WotsDigits) (hi128 : BitVec 128) (i : Fin 20) :
    extractWotsDigit (hi128 ++ encodeWotsQ q v) i = v i := by
  have hext0 : (hi128 ++ encodeWotsQ q v).extractLsb' 0 64 = (encodeWotsQ q v).extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
    simp [hj, show j < 128 by omega]
  have hext1 : (hi128 ++ encodeWotsQ q v).extractLsb' 64 64 =
      encodeWotsWord (fun k => v ⟨10 + k.val, by omega⟩) := by
    rw [← extract64_encodeWotsQ q v]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hj, show 64 + j < 128 by omega]
  apply Fin.ext
  unfold extractWotsDigit
  split_ifs with hi
  · dsimp only
    rw [hext0, encodeWotsQ_w0_toNat, base72_digit_add_mul _ _ _ hi]
    exact encodeWotsWord_digit _ ⟨i.val, hi⟩
  · dsimp only
    rw [hext1, encodeWotsWord_digit _ ⟨i.val - 10, by omega⟩]
    simp [show 10 + (i.val - 10) = i.val by omega]

theorem encodeWotsQ_inj : Function.Injective (fun p : Fin 3 × WotsDigits => encodeWotsQ p.1 p.2) := by
  rintro ⟨q1, v1⟩ ⟨q2, v2⟩ h
  dsimp only at h
  have hv : v1 = v2 := by
    funext i
    rw [← encodeWotsQ_digit q1 v1 (0 : BitVec 128) i,
        ← encodeWotsQ_digit q2 v2 (0 : BitVec 128) i, h]
  subst hv
  have hw0 := congrArg (fun x : BitVec 128 => (x.extractLsb' 0 64).toNat) h
  rw [encodeWotsQ_w0_toNat, encodeWotsQ_w0_toNat] at hw0
  have hq : q1 = q2 := Fin.ext (by omega)
  exact Prod.ext hq rfl

private theorem hi128_nonzero_iff (ans : BitVec 256) :
    ans.extractLsb' 128 128 ≠ 0 ↔ (ans.extractLsb' 128 64 ||| ans.extractLsb' 192 64) ≠ 0 := by
  rw [ne_eq, ne_eq, not_iff_not]
  constructor
  · intro hzero
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hlo := congrArg (fun v : BitVec 128 => v.getLsbD i) hzero
    have hhi := congrArg (fun v : BitVec 128 => v.getLsbD (64 + i)) hzero
    simp only [BitVec.getLsbD_extractLsb', show i < 128 by omega, show 64 + i < 128 by omega,
      decide_true, Bool.true_and] at hlo hhi
    have hsub : 128 + (64 + i) = 192 + i := by omega
    rw [hsub] at hhi
    simp [hi, hlo, hhi]
  · intro hor
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h64 : i < 64
    · have := congrArg (fun v : BitVec 64 => v.getLsbD i) hor
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', h64, decide_true, Bool.true_and] at this
      have h0 : (0 : BitVec 64).getLsbD i = false := by simp
      rw [h0, Bool.or_eq_false_iff] at this
      simp [hi, this.1]
    · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 64)) hor
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_extractLsb', show i - 64 < 64 by omega,
        decide_true, Bool.true_and] at this
      have h0 : (0 : BitVec 64).getLsbD (i - 64) = false := by simp
      rw [h0, Bool.or_eq_false_iff] at this
      have hsub : 192 + (i - 64) = 128 + i := by omega
      rw [hsub] at this
      simp [hi, this.2]

private theorem hi128_lsb_eq (ans : BitVec 256) :
    (ans.extractLsb' 128 128).getLsbD 0 = (ans.extractLsb' 128 64).getLsbD 0 := by
  simp

theorem decodeWots_some_iff (l : Nat) (ans : BitVec 256) (v : WotsDigits) :
    decodeWots l ans = some v ↔
      (∃ q : Fin 3, ans.extractLsb' 0 128 = encodeWotsQ q v) ∧
      (ans.extractLsb' 128 128).getLsbD 0 = false ∧
      ans.extractLsb' 128 128 ≠ 0 ∧
      wotsSum v = htV l ∧
      wotsOddCount v ≤ WOTS_MAX_OC := by
  unfold decodeWots
  dsimp only
  constructor
  · intro h
    split_ifs at h with htop hvalid
    injection h with hv
    subst hv
    rcases htop with ⟨hw0lt, hw1lt, hlsb, hnz⟩
    refine ⟨?_, ?_, (hi128_nonzero_iff ans).mpr hnz, hvalid.1, hvalid.2⟩
    · let qVal := (ans.extractLsb' 0 64).toNat / 72 ^ 10
      have hqLt : qVal < 3 := Nat.div_lt_of_lt_mul (by linarith)
      refine ⟨⟨qVal, hqLt⟩, ?_⟩
      have hremLt : (ans.extractLsb' 0 64).toNat % 72 ^ 10 < 72 ^ 10 := Nat.mod_lt _ (by positivity)
      have h0 : (ans.extractLsb' 0 128).extractLsb' 0 64 =
          BitVec.ofNat 64 (qVal * 72 ^ 10 + (encodeWotsWord (fun i => extractWotsDigit ans ⟨i.val, by omega⟩)).toNat) := by
        have hsame : (ans.extractLsb' 0 128).extractLsb' 0 64 = ans.extractLsb' 0 64 := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
        rw [hsame]; apply BitVec.eq_of_toNat_eq
        simp only [encodeWotsWord, BitVec.toNat_ofNat]
        have hsum0 : (∑ i : Fin 10, (extractWotsDigit ans ⟨i.val, by omega⟩).val * 72 ^ i.val) =
            (ans.extractLsb' 0 64).toNat % 72 ^ 10 := by
          rw [← base72_reconstruct _ hremLt, sum_fin10_eq_range]
          apply Finset.sum_congr rfl; intro i hi
          have hi' : i < 10 := Finset.mem_range.mp hi
          simp only [hi', ↓reduceDIte, extractWotsDigit]
          have hdecomp : (ans.extractLsb' 0 64).toNat =
              qVal * 72 ^ 10 + (ans.extractLsb' 0 64).toNat % 72 ^ 10 := by
            dsimp only [qVal]; omega
          conv_lhs => rw [hdecomp, base72_digit_add_mul _ _ _ hi']
        rw [hsum0, Nat.mod_eq_of_lt (lt_trans hremLt (by norm_num))]
        have hdecomp : qVal * 72 ^ 10 + (ans.extractLsb' 0 64).toNat % 72 ^ 10 =
            (ans.extractLsb' 0 64).toNat := by
          dsimp only [qVal]; omega
        rw [hdecomp, Nat.mod_eq_of_lt (ans.extractLsb' 0 64).isLt]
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
    · rw [hi128_lsb_eq]; exact hlsb
  · rintro ⟨⟨q, henc⟩, hlsb, hnz, hsum, hoc⟩
    have hw0 : ans.extractLsb' 0 64 = (encodeWotsQ q v).extractLsb' 0 64 := by
      rw [← henc]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have hw1 : ans.extractLsb' 64 64 = encodeWotsWord (fun i => v ⟨10 + i.val, by omega⟩) := by
      rw [← extract64_encodeWotsQ q v, ← henc]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have htop0 : (ans.extractLsb' 0 64).toNat < 3 * 72 ^ 10 := by
      rw [hw0, encodeWotsQ_w0_toNat]
      have hq : q.val ≤ 2 := Nat.le_pred_of_lt q.isLt
      have hv := encodeWotsWord_toNat_lt (fun i : Fin 10 => v ⟨i.val, by omega⟩)
      have : q.val * 72 ^ 10 ≤ 2 * 72 ^ 10 := Nat.mul_le_mul_right _ hq
      omega
    have htop1 : (ans.extractLsb' 64 64).toNat < 72 ^ 10 := by
      rw [hw1]; exact encodeWotsWord_toNat_lt _
    have hlsb' : (ans.extractLsb' 128 64).getLsbD 0 = false := by
      rw [← hi128_lsb_eq]; exact hlsb
    have hnz' : (ans.extractLsb' 128 64 ||| ans.extractLsb' 192 64) ≠ 0 :=
      (hi128_nonzero_iff ans).mp hnz
    have hex : extractWotsDigit ans = v := by
      have hsplit : ans = ans.extractLsb' 128 128 ++ encodeWotsQ q v := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append]
        by_cases hlt : i < 128
        · rw [← henc]; simp [hlt]
        · simp [hlt, show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]
      funext i
      conv_lhs => rw [hsplit]
      exact encodeWotsQ_digit q v (ans.extractLsb' 128 128) i
    rw [if_pos ⟨htop0, htop1, hlsb', hnz'⟩]
    simp only [hex, hsum, hoc, and_self, ↓reduceIte]

theorem wots_incomparable (l : Nat) {v1 v2 : WotsDigits}
    (h1 : wotsSum v1 = htV l) (h2 : wotsSum v2 = htV l)
    (hle : ∀ i : Fin 20, (v2 i).val ≤ (v1 i).val) : v1 = v2 := by
  have heq : ∑ i ∈ (Finset.univ : Finset (Fin 20)), (v2 i).val =
             ∑ i ∈ (Finset.univ : Finset (Fin 20)), (v1 i).val := h2.trans h1.symm
  have hpt := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp heq
  funext i
  exact Fin.ext (hpt i (Finset.mem_univ i)).symm

theorem wotsOddCount_mod_two (v : WotsDigits) :
    wotsOddCount v % 2 = wotsSum v % 2 := by
  have hsum : wotsSum v % 2 = (∑ i : Fin 20, (v i).val % 2) % 2 := by
    unfold wotsSum
    rw [Finset.sum_nat_mod]
  have hodd : (∑ i : Fin 20, (v i).val % 2) =
      (Finset.univ.filter fun i : Fin 20 => (v i).val % 2 ≠ 0).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl; intro i _
    have hlt : (v i).val % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h0 : (v i).val % 2 = 0
    · simp [h0]
    · simp [h0]; omega
  have hcomp : wotsOddCount v + (Finset.univ.filter fun i : Fin 20 => (v i).val % 2 ≠ 0).card = 20 := by
    unfold wotsOddCount
    simpa using card_filter_add_not (Finset.univ : Finset (Fin 20)) (fun i : Fin 20 => (v i).val % 2 = 0)
  omega

theorem wotsOddCount_le_htHiCap {l : Nat} (hl : l < D_LAYERS) {v : WotsDigits}
    (hsum : wotsSum v = htV l) (hoc : wotsOddCount v ≤ WOTS_MAX_OC) :
    wotsOddCount v ≤ htHiCap l := by
  have hmod := wotsOddCount_mod_two v
  rw [hsum] at hmod
  unfold htHiCap
  by_cases hlt : l < 3
  · simp only [hlt, ↓reduceIte]; exact hoc
  · simp only [hlt, ↓reduceIte]
    have hcases : l = 3 ∨ l = 4 := by unfold D_LAYERS at hl; omega
    rcases hcases with rfl | rfl
    · simp only [htV] at hmod; unfold WOTS_MAX_OC at hoc; omega
    · simp only [htV] at hmod; unfold WOTS_MAX_OC at hoc; omega

/-! ### Exact Mode-2 WOTS+C Cardinalities via 1D `dpBounded 36 20` Identity -/

def N_HT_496 : Nat := 3860558927645171281866750758395515
def N_HT_497 : Nat := 3512227287259390318774421016290220
def N_HT_495 : Nat := 3337745810764185896478120524915520

def nHt : Nat → Nat
  | 0 => N_HT_496
  | 1 => N_HT_496
  | 2 => N_HT_496
  | 3 => N_HT_497
  | 4 => N_HT_495
  | _ => N_HT_496

set_option maxRecDepth 2000 in
private theorem card_wots_sum_oddCount (V e : Nat) :
    (Finset.univ.filter fun v : WotsDigits => wotsSum v = V ∧ wotsOddCount v = e).card =
      if 20 - e ≤ V ∧ (V - (20 - e)) % 2 = 0 then
        Nat.choose 20 e * dpBounded 36 20 ((V - (20 - e)) / 2)
      else 0 := by
  -- Split `v : Fin 20 → Fin 72` into `S = {i | v i even}` (`Finset (Fin 20)`) and `q i = v i / 2` (`Fin 20 → Fin 36`).
  have hsum_decomp : ∀ v : WotsDigits,
      wotsSum v = 2 * (∑ i : Fin 20, (v i).val / 2) + (20 - wotsOddCount v) := by
    intro v
    have hpt : ∀ i : Fin 20, (v i).val = 2 * ((v i).val / 2) + if (v i).val % 2 = 0 then 0 else 1 := by
      intro i; have hlt : (v i).val % 2 < 2 := Nat.mod_lt _ (by decide); split_ifs <;> omega
    have h1 : wotsSum v = ∑ i : Fin 20, (2 * ((v i).val / 2) + if (v i).val % 2 = 0 then 0 else 1) :=
      Finset.sum_congr rfl (fun i _ => hpt i)
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : (∑ i : Fin 20, if (v i).val % 2 = 0 then 0 else 1) =
        (Finset.univ.filter fun i : Fin 20 => (v i).val % 2 ≠ 0).card := by
      rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro i _; by_cases h0 : (v i).val % 2 = 0 <;> simp [h0]
    have hcomp : wotsOddCount v + (Finset.univ.filter fun i : Fin 20 => (v i).val % 2 ≠ 0).card = 20 := by
      unfold wotsOddCount
      simpa using card_filter_add_not (Finset.univ : Finset (Fin 20)) (fun i : Fin 20 => (v i).val % 2 = 0)
    rw [h2]; omega
  split_ifs with hcond
  · rcases hcond with ⟨hle, hpar⟩
    let s := (V - (20 - e)) / 2
    rw [← card_fin_sum_eq 36 (by decide) 20 s]
    have hch : Nat.choose 20 e = ((Finset.univ : Finset (Fin 20)).powersetCard e).card := by
      rw [Finset.card_powersetCard, Finset.card_fin]
    rw [hch, ← Finset.card_product]
    apply Finset.card_bij (fun (v : WotsDigits) _ =>
      (Finset.univ.filter (fun i : Fin 20 => (v i).val % 2 = 0),
       fun i : Fin 20 => ⟨(v i).val / 2, by have := (v i).isLt; omega⟩))
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_powersetCard, Finset.subset_univ] at hv ⊢
      refine ⟨hv.2, ?_⟩
      have hd := hsum_decomp v
      rw [hv.1, hv.2] at hd
      change ∑ i : Fin 20, (v i).val / 2 = s
      omega
    · intro v1 _ v2 _ heq
      rcases Prod.mk.inj heq with ⟨hS, hq⟩
      funext i
      have hqi : (v1 i).val / 2 = (v2 i).val / 2 := congrArg Fin.val (congrFun hq i)
      have hmi : (v1 i).val % 2 = 0 ↔ (v2 i).val % 2 = 0 := by
        have := congrArg (i ∈ ·) hS
        simpa using this
      have hm1 : (v1 i).val % 2 < 2 := Nat.mod_lt _ (by decide)
      have hm2 : (v2 i).val % 2 < 2 := Nat.mod_lt _ (by decide)
      apply Fin.ext; omega
    · rintro ⟨S, q⟩ hSq
      simp only [Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_filter, Finset.mem_univ] at hSq
      let v : WotsDigits := fun i => ⟨2 * (q i).val + if i ∈ S then 0 else 1, by
        have := (q i).isLt; split_ifs <;> omega⟩
      have hdiv : ∀ i : Fin 20, (v i).val / 2 = (q i).val := by
        intro i; dsimp only [v]; split_ifs <;> omega
      have hmod : ∀ i : Fin 20, (v i).val % 2 = 0 ↔ i ∈ S := by
        intro i; dsimp only [v]; split_ifs with hi <;> simp [hi]
      have hfilt : Finset.univ.filter (fun i : Fin 20 => (v i).val % 2 = 0) = S := by
        ext i; simp [hmod i]
      have hoc : wotsOddCount v = e := by unfold wotsOddCount; rw [hfilt]; exact hSq.1
      have hsum : wotsSum v = V := by
        rw [hsum_decomp v, hoc]
        have hqsum : (∑ i : Fin 20, (v i).val / 2) = s := by
          simpa [hdiv] using hSq.2
        rw [hqsum]; omega
      refine ⟨v, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hsum, hoc⟩
      · apply Prod.ext
        · exact hfilt
        · funext i; exact Fin.ext (hdiv i)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ ⟨hsum, hoc⟩
    have hd := hsum_decomp v
    rw [hsum, hoc] at hd
    omega

def dpWotsHalfFast : Nat → List Nat
  | 0 => 1 :: List.replicate 248 0
  | k + 1 => convWin 36 248 (dpWotsHalfFast k)

private theorem dpWotsHalfFast_eq_iter (k : Nat) :
    dpWotsHalfFast k = Nat.iterate (convWin 36 248) k (1 :: List.replicate 248 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dpWotsHalfFast, ih, Function.iterate_succ_apply']

private theorem dpWotsHalfFast_spec (s : Nat) (hs : s ≤ 248) :
    (dpWotsHalfFast 20).getD s 0 = dpBounded 36 20 s := by
  rw [dpWotsHalfFast_eq_iter]
  exact (convWin_iter_spec 36 248 (by decide) 20).2 s hs

def countValidWotsFast (V : Nat) : Nat :=
  let tbl := dpWotsHalfFast 20
  (List.range 13).foldl (fun acc e =>
    if 20 - e ≤ V ∧ (V - (20 - e)) % 2 = 0 then
      acc + Nat.choose 20 e * tbl.getD ((V - (20 - e)) / 2) 0
    else acc) 0

private theorem countValidWotsFast_eq_sum (V : Nat) (hV : V ≤ 504) :
    countValidWotsFast V =
      ∑ e ∈ Finset.range 13,
        if 20 - e ≤ V ∧ (V - (20 - e)) % 2 = 0 then
          Nat.choose 20 e * dpBounded 36 20 ((V - (20 - e)) / 2)
        else 0 := by
  unfold countValidWotsFast
  set f : Nat → Nat := fun e =>
    if 20 - e ≤ V ∧ (V - (20 - e)) % 2 = 0 then
      Nat.choose 20 e * (dpWotsHalfFast 20).getD ((V - (20 - e)) / 2) 0
    else 0
  have hfold : ∀ n acc, (List.range n).foldl (fun a e => a + f e) acc = acc + ∑ e ∈ Finset.range n, f e := by
    intro n
    induction n with
    | zero => intro acc; simp
    | succ n ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
      simp [Nat.add_assoc]
  have hfoldEq : (List.range 13).foldl (fun acc e =>
      if 20 - e ≤ V ∧ (V - (20 - e)) % 2 = 0 then
        acc + Nat.choose 20 e * (dpWotsHalfFast 20).getD ((V - (20 - e)) / 2) 0
      else acc) 0 = (List.range 13).foldl (fun a e => a + f e) 0 := by
    congr 1; funext a e; dsimp only [f]; split_ifs <;> omega
  rw [hfoldEq, hfold 13 0, Nat.zero_add]
  apply Finset.sum_congr rfl
  intro e he
  have heLt : e < 13 := Finset.mem_range.mp he
  dsimp only [f]
  split_ifs with hc
  · rw [dpWotsHalfFast_spec ((V - (20 - e)) / 2) (by omega)]
  · rfl

set_option maxRecDepth 20000 in
private theorem countValidWotsFast_496 : countValidWotsFast 496 = N_HT_496 := rfl
set_option maxRecDepth 20000 in
private theorem countValidWotsFast_497 : countValidWotsFast 497 = N_HT_497 := rfl
set_option maxRecDepth 20000 in
private theorem countValidWotsFast_495 : countValidWotsFast 495 = N_HT_495 := rfl

set_option maxRecDepth 2000 in
theorem card_validWots_val (V : Nat) (hV : V ≤ 504) :
    (Finset.univ.filter fun v : WotsDigits => wotsSum v = V ∧ wotsOddCount v ≤ WOTS_MAX_OC).card =
      countValidWotsFast V := by
  have hmaps : ∀ v ∈ Finset.univ.filter (fun v : WotsDigits => wotsSum v = V ∧ wotsOddCount v ≤ WOTS_MAX_OC),
      wotsOddCount v ∈ Finset.range 13 := by
    intro v hv
    have hoc := (Finset.mem_filter.mp hv).2.2
    unfold WOTS_MAX_OC at hoc
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps, countValidWotsFast_eq_sum V hV]
  apply Finset.sum_congr rfl
  intro e he
  have heLt : e < 13 := Finset.mem_range.mp he
  have hfilt : (Finset.univ.filter fun v : WotsDigits => wotsSum v = V ∧ wotsOddCount v ≤ WOTS_MAX_OC).filter
      (fun v => wotsOddCount v = e) =
      Finset.univ.filter (fun v : WotsDigits => wotsSum v = V ∧ wotsOddCount v = e) := by
    ext v
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hu, hs, _⟩, rfl⟩; exact ⟨hu, hs, rfl⟩
    · rintro ⟨hu, hs, rfl⟩; exact ⟨⟨hu, hs, by unfold WOTS_MAX_OC; omega⟩, rfl⟩
  rw [hfilt, card_wots_sum_oddCount V e]

theorem card_validWots (l : Nat) :
    (Finset.univ.filter fun v : WotsDigits => wotsSum v = htV l ∧ wotsOddCount v ≤ WOTS_MAX_OC).card =
      nHt l := by
  match l with
  | 0 => exact (card_validWots_val 496 (by decide)).trans countValidWotsFast_496
  | 1 => exact (card_validWots_val 496 (by decide)).trans countValidWotsFast_496
  | 2 => exact (card_validWots_val 496 (by decide)).trans countValidWotsFast_496
  | 3 => exact (card_validWots_val 497 (by decide)).trans countValidWotsFast_497
  | 4 => exact (card_validWots_val 495 (by decide)).trans countValidWotsFast_495
  | _ + 5 => exact (card_validWots_val 496 (by decide)).trans countValidWotsFast_496

/-- Cardinality of valid 128-bit high halves (`hi[0] = false ∧ hi ≠ 0`): exactly `2^127 - 1`. -/
theorem card_validWotsHi :
    Fintype.card {hi : BitVec 128 // hi.getLsbD 0 = false ∧ hi ≠ 0} = 2 ^ 127 - 1 := by
  have heven : Fintype.card {hi : BitVec 128 // hi.getLsbD 0 = false} = 2 ^ 127 := by
    let e : {hi : BitVec 128 // hi.getLsbD 0 = false} ≃ BitVec 127 := {
      toFun := fun ⟨hi, _⟩ => hi.extractLsb' 1 127
      invFun := fun b => ⟨b ++ (0#1), by
        simp only [BitVec.getLsbD_append]
        rfl⟩
      left_inv := fun ⟨hi, h0⟩ => by
        apply Subtype.ext
        apply BitVec.eq_of_getLsbD_eq; intro i hi'
        simp only [BitVec.getLsbD_append]
        by_cases h : i < 1
        · have hi0 : i = 0 := by omega
          subst hi0
          rw [if_pos (by omega : 0 < 1), h0]; rfl
        · simp [h, show i - 1 < 127 by omega, show 1 + (i - 1) = i by omega]
      right_inv := fun b => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi'
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi', decide_true, Bool.true_and,
          show ¬ (1 + i < 1) by omega, ↓reduceIte, show 1 + i - 1 = i by omega]
    }
    rw [Fintype.card_congr e, card_bitVec_any]
  have hsplit : Fintype.card {hi : BitVec 128 // hi.getLsbD 0 = false} =
      Fintype.card {hi : BitVec 128 // hi.getLsbD 0 = false ∧ hi ≠ 0} + 1 := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hmem : (0 : BitVec 128) ∈ Finset.univ.filter (fun hi : BitVec 128 => hi.getLsbD 0 = false) := by
      simp
    have herase : Finset.univ.filter (fun hi : BitVec 128 => hi.getLsbD 0 = false ∧ hi ≠ 0) =
        (Finset.univ.filter (fun hi : BitVec 128 => hi.getLsbD 0 = false)).erase 0 := by
      ext x; simp [and_comm]
    rw [herase, Finset.card_erase_add_one hmem]
  omega

private theorem extract0_64_of_128 (a : BitVec 256) :
    a.extractLsb' 0 64 = (a.extractLsb' 0 128).extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem div_72_10_encodeWotsQ (q : Fin 3) (v : WotsDigits) :
    ((encodeWotsQ q v).extractLsb' 0 64).toNat / 72 ^ 10 = q.val := by
  rw [encodeWotsQ_w0_toNat, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity : 0 < 72 ^ 10),
      Nat.div_eq_of_lt (encodeWotsWord_toNat_lt _), Nat.zero_add]

private theorem decodeWots_append_encodeWotsQ (l : Nat) (q : Fin 3) (v : WotsDigits)
    (hi : BitVec 128) (hlsb : hi.getLsbD 0 = false) (hnz : hi ≠ 0)
    (hsum : wotsSum v = htV l) (hoc : wotsOddCount v ≤ WOTS_MAX_OC) :
    decodeWots l (hi ++ encodeWotsQ q v) = some v := by
  have hlo : (hi ++ encodeWotsQ q v).extractLsb' 0 128 = encodeWotsQ q v := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]; simp [hi']
  have hhi : (hi ++ encodeWotsQ q v).extractLsb' 128 128 = hi := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi', show ¬ (128 + i < 128) by omega]
  rw [decodeWots_some_iff, hhi]
  exact ⟨⟨q, hlo⟩, hlsb, hnz, hsum, hoc⟩

theorem card_decodeWots_eq_some (l : Nat) (v : WotsDigits)
    (hv : wotsSum v = htV l ∧ wotsOddCount v ≤ WOTS_MAX_OC) :
    (Finset.univ.filter fun a : BitVec 256 => decodeWots l a = some v).card =
      3 * (2 ^ 127 - 1) := by
  rw [← Fintype.card_subtype]
  let e : {a : BitVec 256 // decodeWots l a = some v} ≃
      Fin 3 × {hi : BitVec 128 // hi.getLsbD 0 = false ∧ hi ≠ 0} := {
    toFun := fun ⟨a, ha⟩ =>
      let hiff := (decodeWots_some_iff l a v).mp ha
      (⟨(a.extractLsb' 0 64).toNat / 72 ^ 10, by
        rcases hiff.1 with ⟨q, hq⟩
        rw [extract0_64_of_128 a, hq, div_72_10_encodeWotsQ]
        exact q.isLt⟩,
       ⟨a.extractLsb' 128 128, hiff.2.1, hiff.2.2.1⟩)
    invFun := fun ⟨q, ⟨hi, hlsb, hnz⟩⟩ =>
      ⟨hi ++ encodeWotsQ q v, decodeWots_append_encodeWotsQ l q v hi hlsb hnz hv.1 hv.2⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      obtain ⟨⟨q, hq⟩, _, _, _, _⟩ := (decodeWots_some_iff l a v).mp ha
      have hqEq : (a.extractLsb' 0 64).toNat / 72 ^ 10 = q.val := by
        rw [extract0_64_of_128 a, hq, div_72_10_encodeWotsQ]
      have hlo : encodeWotsQ ⟨(a.extractLsb' 0 64).toNat / 72 ^ 10, by rw [hqEq]; exact q.isLt⟩ v =
          a.extractLsb' 0 128 :=
        (congrArg (fun x => encodeWotsQ x v) (Fin.ext hqEq)).trans hq.symm
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append]
      by_cases hlt : i < 128
      · simp only [hlt, ↓reduceIte]
        have := congrArg (fun x : BitVec 128 => x.getLsbD i) hlo
        simpa [hlt] using this
      · simp [hlt, show i - 128 < 128 by omega, show 128 + (i - 128) = i by omega]
    right_inv := fun ⟨q, ⟨hi, hlsb, hnz⟩⟩ => by
      dsimp only
      apply Prod.ext
      · apply Fin.ext; dsimp only
        have hlo : (hi ++ encodeWotsQ q v).extractLsb' 0 128 = encodeWotsQ q v := by
          apply BitVec.eq_of_getLsbD_eq; intro i hi'
          simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]; simp [hi']
        rw [extract0_64_of_128, hlo, div_72_10_encodeWotsQ]
      · apply Subtype.ext; dsimp only
        apply BitVec.eq_of_getLsbD_eq; intro i hi'
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
        simp [hi', show ¬ (128 + i < 128) by omega]
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, card_validWotsHi]

set_option maxRecDepth 2000 in
theorem card_decodeWots_some (l : Nat) :
    (Finset.univ.filter fun a : BitVec 256 => (decodeWots l a).isSome).card =
      nHt l * (3 * (2 ^ 127 - 1)) := by
  let validSet := Finset.univ.filter fun v : WotsDigits => wotsSum v = htV l ∧ wotsOddCount v ≤ WOTS_MAX_OC
  have hmaps : ∀ a ∈ Finset.univ.filter (fun a : BitVec 256 => (decodeWots l a).isSome),
      (decodeWots l a).getD (fun _ => 0) ∈ validSet := by
    intro a ha
    have ha' : (decodeWots l a).isSome = true := (Finset.mem_filter.mp ha).2
    have hdec : decodeWots l a = some (Option.get _ ha') := (Option.some_get ha').symm
    have hiff := (decodeWots_some_iff l a _).mp hdec
    dsimp only [validSet]
    rw [Finset.mem_filter, hdec, Option.getD_some]
    exact ⟨Finset.mem_univ _, hiff.2.2.2.1, hiff.2.2.2.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ v ∈ validSet,
      ((Finset.univ.filter fun a : BitVec 256 => (decodeWots l a).isSome).filter
        fun a => (decodeWots l a).getD (fun _ => 0) = v).card = 3 * (2 ^ 127 - 1) := by
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    have heq : (Finset.univ.filter fun a : BitVec 256 => (decodeWots l a).isSome).filter
        (fun a => (decodeWots l a).getD (fun _ => 0) = v) =
        Finset.univ.filter (fun a : BitVec 256 => decodeWots l a = some v) := by
      ext a
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      cases h : decodeWots l a <;> simp
    rw [heq, card_decodeWots_eq_some l v hv']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, card_validWots l]

/-! ### 2. `H_msg` Digest and Exact Bijection `BitVec 256 ≃ BitVec 19 × RawDigest × BitVec 70` -/

abbrev RawDigest  := BitVec 43 × ((j : Fin 5) → Fin 512 × Fin (2 ^ wctRb j.val))
abbrev GoodDigest := BitVec 43 × ((j : Fin 5) → Fin 512 × Fin (wctM j.val))

private theorem wctM_lt_pow_wctRb (j : Nat) : wctM j < 2 ^ wctRb j := by
  unfold wctM wctRb
  split_ifs <;> decide

def embedGoodDigest (d : GoodDigest) : RawDigest :=
  (d.1, fun j => ((d.2 j).1, ⟨(d.2 j).2.val, lt_trans (d.2 j).2.isLt (wctM_lt_pow_wctRb j.val)⟩))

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

/-- Extract raw `(idx_j : 9b, cw_j : wctRb j bits)` from 32-bit aligned slot `j` at bit `64 + 32 * j`. -/
def extractRawCoord (ans : BitVec 256) (j : Fin 5) : Fin 512 × Fin (2 ^ wctRb j.val) :=
  let base := 64 + 32 * j.val
  (⟨(ans.extractLsb' base 9).toNat, (ans.extractLsb' base 9).isLt⟩,
   ⟨(ans.extractLsb' (base + 9) (wctRb j.val)).toNat, (ans.extractLsb' (base + 9) (wctRb j.val)).isLt⟩)

def decodeHMsg (ans : BitVec 256) : Option GoodDigest :=
  if h : (ans.extractLsb' 0 19).toNat < G_NUM ∧ ∀ j : Fin 5, (extractRawCoord ans j).2.val < wctM j.val then
    some (ans.extractLsb' 19 43,
      fun j => ((extractRawCoord ans j).1, ⟨(extractRawCoord ans j).2.val, h.2 j⟩))
  else none

/-- Unused 70 bits of `H_msg`:
    `w0[62..63]` (2), `j=0: [87..95]` (9), `j=1: [119..127]` (9),
    `j=2: [154..159]` (6), `j=3: [186..191]` (6), `j=4: [218..255]` (38). -/
def extractHMsgRest (ans : BitVec 256) : BitVec 70 :=
  bitVecOfFn 70 fun i =>
    if i < 2 then ans.getLsbD (62 + i)
    else if i < 11 then ans.getLsbD (87 + (i - 2))
    else if i < 20 then ans.getLsbD (119 + (i - 11))
    else if i < 26 then ans.getLsbD (154 + (i - 20))
    else if i < 32 then ans.getLsbD (186 + (i - 26))
    else ans.getLsbD (218 + (i - 32))

def assembleHMsgBit (gate : BitVec 19) (d : RawDigest) (rest : BitVec 70) (i : Nat) : Bool :=
  if i < 19 then gate.getLsbD i
  else if i < 62 then d.1.getLsbD (i - 19)
  else if i < 64 then rest.getLsbD (i - 62)
  else if i < 73 then (BitVec.ofNat 9 (d.2 0).1.val).getLsbD (i - 64)
  else if i < 87 then (BitVec.ofNat 14 (d.2 0).2.val).getLsbD (i - 73)
  else if i < 96 then rest.getLsbD (2 + (i - 87))
  else if i < 105 then (BitVec.ofNat 9 (d.2 1).1.val).getLsbD (i - 96)
  else if i < 119 then (BitVec.ofNat 14 (d.2 1).2.val).getLsbD (i - 105)
  else if i < 128 then rest.getLsbD (11 + (i - 119))
  else if i < 137 then (BitVec.ofNat 9 (d.2 2).1.val).getLsbD (i - 128)
  else if i < 154 then (BitVec.ofNat 17 (d.2 2).2.val).getLsbD (i - 137)
  else if i < 160 then rest.getLsbD (20 + (i - 154))
  else if i < 169 then (BitVec.ofNat 9 (d.2 3).1.val).getLsbD (i - 160)
  else if i < 186 then (BitVec.ofNat 17 (d.2 3).2.val).getLsbD (i - 169)
  else if i < 192 then rest.getLsbD (26 + (i - 186))
  else if i < 201 then (BitVec.ofNat 9 (d.2 4).1.val).getLsbD (i - 192)
  else if i < 218 then (BitVec.ofNat 17 (d.2 4).2.val).getLsbD (i - 201)
  else rest.getLsbD (32 + (i - 218))

def assembleHMsg (gate : BitVec 19) (d : RawDigest) (rest : BitVec 70) : BitVec 256 :=
  bitVecOfFn 256 (assembleHMsgBit gate d rest)

private theorem getLsbD_ofNat_extract (ans : BitVec 256) (base len k : Nat) (hk : k < len) :
    (BitVec.ofNat len (ans.extractLsb' base len).toNat).getLsbD k = ans.getLsbD (base + k) := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.getLsbD_extractLsb']
  simp [hk]

theorem splitHMsg_left_inv (ans : BitVec 256) :
    assembleHMsg (ans.extractLsb' 0 19) (ans.extractLsb' 19 43, extractRawCoord ans)
      (extractHMsgRest ans) = ans := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [assembleHMsg, getLsbD_bitVecOfFn 256 _ i hi]
  unfold assembleHMsgBit
  by_cases h0 : i < 19
  · simp [h0]
  rw [if_neg h0]; by_cases h1 : i < 62
  · simp [h1, show i - 19 < 43 by omega, show 19 + (i - 19) = i by omega]
  rw [if_neg h1]; by_cases h2 : i < 64
  · rw [if_pos h2, extractHMsgRest, getLsbD_bitVecOfFn 70 _ _ (by omega)]
    simp [show i - 62 < 2 by omega, show 62 + (i - 62) = i by omega]
  rw [if_neg h2]; by_cases h3 : i < 73
  · rw [if_pos h3]; dsimp only [extractRawCoord]
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; congr 1; simp only [Fin.val_zero]; omega
  rw [if_neg h3]; by_cases h4 : i < 87
  · rw [if_pos h4]; dsimp only [extractRawCoord]
    change (BitVec.ofNat 14 (ans.extractLsb' 73 14).toNat).getLsbD (i - 73) = ans.getLsbD i
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; exact congrArg ans.getLsbD (by omega)
  rw [if_neg h4]; by_cases h5 : i < 96
  · rw [if_pos h5, extractHMsgRest, getLsbD_bitVecOfFn 70 _ _ (by omega)]
    simp only [show ¬ (2 + (i - 87) < 2) by omega, show 2 + (i - 87) < 11 by omega, ↓reduceIte]
    rw [show 87 + (2 + (i - 87) - 2) = i by omega]
  rw [if_neg h5]; by_cases h6 : i < 105
  · rw [if_pos h6]; dsimp only [extractRawCoord]
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; congr 1; simp only [Fin.val_one]; omega
  rw [if_neg h6]; by_cases h7 : i < 119
  · rw [if_pos h7]; dsimp only [extractRawCoord]
    change (BitVec.ofNat 14 (ans.extractLsb' 105 14).toNat).getLsbD (i - 105) = ans.getLsbD i
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; exact congrArg ans.getLsbD (by omega)
  rw [if_neg h7]; by_cases h8 : i < 128
  · rw [if_pos h8, extractHMsgRest, getLsbD_bitVecOfFn 70 _ _ (by omega)]
    simp only [show ¬ (11 + (i - 119) < 2) by omega, show ¬ (11 + (i - 119) < 11) by omega,
               show 11 + (i - 119) < 20 by omega, ↓reduceIte]
    rw [show 119 + (11 + (i - 119) - 11) = i by omega]
  rw [if_neg h8]; by_cases h9 : i < 137
  · rw [if_pos h9]; dsimp only [extractRawCoord]
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; exact congrArg ans.getLsbD (by change 128 + (i - 128) = i; omega)
  rw [if_neg h9]; by_cases h10 : i < 154
  · rw [if_pos h10]; dsimp only [extractRawCoord]
    change (BitVec.ofNat 17 (ans.extractLsb' 137 17).toNat).getLsbD (i - 137) = ans.getLsbD i
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; exact congrArg ans.getLsbD (by omega)
  rw [if_neg h10]; by_cases h11 : i < 160
  · rw [if_pos h11, extractHMsgRest, getLsbD_bitVecOfFn 70 _ _ (by omega)]
    simp only [show ¬ (20 + (i - 154) < 2) by omega, show ¬ (20 + (i - 154) < 11) by omega,
               show ¬ (20 + (i - 154) < 20) by omega, show 20 + (i - 154) < 26 by omega, ↓reduceIte]
    rw [show 154 + (20 + (i - 154) - 20) = i by omega]
  rw [if_neg h11]; by_cases h12 : i < 169
  · rw [if_pos h12]; dsimp only [extractRawCoord]
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; exact congrArg ans.getLsbD (by change 160 + (i - 160) = i; omega)
  rw [if_neg h12]; by_cases h13 : i < 186
  · rw [if_pos h13]; dsimp only [extractRawCoord]
    change (BitVec.ofNat 17 (ans.extractLsb' 169 17).toNat).getLsbD (i - 169) = ans.getLsbD i
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; exact congrArg ans.getLsbD (by omega)
  rw [if_neg h13]; by_cases h14 : i < 192
  · rw [if_pos h14, extractHMsgRest, getLsbD_bitVecOfFn 70 _ _ (by omega)]
    simp only [show ¬ (26 + (i - 186) < 2) by omega, show ¬ (26 + (i - 186) < 11) by omega,
               show ¬ (26 + (i - 186) < 20) by omega, show ¬ (26 + (i - 186) < 26) by omega,
               show 26 + (i - 186) < 32 by omega, ↓reduceIte]
    rw [show 186 + (26 + (i - 186) - 26) = i by omega]
  rw [if_neg h14]; by_cases h15 : i < 201
  · rw [if_pos h15]; dsimp only [extractRawCoord]
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; exact congrArg ans.getLsbD (by change 192 + (i - 192) = i; omega)
  rw [if_neg h15]; by_cases h16 : i < 218
  · rw [if_pos h16]; dsimp only [extractRawCoord]
    change (BitVec.ofNat 17 (ans.extractLsb' 201 17).toNat).getLsbD (i - 201) = ans.getLsbD i
    rw [getLsbD_ofNat_extract _ _ _ _ (by omega)]; exact congrArg ans.getLsbD (by omega)
  rw [if_neg h16, extractHMsgRest, getLsbD_bitVecOfFn 70 _ _ (by omega)]
  simp only [show ¬ (32 + (i - 218) < 2) by omega, show ¬ (32 + (i - 218) < 11) by omega,
             show ¬ (32 + (i - 218) < 20) by omega, show ¬ (32 + (i - 218) < 26) by omega,
             show ¬ (32 + (i - 218) < 32) by omega, ↓reduceIte]
  rw [show 218 + (32 + (i - 218) - 32) = i by omega]

theorem card_rawDigest : Fintype.card RawDigest = 2 ^ 167 := by
  change Fintype.card (BitVec 43 × ((j : Fin 5) → Fin 512 × Fin (2 ^ wctRb j.val))) = 2 ^ 167
  rw [Fintype.card_prod, card_bitVec_any, Fintype.card_pi]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [Fin.prod_univ_five]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, wctRb, WCT_RB_A, WCT_RB_B]
  norm_num

theorem card_goodDigest : Fintype.card GoodDigest = 2 ^ 88 * WCT_M_A ^ 2 * WCT_M_B ^ 3 := by
  change Fintype.card (BitVec 43 × ((j : Fin 5) → Fin 512 × Fin (wctM j.val))) =
    2 ^ 88 * WCT_M_A ^ 2 * WCT_M_B ^ 3
  rw [Fintype.card_prod, card_bitVec_any, Fintype.card_pi]
  simp only [Fintype.card_prod, Fintype.card_fin]
  rw [Fin.prod_univ_five]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, wctM]
  norm_num [WCT_M_A, WCT_M_B]

noncomputable def splitHMsg : BitVec 256 ≃ BitVec 19 × RawDigest × BitVec 70 :=
  Equiv.ofBijective
    (fun ans => (ans.extractLsb' 0 19, (ans.extractLsb' 19 43, extractRawCoord ans), extractHMsgRest ans))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨
      fun a b hab => by
        have h1 : a.extractLsb' 0 19 = b.extractLsb' 0 19 := congrArg Prod.fst hab
        have h2 : (a.extractLsb' 19 43, extractRawCoord a) = (b.extractLsb' 19 43, extractRawCoord b) :=
          congrArg (fun x => x.2.1) hab
        have h3 : extractHMsgRest a = extractHMsgRest b := congrArg (fun x => x.2.2) hab
        rw [← splitHMsg_left_inv a, ← splitHMsg_left_inv b, h1, h2, h3],
      by
        rw [card_bitVec_any, Fintype.card_prod, Fintype.card_prod, card_bitVec_any,
            card_rawDigest, card_bitVec_any, ← pow_add, ← pow_add]⟩)

theorem splitHMsg_apply (ans : BitVec 256) :
    splitHMsg ans = (ans.extractLsb' 0 19, (ans.extractLsb' 19 43, extractRawCoord ans), extractHMsgRest ans) := rfl

theorem decodeHMsg_some_iff (ans : BitVec 256) (d : GoodDigest) :
    decodeHMsg ans = some d ↔
      (splitHMsg ans).1.toNat < G_NUM ∧ (splitHMsg ans).2.1 = embedGoodDigest d := by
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
    have hlt : ∀ j : Fin 5, (extractRawCoord ans j).2.val < wctM j.val := by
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

theorem decodeHMsg_splitHMsg_symm (g : Fin G_NUM) (d : GoodDigest) (rest : BitVec 70) :
    decodeHMsg (splitHMsg.symm (BitVec.ofNat 19 g.val, embedGoodDigest d, rest)) = some d := by
  rw [decodeHMsg_some_iff, splitHMsg.apply_symm_apply]
  refine ⟨?_, rfl⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans g.isLt (by decide))]
  exact g.isLt

theorem card_decodeHMsg_eq_some (d : GoodDigest) :
    (Finset.univ.filter fun a : BitVec 256 => decodeHMsg a = some d).card = G_NUM * 2 ^ 70 := by
  rw [← Fintype.card_subtype]
  let e : {a : BitVec 256 // decodeHMsg a = some d} ≃ Fin G_NUM × BitVec 70 := {
    toFun := fun ⟨a, ha⟩ =>
      (⟨(splitHMsg a).1.toNat, ((decodeHMsg_some_iff a d).mp ha).1⟩, (splitHMsg a).2.2)
    invFun := fun ⟨g, rest⟩ =>
      ⟨splitHMsg.symm (BitVec.ofNat 19 g.val, embedGoodDigest d, rest),
       decodeHMsg_splitHMsg_symm g d rest⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      obtain ⟨_, hraw⟩ := (decodeHMsg_some_iff a d).mp ha
      have hgate : BitVec.ofNat 19 (splitHMsg a).1.toNat = (splitHMsg a).1 := by
        apply BitVec.eq_of_toNat_eq; simp
      have hpair : (BitVec.ofNat 19 (splitHMsg a).1.toNat, embedGoodDigest d, (splitHMsg a).2.2) = splitHMsg a :=
        Prod.ext hgate (Prod.ext hraw.symm rfl)
      rw [hpair, splitHMsg.symm_apply_apply]
    right_inv := fun ⟨g, rest⟩ => by
      apply Prod.ext
      · apply Fin.ext; dsimp only
        rw [splitHMsg.apply_symm_apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans g.isLt (by decide))]
      · dsimp only; rw [splitHMsg.apply_symm_apply]
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, card_bitVec_any]

theorem card_decodeHMsg_some :
    (Finset.univ.filter fun a : BitVec 256 => (decodeHMsg a).isSome).card =
      G_NUM * 2 ^ 158 * WCT_M_A ^ 2 * WCT_M_B ^ 3 := by
  rw [← Fintype.card_subtype]
  let e : {a : BitVec 256 // (decodeHMsg a).isSome = true} ≃ Fin G_NUM × GoodDigest × BitVec 70 := {
    toFun := fun ⟨a, ha⟩ =>
      have hdec : decodeHMsg a = some (Option.get _ ha) := (Option.some_get ha).symm
      (⟨(splitHMsg a).1.toNat, ((decodeHMsg_some_iff a _).mp hdec).1⟩,
       Option.get _ ha, (splitHMsg a).2.2)
    invFun := fun ⟨g, d, rest⟩ =>
      ⟨splitHMsg.symm (BitVec.ofNat 19 g.val, embedGoodDigest d, rest), by
        rw [decodeHMsg_splitHMsg_symm]; rfl⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      have hdec : decodeHMsg a = some (Option.get _ ha) := (Option.some_get ha).symm
      obtain ⟨_, hraw⟩ := (decodeHMsg_some_iff a _).mp hdec
      have hgate : BitVec.ofNat 19 (splitHMsg a).1.toNat = (splitHMsg a).1 := by
        apply BitVec.eq_of_toNat_eq; simp
      have hpair : (BitVec.ofNat 19 (splitHMsg a).1.toNat, embedGoodDigest (Option.get _ ha), (splitHMsg a).2.2) = splitHMsg a :=
        Prod.ext hgate (Prod.ext hraw.symm rfl)
      rw [hpair, splitHMsg.symm_apply_apply]
    right_inv := fun ⟨g, d, rest⟩ => by
      have hd := decodeHMsg_splitHMsg_symm g d rest
      apply Prod.ext
      · apply Fin.ext; dsimp only
        rw [splitHMsg.apply_symm_apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans g.isLt (by decide))]
      · apply Prod.ext
        · dsimp only; exact Option.some.inj ((Option.some_get _).trans hd)
        · dsimp only; rw [splitHMsg.apply_symm_apply]
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      card_goodDigest, card_bitVec_any]
  have hre : G_NUM * (2 ^ 88 * WCT_M_A ^ 2 * WCT_M_B ^ 3 * 2 ^ 70) =
      G_NUM * 2 ^ 158 * WCT_M_A ^ 2 * WCT_M_B ^ 3 := by ring
  exact hre

/-! ### 3. Generic Lexicographic Unranking + 2-Shape WCT Unranking (Shapes A & B) -/

def wctUnrankStepGen (wc m_rem rem r d : Nat) : Nat → Nat × Nat
  | 0 => (d, r)
  | fuel + 1 =>
    let c := if d ≤ rem then dpBounded wc m_rem (rem - d) else 0
    if r < c then (d, r)
    else wctUnrankStepGen wc m_rem rem (r - c) (d + 1) fuel

private theorem wctUnrankStepGen_spec (wc m rem : Nat) :
    ∀ (fuel d r : Nat), d + fuel = wc →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then dpBounded wc m (rem - (d + k)) else 0) →
      let p := wctUnrankStepGen wc m rem r d fuel
      d ≤ p.1 ∧ p.1 < wc ∧ p.1 ≤ rem ∧ p.2 < dpBounded wc m (rem - p.1) ∧
        r = p.2 + ∑ k ∈ Finset.range (p.1 - d), dpBounded wc m (rem - (d + k)) := by
  intro fuel
  induction fuel with
  | zero => intro d r _ hr; simp at hr
  | succ fuel ih =>
    intro d r hdf hr
    rw [Finset.sum_range_succ'] at hr
    simp only [Nat.add_zero] at hr
    unfold wctUnrankStepGen
    by_cases hlt : r < (if d ≤ rem then dpBounded wc m (rem - d) else 0)
    · simp only [hlt, ↓reduceIte]
      have hdrem : d ≤ rem := by by_contra h; simp [h] at hlt
      simp only [hdrem, ↓reduceIte] at hlt
      exact ⟨le_rfl, by omega, hdrem, hlt, by simp⟩
    · simp only [hlt, ↓reduceIte]
      set c := if d ≤ rem then dpBounded wc m (rem - d) else 0
      have hrc : r - c < ∑ k ∈ Finset.range fuel,
          if d + 1 + k ≤ rem then dpBounded wc m (rem - (d + 1 + k)) else 0 := by
        have hsum : (∑ k ∈ Finset.range fuel, if d + (k + 1) ≤ rem then dpBounded wc m (rem - (d + (k + 1))) else 0) =
            ∑ k ∈ Finset.range fuel, if d + 1 + k ≤ rem then dpBounded wc m (rem - (d + 1 + k)) else 0 := by
          apply Finset.sum_congr rfl; intro k _; rw [show d + (k + 1) = d + 1 + k by omega]
        omega
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (d + 1) (r - c) (by omega) hrc
      refine ⟨by omega, h2, h3, h4, ?_⟩
      have hdrem : d ≤ rem := by omega
      have hc : c = dpBounded wc m (rem - d) := by simp [c, hdrem]
      have hsub : (wctUnrankStepGen wc m rem (r - c) (d + 1) fuel).1 - d =
          ((wctUnrankStepGen wc m rem (r - c) (d + 1) fuel).1 - (d + 1)) + 1 := by omega
      rw [hsub, Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hshift : (∑ k ∈ Finset.range ((wctUnrankStepGen wc m rem (r - c) (d + 1) fuel).1 - (d + 1)),
          dpBounded wc m (rem - (d + (k + 1)))) =
          ∑ k ∈ Finset.range ((wctUnrankStepGen wc m rem (r - c) (d + 1) fuel).1 - (d + 1)),
            dpBounded wc m (rem - (d + 1 + k)) := by
        apply Finset.sum_congr rfl; intro k _; rw [show d + (k + 1) = d + 1 + k by omega]
      rw [hshift]; omega

def wctUnrankRecGen (wc : Nat) : (m : Nat) → (rem r : Nat) → Fin m → Nat
  | 0, _, _, i => Fin.elim0 i
  | 1, rem, _, _ => rem
  | m + 2, rem, r, i =>
    let (d, r') := wctUnrankStepGen wc (m + 1) rem r 0 wc
    if h : i.val = 0 then d
    else wctUnrankRecGen wc (m + 1) (rem - d) r' ⟨i.val - 1, by omega⟩

def wctRankRecGen (wc : Nat) : (m : Nat) → (rem : Nat) → (Fin m → Nat) → Nat
  | 0, _, _ => 0
  | 1, _, _ => 0
  | m + 2, rem, v =>
    let d := v 0
    (∑ k ∈ Finset.range d, dpBounded wc (m + 1) (rem - k)) +
      wctRankRecGen wc (m + 1) (rem - d) (fun j => v j.succ)

private theorem wctUnrankRecGen_spec (wc : Nat) : ∀ (m rem r : Nat),
    r < dpBounded wc m rem →
    (∀ i : Fin m, wctUnrankRecGen wc m rem r i < wc) ∧
    (∑ i : Fin m, wctUnrankRecGen wc m rem r i) = rem ∧
    wctRankRecGen wc m rem (wctUnrankRecGen wc m rem r) = r := by
  intro m
  induction m with
  | zero =>
    intro rem r hr
    cases rem with
    | zero => simp [dpBounded] at hr; exact ⟨fun i => Fin.elim0 i, by simp, by simp [wctRankRecGen, hr]⟩
    | succ rem => simp [dpBounded] at hr
  | succ m ih =>
    cases m with
    | zero =>
      intro rem r hr
      have hdp : dpBounded wc 1 rem = if rem < wc then 1 else 0 := by
        simp only [dpBounded, convSpec]
        by_cases h : rem < wc
        · rw [Finset.sum_eq_single rem]
          · simp [h]
          · intro b hb hne; by_cases hle : b ≤ rem
            · simp [hle, show rem - b ≠ 0 by omega]
            · simp [hle]
          · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr h)
        · simp only [h, ↓reduceIte]
          apply Finset.sum_eq_zero; intro b hb
          have hbw : b < wc := Finset.mem_range.mp hb
          simp [show b ≤ rem by omega, show rem - b ≠ 0 by omega]
      rw [hdp] at hr
      have hlt : rem < wc := by by_contra hc; simp [hc] at hr
      simp only [hlt, ↓reduceIte] at hr
      have hr0 : r = 0 := by omega
      exact ⟨fun _ => hlt, by simp [wctUnrankRecGen], by simp [wctRankRecGen, hr0]⟩
    | succ m' =>
      intro rem r hr
      have hst := wctUnrankStepGen_spec wc (m' + 1) rem wc 0 r (by omega)
        (by simpa [dpBounded, convSpec] using hr)
      set p := wctUnrankStepGen wc (m' + 1) rem r 0 wc
      obtain ⟨_, hp1w, hp1rem, hp2, hreq⟩ := hst
      obtain ⟨ih_lt, ih_sum, ih_rank⟩ := ih (rem - p.1) p.2 hp2
      have h0 : wctUnrankRecGen wc (m' + 2) rem r 0 = p.1 := by simp [wctUnrankRecGen, p]
      have hsucc : ∀ j : Fin (m' + 1), wctUnrankRecGen wc (m' + 2) rem r j.succ =
          wctUnrankRecGen wc (m' + 1) (rem - p.1) p.2 j := by
        intro j; simp [wctUnrankRecGen, p]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => by rw [hsucc j]; exact ih_lt j) i
        rw [h0]; exact hp1w
      · rw [Fin.sum_univ_succ, h0]
        simp_rw [hsucc]
        rw [ih_sum]; omega
      · simp only [wctRankRecGen, h0]
        simp_rw [hsucc]
        rw [ih_rank]
        simp only [Nat.sub_zero, Nat.zero_add] at hreq
        omega

/-! #### Shape A (`L_c = 4, w_c = 32, V_c = 43, M_A = 13,724, hiCap = 3`) -/

abbrev WctDigitsA := Fin 4 → Fin 32

def wctSumA (v : WctDigitsA) : Nat := ∑ i : Fin 4, (v i).val

def wctOddCountA (v : WctDigitsA) : Nat :=
  (Finset.univ.filter fun i : Fin 4 => (v i).val % 2 = 0).card

def wctCntAFast : Nat → List Nat
  | 0 => 1 :: List.replicate WCT_VC_A 0
  | m + 1 => convWin WCT_WC_A WCT_VC_A (wctCntAFast m)

private theorem wctCntAFast_eq_iter (m : Nat) :
    wctCntAFast m = Nat.iterate (convWin WCT_WC_A WCT_VC_A) m (1 :: List.replicate WCT_VC_A 0) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [wctCntAFast, ih, Function.iterate_succ_apply']

theorem wctCntAFast_spec (m s : Nat) (hs : s ≤ WCT_VC_A) :
    (wctCntAFast m).getD s 0 = dpBounded WCT_WC_A m s := by
  rw [wctCntAFast_eq_iter]
  exact (convWin_iter_spec WCT_WC_A WCT_VC_A (by decide) m).2 s hs

theorem wctCntA_4_43 : dpBounded WCT_WC_A 4 WCT_VC_A = WCT_M_A := by
  rw [← wctCntAFast_spec 4 WCT_VC_A le_rfl]; rfl

def wctUnrankA (r : Fin WCT_M_A) : WctDigitsA :=
  fun i => ⟨wctUnrankRecGen WCT_WC_A 4 WCT_VC_A r.val i,
    (wctUnrankRecGen_spec WCT_WC_A 4 WCT_VC_A r.val (by rw [wctCntA_4_43]; exact r.isLt)).1 i⟩

theorem wctUnrankA_sum (r : Fin WCT_M_A) : wctSumA (wctUnrankA r) = WCT_VC_A :=
  (wctUnrankRecGen_spec WCT_WC_A 4 WCT_VC_A r.val (by rw [wctCntA_4_43]; exact r.isLt)).2.1

theorem wctUnrankA_inj : Function.Injective wctUnrankA := by
  intro r1 r2 h
  apply Fin.ext
  have h1 := (wctUnrankRecGen_spec WCT_WC_A 4 WCT_VC_A r1.val (by rw [wctCntA_4_43]; exact r1.isLt)).2.2
  have h2 := (wctUnrankRecGen_spec WCT_WC_A 4 WCT_VC_A r2.val (by rw [wctCntA_4_43]; exact r2.isLt)).2.2
  have hfun : wctUnrankRecGen WCT_WC_A 4 WCT_VC_A r1.val = wctUnrankRecGen WCT_WC_A 4 WCT_VC_A r2.val := by
    funext i; exact congrArg Fin.val (congrFun h i)
  rw [← h1, ← h2, hfun]

theorem wctUnrankA_odd_le (r : Fin WCT_M_A) : wctOddCountA (wctUnrankA r) ≤ WCT_HI_CAP_A := by
  have hsum : wctSumA (wctUnrankA r) = 43 := wctUnrankA_sum r
  have hmod : wctSumA (wctUnrankA r) % 2 = (∑ i : Fin 4, (wctUnrankA r i).val % 2) % 2 := by
    unfold wctSumA; rw [Finset.sum_nat_mod]
  have hodd : (∑ i : Fin 4, (wctUnrankA r i).val % 2) =
      (Finset.univ.filter fun i : Fin 4 => (wctUnrankA r i).val % 2 ≠ 0).card := by
    rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro i _
    have hlt : (wctUnrankA r i).val % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h0 : (wctUnrankA r i).val % 2 = 0
    · simp [h0]
    · simp [h0]; omega
  have hcomp : wctOddCountA (wctUnrankA r) +
      (Finset.univ.filter fun i : Fin 4 => (wctUnrankA r i).val % 2 ≠ 0).card = 4 := by
    unfold wctOddCountA
    simpa using card_filter_add_not (Finset.univ : Finset (Fin 4)) (fun i : Fin 4 => (wctUnrankA r i).val % 2 = 0)
  unfold WCT_HI_CAP_A
  omega

/-! #### Shape B (`L_c = 5, w_c = 24, V_c = 35, M_B = 75,426, hiCap = 4`) -/

abbrev WctDigitsB := Fin 5 → Fin 24

def wctSumB (v : WctDigitsB) : Nat := ∑ i : Fin 5, (v i).val

def wctOddCountB (v : WctDigitsB) : Nat :=
  (Finset.univ.filter fun i : Fin 5 => (v i).val % 2 = 0).card

def wctCntBFast : Nat → List Nat
  | 0 => 1 :: List.replicate WCT_VC_B 0
  | m + 1 => convWin WCT_WC_B WCT_VC_B (wctCntBFast m)

private theorem wctCntBFast_eq_iter (m : Nat) :
    wctCntBFast m = Nat.iterate (convWin WCT_WC_B WCT_VC_B) m (1 :: List.replicate WCT_VC_B 0) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [wctCntBFast, ih, Function.iterate_succ_apply']

theorem wctCntBFast_spec (m s : Nat) (hs : s ≤ WCT_VC_B) :
    (wctCntBFast m).getD s 0 = dpBounded WCT_WC_B m s := by
  rw [wctCntBFast_eq_iter]
  exact (convWin_iter_spec WCT_WC_B WCT_VC_B (by decide) m).2 s hs

theorem wctCntB_5_35 : dpBounded WCT_WC_B 5 WCT_VC_B = WCT_M_B := by
  rw [← wctCntBFast_spec 5 WCT_VC_B le_rfl]; rfl

def wctUnrankB (r : Fin WCT_M_B) : WctDigitsB :=
  fun i => ⟨wctUnrankRecGen WCT_WC_B 5 WCT_VC_B r.val i,
    (wctUnrankRecGen_spec WCT_WC_B 5 WCT_VC_B r.val (by rw [wctCntB_5_35]; exact r.isLt)).1 i⟩

theorem wctUnrankB_sum (r : Fin WCT_M_B) : wctSumB (wctUnrankB r) = WCT_VC_B :=
  (wctUnrankRecGen_spec WCT_WC_B 5 WCT_VC_B r.val (by rw [wctCntB_5_35]; exact r.isLt)).2.1

theorem wctUnrankB_inj : Function.Injective wctUnrankB := by
  intro r1 r2 h
  apply Fin.ext
  have h1 := (wctUnrankRecGen_spec WCT_WC_B 5 WCT_VC_B r1.val (by rw [wctCntB_5_35]; exact r1.isLt)).2.2
  have h2 := (wctUnrankRecGen_spec WCT_WC_B 5 WCT_VC_B r2.val (by rw [wctCntB_5_35]; exact r2.isLt)).2.2
  have hfun : wctUnrankRecGen WCT_WC_B 5 WCT_VC_B r1.val = wctUnrankRecGen WCT_WC_B 5 WCT_VC_B r2.val := by
    funext i; exact congrArg Fin.val (congrFun h i)
  rw [← h1, ← h2, hfun]

theorem wctUnrankB_odd_le (r : Fin WCT_M_B) : wctOddCountB (wctUnrankB r) ≤ WCT_HI_CAP_B := by
  have hsum : wctSumB (wctUnrankB r) = 35 := wctUnrankB_sum r
  have hmod : wctSumB (wctUnrankB r) % 2 = (∑ i : Fin 5, (wctUnrankB r i).val % 2) % 2 := by
    unfold wctSumB; rw [Finset.sum_nat_mod]
  have hodd : (∑ i : Fin 5, (wctUnrankB r i).val % 2) =
      (Finset.univ.filter fun i : Fin 5 => (wctUnrankB r i).val % 2 ≠ 0).card := by
    rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro i _
    have hlt : (wctUnrankB r i).val % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h0 : (wctUnrankB r i).val % 2 = 0
    · simp [h0]
    · simp [h0]; omega
  have hcomp : wctOddCountB (wctUnrankB r) +
      (Finset.univ.filter fun i : Fin 5 => (wctUnrankB r i).val % 2 ≠ 0).card = 5 := by
    unfold wctOddCountB
    simpa using card_filter_add_not (Finset.univ : Finset (Fin 5)) (fun i : Fin 5 => (wctUnrankB r i).val % 2 = 0)
  unfold WCT_HI_CAP_B
  omega

/-! #### Unified 2-Shape WCT Unranking Helper -/

def wctUnrankFun (j : Nat) (r : Fin (wctM j)) : Nat → Nat :=
  if hj : j < 2 then
    let rA : Fin WCT_M_A := Fin.cast (by simp [wctM, hj]) r
    fun ci => if h : ci < WCT_LC_A then (wctUnrankA rA ⟨ci, h⟩).val else 0
  else
    let rB : Fin WCT_M_B := Fin.cast (by simp [wctM, hj]) r
    fun ci => if h : ci < WCT_LC_B then (wctUnrankB rB ⟨ci, h⟩).val else 0

theorem wctUnrankFun_lt (j : Nat) (r : Fin (wctM j)) {ci : Nat} (hci : ci < wctLc j) :
    wctUnrankFun j r ci < wctWc j := by
  unfold wctUnrankFun
  split_ifs with hj
  · simp only [wctLc, wctWc, hj, ↓reduceIte] at hci ⊢
    rw [dif_pos hci]
    exact (wctUnrankA _ ⟨ci, hci⟩).isLt
  · simp only [wctLc, wctWc, hj, ↓reduceIte] at hci ⊢
    rw [dif_pos hci]
    exact (wctUnrankB _ ⟨ci, hci⟩).isLt

private theorem sum_range_dite_fin' {n : Nat} (f : Fin n → Nat) :
    (∑ i ∈ Finset.range n, if h : i < n then f ⟨i, h⟩ else 0) = ∑ i : Fin n, f i := by
  symm
  have h1 : (∑ i : Fin n, f i) = ∑ i : Fin n, (if h : i.val < n then f ⟨i.val, h⟩ else 0) :=
    Finset.sum_congr rfl (fun i _ => by simp)
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => if h : i < n then f ⟨i, h⟩ else 0) n]

theorem wctUnrankFun_sum (j : Nat) (r : Fin (wctM j)) :
    (∑ ci ∈ Finset.range (wctLc j), wctUnrankFun j r ci) = wctVc j := by
  unfold wctUnrankFun wctLc wctVc
  split_ifs with hj
  · let rA : Fin WCT_M_A := Fin.cast (by simp [wctM, hj]) r
    change (∑ ci ∈ Finset.range 4, if h : ci < 4 then (wctUnrankA rA ⟨ci, h⟩).val else 0) = WCT_VC_A
    rw [sum_range_dite_fin' (fun i : Fin 4 => (wctUnrankA rA i).val)]
    exact wctUnrankA_sum rA
  · let rB : Fin WCT_M_B := Fin.cast (by simp [wctM, hj]) r
    change (∑ ci ∈ Finset.range 5, if h : ci < 5 then (wctUnrankB rB ⟨ci, h⟩).val else 0) = WCT_VC_B
    rw [sum_range_dite_fin' (fun i : Fin 5 => (wctUnrankB rB i).val)]
    exact wctUnrankB_sum rB

private theorem card_range_filter_eq_fin {n : Nat} (P : Fin n → Prop) [DecidablePred P] :
    ((Finset.range n).filter fun i => if h : i < n then P ⟨i, h⟩ else False).card =
      (Finset.univ.filter P).card := by
  apply Finset.card_bij (fun i hi => ⟨i, Finset.mem_range.mp (Finset.mem_filter.mp hi).1⟩)
  · intro i hi
    have hmem := Finset.mem_filter.mp hi
    have hlt : i < n := Finset.mem_range.mp hmem.1
    simpa [hlt] using hmem.2
  · intro a _ b _ h; exact congrArg Fin.val h
  · intro x hx
    refine ⟨x.val, ?_, Fin.eta x x.isLt⟩
    simp only [Finset.mem_filter, Finset.mem_range, x.isLt, true_and, ↓reduceDIte]
    exact (Finset.mem_filter.mp hx).2

theorem wctUnrankFun_odd_le (j : Nat) (r : Fin (wctM j)) :
    ((Finset.range (wctLc j)).filter fun ci => wctUnrankFun j r ci % 2 = 0).card ≤ wctHiCap j := by
  unfold wctUnrankFun wctLc wctHiCap
  split_ifs with hj
  · let rA : Fin WCT_M_A := Fin.cast (by simp [wctM, hj]) r
    have hfilt : ((Finset.range 4).filter fun ci =>
        (if h : ci < 4 then (wctUnrankA rA ⟨ci, h⟩).val else 0) % 2 = 0) =
        ((Finset.range 4).filter fun ci => if h : ci < 4 then (wctUnrankA rA ⟨ci, h⟩).val % 2 = 0 else False) := by
      ext ci; simp only [Finset.mem_filter, Finset.mem_range]
      by_cases h : ci < 4 <;> simp [h]
    change ((Finset.range 4).filter fun ci =>
      (if h : ci < 4 then (wctUnrankA rA ⟨ci, h⟩).val else 0) % 2 = 0).card ≤ WCT_HI_CAP_A
    rw [hfilt, card_range_filter_eq_fin (fun i : Fin 4 => (wctUnrankA rA i).val % 2 = 0)]
    exact wctUnrankA_odd_le rA
  · let rB : Fin WCT_M_B := Fin.cast (by simp [wctM, hj]) r
    have hfilt : ((Finset.range 5).filter fun ci =>
        (if h : ci < 5 then (wctUnrankB rB ⟨ci, h⟩).val else 0) % 2 = 0) =
        ((Finset.range 5).filter fun ci => if h : ci < 5 then (wctUnrankB rB ⟨ci, h⟩).val % 2 = 0 else False) := by
      ext ci; simp only [Finset.mem_filter, Finset.mem_range]
      by_cases h : ci < 5 <;> simp [h]
    change ((Finset.range 5).filter fun ci =>
      (if h : ci < 5 then (wctUnrankB rB ⟨ci, h⟩).val else 0) % 2 = 0).card ≤ WCT_HI_CAP_B
    rw [hfilt, card_range_filter_eq_fin (fun i : Fin 5 => (wctUnrankB rB i).val % 2 = 0)]
    exact wctUnrankB_odd_le rB

end ShrincsGolfCandidate.Wct5.Codebook
