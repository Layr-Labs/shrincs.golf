import ShrincsGolfCandidate.Bgs4.Params
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Bgs4-S1 (`Bgs4_S1_H37_b0_2998`) Codebooks: 3-Kind WOTS+C, 1-Block 4×64b `H_msg`, and BGS-CC Unranking

Zero-`sorry`, zero-`bv_decide`, zero-`native_decide` proofs for:
1. Shared 1D sliding-window convolution `convWin` and bounded-radix cardinality `card_fin_sum_eq`.
2. Heterogeneous `d = 4` two-word WOTS+C (`WotsDigits := Fin 23 → Fin 80`, non-dependent):
   - layers `0, 1`: `(23, 37, 379)`, `12 + 11` base-37 digits (`N_HT_0 = 7217079617193183482208132574043570`)
   - layer `2`: `(20, 67, 607)`, `10 + 10` base-67 digits (`N_HT_2 = 12673824905431224857281805303312040`)
   - layer `3`: `(19, 80, 684)`, `10 + 9` base-80 digits (`N_HT_3 = 4584621918156887752168067302466970`)
3. Zero-cross-word 4×64-bit `H_msg` digest (`blocks = 1`):
   - `W0`: `gate27 < 1384` (`[0..27)`) | `pos` (`[27..64)`, `37b`)
   - `W1`: `leaves[0..7]` (`6b` each, `[0..48)`) | `uIdx` (`6b`, `[48..54)`) | unused (`10b`, `[54..64)`)
   - `W2, W3`: each `< BGS_LIM4 = 34347 * 4814^4`, unpacking `4 + 4` exact uniform base-`4814` ranks
   - Exact bijection `decodeHMsgEquiv : {a // (decodeHMsg a).isSome} ≃ GoodDigest × HMsgFiber`
     with uniform multiplicity `HMSG_MULT = 1384 * 2^10 * 34347^2 = 1671912970297344`.
4. Variable-capacity BGS-CC suffix DP `bgsDp` (`c = [2, 4, 4, 4, 4, 4, 5], E = 11, N = 4814`) and
   bijective lexicographic unranking `bgsUnrank : Fin 4814 → BgsDigits` (`bgsUnrankEquiv`).
-/

namespace ShrincsGolfCandidate.Bgs4.Codebook

open ShrincsGolf ShrincsGolfCandidate.Bgs4
open scoped BigOperators

/-! ### 0. Shared 1D Sliding-Window Convolution & Little-Endian Radix Engine -/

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

theorem card_bitVec_any (n : Nat) [inst : Fintype (BitVec n)] :
    @Fintype.card (BitVec n) inst = 2 ^ n := by
  rw [Subsingleton.elim inst (@FinEnum.instFintype (BitVec n) (FinEnum.instBitVec n))]
  exact Fintype.card_bitVec n

/-! ### 1. Heterogeneous 3-Kind Two-Word WOTS+C (`Fin 23 → Fin 80`) -/

abbrev WotsDigits := Fin 23 → Fin 80

def wotsSum (v : WotsDigits) : Nat := ∑ i : Fin 23, (v i).val

theorem htL_eq_l0_add_l1 (l : Nat) : htL l = htL0 l + htL1 l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htL, htL0, htL1]

theorem htL_le_23 (l : Nat) : htL l ≤ 23 := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htL]

theorem htW_pos (l : Nat) : 0 < htW l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htW]

theorem htW_le_80 (l : Nat) : htW l ≤ 80 := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htW]

theorem wots_cap0 (l : Nat) : htW l ^ htL0 l ≤ 2 ^ 64 := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp only [htW, htL0, htL]; decide

theorem wots_cap1 (l : Nat) : htW l ^ htL1 l ≤ 2 ^ 64 := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp only [htW, htL1, htL]; decide

/-- Valid layer-`l` WOTS+C codewords: digits `< htW l`, zero at `i ≥ htL l`, digit sum `htV l`. -/
def wotsValid (l : Nat) (v : WotsDigits) : Prop :=
  (∀ i : Fin 23, (v i).val < htW l) ∧ (∀ i : Fin 23, htL l ≤ i.val → (v i).val = 0) ∧
    wotsSum v = htV l

instance (l : Nat) : DecidablePred (wotsValid l) := fun v => by
  unfold wotsValid; infer_instance

/-- Digit `i` of the layer-`l` decode of `ans` (`0` at and beyond `htL l`). -/
def wotsDigitNat (l : Nat) (ans : BitVec 256) (i : Nat) : Nat :=
  if i < htL0 l then ((ans.extractLsb' 0 64).toNat / htW l ^ i) % htW l
  else if i < htL l then ((ans.extractLsb' 64 64).toNat / htW l ^ (i - htL0 l)) % htW l
  else 0

theorem wotsDigitNat_lt (l : Nat) (ans : BitVec 256) (i : Nat) : wotsDigitNat l ans i < htW l := by
  unfold wotsDigitNat
  split_ifs
  · exact Nat.mod_lt _ (htW_pos l)
  · exact Nat.mod_lt _ (htW_pos l)
  · exact htW_pos l

def extractWotsDigit (l : Nat) (ans : BitVec 256) (i : Fin 23) : Fin 80 :=
  ⟨wotsDigitNat l ans i.val, lt_of_lt_of_le (wotsDigitNat_lt l ans i.val) (htW_le_80 l)⟩

def decodeWots (l : Nat) (ans : BitVec 256) : Option WotsDigits :=
  if (ans.extractLsb' 0 64).toNat < htW l ^ htL0 l ∧
      (ans.extractLsb' 64 64).toNat < htW l ^ htL1 l then
    let v : WotsDigits := extractWotsDigit l ans
    if wotsSum v = htV l then some v else none
  else none

/-- Natural-number view of a digit vector (`0` outside `Fin 23`). -/
def wotsNat (v : WotsDigits) (i : Nat) : Nat := if h : i < 23 then (v ⟨i, h⟩).val else 0

def encodeWotsLo (l : Nat) (v : WotsDigits) : BitVec 64 :=
  BitVec.ofNat 64 (wordNat (htW l) (htL0 l) (wotsNat v))

def encodeWotsHi (l : Nat) (v : WotsDigits) : BitVec 64 :=
  BitVec.ofNat 64 (wordNat (htW l) (htL1 l) (fun i => wotsNat v (htL0 l + i)))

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
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem hi64_of_lo128 (ans : BitVec 256) :
    (ans.extractLsb' 0 128).extractLsb' 64 64 = ans.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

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

private theorem l0_lt_23 (l : Nat) {i : Nat} (hi : i < htL0 l) : i < 23 := by
  have h := htL_le_23 l; rw [htL_eq_l0_add_l1] at h; omega

private theorem l0l1_lt_23 (l : Nat) {i : Nat} (hi : i < htL1 l) : htL0 l + i < 23 := by
  have h := htL_le_23 l; rw [htL_eq_l0_add_l1] at h; omega

theorem decodeWots_some_iff (l : Nat) (ans : BitVec 256) (v : WotsDigits) :
    decodeWots l ans = some v ↔ ans.extractLsb' 0 128 = encodeWots l v ∧ wotsValid l v := by
  have hb := htW_pos l
  have hL := htL_eq_l0_add_l1 l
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
        have hsum0 : wordNat (htW l) (htL0 l) (wotsNat (extractWotsDigit l ans)) =
            (ans.extractLsb' 0 64).toNat := by
          conv_rhs => rw [← wordNat_reconstruct (htW l) (htL0 l) _ hb htop.1]
          unfold wordNat
          apply Finset.sum_congr rfl; intro i hi
          have hi' : i < htL0 l := Finset.mem_range.mp hi
          simp [wotsNat, l0_lt_23 l hi', extractWotsDigit, wotsDigitNat, hi']
        rw [hsum0, Nat.mod_eq_of_lt (BitVec.isLt _)]
      · rw [hi64_of_lo128]; apply BitVec.eq_of_toNat_eq
        rw [encodeWotsHi, BitVec.toNat_ofNat]
        have hsum1 : wordNat (htW l) (htL1 l)
            (fun i => wotsNat (extractWotsDigit l ans) (htL0 l + i)) =
            (ans.extractLsb' 64 64).toNat := by
          conv_rhs => rw [← wordNat_reconstruct (htW l) (htL1 l) _ hb htop.2]
          unfold wordNat
          apply Finset.sum_congr rfl; intro i hi
          have hi' : i < htL1 l := Finset.mem_range.mp hi
          have hge : ¬ (htL0 l + i < htL0 l) := by omega
          have hlt : htL0 l + i < htL l := by omega
          simp [wotsNat, l0l1_lt_23 l hi', extractWotsDigit, wotsDigitNat, hge, hlt]
        rw [hsum1, Nat.mod_eq_of_lt (BitVec.isLt _)]
    · intro i hi
      show wotsDigitNat l ans i.val = 0
      unfold wotsDigitNat
      rw [if_neg (by omega), if_neg (by omega)]
  · rintro ⟨henc, hval⟩
    have hf0 : ∀ i < htL0 l, wotsNat v i < htW l := by
      intro i hi; simp only [wotsNat, l0_lt_23 l hi, dif_pos]; exact hval.1 _
    have hf1 : ∀ i < htL1 l, wotsNat v (htL0 l + i) < htW l := by
      intro i hi; simp only [wotsNat, l0l1_lt_23 l hi, dif_pos]; exact hval.1 _
    have hlt0 := wordNat_lt (htW l) (htL0 l) (wotsNat v) hf0
    have hlt1 := wordNat_lt (htW l) (htL1 l) _ hf1
    have hw0 : (ans.extractLsb' 0 64).toNat = wordNat (htW l) (htL0 l) (wotsNat v) := by
      rw [← lo64_of_lo128, henc, encodeWots_extract_lo, encodeWotsLo, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt_of_lt_of_le hlt0 (wots_cap0 l))]
    have hw1 : (ans.extractLsb' 64 64).toNat =
        wordNat (htW l) (htL1 l) (fun i => wotsNat v (htL0 l + i)) := by
      rw [← hi64_of_lo128, henc, encodeWots_extract_hi, encodeWotsHi, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (lt_of_lt_of_le hlt1 (wots_cap1 l))]
    have htop0 : (ans.extractLsb' 0 64).toNat < htW l ^ htL0 l := by rw [hw0]; exact hlt0
    have htop1 : (ans.extractLsb' 64 64).toNat < htW l ^ htL1 l := by rw [hw1]; exact hlt1
    have hex : extractWotsDigit l ans = v := by
      funext i
      apply Fin.ext
      show wotsDigitNat l ans i.val = (v i).val
      unfold wotsDigitNat
      split_ifs with h0 h1
      · rw [hw0, wordNat_digit _ _ hb _ hf0 h0]
        simp [wotsNat, i.isLt]
      · rw [hw1, wordNat_digit _ _ hb _ hf1 (by omega : i.val - htL0 l < htL1 l)]
        simp [wotsNat, show htL0 l + (i.val - htL0 l) = i.val by omega, i.isLt]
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
    (h2 : wotsValid l v2) (hle : ∀ i : Fin 23, (v2 i).val ≤ (v1 i).val) : v1 = v2 := by
  have heq : ∑ i ∈ (Finset.univ : Finset (Fin 23)), (v2 i).val =
             ∑ i ∈ (Finset.univ : Finset (Fin 23)), (v1 i).val := h2.2.2.trans h1.2.2.symm
  have hpt := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp heq
  funext i
  exact Fin.ext (hpt i (Finset.mem_univ i)).symm

/-- Exact per-layer WOTS+C codeword counts. -/
def N_HT_0 : Nat := 7217079617193183482208132574043570
def N_HT_2 : Nat := 12673824905431224857281805303312040
def N_HT_3 : Nat := 4584621918156887752168067302466970

def N_HT (l : Nat) : Nat :=
  if l < 2 then N_HT_0 else if l = 2 then N_HT_2 else N_HT_3

def dpWotsFast (w V : Nat) : Nat → List Nat
  | 0 => 1 :: List.replicate V 0
  | k + 1 => convWin w V (dpWotsFast w V k)

private theorem dpWotsFast_eq_iter (w V k : Nat) :
    dpWotsFast w V k = Nat.iterate (convWin w V) k (1 :: List.replicate V 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dpWotsFast, ih, Function.iterate_succ_apply']

set_option maxRecDepth 20000 in
private theorem dpWotsFast_0 : (dpWotsFast 37 379 23).getD 379 0 = N_HT_0 := rfl

set_option maxRecDepth 25000 in
private theorem dpWotsFast_2 : (dpWotsFast 67 607 20).getD 607 0 = N_HT_2 := rfl

set_option maxRecDepth 25000 in
private theorem dpWotsFast_3 : (dpWotsFast 80 684 19).getD 684 0 = N_HT_3 := rfl

theorem dpBounded_0 : dpBounded 37 23 379 = N_HT_0 := by
  have h := (convWin_iter_spec 37 379 (by decide) 23).2 379 le_rfl
  rw [← dpWotsFast_eq_iter 37 379 23, dpWotsFast_0] at h
  exact h.symm

theorem dpBounded_2 : dpBounded 67 20 607 = N_HT_2 := by
  have h := (convWin_iter_spec 67 607 (by decide) 20).2 607 le_rfl
  rw [← dpWotsFast_eq_iter 67 607 20, dpWotsFast_2] at h
  exact h.symm

theorem dpBounded_3 : dpBounded 80 19 684 = N_HT_3 := by
  have h := (convWin_iter_spec 80 684 (by decide) 19).2 684 le_rfl
  rw [← dpWotsFast_eq_iter 80 684 19, dpWotsFast_3] at h
  exact h.symm

private theorem wotsSum_eq_prefix (L : Nat) (hL : L ≤ 23) (v : WotsDigits)
    (hzero : ∀ i : Fin 23, L ≤ i.val → (v i).val = 0) :
    wotsSum v = ∑ i : Fin L, (v ⟨i.val, by omega⟩).val := by
  unfold wotsSum
  have h1 : (∑ i : Fin 23, (v i).val) = ∑ i ∈ Finset.range 23, wotsNat v i := by
    rw [← Fin.sum_univ_eq_sum_range (wotsNat v) 23]
    apply Finset.sum_congr rfl; intro i _; simp [wotsNat, i.isLt]
  have h2 : (∑ i : Fin L, (v ⟨i.val, by omega⟩).val) = ∑ i ∈ Finset.range L, wotsNat v i := by
    rw [← Fin.sum_univ_eq_sum_range (wotsNat v) L]
    apply Finset.sum_congr rfl; intro i _; simp [wotsNat, show i.val < 23 by omega]
  rw [h1, h2]
  have h23 : 23 = L + (23 - L) := by omega
  conv_lhs => rw [h23, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range (23 - L), wotsNat v (L + x)) = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    have hx' : L + x < 23 := by have := Finset.mem_range.mp hx; omega
    simp only [wotsNat, hx', ↓reduceDIte]
    exact hzero ⟨L + x, hx'⟩ (Nat.le_add_right L x)
  omega

set_option maxRecDepth 2000 in
/-- Generic cardinality reduction from `Fin 23 → Fin 80` (with zero tail `i ≥ L`) to `Fin L → Fin w`. -/
private theorem card_valid_generic (L w V : Nat) (hL : L ≤ 23) (hw : 0 < w) (hw80 : w ≤ 80) :
    (Finset.univ.filter (fun v : WotsDigits =>
      (∀ i : Fin 23, (v i).val < w) ∧ (∀ i : Fin 23, L ≤ i.val → (v i).val = 0) ∧
        wotsSum v = V)).card = dpBounded w L V := by
  rw [← card_fin_sum_eq w hw L V]
  apply Finset.card_bij
    (fun (v : WotsDigits) _ => fun i : Fin L =>
      (⟨(v ⟨i.val, by omega⟩).val % w, Nat.mod_lt _ hw⟩ : Fin w))
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [← hv.2.2, wotsSum_eq_prefix L hL v hv.2.1]
    apply Finset.sum_congr rfl; intro i _
    exact Nat.mod_eq_of_lt (hv.1 ⟨i.val, by omega⟩)
  · intro v1 hv1 v2 hv2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    funext i
    by_cases hi : i.val < L
    · have hci := congrArg Fin.val (congrFun heq ⟨i.val, hi⟩)
      simp only at hci
      rw [Nat.mod_eq_of_lt (hv1.1 i), Nat.mod_eq_of_lt (hv2.1 i)] at hci
      exact Fin.ext hci
    · exact Fin.ext ((hv1.2.1 i (by omega)).trans (hv2.2.1 i (by omega)).symm)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    let v : WotsDigits := fun i =>
      if h : i.val < L then ⟨(u ⟨i.val, h⟩).val, lt_of_lt_of_le (u ⟨i.val, h⟩).isLt hw80⟩
      else ⟨0, by decide⟩
    have hvzero : ∀ i : Fin 23, L ≤ i.val → (v i).val = 0 := by
      intro i hi; simp only [v, show ¬ (i.val < L) by omega, ↓reduceDIte]
    refine ⟨v, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun i => ?_, hvzero, ?_⟩
      · simp only [v]; split_ifs with h
        · exact (u ⟨i.val, h⟩).isLt
        · exact hw
      · rw [wotsSum_eq_prefix L hL v hvzero, ← hu]
        apply Finset.sum_congr rfl; intro i _; simp [v, i.isLt]
    · funext j; apply Fin.ext; simp [v, j.isLt, Nat.mod_eq_of_lt (u j).isLt]

theorem card_validWots (l : Nat) : (Finset.univ.filter (wotsValid l)).card = N_HT l := by
  match l with
  | 0 =>
    have h := card_valid_generic 23 37 379 (by decide) (by decide) (by decide)
    rw [dpBounded_0] at h
    refine (congrArg Finset.card (Finset.filter_congr fun v _ => ?_)).trans h
    simp [wotsValid, htW, htL, htV]
  | 1 =>
    have h := card_valid_generic 23 37 379 (by decide) (by decide) (by decide)
    rw [dpBounded_0] at h
    refine (congrArg Finset.card (Finset.filter_congr fun v _ => ?_)).trans h
    simp [wotsValid, htW, htL, htV]
  | 2 =>
    have h := card_valid_generic 20 67 607 (by decide) (by decide) (by decide)
    rw [dpBounded_2] at h
    refine (congrArg Finset.card (Finset.filter_congr fun v _ => ?_)).trans h
    simp [wotsValid, htW, htL, htV]
  | k + 3 =>
    have h := card_valid_generic 19 80 684 (by decide) (by decide) (by decide)
    rw [dpBounded_3] at h
    have hN : N_HT (k + 3) = N_HT_3 := by simp [N_HT]
    rw [hN]
    refine (congrArg Finset.card (Finset.filter_congr fun v _ => ?_)).trans h
    simp [wotsValid, htW, htL, htV]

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

/-! ### 2. Zero-Cross-Word 4×64-bit `H_msg` Digest (`blocks = 1`) -/

def HMSG_MULT : Nat := T_GATE * 2 ^ 10 * BGS_Q4 ^ 2  -- 1,671,912,970,297,344

theorem bgsN_pos : 0 < BGS_N := by decide
theorem bgsN4_eq : BGS_N4 = BGS_N ^ 4 := by decide
theorem bgsN4_pos : 0 < BGS_N4 := by decide
theorem bgsLim4_eq : BGS_LIM4 = BGS_Q4 * BGS_N4 := by decide
theorem bgsLim4_lt : BGS_LIM4 < 2 ^ 64 := by decide
theorem bgsGateT_lt : T_GATE < 2 ^ 27 := by decide

/-- Accepted BGS-CC `H_msg` digest (`|GoodDigest| = 2^91 * 4814^8`). -/
structure GoodDigest where
  pos    : BitVec 37
  uIdx   : Fin BGS_O
  leaves : Fin BGS_R → Fin BGS_T
  ranks  : Fin BGS_R → Fin BGS_N
  deriving DecidableEq

/-- Owner tree opened at BGS layer `s ∈ Fin BGS_R`: `uIdx` at layer `0`, `leaves (s - 1)` at `s > 0`. -/
def openOwner (gd : GoodDigest) (s : Fin BGS_R) : Fin BGS_O :=
  if h : s.val = 0 then gd.uIdx else gd.leaves ⟨s.val - 1, by omega⟩

/-- Preimage fiber over each `GoodDigest` (`|HMsgFiber| = HMSG_MULT`). -/
abbrev HMsgFiber := Fin T_GATE × BitVec 10 × Fin BGS_Q4 × Fin BGS_Q4

def goodDigestEquiv :
    GoodDigest ≃ BitVec 37 × Fin BGS_O × (Fin BGS_R → Fin BGS_T) × (Fin BGS_R → Fin BGS_N) where
  toFun gd := (gd.pos, gd.uIdx, gd.leaves, gd.ranks)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype GoodDigest := Fintype.ofEquiv _ goodDigestEquiv.symm

theorem card_goodDigest [inst : Fintype GoodDigest] :
    @Fintype.card GoodDigest inst = 2 ^ 91 * BGS_N ^ 8 := by
  let iPos : Fintype (BitVec 37) := inferInstance
  let iU   : Fintype (Fin BGS_O) := Fin.fintype BGS_O
  let iLf  : Fintype (Fin BGS_R → Fin BGS_T) :=
    @Pi.instFintype (Fin BGS_R) (fun _ => Fin BGS_T) inferInstance (Fin.fintype BGS_R) (fun _ => Fin.fintype BGS_T)
  let iRk  : Fintype (Fin BGS_R → Fin BGS_N) :=
    @Pi.instFintype (Fin BGS_R) (fun _ => Fin BGS_N) inferInstance (Fin.fintype BGS_R) (fun _ => Fin.fintype BGS_N)
  let i34  := @instFintypeProd _ _ iLf iRk
  let i234 := @instFintypeProd _ _ iU i34
  let iAll := @instFintypeProd _ _ iPos i234
  have hgd := @Fintype.card_congr _ _ inst iAll goodDigestEquiv
  rw [hgd]
  have hp1 : @Fintype.card _ iAll = @Fintype.card _ iPos * @Fintype.card _ i234 := @Fintype.card_prod _ _ iPos i234
  have hp2 : @Fintype.card _ i234 = @Fintype.card _ iU * @Fintype.card _ i34 := @Fintype.card_prod _ _ iU i34
  have hp3 : @Fintype.card _ i34 = @Fintype.card _ iLf * @Fintype.card _ iRk := @Fintype.card_prod _ _ iLf iRk
  have hlf : @Fintype.card _ iLf = BGS_T ^ BGS_R := by
    rw [Fintype.card_pi]; simp [Fintype.card_fin]
  have hrk : @Fintype.card _ iRk = BGS_N ^ BGS_R := by
    rw [Fintype.card_pi]; simp [Fintype.card_fin]
  rw [hp1, hp2, hp3, card_bitVec_any, Fintype.card_fin, hlf, hrk]
  change 2 ^ 37 * (64 * (64 ^ 8 * BGS_N ^ 8)) = 2 ^ 91 * BGS_N ^ 8
  have h64 : (64 : Nat) = 2 ^ 6 := rfl
  have hpow : (2 : Nat) ^ 37 * (64 * 64 ^ 8) = 2 ^ 91 := by
    rw [h64, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  rw [← Nat.mul_assoc 64 (64 ^ 8), ← Nat.mul_assoc (2 ^ 37), hpow]

private theorem mul_sq_assoc (a b c : Nat) : a * (b * (c * c)) = a * b * c ^ 2 := by
  rw [← Nat.mul_assoc, ← Nat.pow_two]

theorem card_hMsgFiber [inst : Fintype HMsgFiber] :
    @Fintype.card HMsgFiber inst = HMSG_MULT := by
  let i1 : Fintype (Fin T_GATE) := Fin.fintype T_GATE
  let i2 : Fintype (BitVec 10) := inferInstance
  let i3 : Fintype (Fin BGS_Q4) := Fin.fintype BGS_Q4
  let i4 : Fintype (Fin BGS_Q4) := Fin.fintype BGS_Q4
  let i34 := @instFintypeProd _ _ i3 i4
  let i234 := @instFintypeProd _ _ i2 i34
  let iAll := @instFintypeProd _ _ i1 i234
  have heq : @Fintype.card HMsgFiber inst = @Fintype.card HMsgFiber iAll :=
    congrArg (@Fintype.card HMsgFiber) (Subsingleton.elim inst iAll)
  rw [heq]
  have hp1 : @Fintype.card _ iAll = @Fintype.card _ i1 * @Fintype.card _ i234 := @Fintype.card_prod _ _ i1 i234
  have hp2 : @Fintype.card _ i234 = @Fintype.card _ i2 * @Fintype.card _ i34 := @Fintype.card_prod _ _ i2 i34
  have hp3 : @Fintype.card _ i34 = @Fintype.card _ i3 * @Fintype.card _ i4 := @Fintype.card_prod _ _ i3 i4
  have h1 : @Fintype.card _ i1 = T_GATE := Fintype.card_fin T_GATE
  have h2 : @Fintype.card _ i2 = 2 ^ 10 := card_bitVec_any 10
  have h3 : @Fintype.card _ i3 = BGS_Q4 := Fintype.card_fin BGS_Q4
  rw [hp1, hp2, hp3, h1, h2, h3]
  exact mul_sq_assoc T_GATE (2 ^ 10) BGS_Q4

/-- Extract the 4 little-endian 64-bit words of a 256-bit `H_msg` answer. -/
def hMsgW0 (ans : BitVec 256) : BitVec 64 := ans.extractLsb' 0 64
def hMsgW1 (ans : BitVec 256) : BitVec 64 := ans.extractLsb' 64 64
def hMsgW2 (ans : BitVec 256) : BitVec 64 := ans.extractLsb' 128 64
def hMsgW3 (ans : BitVec 256) : BitVec 64 := ans.extractLsb' 192 64

def extractPos (ans : BitVec 256) : BitVec 37 := ans.extractLsb' 27 37

def extractLeaf (ans : BitVec 256) (s : Fin BGS_R) : Fin BGS_T :=
  ⟨(ans.extractLsb' (64 + 6 * s.val) 6).toNat, (ans.extractLsb' (64 + 6 * s.val) 6).isLt⟩

def extractUIdx (ans : BitVec 256) : Fin BGS_O :=
  ⟨(ans.extractLsb' 112 6).toNat, (ans.extractLsb' 112 6).isLt⟩

def extractRank (ans : BitVec 256) (s : Fin BGS_R) : Fin BGS_N :=
  if s.val < 4 then
    ⟨(((hMsgW2 ans).toNat % BGS_N4) / BGS_N ^ s.val) % BGS_N, Nat.mod_lt _ bgsN_pos⟩
  else
    ⟨(((hMsgW3 ans).toNat % BGS_N4) / BGS_N ^ (s.val - 4)) % BGS_N, Nat.mod_lt _ bgsN_pos⟩

def decodeHMsg (ans : BitVec 256) : Option GoodDigest :=
  if (ans.extractLsb' 0 27).toNat < T_GATE ∧
      (hMsgW2 ans).toNat < BGS_LIM4 ∧
      (hMsgW3 ans).toNat < BGS_LIM4 then
    some {
      pos := extractPos ans
      uIdx := extractUIdx ans
      leaves := extractLeaf ans
      ranks := extractRank ans
    }
  else none

/-- Reconstruct a 64-bit word from quotient `q < BGS_Q4` and 4 base-`BGS_N` digits. -/
def packRankWord (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_N) : BitVec 64 :=
  BitVec.ofNat 64 (q.val * BGS_N4 + wordNat BGS_N 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0))

private theorem packRankWord_val_lt (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_N) :
    q.val * BGS_N4 + wordNat BGS_N 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) < BGS_LIM4 := by
  have hrem : wordNat BGS_N 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) < BGS_N4 := by
    rw [bgsN4_eq]
    apply wordNat_lt BGS_N 4
    intro i hi; simp [hi]
  have hq : q.val + 1 ≤ BGS_Q4 := q.isLt
  rw [bgsLim4_eq]
  calc
    q.val * BGS_N4 + wordNat BGS_N 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0)
      < q.val * BGS_N4 + BGS_N4 := Nat.add_lt_add_left hrem _
    _ = (q.val + 1) * BGS_N4 := by ring
    _ ≤ BGS_Q4 * BGS_N4 := Nat.mul_le_mul_right _ hq

theorem packRankWord_toNat (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_N) :
    (packRankWord q r).toNat =
      q.val * BGS_N4 + wordNat BGS_N 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) := by
  rw [packRankWord, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_trans (packRankWord_val_lt q r) bgsLim4_lt)

theorem packRankWord_lt_lim (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_N) :
    (packRankWord q r).toNat < BGS_LIM4 := by
  rw [packRankWord_toNat]; exact packRankWord_val_lt q r

theorem packRankWord_div (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_N) :
    (packRankWord q r).toNat / BGS_N4 = q.val := by
  rw [packRankWord_toNat]
  have hrem : wordNat BGS_N 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) < BGS_N4 := by
    rw [bgsN4_eq]; exact wordNat_lt BGS_N 4 _ (fun i hi => by simp [hi])
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ bgsN4_pos, Nat.div_eq_of_lt hrem, Nat.zero_add]

theorem packRankWord_mod_digit (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_N) (j : Fin 4) :
    (((packRankWord q r).toNat % BGS_N4) / BGS_N ^ j.val) % BGS_N = (r j).val := by
  rw [packRankWord_toNat]
  have hf : ∀ i < 4, (if h : i < 4 then (r ⟨i, h⟩).val else 0) < BGS_N := fun i hi => by simp [hi]
  have hrem : wordNat BGS_N 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) < BGS_N4 := by
    rw [bgsN4_eq]; exact wordNat_lt BGS_N 4 _ hf
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
  rw [wordNat_digit BGS_N 4 bgsN_pos _ hf j.isLt]
  simp [j.isLt]

/-- Pack `W1` (`leaves[0..7]` in `[0..48)`, `uIdx` in `[48..54)`, `rest10` in `[54..64)`). -/
def packW1 (leaves : Fin BGS_R → Fin BGS_T) (uIdx : Fin BGS_O) (rest10 : BitVec 10) : BitVec 64 :=
  bitVecOfFn 64 fun i =>
    if h : i < 48 then (leaves ⟨i / 6, by change i / 6 < 8; omega⟩).val.testBit (i % 6)
    else if i < 54 then uIdx.val.testBit (i - 48)
    else rest10.getLsbD (i - 54)

/-- Pack `W0` (`gate27` in `[0..27)`, `pos` in `[27..64)`). -/
def packW0 (gate : Fin T_GATE) (pos : BitVec 37) : BitVec 64 :=
  BitVec.cast (by decide) (pos ++ BitVec.ofNat 27 gate.val)

/-- Constructive encoder `(GoodDigest, HMsgFiber) → BitVec 256`. -/
def encodeGoodHMsg (gd : GoodDigest) (fb : HMsgFiber) : BitVec 256 :=
  let w0 := packW0 fb.1 gd.pos
  let w1 := packW1 gd.leaves gd.uIdx fb.2.1
  let w2 := packRankWord fb.2.2.1 (fun j => gd.ranks ⟨j.val, by change j.val < 8; omega⟩)
  let w3 := packRankWord fb.2.2.2 (fun j => gd.ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩)
  BitVec.cast (by decide) ((w3 ++ w2) ++ (w1 ++ w0))

private theorem bv256_extract_w0 (w0 w1 w2 w3 : BitVec 64) :
    hMsgW0 (BitVec.cast (by decide) ((w3 ++ w2) ++ (w1 ++ w0))) = w0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
    Nat.zero_add, hi, show i < 128 by omega, decide_true, Bool.true_and, ↓reduceIte]

private theorem bv256_extract_w1 (w0 w1 w2 w3 : BitVec 64) :
    hMsgW1 (BitVec.cast (by decide) ((w3 ++ w2) ++ (w1 ++ w0))) = w1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW1, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
    hi, show 64 + i < 128 by omega, show ¬ (64 + i < 64) by omega,
    show 64 + i - 64 = i by omega, decide_true, Bool.true_and, ↓reduceIte]

private theorem bv256_extract_w2 (w0 w1 w2 w3 : BitVec 64) :
    hMsgW2 (BitVec.cast (by decide) ((w3 ++ w2) ++ (w1 ++ w0))) = w2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW2, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
    hi, show ¬ (128 + i < 128) by omega,
    show 128 + i - 128 = i by omega, decide_true, Bool.true_and, ↓reduceIte]

private theorem bv256_extract_w3 (w0 w1 w2 w3 : BitVec 64) :
    hMsgW3 (BitVec.cast (by decide) ((w3 ++ w2) ++ (w1 ++ w0))) = w3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW3, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
    hi, show ¬ (192 + i < 128) by omega, show ¬ (192 + i - 128 < 64) by omega,
    show 192 + i - 128 - 64 = i by omega, decide_true, Bool.true_and, ↓reduceIte]

private theorem bv256_eq_of_words {a b : BitVec 256}
    (h0 : hMsgW0 a = hMsgW0 b) (h1 : hMsgW1 a = hMsgW1 b)
    (h2 : hMsgW2 a = hMsgW2 b) (h3 : hMsgW3 a = hMsgW3 b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases c0 : i < 64
  · have := congrArg (fun v : BitVec 64 => v.getLsbD i) h0
    simpa [hMsgW0, c0] using this
  · by_cases c1 : i < 128
    · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 64)) h1
      simpa [hMsgW1, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this
    · by_cases c2 : i < 192
      · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 128)) h2
        simpa [hMsgW2, show i - 128 < 64 by omega, show 128 + (i - 128) = i by omega] using this
      · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 192)) h3
        simpa [hMsgW3, show i - 192 < 64 by omega, show 192 + (i - 192) = i by omega] using this

/-- Exact 4×64-bit word bijection `BitVec 256 ≃ BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64`. -/
def splitHMsg : BitVec 256 ≃ BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 where
  toFun a := (hMsgW0 a, hMsgW1 a, hMsgW2 a, hMsgW3 a)
  invFun w := BitVec.cast (by decide) ((w.2.2.2 ++ w.2.2.1) ++ (w.2.1 ++ w.1))
  left_inv a := by
    apply bv256_eq_of_words
    · exact bv256_extract_w0 _ _ _ _
    · exact bv256_extract_w1 _ _ _ _
    · exact bv256_extract_w2 _ _ _ _
    · exact bv256_extract_w3 _ _ _ _
  right_inv w := by
    rcases w with ⟨w0, w1, w2, w3⟩
    exact Prod.ext (bv256_extract_w0 _ _ _ _)
      (Prod.ext (bv256_extract_w1 _ _ _ _)
        (Prod.ext (bv256_extract_w2 _ _ _ _) (bv256_extract_w3 _ _ _ _)))

theorem splitHMsg_apply (ans : BitVec 256) :
    splitHMsg ans = (hMsgW0 ans, hMsgW1 ans, hMsgW2 ans, hMsgW3 ans) := rfl

private theorem nat_eq_of_testBit_lt {x y n : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ∀ k < n, x.testBit k = y.testBit k) : x = y := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < n
  · exact h k hk
  · have h1 : x.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : y.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2]

theorem decodeHMsg_encodeGoodHMsg (gd : GoodDigest) (fb : HMsgFiber) :
    decodeHMsg (encodeGoodHMsg gd fb) = some gd := by
  set a := encodeGoodHMsg gd fb
  have hw0 : hMsgW0 a = packW0 fb.1 gd.pos := bv256_extract_w0 _ _ _ _
  have hw1 : hMsgW1 a = packW1 gd.leaves gd.uIdx fb.2.1 := bv256_extract_w1 _ _ _ _
  have hw2 : hMsgW2 a = packRankWord fb.2.2.1 (fun j => gd.ranks ⟨j.val, by change j.val < 8; omega⟩) := bv256_extract_w2 _ _ _ _
  have hw3 : hMsgW3 a = packRankWord fb.2.2.2 (fun j => gd.ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩) := bv256_extract_w3 _ _ _ _
  have hgate : a.extractLsb' 0 27 = BitVec.ofNat 27 fb.1.val := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun v : BitVec 64 => v.getLsbD i) hw0
    simp only [hMsgW0, packW0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
      Nat.zero_add, show i < 64 by omega, hi, decide_true, Bool.true_and, ↓reduceIte] at h0 ⊢
    exact h0
  have hgate_lt : (a.extractLsb' 0 27).toNat < T_GATE := by
    rw [hgate, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans fb.1.isLt bgsGateT_lt)]
    exact fb.1.isLt
  have hlim2 : (hMsgW2 a).toNat < BGS_LIM4 := by rw [hw2]; exact packRankWord_lt_lim _ _
  have hlim3 : (hMsgW3 a).toNat < BGS_LIM4 := by rw [hw3]; exact packRankWord_lt_lim _ _
  unfold decodeHMsg
  rw [if_pos ⟨hgate_lt, hlim2, hlim3⟩]
  congr 1
  cases gd with | mk pos uIdx leaves ranks =>
  simp only [GoodDigest.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun v : BitVec 64 => v.getLsbD (27 + i)) hw0
    simp only [hMsgW0, packW0, extractPos, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
      BitVec.getLsbD_append, Nat.zero_add, show 27 + i < 64 by omega, hi, decide_true, Bool.true_and,
      show ¬ (27 + i < 27) by omega, ↓reduceIte, show 27 + i - 27 = i by omega] at h0 ⊢
    exact h0
  · apply Fin.ext
    apply nat_eq_of_testBit_lt (n := 6) (extractUIdx a).isLt uIdx.isLt
    intro k hk
    have h1 := congrArg (fun v : BitVec 64 => v.getLsbD (48 + k)) hw1
    rw [packW1, getLsbD_bitVecOfFn 64 _ (48 + k) (by omega)] at h1
    simp only [hMsgW1, BitVec.getLsbD_extractLsb', show 48 + k < 64 by omega,
      decide_true, Bool.true_and, show ¬ (48 + k < 48) by omega, show 48 + k < 54 by omega,
      ↓reduceDIte, ↓reduceIte, show 48 + k - 48 = k by omega,
      show 64 + (48 + k) = 112 + k by omega] at h1
    change (a.extractLsb' 112 6).getLsbD k = uIdx.val.testBit k
    rw [BitVec.getLsbD_extractLsb']; simp [hk, h1]
  · funext s
    have hs8 : s.val < 8 := s.isLt
    apply Fin.ext
    apply nat_eq_of_testBit_lt (n := 6) (extractLeaf a s).isLt (leaves s).isLt
    intro k hk
    have h1 := congrArg (fun v : BitVec 64 => v.getLsbD (6 * s.val + k)) hw1
    rw [packW1, getLsbD_bitVecOfFn 64 _ (6 * s.val + k) (by omega)] at h1
    have hdiv : (6 * s.val + k) / 6 = s.val := by omega
    have hmod : (6 * s.val + k) % 6 = k := by omega
    simp only [hMsgW1, BitVec.getLsbD_extractLsb', show 6 * s.val + k < 64 by omega,
      decide_true, Bool.true_and, show 6 * s.val + k < 48 by omega, ↓reduceDIte, hdiv, hmod,
      Fin.eta] at h1
    change (a.extractLsb' (64 + 6 * s.val) 6).getLsbD k = (leaves s).val.testBit k
    rw [BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and]
    rw [show 64 + 6 * s.val + k = 64 + (6 * s.val + k) by omega, h1]
  · funext s
    have hs8 : s.val < 8 := s.isLt
    apply Fin.ext
    unfold extractRank
    by_cases hs : s.val < 4
    · simp only [hs, ↓reduceIte, hw2]
      exact packRankWord_mod_digit fb.2.2.1 (fun j => ranks ⟨j.val, by change j.val < 8; omega⟩) ⟨s.val, hs⟩
    · simp only [hs, ↓reduceIte, hw3]
      have hsub : s.val - 4 < 4 := by omega
      have h := packRankWord_mod_digit fb.2.2.2 (fun j => ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩) ⟨s.val - 4, hsub⟩
      simpa [show s.val - 4 + 4 = s.val by omega] using h

/-- Extract the fiber element from an accepted 256-bit `H_msg` answer. -/
def extractHMsgFiber (a : BitVec 256) (ha : (decodeHMsg a).isSome = true) : HMsgFiber :=
  have hcond : (a.extractLsb' 0 27).toNat < T_GATE ∧
      (hMsgW2 a).toNat < BGS_LIM4 ∧ (hMsgW3 a).toNat < BGS_LIM4 := by
    unfold decodeHMsg at ha
    split_ifs at ha with h
    · exact h
    · simp at ha
  (⟨(a.extractLsb' 0 27).toNat, hcond.1⟩,
   a.extractLsb' 118 10,
   ⟨(hMsgW2 a).toNat / BGS_N4, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← bgsLim4_eq]; exact hcond.2.1)⟩,
   ⟨(hMsgW3 a).toNat / BGS_N4, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← bgsLim4_eq]; exact hcond.2.2)⟩)

private theorem encodeGoodHMsg_extract (a : BitVec 256) (ha : (decodeHMsg a).isSome = true) :
    encodeGoodHMsg (Option.get _ ha) (extractHMsgFiber a ha) = a := by
  have hcond : (a.extractLsb' 0 27).toNat < T_GATE ∧
      (hMsgW2 a).toNat < BGS_LIM4 ∧ (hMsgW3 a).toNat < BGS_LIM4 := by
    unfold decodeHMsg at ha
    split_ifs at ha with h
    · exact h
    · simp at ha
  have hget : Option.get _ ha =
      GoodDigest.mk (extractPos a) (extractUIdx a) (extractLeaf a) (extractRank a) := by
    have hdec : decodeHMsg a =
        some (GoodDigest.mk (extractPos a) (extractUIdx a) (extractLeaf a) (extractRank a)) := by
      unfold decodeHMsg; rw [if_pos hcond]
    exact Option.some.inj ((Option.some_get ha).trans hdec)
  rw [hget]
  apply bv256_eq_of_words
  · rw [encodeGoodHMsg, bv256_extract_w0]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [packW0, extractHMsgFiber, extractPos, hMsgW0, BitVec.getLsbD_cast,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
    by_cases h27 : i < 27
    · simp only [h27, ↓reduceIte, BitVec.getLsbD_ofNat, decide_true, Bool.true_and]
      change (a.extractLsb' 0 27).getLsbD i = a.getLsbD i
      rw [BitVec.getLsbD_extractLsb']; simp [h27]
    · simp [h27, show i - 27 < 37 by omega, show 27 + (i - 27) = i by omega]
  · rw [encodeGoodHMsg, bv256_extract_w1]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [packW1, getLsbD_bitVecOfFn 64 _ i hi]
    simp only [hMsgW1, extractHMsgFiber, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h48 : i < 48
    · simp only [h48, ↓reduceDIte, extractLeaf]
      change (a.extractLsb' (64 + 6 * (i / 6)) 6).getLsbD (i % 6) = a.getLsbD (64 + i)
      rw [BitVec.getLsbD_extractLsb']
      simp [Nat.mod_lt _ (by decide : 0 < 6), show 64 + 6 * (i / 6) + i % 6 = 64 + i by omega]
    · by_cases h54 : i < 54
      · simp only [h48, ↓reduceDIte, h54, ↓reduceIte, extractUIdx]
        change (a.extractLsb' 112 6).getLsbD (i - 48) = a.getLsbD (64 + i)
        rw [BitVec.getLsbD_extractLsb']
        simp [show i - 48 < 6 by omega, show 112 + (i - 48) = 64 + i by omega]
      · simp only [h48, ↓reduceDIte, h54, ↓reduceIte]
        simp [show i - 54 < 10 by omega, show 118 + (i - 54) = 64 + i by omega]
  · rw [encodeGoodHMsg, bv256_extract_w2]
    apply BitVec.eq_of_toNat_eq
    rw [packRankWord_toNat]
    simp only [extractHMsgFiber]
    have hrec : wordNat BGS_N 4 (fun i => if h : i < 4 then (extractRank a ⟨i, by change i < 8; omega⟩).val else 0) =
        (hMsgW2 a).toNat % BGS_N4 := by
      conv_rhs => rw [← wordNat_reconstruct BGS_N 4 ((hMsgW2 a).toNat % BGS_N4) bgsN_pos (by rw [← bgsN4_eq]; exact Nat.mod_lt _ bgsN4_pos)]
      unfold wordNat
      apply Finset.sum_congr rfl; intro i hi
      have hi' : i < 4 := Finset.mem_range.mp hi
      simp [hi', extractRank]
    rw [hrec, Nat.mul_comm, Nat.div_add_mod]
  · rw [encodeGoodHMsg, bv256_extract_w3]
    apply BitVec.eq_of_toNat_eq
    rw [packRankWord_toNat]
    simp only [extractHMsgFiber]
    have hrec : wordNat BGS_N 4 (fun i => if h : i < 4 then (extractRank a ⟨i + 4, by change i + 4 < 8; omega⟩).val else 0) =
        (hMsgW3 a).toNat % BGS_N4 := by
      conv_rhs => rw [← wordNat_reconstruct BGS_N 4 ((hMsgW3 a).toNat % BGS_N4) bgsN_pos (by rw [← bgsN4_eq]; exact Nat.mod_lt _ bgsN4_pos)]
      unfold wordNat
      apply Finset.sum_congr rfl; intro i hi
      have hi' : i < 4 := Finset.mem_range.mp hi
      simp [hi', extractRank, show ¬ (i + 4 < 4) by omega]
    rw [hrec, Nat.mul_comm, Nat.div_add_mod]

private theorem extractHMsgFiber_encode (gd : GoodDigest) (fb : HMsgFiber)
    (ha : (decodeHMsg (encodeGoodHMsg gd fb)).isSome = true) :
    extractHMsgFiber (encodeGoodHMsg gd fb) ha = fb := by
  rcases fb with ⟨gate, rest10, q2, q3⟩
  let a := encodeGoodHMsg gd (gate, rest10, q2, q3)
  have hw0 : hMsgW0 a = packW0 gate gd.pos := bv256_extract_w0 _ _ _ _
  have hw1 : hMsgW1 a = packW1 gd.leaves gd.uIdx rest10 := bv256_extract_w1 _ _ _ _
  have hw2 : hMsgW2 a = packRankWord q2 (fun j => gd.ranks ⟨j.val, by change j.val < 8; omega⟩) := bv256_extract_w2 _ _ _ _
  have hw3 : hMsgW3 a = packRankWord q3 (fun j => gd.ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩) := bv256_extract_w3 _ _ _ _
  change extractHMsgFiber a ha = (gate, rest10, q2, q3)
  unfold extractHMsgFiber
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · apply Fin.ext
    have hgate : a.extractLsb' 0 27 = BitVec.ofNat 27 gate.val := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h0 := congrArg (fun v : BitVec 64 => v.getLsbD i) hw0
      simp only [hMsgW0, packW0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
        BitVec.getLsbD_append, Nat.zero_add, show i < 64 by omega, hi, decide_true, Bool.true_and,
        ↓reduceIte] at h0 ⊢
      exact h0
    simp only [hgate, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_trans gate.isLt bgsGateT_lt)
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun v : BitVec 64 => v.getLsbD (54 + i)) hw1
    rw [packW1, getLsbD_bitVecOfFn 64 _ (54 + i) (by omega)] at h1
    simp only [hMsgW1, BitVec.getLsbD_extractLsb', show 54 + i < 64 by omega, hi,
      decide_true, Bool.true_and, show ¬ (54 + i < 48) by omega, show ¬ (54 + i < 54) by omega,
      ↓reduceDIte, ↓reduceIte, show 54 + i - 54 = i by omega,
      show 64 + (54 + i) = 118 + i by omega] at h1 ⊢
    exact h1
  · apply Fin.ext; simp only [hw2]; exact packRankWord_div q2 _
  · apply Fin.ext; simp only [hw3]; exact packRankWord_div q3 _

/-- Exact constructive bijection between accepted 256-bit `H_msg` digests and `GoodDigest × HMsgFiber`. -/
def decodeHMsgEquiv :
    {a : BitVec 256 // (decodeHMsg a).isSome = true} ≃ GoodDigest × HMsgFiber where
  toFun a := (Option.get _ a.2, extractHMsgFiber a.1 a.2)
  invFun p := ⟨encodeGoodHMsg p.1 p.2, by rw [decodeHMsg_encodeGoodHMsg]; rfl⟩
  left_inv a := Subtype.ext (encodeGoodHMsg_extract a.1 a.2)
  right_inv p := by
    dsimp only
    apply Prod.ext
    · exact Option.some.inj ((Option.some_get _).trans (decodeHMsg_encodeGoodHMsg p.1 p.2))
    · exact extractHMsgFiber_encode p.1 p.2 (by rw [decodeHMsg_encodeGoodHMsg]; rfl)

theorem decodeHMsg_some_iff (a : BitVec 256) (gd : GoodDigest) :
    decodeHMsg a = some gd ↔ ∃ fb : HMsgFiber, a = encodeGoodHMsg gd fb := by
  constructor
  · intro h
    have ha : (decodeHMsg a).isSome = true := by rw [h]; rfl
    refine ⟨extractHMsgFiber a ha, ?_⟩
    have hget : Option.get _ ha = gd := Option.some.inj ((Option.some_get ha).trans h)
    rw [← hget, encodeGoodHMsg_extract a ha]
  · rintro ⟨fb, rfl⟩
    exact decodeHMsg_encodeGoodHMsg gd fb

theorem encodeGoodHMsg_inj :
    Function.Injective (fun p : GoodDigest × HMsgFiber => encodeGoodHMsg p.1 p.2) := by
  intro p1 p2 h
  have hs : decodeHMsgEquiv.symm p1 = decodeHMsgEquiv.symm p2 := Subtype.ext h
  exact decodeHMsgEquiv.symm.injective hs

theorem card_decodeHMsg_some_eq_mult :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHMsg a).isSome)).card =
      2 ^ 91 * BGS_N ^ 8 * HMSG_MULT := by
  rw [← Fintype.card_subtype]
  let i1 : Fintype GoodDigest := inferInstance
  let i2 : Fintype HMsgFiber := inferInstance
  let instP : Fintype (GoodDigest × HMsgFiber) := @instFintypeProd _ _ i1 i2
  have hprod : @Fintype.card (GoodDigest × HMsgFiber) instP =
      @Fintype.card GoodDigest i1 * @Fintype.card HMsgFiber i2 :=
    @Fintype.card_prod _ _ i1 i2
  rw [@Fintype.card_congr _ _ _ instP decodeHMsgEquiv, hprod, card_goodDigest, card_hMsgFiber]

private theorem mul_reassoc_pow (a b c x y : Nat) :
    x * c * (a * y * b) = a * (x * y) * b * c := by
  rw [Nat.mul_comm x c, Nat.mul_assoc c x (a * y * b), Nat.mul_comm c (x * (a * y * b))]
  rw [Nat.mul_assoc a y b, Nat.mul_left_comm x a (y * b), ← Nat.mul_assoc x y b, ← Nat.mul_assoc a (x * y) b]

private theorem hmsg_card_arith :
    2 ^ 91 * BGS_N ^ 8 * HMSG_MULT = T_GATE * 2 ^ 101 * BGS_Q4 ^ 2 * BGS_N ^ 8 :=
  (mul_reassoc_pow T_GATE (BGS_Q4 ^ 2) (BGS_N ^ 8) (2 ^ 91) (2 ^ 10)).trans
    (congrArg (fun t => T_GATE * t * BGS_Q4 ^ 2 * BGS_N ^ 8) (Nat.pow_add 2 91 10).symm)

theorem card_decodeHMsg_some :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHMsg a).isSome)).card =
      T_GATE * 2 ^ 101 * BGS_Q4 ^ 2 * BGS_N ^ 8 :=
  card_decodeHMsg_some_eq_mult.trans hmsg_card_arith

theorem card_decodeHMsg_fiber (gd : GoodDigest) :
    (Finset.univ.filter (fun a : BitVec 256 => decodeHMsg a = some gd)).card = HMSG_MULT := by
  rw [← Fintype.card_subtype]
  let e : {a : BitVec 256 // decodeHMsg a = some gd} ≃ HMsgFiber := {
    toFun := fun ⟨a, ha⟩ => extractHMsgFiber a (by rw [ha]; rfl)
    invFun := fun fb => ⟨encodeGoodHMsg gd fb, decodeHMsg_encodeGoodHMsg gd fb⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      have his : (decodeHMsg a).isSome = true := by rw [ha]; rfl
      have hget : Option.get _ his = gd := Option.some.inj ((Option.some_get his).trans ha)
      have hex := encodeGoodHMsg_extract a his
      rw [hget] at hex
      exact hex
    right_inv := fun fb => extractHMsgFiber_encode gd fb (by rw [decodeHMsg_encodeGoodHMsg]; rfl)
  }
  rw [Fintype.card_congr e, card_hMsgFiber]

/-- Collapse any sum over `BitVec 256` gated by `decodeHMsg` into `HMSG_MULT • ∑ gd, g gd`
    with zero `Fintype` diamond on `GoodDigest`. -/
theorem sum_decodeHMsg_eq {α : Type*} [AddCommMonoid α] (g : GoodDigest → α)
    [instBV : Fintype (BitVec 256)] [instGD : Fintype GoodDigest] :
    @Finset.sum (BitVec 256) α _ (@Finset.univ (BitVec 256) instBV)
      (fun a => match decodeHMsg a with | some gd => g gd | none => 0) =
    HMSG_MULT • @Finset.sum GoodDigest α _ (@Finset.univ GoodDigest instGD) g := by
  let s : Finset (BitVec 256) := (@Finset.univ (BitVec 256) instBV).filter (fun a => (decodeHMsg a).isSome)
  have hfilter :
      @Finset.sum (BitVec 256) α _ (@Finset.univ (BitVec 256) instBV)
        (fun a => match decodeHMsg a with | some gd => g gd | none => 0) =
      ∑ a ∈ s, match decodeHMsg a with | some gd => g gd | none => 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _
    cases h : decodeHMsg a <;> simp
  rw [hfilter, ← Finset.sum_attach s]
  let iF : Fintype HMsgFiber := inferInstance
  let instP : Fintype (GoodDigest × HMsgFiber) := @instFintypeProd _ _ instGD iF
  have hbij :
      ∑ a ∈ s.attach, (match decodeHMsg a.1 with | some gd => g gd | none => 0) =
      @Finset.sum (GoodDigest × HMsgFiber) α _ (@Finset.univ (GoodDigest × HMsgFiber) instP) (fun p => g p.1) := by
    refine Finset.sum_bij
      (fun (a : {x // x ∈ s}) _ =>
        decodeHMsgEquiv ⟨a.1, (Finset.mem_filter.mp a.2).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a1 _ a2 _ h => by
        have hsub := decodeHMsgEquiv.injective h
        exact Subtype.ext (congrArg (fun z : {x : BitVec 256 // (decodeHMsg x).isSome = true} => z.1) hsub))
      (fun p _ => by
        let q := decodeHMsgEquiv.symm p
        have hmem : q.1 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩
        exact ⟨⟨q.1, hmem⟩, Finset.mem_attach _ _, by simp [q]⟩)
      (fun a _ => by
        have ha : (decodeHMsg a.1).isSome = true := (Finset.mem_filter.mp a.2).2
        change (match decodeHMsg a.1 with | some gd => g gd | none => 0) = g (Option.get _ ha)
        revert ha
        cases decodeHMsg a.1 with
        | none => intro ha; simp at ha
        | some gd => intro _; rfl)
  rw [hbij]
  have hprod :
      @Finset.sum (GoodDigest × HMsgFiber) α _ (@Finset.univ (GoodDigest × HMsgFiber) instP) (fun p => g p.1) =
      @Finset.sum GoodDigest α _ (@Finset.univ GoodDigest instGD)
        (fun gd => @Finset.sum HMsgFiber α _ (@Finset.univ HMsgFiber iF) (fun _ => g gd)) := by
    let _ : Fintype GoodDigest := instGD
    let _ : Fintype HMsgFiber := iF
    exact Fintype.sum_prod_type (fun p : GoodDigest × HMsgFiber => g p.1)
  rw [hprod]
  simp only [Finset.sum_const, Finset.card_univ, card_hMsgFiber]
  rw [← Finset.smul_sum]

/-! ### 3. Variable-Capacity BGS-CC Suffix DP & Lexicographic Unranking (`N = 4814`) -/

abbrev BgsDigits := Fin 7 → Fin 6

def bgsSum (v : BgsDigits) : Nat := ∑ j : Fin 7, (v j).val

def bgsValid (v : BgsDigits) : Prop :=
  (∀ j : Fin 7, (v j).val ≤ bgsCap j.val) ∧ bgsSum v = BGS_E

instance : DecidablePred bgsValid := fun v => by
  unfold bgsValid; infer_instance

theorem bgsCap_le_five (j : Nat) : bgsCap j ≤ 5 := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | _ + 6 => simp [bgsCap]

/-- Suffix DP: `bgsDp m s` = number of length-`m` suffix vectors `(e_{7-m}, …, e_6)`
    with `0 ≤ e_j ≤ bgsCap j` summing to `s`. -/
def bgsDp : Nat → Nat → Nat
  | 0, s => if s = 0 then 1 else 0
  | m + 1, s => convSpec (bgsCap (6 - m) + 1) (bgsDp m) s

def bgsDpFast : Nat → List Nat
  | 0 => 1 :: List.replicate BGS_E 0
  | m + 1 => convWin (bgsCap (6 - m) + 1) BGS_E (bgsDpFast m)

theorem bgsDpFast_spec : ∀ (m : Nat),
    (bgsDpFast m).length = BGS_E + 1 ∧ ∀ s ≤ BGS_E, (bgsDpFast m).getD s 0 = bgsDp m s := by
  intro m
  induction m with
  | zero =>
    simp only [bgsDpFast, List.length_cons, List.length_replicate, bgsDp]
    refine ⟨trivial, fun s hs => ?_⟩
    cases s with
    | zero => rfl
    | succ s' => simp [List.getD_eq_getElem?_getD, show s' < BGS_E by omega]
  | succ m ih =>
    have h0 : ∀ s > BGS_E, (bgsDpFast m).getD s 0 = 0 := by
      intro s hs
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : _ ≤ s)]; rfl
    exact convWin_spec (bgsCap (6 - m) + 1) BGS_E (Nat.succ_pos _) _ (bgsDp m) ih.2 h0

theorem bgsDp_eq_fast (m s : Nat) (hs : s ≤ BGS_E) :
    bgsDp m s = (bgsDpFast m).getD s 0 :=
  ((bgsDpFast_spec m).2 s hs).symm

theorem bgsDp_7_11 : bgsDp 7 BGS_E = BGS_N := by
  rw [bgsDp_eq_fast 7 BGS_E le_rfl]; rfl

/-- Exact cardinality of suffix vectors of length `m ≤ 7` with capacities `bgsCap (7 - m + i)`. -/
theorem card_bgsSuffix_eq : ∀ (m : Nat), m ≤ 7 → ∀ (s : Nat),
    (Finset.univ.filter (fun v : Fin m → Fin 6 =>
      (∀ i : Fin m, (v i).val ≤ bgsCap (7 - m + i.val)) ∧ ∑ i : Fin m, (v i).val = s)).card =
      bgsDp m s := by
  intro m
  induction m with
  | zero =>
    intro _ s; cases s <;> simp [bgsDp]
  | succ m ih =>
    intro hm s
    simp only [bgsDp, convSpec]
    let firstVal : (Fin (m + 1) → Fin 6) → Nat := fun v => (v 0).val
    have hmaps : ∀ v ∈ Finset.univ.filter (fun v : Fin (m + 1) → Fin 6 =>
        (∀ i : Fin (m + 1), (v i).val ≤ bgsCap (7 - (m + 1) + i.val)) ∧ ∑ i, (v i).val = s),
        firstVal v ∈ Finset.range (bgsCap (6 - m) + 1) := by
      intro v hv
      have h0 := (Finset.mem_filter.mp hv).2.1 0
      simp only [Fin.val_zero, Nat.add_zero, show 7 - (m + 1) = 6 - m by omega] at h0
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le h0)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro d hd
    have hdw : d ≤ bgsCap (6 - m) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hd6 : d < 6 := lt_of_le_of_lt (le_trans hdw (bgsCap_le_five _)) (by decide)
    by_cases hds : d ≤ s
    · simp only [hds, ↓reduceIte, ← ih (by omega) (s - d)]
      apply Finset.card_bij (fun (v : Fin (m + 1) → Fin 6) _ => fun i : Fin m => v i.succ)
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [Fin.sum_univ_succ] at hv
        refine ⟨fun i => ?_, ?_⟩
        · have hi := hv.1.1 i.succ
          rwa [show 7 - (m + 1) + i.succ.val = 7 - m + i.val by simp; omega] at hi
        · have h1 : (v 0).val + ∑ i : Fin m, (v i.succ).val = s := hv.1.2
          have h2 : (v 0).val = d := hv.2
          omega
      · intro v1 hv1 v2 hv2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        funext i
        refine Fin.cases ?_ (fun j => congrFun heq j) i
        exact Fin.ext (hv1.2.trans hv2.2.symm)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨Fin.cons ⟨d, hd6⟩ u, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_succ,
            Fin.cons_zero, Fin.cons_succ, firstVal]
          refine ⟨⟨fun i => Fin.cases ?_ (fun j => ?_) i, by omega⟩, trivial⟩
          · simp [show 7 - (m + 1) = 6 - m by omega, hdw]
          · have hj := hu.1 j
            rwa [show 7 - (m + 1) + j.succ.val = 7 - m + j.val by simp; omega]
        · funext j; simp
    · simp only [hds, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv hfirst
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Fin.sum_univ_succ] at hv
      change (v 0).val = d at hfirst
      omega

theorem card_bgsValid : (Finset.univ.filter bgsValid).card = BGS_N := by
  have h := card_bgsSuffix_eq 7 le_rfl BGS_E
  simp only [Nat.sub_self, Nat.zero_add] at h
  rw [← bgsDp_7_11, ← h]
  rfl

def bgsUnrankStep (m_rem rem r d : Nat) : Nat → Nat × Nat
  | 0 => (d, r)
  | fuel + 1 =>
    let c := if d ≤ rem then bgsDp m_rem (rem - d) else 0
    if r < c then (d, r)
    else bgsUnrankStep m_rem rem (r - c) (d + 1) fuel

private theorem bgsUnrankStep_spec (m rem cap : Nat) :
    ∀ (fuel d r : Nat), d + fuel = cap + 1 →
      r < (∑ k ∈ Finset.range fuel, if d + k ≤ rem then bgsDp m (rem - (d + k)) else 0) →
      let p := bgsUnrankStep m rem r d fuel
      d ≤ p.1 ∧ p.1 ≤ cap ∧ p.1 ≤ rem ∧ p.2 < bgsDp m (rem - p.1) ∧
        r = p.2 + ∑ k ∈ Finset.range (p.1 - d), bgsDp m (rem - (d + k)) := by
  intro fuel
  induction fuel with
  | zero => intro d r _ hr; simp at hr
  | succ fuel ih =>
    intro d r hdf hr
    rw [Finset.sum_range_succ'] at hr
    simp only [Nat.add_zero] at hr
    unfold bgsUnrankStep
    by_cases hlt : r < (if d ≤ rem then bgsDp m (rem - d) else 0)
    · simp only [hlt, ↓reduceIte]
      have hdrem : d ≤ rem := by by_contra h; simp [h] at hlt
      simp only [hdrem, ↓reduceIte] at hlt
      exact ⟨le_rfl, by omega, hdrem, hlt, by simp⟩
    · simp only [hlt, ↓reduceIte]
      set c := if d ≤ rem then bgsDp m (rem - d) else 0
      have hrc : r - c < ∑ k ∈ Finset.range fuel,
          if d + 1 + k ≤ rem then bgsDp m (rem - (d + 1 + k)) else 0 := by
        have hsum : (∑ k ∈ Finset.range fuel, if d + (k + 1) ≤ rem then bgsDp m (rem - (d + (k + 1))) else 0) =
            ∑ k ∈ Finset.range fuel, if d + 1 + k ≤ rem then bgsDp m (rem - (d + 1 + k)) else 0 := by
          apply Finset.sum_congr rfl; intro k _; rw [show d + (k + 1) = d + 1 + k by omega]
        omega
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (d + 1) (r - c) (by omega) hrc
      refine ⟨by omega, h2, h3, h4, ?_⟩
      have hdrem : d ≤ rem := by omega
      have hc : c = bgsDp m (rem - d) := by simp [c, hdrem]
      have hsub : (bgsUnrankStep m rem (r - c) (d + 1) fuel).1 - d =
          ((bgsUnrankStep m rem (r - c) (d + 1) fuel).1 - (d + 1)) + 1 := by omega
      rw [hsub, Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hshift : (∑ k ∈ Finset.range ((bgsUnrankStep m rem (r - c) (d + 1) fuel).1 - (d + 1)),
          bgsDp m (rem - (d + (k + 1)))) =
          ∑ k ∈ Finset.range ((bgsUnrankStep m rem (r - c) (d + 1) fuel).1 - (d + 1)),
            bgsDp m (rem - (d + 1 + k)) := by
        apply Finset.sum_congr rfl; intro k _; rw [show d + (k + 1) = d + 1 + k by omega]
      rw [hshift]; omega

def bgsUnrankRec : (m : Nat) → (rem r : Nat) → Fin m → Nat
  | 0, _, _, i => Fin.elim0 i
  | 1, rem, _, _ => rem
  | m + 2, rem, r, i =>
    let cap := bgsCap (6 - (m + 1))
    let (d, r') := bgsUnrankStep (m + 1) rem r 0 (cap + 1)
    if h : i.val = 0 then d
    else bgsUnrankRec (m + 1) (rem - d) r' ⟨i.val - 1, by omega⟩

def bgsRankRec : (m : Nat) → (rem : Nat) → (Fin m → Nat) → Nat
  | 0, _, _ => 0
  | 1, _, _ => 0
  | m + 2, rem, v =>
    let d := v 0
    (∑ k ∈ Finset.range d, bgsDp (m + 1) (rem - k)) +
      bgsRankRec (m + 1) (rem - d) (fun j => v j.succ)

private theorem bgsUnrankRec_spec : ∀ (m : Nat), m ≤ 7 → ∀ (rem r : Nat),
    r < bgsDp m rem →
    (∀ i : Fin m, bgsUnrankRec m rem r i ≤ bgsCap (7 - m + i.val)) ∧
    (∑ i : Fin m, bgsUnrankRec m rem r i) = rem ∧
    bgsRankRec m rem (bgsUnrankRec m rem r) = r := by
  intro m
  induction m with
  | zero =>
    intro _ rem r hr
    cases rem with
    | zero => simp [bgsDp] at hr; exact ⟨fun i => Fin.elim0 i, by simp, by simp [bgsRankRec, hr]⟩
    | succ rem => simp [bgsDp] at hr
  | succ m ih =>
    cases m with
    | zero =>
      intro _ rem r hr
      have hdp : bgsDp 1 rem = if rem ≤ bgsCap 6 then 1 else 0 := by
        simp only [bgsDp, convSpec, Nat.sub_zero]
        by_cases h : rem ≤ bgsCap 6
        · rw [Finset.sum_eq_single rem]
          · simp [h]
          · intro b hb hne; by_cases hle : b ≤ rem
            · simp [hle, show rem - b ≠ 0 by omega]
            · simp [hle]
          · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        · simp only [h, ↓reduceIte]
          apply Finset.sum_eq_zero; intro b hb
          have hbw : b ≤ bgsCap 6 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          simp [show b ≤ rem by omega, show rem - b ≠ 0 by omega]
      rw [hdp] at hr
      have hle : rem ≤ bgsCap 6 := by by_contra hc; simp [hc] at hr
      simp only [hle, ↓reduceIte] at hr
      have hr0 : r = 0 := by omega
      exact ⟨fun i => by simp [bgsUnrankRec, Fin.eq_zero i, hle], by simp [bgsUnrankRec], by simp [bgsRankRec, hr0]⟩
    | succ m' =>
      intro hm rem r hr
      have hst := bgsUnrankStep_spec (m' + 1) rem (bgsCap (6 - (m' + 1))) (bgsCap (6 - (m' + 1)) + 1) 0 r
        (by omega) (by simpa [bgsDp, convSpec] using hr)
      set p := bgsUnrankStep (m' + 1) rem r 0 (bgsCap (6 - (m' + 1)) + 1)
      obtain ⟨_, hp1c, hp1rem, hp2, hreq⟩ := hst
      obtain ⟨ih_le, ih_sum, ih_rank⟩ := ih (by omega) (rem - p.1) p.2 hp2
      have h0 : bgsUnrankRec (m' + 2) rem r 0 = p.1 := by simp [bgsUnrankRec, p]
      have hsucc : ∀ j : Fin (m' + 1), bgsUnrankRec (m' + 2) rem r j.succ =
          bgsUnrankRec (m' + 1) (rem - p.1) p.2 j := by
        intro j; simp [bgsUnrankRec, p]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [h0, show 7 - (m' + 2) + (0 : Fin (m' + 2)).val = 6 - (m' + 1) by simp]
          exact hp1c
        · rw [hsucc j, show 7 - (m' + 2) + j.succ.val = 7 - (m' + 1) + j.val by simp; omega]
          exact ih_le j
      · rw [Fin.sum_univ_succ, h0]
        simp_rw [hsucc]
        rw [ih_sum]; omega
      · simp only [bgsRankRec, h0]
        simp_rw [hsucc]
        rw [ih_rank]
        simp only [Nat.sub_zero, Nat.zero_add] at hreq
        omega

/-- Lexicographic unranking `Fin 4814 → BgsDigits`. -/
def bgsUnrank (r : Fin BGS_N) : BgsDigits :=
  fun j =>
    ⟨bgsUnrankRec 7 BGS_E r.val j,
     lt_of_le_of_lt
       (le_trans ((bgsUnrankRec_spec 7 le_rfl BGS_E r.val (by rw [bgsDp_7_11]; exact r.isLt)).1 j)
         (by simpa using bgsCap_le_five j.val))
       (by decide)⟩

theorem bgsUnrank_cap (r : Fin BGS_N) (j : Fin 7) : (bgsUnrank r j).val ≤ bgsCap j.val := by
  simpa [bgsUnrank] using
    (bgsUnrankRec_spec 7 le_rfl BGS_E r.val (by rw [bgsDp_7_11]; exact r.isLt)).1 j

theorem bgsUnrank_sum (r : Fin BGS_N) : (∑ j : Fin 7, (bgsUnrank r j).val) = BGS_E :=
  (bgsUnrankRec_spec 7 le_rfl BGS_E r.val (by rw [bgsDp_7_11]; exact r.isLt)).2.1

theorem bgsUnrank_bgsSum (r : Fin BGS_N) : bgsSum (bgsUnrank r) = BGS_E :=
  bgsUnrank_sum r

theorem bgsUnrank_valid (r : Fin BGS_N) : bgsValid (bgsUnrank r) :=
  ⟨bgsUnrank_cap r, bgsUnrank_sum r⟩

theorem bgsUnrank_inj : Function.Injective bgsUnrank := by
  intro r1 r2 h
  apply Fin.ext
  have h1 := (bgsUnrankRec_spec 7 le_rfl BGS_E r1.val (by rw [bgsDp_7_11]; exact r1.isLt)).2.2
  have h2 := (bgsUnrankRec_spec 7 le_rfl BGS_E r2.val (by rw [bgsDp_7_11]; exact r2.isLt)).2.2
  have hfun : bgsUnrankRec 7 BGS_E r1.val = bgsUnrankRec 7 BGS_E r2.val := by
    funext j; exact congrArg Fin.val (congrFun h j)
  rw [← h1, ← h2, hfun]

/-- Bijection between `Fin 4814` and valid BGS-CC codewords `{v : BgsDigits // bgsValid v}`. -/
noncomputable def bgsUnrankEquiv : Fin BGS_N ≃ {v : BgsDigits // bgsValid v} :=
  Equiv.ofBijective
    (fun r => ⟨bgsUnrank r, bgsUnrank_valid r⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => bgsUnrank_inj (congrArg Subtype.val h),
       by rw [Fintype.card_fin, Fintype.card_subtype, card_bgsValid]⟩)

end ShrincsGolfCandidate.Bgs4.Codebook
