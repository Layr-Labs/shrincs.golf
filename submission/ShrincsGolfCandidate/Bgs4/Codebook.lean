import ShrincsGolfCandidate.Bgs4.Params
import ShrincsGolfCandidate.Bgs4.PcwMask
import ShrincsGolfCandidate.Bgs4.D180Sel
import ShrincsGolfCandidate.Bgs4.Security.WaveD.HitMult
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# `S = 2,883 B` Codebooks (`9L5` butterfly, `K = 2300 / 6804`, `WOTS_HIT_K = 474`)

1. Shared 1D sliding-window convolution `convWin` and bounded-radix cardinality `card_fin_sum_eq` (unchanged).
2. Two-word WOTS+C, hit `474 / 2^136` (`w1' : BitVec 72`), `≤ 1` step-1 digit, exact accepted counts
   (`decide +kernel` on the proven DP): layers 0, 1 `(20, 65, 521)`:
   `N_HTX_0 = 3163201056764455851279095795159280`; layers 2, 3 `(22, 43, 402)`:
   `N_HTX_2 = N_HTX_3 = 3361878186677697584292042842708536`; `card_decodeHWots_some = 474 · N_HTX · 2^120`.
3. 4×64-bit `H_msg` digest (`u = 4`, `9L5` butterfly): `W0 = gate_lo27 | pos37`,
   `W1 = uIdx 4 | leaves 9×5 | unused 2 | gate_hi13`, 40-bit gate `< T_GATE = 15,460,000`,
   `pos < 418·2^28`, `W2 < 286·2300^5` (5 ranks), `W3 < 659186·2300^4` (4 ranks).
   Exact bijection `decodeHMsgEquiv : {a // (decodeHMsg a).isSome} ≃ GoodDigest × HMsgFiber`.
4. `D180` keep bitmap + select table (`d180SelFin : Fin 2300 → Fin 6804`, strictly monotone onto the kept set,
   `= D180Sel.d180Sel`, the machine `lhu` table) and `d180Unrank = bgsUnrank ∘ d180SelFin`.
5. Variable-capacity BGS-CC suffix DP `bgsDp` (`c = [5,6,7,6,5,8], E = 14, N = 6804`) and bijective
   lexicographic unranking `bgsUnrank : Fin 6804 → BgsDigits` (`bgsUnrankEquiv`).
-/

namespace ShrincsGolfCandidate.Bgs4.Codebook

open ShrincsGolf ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Security.WaveD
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

/-! ### 1. Unranked WOTS+C B1 Digest Carry (`C = 1`, `489 / 2^136`, Meet-in-the-Middle `10+10` / `11+11`) -/

/-- WOTS+C digit vector padded with zeros to length 24 (`v i < htW l`, `v i = 0` for `i ≥ htL l`). -/
abbrev WotsDigits := Fin 24 → Fin 80

def wotsSum (v : WotsDigits) : Nat := ∑ i : Fin 24, (v i).val

theorem htL_le_24 (l : Nat) : htL l ≤ 24 := by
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

theorem htW_ge_2 (l : Nat) : 2 ≤ htW l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htW]

theorem htHalfL_pos (l : Nat) : 0 < htHalfL l := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htHalfL, htL]

/-- A WOTS+C codeword is valid for layer `l`: digits `< w`, zero above `L`, sum `= V`. -/
def wotsValid (l : Nat) (v : WotsDigits) : Prop :=
  (∀ i : Fin 24, (v i).val < htW l) ∧ (∀ i : Fin 24, htL l ≤ i.val → (v i).val = 0) ∧
    wotsSum v = htV l

instance (l : Nat) : DecidablePred (wotsValid l) := fun v => by
  unfold wotsValid; infer_instance

/-- `i`-th digit of `v` (0 above 24). -/
def wotsNat (v : WotsDigits) (i : Nat) : Nat := if h : i < 24 then (v ⟨i, h⟩).val else 0

/-- Number of step-1 digits (`d_i = w - 2`) in the active prefix `0 .. htL l - 1`. -/
def wotsStep1Count (l : Nat) (v : WotsDigits) : Nat :=
  ∑ i : Fin 24, if i.val < htL l ∧ (v i).val = htW l - 2 then 1 else 0

/-- Accepted WOTS+C codeword (`≤ 1` step-1 digit). -/
def wotsValidX (l : Nat) (v : WotsDigits) : Prop := wotsValid l v ∧ wotsStep1Count l v ≤ 1

instance (l : Nat) : DecidablePred (wotsValidX l) := fun v => by
  unfold wotsValidX; infer_instance

theorem wots_incomparable (l : Nat) {v1 v2 : WotsDigits} (h1 : wotsValid l v1)
    (h2 : wotsValid l v2) (hle : ∀ i : Fin 24, (v2 i).val ≤ (v1 i).val) : v1 = v2 := by
  have heq : ∑ i ∈ (Finset.univ : Finset (Fin 24)), (v2 i).val =
             ∑ i ∈ (Finset.univ : Finset (Fin 24)), (v1 i).val := h2.2.2.trans h1.2.2.symm
  have hpt := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp heq
  funext i
  exact Fin.ext (hpt i (Finset.mem_univ i)).symm

/-! #### Exact accepted-codeword counts (`≤ 1` step-1 digit) -/

/-- Number of coordinates of `u` equal to `b`. -/
def cntEq {k w : Nat} (b : Nat) (u : Fin k → Fin w) : Nat := ∑ i : Fin k, if (u i).val = b then 1 else 0

/-- `dpCnt w b k c s = #{u : Fin k → Fin w | Σ u = s, #{i | u i = b} = c}`. -/
def dpCnt (w b : Nat) : Nat → Nat → Nat → Nat
  | 0, c, s => if s = 0 ∧ c = 0 then 1 else 0
  | k + 1, c, s => ∑ d ∈ Finset.range w,
      if d ≤ s then (if d = b then (if c = 0 then 0 else dpCnt w b k (c - 1) (s - d))
        else dpCnt w b k c (s - d)) else 0

theorem card_fin_sum_cnt_eq (w b : Nat) : ∀ (k c s : Nat),
    (Finset.univ.filter (fun u : Fin k → Fin w => ∑ i : Fin k, (u i).val = s ∧ cntEq b u = c)).card =
      dpCnt w b k c s := by
  intro k
  induction k with
  | zero =>
    intro c s
    by_cases h : s = 0 ∧ c = 0
    · obtain ⟨rfl, rfl⟩ := h; simp [dpCnt, cntEq]
    · rw [show dpCnt w b 0 c s = 0 by simp [dpCnt, h]]
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
      intro u ⟨hs, hc⟩
      simp [cntEq] at hs hc
      exact h ⟨hs.symm, hc.symm⟩
  | succ k ih =>
    intro c s
    simp only [dpCnt]
    let lastVal : (Fin (k + 1) → Fin w) → Nat := fun v => (v (Fin.last k)).val
    have hmaps : ∀ v ∈ Finset.univ.filter
        (fun u : Fin (k + 1) → Fin w => ∑ i, (u i).val = s ∧ cntEq b u = c),
        lastVal v ∈ Finset.range w := fun v _ => Finset.mem_range.mpr (v (Fin.last k)).isLt
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro d hd
    have hdw : d < w := Finset.mem_range.mp hd
    have hcnt : ∀ u : Fin (k + 1) → Fin w, cntEq b u =
        cntEq b (fun i : Fin k => u i.castSucc) + (if (u (Fin.last k)).val = b then 1 else 0) := by
      intro u; unfold cntEq; rw [Fin.sum_univ_castSucc]
    have key : ∀ c', (d ≤ s) → (if d = b then c = c' + 1 else c = c') →
        (Finset.filter (fun v => lastVal v = d) (Finset.univ.filter
          (fun u : Fin (k + 1) → Fin w => ∑ i, (u i).val = s ∧ cntEq b u = c))).card =
          dpCnt w b k c' (s - d) := by
      intro c' hds hc'
      rw [← ih c' (s - d)]
      apply Finset.card_bij (fun (v : Fin (k + 1) → Fin w) _ => fun i : Fin k => v i.castSucc)
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        obtain ⟨⟨hsum, hc⟩, hlast⟩ := hv
        rw [Fin.sum_univ_castSucc] at hsum
        rw [hcnt] at hc
        change (∑ i : Fin k, (v i.castSucc).val) + (v (Fin.last k)).val = s at hsum
        change (v (Fin.last k)).val = d at hlast
        rw [hlast] at hc
        refine ⟨by omega, ?_⟩
        by_cases hdb : d = b
        · rw [if_pos hdb] at hc'; rw [if_pos hdb] at hc; omega
        · rw [if_neg hdb] at hc'; rw [if_neg hdb] at hc; omega
      · intro v1 hv1 v2 hv2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
        funext i
        refine Fin.lastCases ?_ (fun j => congrFun heq j) i
        exact Fin.ext (hv1.2.trans hv2.2.symm)
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨Fin.snoc u ⟨d, hdw⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega
          · rw [hcnt]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
            have he : (fun i : Fin k => u i) = u := rfl
            rw [he, hu.2]
            by_cases hdb : d = b
            · rw [if_pos hdb] at hc'; rw [if_pos hdb]; omega
            · rw [if_neg hdb] at hc'; rw [if_neg hdb]; omega
          · show lastVal (Fin.snoc (α := fun _ => Fin w) u ⟨d, hdw⟩) = d
            simp [lastVal]
        · funext j; simp
    by_cases hds : d ≤ s
    · rw [if_pos hds]
      by_cases hdb : d = b
      · rw [if_pos hdb]
        by_cases hc0 : c = 0
        · rw [if_pos hc0]
          simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_filter,
            Finset.mem_univ, true_and]
          intro v ⟨_, hc⟩ hlast
          rw [hcnt] at hc
          change (v (Fin.last k)).val = d at hlast
          rw [hlast, if_pos hdb] at hc
          omega
        · rw [if_neg hc0]; exact key (c - 1) hds (by rw [if_pos hdb]; omega)
      · rw [if_neg hdb]; exact key c hds (by rw [if_neg hdb])
    · rw [if_neg hds]
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      intro v ⟨hsum, _⟩ hlast
      rw [Fin.sum_univ_castSucc] at hsum
      change (∑ i : Fin k, (v i.castSucc).val) + (v (Fin.last k)).val = s at hsum
      change (v (Fin.last k)).val = d at hlast
      omega

/-- Linear-time two-row DP (`cnt = 0` row, `cnt = 1` row): window convolution minus the `b` shift. -/
def dpRowStep (w b V : Nat) (r : List Nat × List Nat) : List Nat × List Nat :=
  (List.zipWith (· - ·) (convWin w V r.1) (List.replicate b 0 ++ r.1),
   List.zipWith (· + ·) (List.zipWith (· - ·) (convWin w V r.2) (List.replicate b 0 ++ r.2))
     (List.replicate b 0 ++ r.1))

def dpRows (w b V : Nat) : Nat → List Nat × List Nat
  | 0 => (1 :: List.replicate V 0, List.replicate (V + 1) 0)
  | k + 1 => dpRowStep w b V (dpRows w b V k)

private theorem getD_zipWith' (f : Nat → Nat → Nat) (l1 l2 : List Nat) (s : Nat)
    (h1 : s < l1.length) (h2 : s < l2.length) :
    (List.zipWith f l1 l2).getD s 0 = f (l1.getD s 0) (l2.getD s 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2]

private theorem getD_shift (b : Nat) (r : List Nat) (s : Nat) :
    (List.replicate b 0 ++ r).getD s 0 = if b ≤ s then r.getD (s - b) 0 else 0 := by
  split_ifs with h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    simp [List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
    simp [show s < b by omega]

private theorem dpCnt_succ_split (w b : Nat) (hb : b < w) (k c s : Nat) :
    dpCnt w b (k + 1) c s + (if b ≤ s then dpCnt w b k c (s - b) else 0) =
      convSpec w (dpCnt w b k c) s +
        (if b ≤ s then (if c = 0 then 0 else dpCnt w b k (c - 1) (s - b)) else 0) := by
  have hmem : b ∈ Finset.range w := Finset.mem_range.mpr hb
  simp only [dpCnt, convSpec]
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hrest : (∑ d ∈ (Finset.range w).erase b,
      if d ≤ s then (if d = b then (if c = 0 then 0 else dpCnt w b k (c - 1) (s - d))
        else dpCnt w b k c (s - d)) else 0) =
      ∑ d ∈ (Finset.range w).erase b, if d ≤ s then dpCnt w b k c (s - d) else 0 := by
    apply Finset.sum_congr rfl
    intro d hd
    rw [if_neg (Finset.ne_of_mem_erase hd)]
  rw [hrest]
  by_cases hbs : b ≤ s
  · simp only [hbs, ↓reduceIte]; omega
  · simp only [hbs, ↓reduceIte]

private theorem convSpec_ge (w : Nat) (g : Nat → Nat) (s b : Nat) (hb : b < w) (hbs : b ≤ s) :
    g (s - b) ≤ convSpec w g s := by
  unfold convSpec
  have := Finset.single_le_sum (f := fun d => if d ≤ s then g (s - d) else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hb)
  simpa [hbs] using this

theorem dpRows_spec (w b V : Nat) (hw : 0 < w) (hb : b < w) : ∀ k,
    (dpRows w b V k).1.length = V + 1 ∧ (dpRows w b V k).2.length = V + 1 ∧
      ∀ s ≤ V, (dpRows w b V k).1.getD s 0 = dpCnt w b k 0 s ∧
        (dpRows w b V k).2.getD s 0 = dpCnt w b k 1 s := by
  intro k
  induction k with
  | zero =>
    refine ⟨by simp [dpRows], by simp [dpRows], fun s hs => ?_⟩
    cases s with
    | zero => simp [dpRows, dpCnt]
    | succ s' =>
      simp [dpRows, dpCnt, List.getD_eq_getElem?_getD, show s' + 1 < V + 1 by omega]
  | succ k ih =>
    obtain ⟨hl0, hl1, hget⟩ := ih
    set r := dpRows w b V k with hr
    have hc0 := convWin_spec w V hw r.1 (dpCnt w b k 0) (fun s hs => (hget s hs).1)
      (fun s hs => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
    have hc1 := convWin_spec w V hw r.2 (dpCnt w b k 1) (fun s hs => (hget s hs).2)
      (fun s hs => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl)
    have hsh0 : (List.replicate b 0 ++ r.1).length = b + (V + 1) := by simp [hl0]
    have hsh1 : (List.replicate b 0 ++ r.2).length = b + (V + 1) := by simp [hl1]
    show (dpRowStep w b V r).1.length = V + 1 ∧ (dpRowStep w b V r).2.length = V + 1 ∧
      ∀ s ≤ V, (dpRowStep w b V r).1.getD s 0 = dpCnt w b (k + 1) 0 s ∧
        (dpRowStep w b V r).2.getD s 0 = dpCnt w b (k + 1) 1 s
    simp only [dpRowStep]
    refine ⟨by rw [List.length_zipWith, hc0.1, hsh0]; omega,
      by rw [List.length_zipWith, List.length_zipWith, hc1.1, hsh1, hsh0]; omega, fun s hs => ⟨?_, ?_⟩⟩
    · rw [getD_zipWith' _ _ _ _ (by rw [hc0.1]; omega) (by rw [hsh0]; omega), hc0.2 s hs, getD_shift]
      have hsp := dpCnt_succ_split w b hb k 0 s
      have hsh : (if b ≤ s then r.1.getD (s - b) 0 else 0) =
          (if b ≤ s then dpCnt w b k 0 (s - b) else 0) := by
        split_ifs with hbs
        · exact (hget (s - b) (by omega)).1
        · rfl
      rw [hsh]
      simp only [↓reduceIte, ite_self, Nat.add_zero] at hsp
      omega
    · rw [getD_zipWith' _ _ _ _ (by rw [List.length_zipWith, hc1.1, hsh1]; omega) (by rw [hsh0]; omega),
        getD_zipWith' _ _ _ _ (by rw [hc1.1]; omega) (by rw [hsh1]; omega), hc1.2 s hs,
        getD_shift, getD_shift]
      have hsp := dpCnt_succ_split w b hb k 1 s
      have hsh1' : (if b ≤ s then r.2.getD (s - b) 0 else 0) =
          (if b ≤ s then dpCnt w b k 1 (s - b) else 0) := by
        split_ifs with hbs
        · exact (hget (s - b) (by omega)).2
        · rfl
      have hsh0' : (if b ≤ s then r.1.getD (s - b) 0 else 0) =
          (if b ≤ s then dpCnt w b k 0 (s - b) else 0) := by
        split_ifs with hbs
        · exact (hget (s - b) (by omega)).1
        · rfl
      rw [hsh1', hsh0']
      by_cases hbs : b ≤ s
      · have hge := convSpec_ge w (dpCnt w b k 1) s b hb hbs
        simp only [hbs, ↓reduceIte, one_ne_zero, Nat.sub_self] at hsp ⊢
        omega
      · simp only [hbs, ↓reduceIte] at hsp ⊢
        omega

/-- Exact per-layer accepted WOTS+C codeword counts (valid, `≤ 1` digit equal to `w - 2`):
    layers 0, 1: `(20, 65, 524)`; layers 2, 3: `(22, 43, 402)` (`N_HTX_3 = N_HTX_2`). -/
def N_HTX_0 : Nat := 3215964800007584794894533017662200
def N_HTX_2 : Nat := 3361878186677697584292042842708536
def N_HTX_3 : Nat := 3361878186677697584292042842708536

def N_HTX (l : Nat) : Nat :=
  if l = 0 then N_HTX_0 else if l = 1 then N_HTX_0 else if l = 2 then N_HTX_2 else N_HTX_3

private theorem dpRows_eval_0 :
    (dpRows 65 63 522 20).1.getD 522 0 + (dpRows 65 63 522 20).2.getD 522 0 = N_HTX_0 := by
  decide +kernel

private theorem dpRows_eval_2 :
    (dpRows 43 41 402 22).1.getD 402 0 + (dpRows 43 41 402 22).2.getD 402 0 = N_HTX_2 := by
  decide +kernel


private theorem wotsSum_eq_prefix (L : Nat) (hL : L ≤ 24) (v : WotsDigits)
    (hzero : ∀ i : Fin 24, L ≤ i.val → (v i).val = 0) :
    wotsSum v = ∑ i : Fin L, (v ⟨i.val, by omega⟩).val := by
  unfold wotsSum
  have h1 : (∑ i : Fin 24, (v i).val) = ∑ i ∈ Finset.range 24, wotsNat v i := by
    rw [← Fin.sum_univ_eq_sum_range (wotsNat v) 24]
    apply Finset.sum_congr rfl; intro i _; simp [wotsNat, i.isLt]
  have h2 : (∑ i : Fin L, (v ⟨i.val, by omega⟩).val) = ∑ i ∈ Finset.range L, wotsNat v i := by
    rw [← Fin.sum_univ_eq_sum_range (wotsNat v) L]
    apply Finset.sum_congr rfl; intro i _; simp [wotsNat, show i.val < 24 by omega]
  rw [h1, h2]
  have h24 : 24 = L + (24 - L) := by omega
  conv_lhs => rw [h24, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range (24 - L), wotsNat v (L + x)) = 0 := by
    apply Finset.sum_eq_zero; intro x hx
    have hx' : L + x < 24 := by have := Finset.mem_range.mp hx; omega
    simp only [wotsNat, hx', ↓reduceDIte]
    exact hzero ⟨L + x, hx'⟩ (Nat.le_add_right L x)
  omega

private theorem step1Count_eq_prefix (l : Nat) (v : WotsDigits) :
    wotsStep1Count l v = ∑ i : Fin (htL l),
      if (v ⟨i.val, lt_of_lt_of_le i.isLt (htL_le_24 l)⟩).val = htW l - 2 then 1 else 0 := by
  have hL := htL_le_24 l
  let g : Nat → Nat := fun i => if h : i < 24 then (if (v ⟨i, h⟩).val = htW l - 2 then 1 else 0) else 0
  have h1 : wotsStep1Count l v = ∑ i ∈ Finset.range 24, if i < htL l then g i else 0 := by
    unfold wotsStep1Count
    rw [← Fin.sum_univ_eq_sum_range (fun i => if i < htL l then g i else 0) 24]
    apply Finset.sum_congr rfl; intro i _
    by_cases hi : i.val < htL l
    · simp [g, hi, i.isLt]
    · simp [g, hi]
  have h2 : (∑ i : Fin (htL l), if (v ⟨i.val, lt_of_lt_of_le i.isLt hL⟩).val = htW l - 2 then 1 else 0) =
      ∑ i ∈ Finset.range (htL l), g i := by
    rw [← Fin.sum_univ_eq_sum_range g (htL l)]
    apply Finset.sum_congr rfl; intro i _; simp [g, show i.val < 24 by omega]
  rw [h1, h2]
  have h24 : 24 = htL l + (24 - htL l) := by omega
  conv_lhs => rw [h24, Finset.sum_range_add]
  have hhead : (∑ x ∈ Finset.range (htL l), if x < htL l then g x else 0) =
      ∑ x ∈ Finset.range (htL l), g x := by
    apply Finset.sum_congr rfl; intro x hx; rw [if_pos (Finset.mem_range.mp hx)]
  have htail : (∑ x ∈ Finset.range (24 - htL l), if htL l + x < htL l then g (htL l + x) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x _; rw [if_neg (by omega)]
  rw [hhead, htail, Nat.add_zero]

set_option maxRecDepth 2000 in
/-- Generic transfer from `Fin 24 → Fin 80` (zero tail `i ≥ L`) to `Fin L → Fin w` for any predicate. -/
private theorem card_valid_transfer (L w : Nat) (hL : L ≤ 24) (hw : 0 < w) (hw80 : w ≤ 80)
    (P : (Fin L → Fin w) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun v : WotsDigits =>
      (∀ i : Fin 24, (v i).val < w) ∧ (∀ i : Fin 24, L ≤ i.val → (v i).val = 0) ∧
        P (fun i : Fin L => ⟨(v ⟨i.val, by omega⟩).val % w, Nat.mod_lt _ hw⟩))).card =
      (Finset.univ.filter P).card := by
  apply Finset.card_bij
    (fun (v : WotsDigits) _ => fun i : Fin L =>
      (⟨(v ⟨i.val, by omega⟩).val % w, Nat.mod_lt _ hw⟩ : Fin w))
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.2.2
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
    have hvzero : ∀ i : Fin 24, L ≤ i.val → (v i).val = 0 := by
      intro i hi; simp only [v, show ¬ (i.val < L) by omega, ↓reduceDIte]
    have hres : (fun i : Fin L => (⟨(v ⟨i.val, by omega⟩).val % w, Nat.mod_lt _ hw⟩ : Fin w)) = u := by
      funext j; apply Fin.ext; simp [v, j.isLt, Nat.mod_eq_of_lt (u j).isLt]
    refine ⟨v, ?_, hres⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i => ?_, hvzero, by rw [hres]; exact hu⟩
    simp only [v]; split_ifs with h
    · exact (u ⟨i.val, h⟩).isLt
    · exact hw

private theorem card_sum_cnt_le_one (L w V b : Nat) :
    (Finset.univ.filter (fun u : Fin L → Fin w => ∑ i : Fin L, (u i).val = V ∧ cntEq b u ≤ 1)).card =
      dpCnt w b L 0 V + dpCnt w b L 1 V := by
  rw [← card_fin_sum_cnt_eq w b L 0 V, ← card_fin_sum_cnt_eq w b L 1 V]
  have hsplit : Finset.univ.filter (fun u : Fin L → Fin w => ∑ i : Fin L, (u i).val = V ∧ cntEq b u ≤ 1) =
      Finset.univ.filter (fun u : Fin L → Fin w => ∑ i : Fin L, (u i).val = V ∧ cntEq b u = 0) ∪
        Finset.univ.filter (fun u : Fin L → Fin w => ∑ i : Fin L, (u i).val = V ∧ cntEq b u = 1) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  rw [hsplit, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_filter]
  intro u _ h1 h2; omega

private theorem card_validWotsX_gen (l : Nat) : (Finset.univ.filter (wotsValidX l)).card =
    dpCnt (htW l) (htW l - 2) (htL l) 0 (htV l) + dpCnt (htW l) (htW l - 2) (htL l) 1 (htV l) := by
  have hL := htL_le_24 l
  have hw := htW_pos l
  have hw80 := htW_le_80 l
  have htr := card_valid_transfer (htL l) (htW l) hL hw hw80
    (fun u => ∑ i : Fin (htL l), (u i).val = htV l ∧ cntEq (htW l - 2) u ≤ 1)
  rw [card_sum_cnt_le_one] at htr
  have hcongr : Finset.univ.filter (wotsValidX l) = Finset.univ.filter (fun v : WotsDigits =>
      (∀ i : Fin 24, (v i).val < htW l) ∧ (∀ i : Fin 24, htL l ≤ i.val → (v i).val = 0) ∧
        (fun u : Fin (htL l) → Fin (htW l) => ∑ i : Fin (htL l), (u i).val = htV l ∧
          cntEq (htW l - 2) u ≤ 1)
          (fun i : Fin (htL l) => ⟨(v ⟨i.val, by omega⟩).val % htW l, Nat.mod_lt _ hw⟩)) := by
    apply Finset.filter_congr
    intro v _
    simp only [wotsValidX, wotsValid]
    constructor
    · rintro ⟨⟨hlt, hz, hs⟩, hc⟩
      refine ⟨hlt, hz, ?_, ?_⟩
      · rw [← hs, wotsSum_eq_prefix (htL l) hL v hz]
        apply Finset.sum_congr rfl; intro i _
        exact Nat.mod_eq_of_lt (hlt _)
      · rw [step1Count_eq_prefix] at hc
        unfold cntEq
        refine le_trans (le_of_eq ?_) hc
        apply Finset.sum_congr rfl; intro i _
        simp only [Nat.mod_eq_of_lt (hlt _)]
    · rintro ⟨hlt, hz, hs, hc⟩
      refine ⟨⟨hlt, hz, ?_⟩, ?_⟩
      · rw [wotsSum_eq_prefix (htL l) hL v hz, ← hs]
        apply Finset.sum_congr rfl; intro i _
        exact (Nat.mod_eq_of_lt (hlt _)).symm
      · rw [step1Count_eq_prefix]
        unfold cntEq at hc
        refine le_trans (le_of_eq ?_) hc
        apply Finset.sum_congr rfl; intro i _
        simp only [Nat.mod_eq_of_lt (hlt _)]
  rw [hcongr, htr]


private theorem dpCnt_num_0 : dpCnt 65 63 20 0 522 + dpCnt 65 63 20 1 522 = N_HTX_0 := by
  have h := (dpRows_spec 65 63 522 (by decide) (by decide) 20).2.2 522 le_rfl
  rw [← h.1, ← h.2]; exact dpRows_eval_0

private theorem dpCnt_num_2 : dpCnt 43 41 22 0 402 + dpCnt 43 41 22 1 402 = N_HTX_2 := by
  have h := (dpRows_spec 43 41 402 (by decide) (by decide) 22).2.2 402 le_rfl
  rw [← h.1, ← h.2]; exact dpRows_eval_2

private theorem dpCnt_num_3 : dpCnt 43 41 22 0 402 + dpCnt 43 41 22 1 402 = N_HTX_3 := dpCnt_num_2

/-- Exact accepted-codeword counts `N_HTX l` (kernel-checked DP, `≤ 1` step-1 digit). -/
theorem card_validWotsX (l : Nat) : (Finset.univ.filter (wotsValidX l)).card = N_HTX l := by
  rw [card_validWotsX_gen]
  match l with
  | 0 =>
    rw [show htW 0 = 65 from rfl, show htL 0 = 20 from rfl, show htV 0 = 522 from rfl,
      show (65 : Nat) - 2 = 63 from rfl, show N_HTX 0 = N_HTX_0 from rfl]
    exact dpCnt_num_0
  | 1 =>
    rw [show htW 1 = 65 from rfl, show htL 1 = 20 from rfl, show htV 1 = 522 from rfl,
      show (65 : Nat) - 2 = 63 from rfl, show N_HTX 1 = N_HTX_0 from rfl]
    exact dpCnt_num_0
  | 2 =>
    rw [show htW 2 = 43 from rfl, show htL 2 = 22 from rfl, show htV 2 = 402 from rfl,
      show (43 : Nat) - 2 = 41 from rfl, show N_HTX 2 = N_HTX_2 from rfl]
    exact dpCnt_num_2
  | k + 3 =>
    have hN : N_HTX (k + 3) = N_HTX_3 := by simp [N_HTX]
    rw [show htW (k + 3) = 43 from rfl, show htL (k + 3) = 22 from rfl, show htV (k + 3) = 402 from rfl,
      show (43 : Nat) - 2 = 41 from rfl, hN]
    exact dpCnt_num_3

theorem nHtx_pos (l : Nat) : 0 < N_HTX l := by
  unfold N_HTX N_HTX_0 N_HTX_2 N_HTX_3; split_ifs <;> decide

theorem wots_x136_cap (l : Nat) : WOTS_HIT_K * htCarryT l * N_HTX l < 2 ^ 136 - 1 := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [WOTS_HIT_K, htCarryT, N_HTX, N_HTX_3]

/-! #### Meet-in-the-Middle 64-bit WOTS+C Unranking (`dp1[i][s] = i * dp0[i-1][s-b]`) -/

/-- Exact combinatorial identity: `dp1[k][s] = k * dp0[k-1][s-b]`. -/
def dp1H (w b H s : Nat) : Nat :=
  if 0 < H ∧ b ≤ s then H * dpCnt w b (H - 1) 0 (s - b) else 0

theorem dpCnt_one_eq (w b : Nat) (hb : b < w) : ∀ k s, dpCnt w b k 1 s = dp1H w b k s := by
  intro k
  induction k with
  | zero => intro s; simp [dpCnt, dp1H]
  | succ k ih =>
    intro s
    simp only [dpCnt, dp1H, Nat.succ_pos, true_and, Nat.add_sub_cancel]
    have hmem : b ∈ Finset.range w := Finset.mem_range.mpr hb
    rw [← Finset.add_sum_erase _ _ hmem]
    have hbTerm : (if b ≤ s then (if b = b then (if (1 : Nat) = 0 then 0 else dpCnt w b k (1 - 1) (s - b))
        else dpCnt w b k 1 (s - b)) else 0) = if b ≤ s then dpCnt w b k 0 (s - b) else 0 := by
      simp
    rw [hbTerm]
    have hrest : ∑ d ∈ (Finset.range w).erase b,
        (if d ≤ s then (if d = b then (if (1 : Nat) = 0 then 0 else dpCnt w b k (1 - 1) (s - d))
          else dpCnt w b k 1 (s - d)) else 0) =
        if b ≤ s then k * dpCnt w b k 0 (s - b) else 0 := by
      by_cases hk : k = 0
      · subst hk
        simp only [zero_mul, ite_self]
        apply Finset.sum_eq_zero
        intro d hd
        have hne : d ≠ b := Finset.ne_of_mem_erase hd
        simp [hne, dpCnt]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
        have hstep : ∀ d ∈ (Finset.range w).erase b,
            (if d ≤ s then (if d = b then (if (1 : Nat) = 0 then 0 else dpCnt w b k (1 - 1) (s - d))
              else dpCnt w b k 1 (s - d)) else 0) =
            if b ≤ s then k * (if d ≤ s - b then (if d = b then 0 else dpCnt w b (k - 1) 0 (s - b - d)) else 0) else 0 := by
          intro d hd
          have hne : d ≠ b := Finset.ne_of_mem_erase hd
          rw [if_neg hne, ih (s - d), dp1H]
          by_cases hbs : b ≤ s
          · rw [if_pos hbs, if_neg hne]
            by_cases hdsb : d ≤ s - b
            · have hds : d ≤ s := by omega
              have hbsd : b ≤ s - d := by omega
              rw [if_pos hds, if_pos ⟨hkpos, hbsd⟩, if_pos hdsb, show s - d - b = s - b - d by omega]
            · rw [if_neg hdsb, mul_zero]
              by_cases hds : d ≤ s
              · rw [if_pos hds, if_neg (by omega)]
              · rw [if_neg hds]
          · rw [if_neg hbs]
            by_cases hds : d ≤ s
            · rw [if_pos hds, if_neg (by omega)]
            · rw [if_neg hds]
        rw [Finset.sum_congr rfl hstep]
        by_cases hbs : b ≤ s
        · simp only [hbs, ↓reduceIte, ← Finset.mul_sum]
          congr 1
          have hkm1 : k = (k - 1) + 1 := by omega
          conv_rhs => rw [hkm1, dpCnt]
          rw [← Finset.add_sum_erase _ _ hmem]
          simp
        · simp [hbs]
    rw [hrest]
    by_cases hbs : b ≤ s
    · simp only [hbs, ↓reduceIte]; ring
    · simp [hbs]

/-- Scan `d = 0..w-1` skipping `b`, subtracting `dp0[k][s - d]` until `r < dp0[k][s - d]`. -/
def unrankHalf0Find (w b k s r d : Nat) : Nat × Nat :=
  if d < w then
    if d = b then unrankHalf0Find w b k s r (d + 1)
    else if d ≤ s then
      let c := dpCnt w b k 0 (s - d)
      if r < c then (d, r)
      else unrankHalf0Find w b k s (r - c) (d + 1)
    else (0, 0)
  else (0, 0)
termination_by w - d

/-- Lexicographic unranker for a half-tuple of length `k`, sum `s`, zero entries `= b`. -/
def unrankHalf0 (w b : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, s, r =>
      let res := unrankHalf0Find w b k s r 0
      res.1 :: unrankHalf0 w b k (s - res.1) res.2

/-- Partial sum of `dp0[k][s - d']` over `d' ∈ [lo, hi)` skipping `b`. -/
def dp0Seg (w b k s lo hi : Nat) : Nat :=
  ∑ d ∈ Finset.Ico lo hi, if d = b then 0 else if d ≤ s then dpCnt w b k 0 (s - d) else 0

private theorem dp0Seg_full (w b k s : Nat) : dp0Seg w b k s 0 w = dpCnt w b (k + 1) 0 s := by
  unfold dp0Seg
  rw [Nat.Ico_zero_eq_range, dpCnt]
  apply Finset.sum_congr rfl; intro d _
  by_cases hdb : d = b <;> by_cases hds : d ≤ s <;> simp [hdb, hds]

private theorem dp0Seg_succ (w b k s lo hi : Nat) (h : lo < hi) :
    dp0Seg w b k s lo hi =
      (if lo = b then 0 else if lo ≤ s then dpCnt w b k 0 (s - lo) else 0) +
        dp0Seg w b k s (lo + 1) hi := by
  unfold dp0Seg
  rw [Finset.sum_eq_sum_Ico_succ_bot h]

private theorem dp0Seg_split (w b k s lo mid hi : Nat) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    dp0Seg w b k s lo hi = dp0Seg w b k s lo mid + dp0Seg w b k s mid hi := by
  unfold dp0Seg
  exact (Finset.sum_Ico_consecutive _ h1 h2).symm

private theorem dp0Seg_zero_above (w b k s lo hi : Nat) (h : s < lo) :
    dp0Seg w b k s lo hi = 0 := by
  unfold dp0Seg
  apply Finset.sum_eq_zero; intro d hd
  have hlo : lo ≤ d := (Finset.mem_Ico.mp hd).1
  simp [show ¬ d ≤ s by omega]

private theorem unrankHalf0Find_spec (w b k s : Nat) :
    ∀ d r, d ≤ w → r < dp0Seg w b k s d w →
      let res := unrankHalf0Find w b k s r d
      d ≤ res.1 ∧ res.1 < w ∧ res.1 ≠ b ∧ res.1 ≤ s ∧
        res.2 < dpCnt w b k 0 (s - res.1) ∧
        dp0Seg w b k s d res.1 + res.2 = r := by
  intro d
  induction hrem : w - d generalizing d with
  | zero =>
    intro r hdw hr
    have hEq : d = w := by omega
    subst hEq; unfold dp0Seg at hr; simp at hr
  | succ m ih =>
    intro r hdw hr
    have hlt : d < w := by omega
    rw [unrankHalf0Find, if_pos hlt]
    rw [dp0Seg_succ w b k s d w hlt] at hr
    by_cases hdb : d = b
    · rw [if_pos hdb]
      rw [if_pos hdb, Nat.zero_add] at hr
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (d + 1) (by omega) r (by omega) hr
      refine ⟨by omega, h2, h3, h4, h5, ?_⟩
      rw [dp0Seg_succ w b k s d _ (by omega), if_pos hdb, Nat.zero_add, h6]
    · rw [if_neg hdb]
      rw [if_neg hdb] at hr
      by_cases hds : d ≤ s
      · rw [if_pos hds]
        rw [if_pos hds] at hr
        by_cases hrc : r < dpCnt w b k 0 (s - d)
        · rw [if_pos hrc]
          refine ⟨le_rfl, hlt, hdb, hds, hrc, ?_⟩
          simp [dp0Seg]
        · rw [if_neg hrc]
          have hr' : r - dpCnt w b k 0 (s - d) < dp0Seg w b k s (d + 1) w := by omega
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih (d + 1) (by omega) _ (by omega) hr'
          refine ⟨by omega, h2, h3, h4, h5, ?_⟩
          rw [dp0Seg_succ w b k s d _ (by omega), if_neg hdb, if_pos hds]
          omega
      · exfalso
        rw [if_neg hds, Nat.zero_add, dp0Seg_zero_above w b k s (d + 1) w (by omega)] at hr
        omega

/-- Lexicographic rank of a `b`-free half-tuple. -/
def rankHalf0 (w b : Nat) : List Nat → Nat
  | [] => 0
  | d :: rest => dp0Seg w b rest.length (d + rest.sum) 0 d + rankHalf0 w b rest

theorem unrankHalf0_spec (w b : Nat) : ∀ k s r, r < dpCnt w b k 0 s →
    let u := unrankHalf0 w b k s r
    u.length = k ∧ u.sum = s ∧ (∀ x ∈ u, x < w ∧ x ≠ b) ∧ rankHalf0 w b u = r := by
  intro k
  induction k with
  | zero =>
    intro s r hr
    unfold dpCnt at hr
    by_cases hs : s = 0
    · subst hs; simp only [and_self, ↓reduceIte] at hr
      simp [unrankHalf0, rankHalf0]; omega
    · simp [hs] at hr
  | succ k ih =>
    intro s r hr
    have hr' : r < dp0Seg w b k s 0 w := by rw [dp0Seg_full]; exact hr
    obtain ⟨_, hdw, hdb, hds, hr2, hseg⟩ := unrankHalf0Find_spec w b k s 0 r (Nat.zero_le _) hr'
    set res := unrankHalf0Find w b k s r 0
    obtain ⟨hlen, hsum, hmem, hrk⟩ := ih (s - res.1) res.2 hr2
    change (res.1 :: unrankHalf0 w b k (s - res.1) res.2).length = k + 1 ∧
      (res.1 :: unrankHalf0 w b k (s - res.1) res.2).sum = s ∧
      (∀ x ∈ res.1 :: unrankHalf0 w b k (s - res.1) res.2, x < w ∧ x ≠ b) ∧
      rankHalf0 w b (res.1 :: unrankHalf0 w b k (s - res.1) res.2) = r
    refine ⟨by simp [hlen], by simp [hsum]; omega, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨hdw, hdb⟩
      · exact hmem x hx
    · simp only [rankHalf0, hlen, hsum, show res.1 + (s - res.1) = s by omega, hrk]
      exact hseg

/-- Unrank a half-tuple of length `H`, sum `s`, with exactly one entry `= b`:
    `pos = r / dp0[H-1][s-b]`, `r0 = r % dp0[H-1][s-b]`, insert `b` at index `pos`. -/
def unrankHalf1 (w b H s r : Nat) : List Nat :=
  let denom := dpCnt w b (H - 1) 0 (s - b)
  let pos := r / denom
  let r0 := r % denom
  let rest := unrankHalf0 w b (H - 1) (s - b) r0
  rest.take pos ++ b :: rest.drop pos

/-- First index of `b` in `u`. -/
def firstIdxOf (b : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => if x = b then 0 else 1 + firstIdxOf b xs

private theorem firstIdxOf_insert {b : Nat} {pos : Nat} {rest : List Nat}
    (hpos : pos ≤ rest.length) (hno : ∀ x ∈ rest, x ≠ b) :
    firstIdxOf b (rest.take pos ++ b :: rest.drop pos) = pos := by
  induction rest generalizing pos with
  | nil =>
    simp at hpos; subst hpos; simp [firstIdxOf]
  | cons y ys ih =>
    cases pos with
    | zero => simp [firstIdxOf]
    | succ p =>
      have hy : y ≠ b := hno y (List.mem_cons_self ..)
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, firstIdxOf, if_neg hy]
      rw [ih (by simpa using hpos) (fun x hx => hno x (List.mem_cons_of_mem _ hx))]
      omega

private theorem count_eq_zero_of_ne {b : Nat} {xs : List Nat} (h : ∀ x ∈ xs, x ≠ b) :
    xs.count b = 0 := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.count_cons, beq_eq_false_iff_ne.mpr (h y (List.mem_cons_self ..)),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

private theorem remove_insert_eq {b : Nat} {pos : Nat} {rest : List Nat} (hpos : pos ≤ rest.length) :
    let u := rest.take pos ++ b :: rest.drop pos
    u.take pos ++ u.drop (pos + 1) = rest := by
  have hl : (rest.take pos).length = pos := by simp [List.length_take]; omega
  dsimp only
  rw [List.take_left' hl, List.drop_append, hl, List.drop_eq_nil_of_le (by omega), List.nil_append,
    show pos + 1 - pos = 1 by omega]
  exact List.take_append_drop pos rest

/-- Rank of a half-tuple with exactly one entry `= b`. -/
def rankHalf1 (w b : Nat) (u : List Nat) : Nat :=
  let pos := firstIdxOf b u
  let rest := u.take pos ++ u.drop (pos + 1)
  pos * dpCnt w b (u.length - 1) 0 (u.sum - b) + rankHalf0 w b rest

theorem unrankHalf1_spec (w b H s r : Nat) (hb : b < w) (hr : r < dp1H w b H s) :
    let u := unrankHalf1 w b H s r
    u.length = H ∧ u.sum = s ∧ (∀ x ∈ u, x < w) ∧ u.count b = 1 ∧ rankHalf1 w b u = r := by
  unfold dp1H at hr
  by_cases hHs : 0 < H ∧ b ≤ s
  · rw [if_pos hHs] at hr
    set denom := dpCnt w b (H - 1) 0 (s - b)
    have hdenom : 0 < denom := by
      by_contra h0; push Not at h0
      have : denom = 0 := by omega
      rw [this, mul_zero] at hr; omega
    have hpos_lt : r / denom < H := (Nat.div_lt_iff_lt_mul hdenom).mpr hr
    have hr0_lt : r % denom < denom := Nat.mod_lt r hdenom
    obtain ⟨hlen, hsum, hmem, hrk⟩ := unrankHalf0_spec w b (H - 1) (s - b) (r % denom) hr0_lt
    set rest := unrankHalf0 w b (H - 1) (s - b) (r % denom)
    set pos := r / denom
    have hpos_le : pos ≤ rest.length := by omega
    have hlenU : (rest.take pos ++ b :: rest.drop pos).length = H := by
      simp [List.length_take, List.length_drop]; omega
    have hsumU : (rest.take pos ++ b :: rest.drop pos).sum = s := by
      have hsp := congrArg List.sum (List.take_append_drop pos rest)
      rw [List.sum_append] at hsp
      simp only [List.sum_append, List.sum_cons]
      omega
    have hmemU : ∀ x ∈ rest.take pos ++ b :: rest.drop pos, x < w := by
      intro x hx
      rw [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact (hmem x (List.mem_of_mem_take hx)).1
      · exact hb
      · exact (hmem x (List.mem_of_mem_drop hx)).1
    have hcntU : (rest.take pos ++ b :: rest.drop pos).count b = 1 := by
      rw [List.count_append, List.count_cons, beq_self_eq_true,
        count_eq_zero_of_ne (fun x hx => (hmem x (List.mem_of_mem_take hx)).2),
        count_eq_zero_of_ne (fun x hx => (hmem x (List.mem_of_mem_drop hx)).2)]; decide
    have hfi : firstIdxOf b (rest.take pos ++ b :: rest.drop pos) = pos :=
      firstIdxOf_insert hpos_le (fun x hx => (hmem x hx).2)
    have hrm : (rest.take pos ++ b :: rest.drop pos).take pos ++
        (rest.take pos ++ b :: rest.drop pos).drop (pos + 1) = rest := remove_insert_eq hpos_le
    refine ⟨hlenU, hsumU, hmemU, hcntU, ?_⟩
    unfold unrankHalf1 rankHalf1
    dsimp only
    rw [hfi, hrm, hlenU, hsumU, hrk, Nat.mul_comm]
    exact Nat.div_add_mod r denom
  · rw [if_neg hHs] at hr; omega

/-- Meet-in-the-Middle split-sum counts (`sA + sB = V`, `(cA, cB) ∈ {(0,0), (0,1), (1,0)}`). -/
def mitmCnt0 (w b H V sA : Nat) : Nat :=
  let sB := V - sA
  dpCnt w b H 0 sA * (dpCnt w b H 0 sB + dp1H w b H sB)

def mitmCnt1 (w b H V sA : Nat) : Nat :=
  let sB := V - sA
  dp1H w b H sA * dpCnt w b H 0 sB

def mitmCnt (w b H V sA : Nat) : Nat :=
  mitmCnt0 w b H V sA + mitmCnt1 w b H V sA

def mitmPref (w b H V : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => mitmPref w b H V n + mitmCnt w b H V n

private theorem mitmPref_eq_sum (w b H V : Nat) : ∀ n,
    mitmPref w b H V n = ∑ i ∈ Finset.range n, mitmCnt w b H V i := by
  intro n; induction n with
  | zero => simp [mitmPref]
  | succ n ih => rw [mitmPref, Finset.sum_range_succ, ih]

private theorem dpCnt_add_zero (w b k1 : Nat) : ∀ k2 s,
    dpCnt w b (k1 + k2) 0 s = ∑ sA ∈ Finset.range (s + 1), dpCnt w b k1 0 sA * dpCnt w b k2 0 (s - sA) := by
  intro k2
  induction k2 with
  | zero =>
    intro s
    rw [Nat.add_zero, Finset.sum_eq_single s]
    · simp [dpCnt]
    · intro x hx hne; simp [dpCnt, show s - x ≠ 0 by have := Finset.mem_range.mp hx; omega]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) h
  | succ k2 ih =>
    intro s
    rw [← Nat.add_assoc, dpCnt]
    have h1 : ∀ d ∈ Finset.range w,
        (if d ≤ s then (if d = b then (if (0 : Nat) = 0 then 0 else dpCnt w b (k1 + k2) (0 - 1) (s - d))
          else dpCnt w b (k1 + k2) 0 (s - d)) else 0) =
        ∑ sA ∈ Finset.range (s + 1), dpCnt w b k1 0 sA *
          (if d ≤ s - sA then (if d = b then (if (0 : Nat) = 0 then 0 else dpCnt w b k2 (0 - 1) (s - sA - d))
            else dpCnt w b k2 0 (s - sA - d)) else 0) := by
      intro d _
      simp only [↓reduceIte]
      by_cases hds : d ≤ s
      · rw [if_pos hds]
        by_cases hdb : d = b
        · simp [hdb]
        · rw [if_neg hdb, ih (s - d)]
          conv_rhs => rw [show s + 1 = (s - d + 1) + d by omega, Finset.sum_range_add]
          have hzero : ∑ x ∈ Finset.range d, dpCnt w b k1 0 (s - d + 1 + x) *
              (if d ≤ s - (s - d + 1 + x) then (if d = b then 0 else dpCnt w b k2 0 (s - (s - d + 1 + x) - d)) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hxd : x < d := Finset.mem_range.mp hx
            rw [if_neg (by omega), mul_zero]
          rw [hzero, Nat.add_zero]
          apply Finset.sum_congr rfl; intro sA hsA
          have hsAle : sA ≤ s - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsA)
          rw [if_pos (by omega), if_neg hdb, show s - sA - d = s - d - sA by omega]
      · rw [if_neg hds]
        symm; apply Finset.sum_eq_zero; intro sA _
        rw [if_neg (by omega), mul_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro sA _
    rw [← Finset.mul_sum]; rfl

private theorem dpCnt_add_one (w b k1 : Nat) : ∀ k2 s,
    dpCnt w b (k1 + k2) 1 s =
      ∑ sA ∈ Finset.range (s + 1),
        (dpCnt w b k1 0 sA * dpCnt w b k2 1 (s - sA) + dpCnt w b k1 1 sA * dpCnt w b k2 0 (s - sA)) := by
  intro k2
  induction k2 with
  | zero =>
    intro s
    rw [Nat.add_zero, Finset.sum_eq_single s]
    · simp [dpCnt]
    · intro x hx hne; simp [dpCnt, show s - x ≠ 0 by have := Finset.mem_range.mp hx; omega]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) h
  | succ k2 ih =>
    intro s
    rw [← Nat.add_assoc, dpCnt]
    have h1 : ∀ d ∈ Finset.range w,
        (if d ≤ s then (if d = b then (if (1 : Nat) = 0 then 0 else dpCnt w b (k1 + k2) (1 - 1) (s - d))
          else dpCnt w b (k1 + k2) 1 (s - d)) else 0) =
        ∑ sA ∈ Finset.range (s + 1),
          (dpCnt w b k1 0 sA *
            (if d ≤ s - sA then (if d = b then (if (1 : Nat) = 0 then 0 else dpCnt w b k2 (1 - 1) (s - sA - d))
              else dpCnt w b k2 1 (s - sA - d)) else 0) +
           dpCnt w b k1 1 sA *
            (if d ≤ s - sA then (if d = b then (if (0 : Nat) = 0 then 0 else dpCnt w b k2 (0 - 1) (s - sA - d))
              else dpCnt w b k2 0 (s - sA - d)) else 0)) := by
      intro d _
      simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
      by_cases hds : d ≤ s
      · rw [if_pos hds]
        by_cases hdb : d = b
        · simp only [hdb, ↓reduceIte, dpCnt_add_zero]
          conv_rhs => rw [show s + 1 = (s - b + 1) + b by omega, Finset.sum_range_add]
          have hzero : ∑ x ∈ Finset.range b,
              (dpCnt w b k1 0 (s - b + 1 + x) * (if b ≤ s - (s - b + 1 + x) then dpCnt w b k2 0 (s - (s - b + 1 + x) - b) else 0) +
               dpCnt w b k1 1 (s - b + 1 + x) * (if b ≤ s - (s - b + 1 + x) then 0 else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hxb : x < b := Finset.mem_range.mp hx
            rw [if_neg (by omega), if_neg (by omega)]; simp
          rw [hzero, Nat.add_zero]
          apply Finset.sum_congr rfl; intro sA hsA
          have hsAle : sA ≤ s - b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsA)
          rw [if_pos (by omega), show s - sA - b = s - b - sA by omega]; simp
        · rw [if_neg hdb, ih (s - d)]
          conv_rhs => rw [show s + 1 = (s - d + 1) + d by omega, Finset.sum_range_add]
          have hzero : ∑ x ∈ Finset.range d,
              (dpCnt w b k1 0 (s - d + 1 + x) *
                (if d ≤ s - (s - d + 1 + x) then (if d = b then dpCnt w b k2 0 (s - (s - d + 1 + x) - d)
                  else dpCnt w b k2 1 (s - (s - d + 1 + x) - d)) else 0) +
               dpCnt w b k1 1 (s - d + 1 + x) *
                (if d ≤ s - (s - d + 1 + x) then (if d = b then 0 else dpCnt w b k2 0 (s - (s - d + 1 + x) - d)) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hxd : x < d := Finset.mem_range.mp hx
            rw [if_neg (by omega), if_neg (by omega)]; simp
          rw [hzero, Nat.add_zero]
          apply Finset.sum_congr rfl; intro sA hsA
          have hsAle : sA ≤ s - d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hsA)
          rw [if_pos (by omega), if_neg hdb, if_pos (by omega), if_neg hdb, show s - sA - d = s - d - sA by omega]
      · rw [if_neg hds]
        symm; apply Finset.sum_eq_zero; intro sA _
        rw [if_neg (by omega), if_neg (by omega)]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro sA _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl

theorem mitmPref_eq_dpCnt (w b H V : Nat) (hb : b < w) :
    mitmPref w b H V (V + 1) = dpCnt w b (2 * H) 0 V + dpCnt w b (2 * H) 1 V := by
  rw [mitmPref_eq_sum, show 2 * H = H + H by omega, dpCnt_add_zero, dpCnt_add_one, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro sA _
  unfold mitmCnt mitmCnt0 mitmCnt1; dsimp only
  rw [← dpCnt_one_eq w b hb H sA, ← dpCnt_one_eq w b hb H (V - sA)]
  ring

theorem mitmPref_total (l : Nat) :
    mitmPref (htW l) (htW l - 2) (htHalfL l) (htV l) (htV l + 1) = N_HTX l := by
  rw [mitmPref_eq_dpCnt _ _ _ _ (by have := htW_ge_2 l; omega), ← htL_eq_two_mul_half,
    ← card_validWotsX_gen, card_validWotsX]

/-- Find unique `sA ≤ V` with `mitmPref sA ≤ r < mitmPref (sA + 1)`, returning `(sA, r - mitmPref sA)`. -/
def mitmFindSA (w b H V r sA : Nat) : Nat × Nat :=
  if sA ≤ V then
    let c := mitmCnt w b H V sA
    if r < c then (sA, r)
    else mitmFindSA w b H V (r - c) (sA + 1)
  else (0, 0)
termination_by V + 1 - sA

private theorem mitmFindSA_spec (w b H V : Nat) :
    ∀ sA r, sA ≤ V + 1 → mitmPref w b H V sA + r < mitmPref w b H V (V + 1) →
      let res := mitmFindSA w b H V r sA
      sA ≤ res.1 ∧ res.1 ≤ V ∧ res.2 < mitmCnt w b H V res.1 ∧
        mitmPref w b H V res.1 + res.2 = mitmPref w b H V sA + r := by
  intro sA
  induction hrem : V + 1 - sA generalizing sA with
  | zero =>
    intro r hsA hr; have : sA = V + 1 := by omega
    subst this; omega
  | succ m ih =>
    intro r hsA hr
    have hle : sA ≤ V := by omega
    rw [mitmFindSA, if_pos hle]
    by_cases hrc : r < mitmCnt w b H V sA
    · rw [if_pos hrc]; exact ⟨le_rfl, hle, hrc, rfl⟩
    · rw [if_neg hrc]
      have hpr : mitmPref w b H V (sA + 1) + (r - mitmCnt w b H V sA) = mitmPref w b H V sA + r := by
        rw [mitmPref]; omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (sA + 1) (by omega) (r - mitmCnt w b H V sA) (by omega) (by omega)
      exact ⟨by omega, h2, h3, by omega⟩

/-- Meet-in-the-Middle WOTS+C unranker matching the RV64IM contract bit-for-bit. -/
def unrankMitm (w b H V r : Nat) : List Nat :=
  let (sA, rem) := mitmFindSA w b H V r 0
  let sB := V - sA
  let dA0 := dpCnt w b H 0 sA
  let dB0 := dpCnt w b H 0 sB
  let sumB := dB0 + dp1H w b H sB
  let cnt0 := dA0 * sumB
  if rem < cnt0 then
    let q := rem / sumB
    let rB := rem % sumB
    let uA := unrankHalf0 w b H sA q
    let uB := if rB < dB0 then unrankHalf0 w b H sB rB else unrankHalf1 w b H sB (rB - dB0)
    uA ++ uB
  else
    let rem1 := rem - cnt0
    let q := rem1 / dB0
    let rB := rem1 % dB0
    let uA := unrankHalf1 w b H sA q
    let uB := unrankHalf0 w b H sB rB
    uA ++ uB

/-- Inverse Meet-in-the-Middle ranker. -/
def rankMitm (w b H V : Nat) (u : List Nat) : Nat :=
  let uA := u.take H
  let uB := u.drop H
  let sA := uA.sum
  let sB := V - sA
  let dA0 := dpCnt w b H 0 sA
  let dB0 := dpCnt w b H 0 sB
  let sumB := dB0 + dp1H w b H sB
  if uA.count b = 0 then
    let rA := rankHalf0 w b uA
    let rB := if uB.count b = 0 then rankHalf0 w b uB else dB0 + rankHalf1 w b uB
    mitmPref w b H V sA + (rA * sumB + rB)
  else
    let rA := rankHalf1 w b uA
    let rB := rankHalf0 w b uB
    mitmPref w b H V sA + (dA0 * sumB + (rA * dB0 + rB))

theorem unrankMitm_spec (w b H V r : Nat) (hb : b < w) (hr : r < mitmPref w b H V (V + 1)) :
    let u := unrankMitm w b H V r
    u.length = 2 * H ∧ u.sum = V ∧ (∀ x ∈ u, x < w) ∧ u.count b ≤ 1 ∧ rankMitm w b H V u = r := by
  obtain ⟨_, hsAV, hrem, hpref⟩ := mitmFindSA_spec w b H V 0 r (Nat.zero_le _) (by simpa [mitmPref] using hr)
  set res := mitmFindSA w b H V r 0
  set sA := res.1; set rem := res.2; set sB := V - sA
  set dA0 := dpCnt w b H 0 sA; set dB0 := dpCnt w b H 0 sB
  set sumB := dB0 + dp1H w b H sB; set cnt0 := dA0 * sumB
  have hpref0 : mitmPref w b H V sA + rem = r := by simpa [mitmPref] using hpref
  unfold unrankMitm
  change let u := (if rem < cnt0 then
      unrankHalf0 w b H sA (rem / sumB) ++
        (if rem % sumB < dB0 then unrankHalf0 w b H sB (rem % sumB)
         else unrankHalf1 w b H sB (rem % sumB - dB0))
    else
      unrankHalf1 w b H sA ((rem - cnt0) / dB0) ++ unrankHalf0 w b H sB ((rem - cnt0) % dB0))
    u.length = 2 * H ∧ u.sum = V ∧ (∀ x ∈ u, x < w) ∧ u.count b ≤ 1 ∧ rankMitm w b H V u = r
  by_cases hlt0 : rem < cnt0
  · rw [if_pos hlt0]
    have hsumB_pos : 0 < sumB := by
      by_contra h0; push Not at h0
      have : sumB = 0 := by omega
      have : cnt0 = 0 := by simp [cnt0, this]
      omega
    have hq_lt : rem / sumB < dA0 := (Nat.div_lt_iff_lt_mul hsumB_pos).mpr hlt0
    have hrB_lt : rem % sumB < sumB := Nat.mod_lt rem hsumB_pos
    obtain ⟨hlA, hsA, hmA, hrkA⟩ := unrankHalf0_spec w b H sA (rem / sumB) hq_lt
    set uA := unrankHalf0 w b H sA (rem / sumB)
    have hcntA : uA.count b = 0 := count_eq_zero_of_ne (fun x hx => (hmA x hx).2)
    by_cases hrB0 : rem % sumB < dB0
    · rw [if_pos hrB0]
      obtain ⟨hlB, hsB, hmB, hrkB⟩ := unrankHalf0_spec w b H sB (rem % sumB) hrB0
      set uB := unrankHalf0 w b H sB (rem % sumB)
      have hcntB : uB.count b = 0 := count_eq_zero_of_ne (fun x hx => (hmB x hx).2)
      refine ⟨by simp [hlA, hlB]; omega, by simp [hsA, hsB]; omega, ?_, ?_, ?_⟩
      · intro x hx; rw [List.mem_append] at hx
        rcases hx with hx | hx; exact (hmA x hx).1; exact (hmB x hx).1
      · rw [List.count_append, hcntA, hcntB]; decide
      · unfold rankMitm; dsimp only
        rw [List.take_left' hlA, List.drop_left' hlA, hsA, hcntA, if_pos rfl, hcntB, if_pos rfl,
          hrkA, hrkB, Nat.mul_comm _ sumB, Nat.div_add_mod, hpref0]
    · rw [if_neg hrB0]
      have hrB1 : rem % sumB - dB0 < dp1H w b H sB := by omega
      obtain ⟨hlB, hsB, hmB, hcntB, hrkB⟩ := unrankHalf1_spec w b H sB (rem % sumB - dB0) hb hrB1
      set uB := unrankHalf1 w b H sB (rem % sumB - dB0)
      refine ⟨by simp [hlA, hlB]; omega, by simp [hsA, hsB]; omega, ?_, ?_, ?_⟩
      · intro x hx; rw [List.mem_append] at hx
        rcases hx with hx | hx; exact (hmA x hx).1; exact hmB x hx
      · rw [List.count_append, hcntA, hcntB]
      · unfold rankMitm; dsimp only
        rw [List.take_left' hlA, List.drop_left' hlA, hsA, hcntA, if_pos rfl, hcntB,
          if_neg (by decide : (1 : Nat) ≠ 0), hrkA, hrkB]
        have hdm : rem / sumB * sumB + (dB0 + (rem % sumB - dB0)) = rem := by
          have := Nat.div_add_mod rem sumB; rw [Nat.mul_comm] at this; omega
        rw [hdm, hpref0]
  · rw [if_neg hlt0]
    have hrem1 : rem - cnt0 < dp1H w b H sA * dB0 := by
      have hcEq : mitmCnt w b H V sA = cnt0 + dp1H w b H sA * dB0 := rfl
      omega
    have hdB0_pos : 0 < dB0 := by
      by_contra h0; push Not at h0
      have : dB0 = 0 := by omega
      rw [this, mul_zero] at hrem1; omega
    have hq_lt : (rem - cnt0) / dB0 < dp1H w b H sA := (Nat.div_lt_iff_lt_mul hdB0_pos).mpr hrem1
    have hrB_lt : (rem - cnt0) % dB0 < dB0 := Nat.mod_lt _ hdB0_pos
    obtain ⟨hlA, hsA, hmA, hcntA, hrkA⟩ := unrankHalf1_spec w b H sA ((rem - cnt0) / dB0) hb hq_lt
    obtain ⟨hlB, hsB, hmB, hrkB⟩ := unrankHalf0_spec w b H sB ((rem - cnt0) % dB0) hrB_lt
    set uA := unrankHalf1 w b H sA ((rem - cnt0) / dB0)
    set uB := unrankHalf0 w b H sB ((rem - cnt0) % dB0)
    have hcntB : uB.count b = 0 := count_eq_zero_of_ne (fun x hx => (hmB x hx).2)
    refine ⟨by simp [hlA, hlB]; omega, by simp [hsA, hsB]; omega, ?_, ?_, ?_⟩
    · intro x hx; rw [List.mem_append] at hx
      rcases hx with hx | hx; exact hmA x hx; exact (hmB x hx).1
    · rw [List.count_append, hcntA, hcntB]
    · unfold rankMitm; dsimp only
      rw [List.take_left' hlA, List.drop_left' hlA, hsA, hcntA, if_neg (by decide : (1 : Nat) ≠ 0),
        hrkA, hrkB]
      have hdm : (rem - cnt0) / dB0 * dB0 + (rem - cnt0) % dB0 = rem - cnt0 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
      rw [hdm]
      change mitmPref w b H V sA + (cnt0 + (rem - cnt0)) = r
      omega

/-- Convert a list of digits (`< 80`) into `WotsDigits` (zero-padded to length 24). -/
def listToWotsDigits (u : List Nat) : WotsDigits :=
  fun i =>
    let x := u.getD i.val 0
    if h : x < 80 then ⟨x, h⟩ else ⟨0, by decide⟩

/-- Convert `WotsDigits` back to its active length-`htL l` list of digits. -/
def wotsDigitsToList (l : Nat) (v : WotsDigits) : List Nat :=
  (List.range (htL l)).map (wotsNat v)

/-- Unranked WOTS+C codeword of layer `l` at rank `r < N_HTX l` (Meet-in-the-Middle `10+10` / `11+11`). -/
def unrankWots (l r : Nat) : WotsDigits :=
  listToWotsDigits (unrankMitm (htW l) (htW l - 2) (htHalfL l) (htV l) r)

/-- Inverse rank of a WOTS+C codeword of layer `l`. -/
def rankWots (l : Nat) (v : WotsDigits) : Nat :=
  rankMitm (htW l) (htW l - 2) (htHalfL l) (htV l) (wotsDigitsToList l v)

private theorem list_sum_eq_fin_sum (u : List Nat) :
    u.sum = ∑ i : Fin u.length, u.getD i.val 0 := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Fin.sum_univ_succ, ih]
    simp

private theorem list_count_eq_fin_sum (b : Nat) (u : List Nat) :
    u.count b = ∑ i : Fin u.length, if u.getD i.val 0 = b then 1 else 0 := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, List.length_cons, Fin.sum_univ_succ, ih]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Fin.val_zero, Fin.val_succ]
    by_cases hxb : x = b
    · subst hxb; simp [Nat.add_comm]
    · simp [hxb]

private theorem wotsDigitsToList_listToWotsDigits (l : Nat) (u : List Nat)
    (hlen : u.length = htL l) (hlt : ∀ x ∈ u, x < 80) :
    wotsDigitsToList l (listToWotsDigits u) = u := by
  have hL24 := htL_le_24 l
  apply List.ext_getElem
  · simp [wotsDigitsToList, hlen]
  · intro i hi1 hi2
    simp only [wotsDigitsToList, List.getElem_map, List.getElem_range, wotsNat,
      show i < 24 by omega, ↓reduceDIte, listToWotsDigits]
    have hget : u.getD i 0 = u[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
    have hx80 : u.getD i 0 < 80 := by rw [hget]; exact hlt u[i] (List.getElem_mem hi2)
    change (if h : u.getD i 0 < 80 then (⟨u.getD i 0, h⟩ : Fin 80) else ⟨0, by decide⟩).val = u[i]
    rw [dif_pos hx80]; exact hget

theorem unrankWots_validX {l r : Nat} (hr : r < N_HTX l) : wotsValidX l (unrankWots l r) := by
  have hr' : r < mitmPref (htW l) (htW l - 2) (htHalfL l) (htV l) (htV l + 1) := by
    rw [mitmPref_total]; exact hr
  have hb : htW l - 2 < htW l := by have := htW_ge_2 l; omega
  obtain ⟨hlen, hsum, hmem, hcnt, _⟩ := unrankMitm_spec (htW l) (htW l - 2) (htHalfL l) (htV l) r hb hr'
  have hlenL : (unrankMitm (htW l) (htW l - 2) (htHalfL l) (htV l) r).length = htL l := by
    rw [hlen, ← htL_eq_two_mul_half]
  set u := unrankMitm (htW l) (htW l - 2) (htHalfL l) (htV l) r
  have hw80 := htW_le_80 l
  have hL24 := htL_le_24 l
  have hval : ∀ i : Fin 24, (listToWotsDigits u i).val = u.getD i.val 0 := by
    intro i
    unfold listToWotsDigits; dsimp only
    by_cases hi : i.val < u.length
    · have hget : u.getD i.val 0 = u[i.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      have hx80 : u.getD i.val 0 < 80 := by
        rw [hget]; exact lt_of_lt_of_le (hmem u[i.val] (List.getElem_mem hi)) hw80
      rw [dif_pos hx80]
    · have hget : u.getD i.val 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      have hx80 : u.getD i.val 0 < 80 := by rw [hget]; decide
      rw [dif_pos hx80]
  have hzero : ∀ i : Fin 24, htL l ≤ i.val → (listToWotsDigits u i).val = 0 := by
    intro i hi
    rw [hval i, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  change wotsValidX l (listToWotsDigits u)
  refine ⟨⟨fun i => ?_, hzero, ?_⟩, ?_⟩
  · rw [hval i]
    by_cases hi : i.val < u.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hmem u[i.val] (List.getElem_mem hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      exact htW_pos l
  · rw [wotsSum_eq_prefix (htL l) hL24 _ hzero]
    have hs1 : ∑ i : Fin (htL l), (listToWotsDigits u ⟨i.val, by omega⟩).val =
        ∑ i : Fin u.length, u.getD i.val 0 := by
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj_iff.mp h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => hval _)
    rw [hs1, ← list_sum_eq_fin_sum, hsum]
  · rw [step1Count_eq_prefix]
    have hc1 : ∑ i : Fin (htL l), (if (listToWotsDigits u ⟨i.val, by omega⟩).val = htW l - 2 then 1 else 0) =
        ∑ i : Fin u.length, if u.getD i.val 0 = htW l - 2 then 1 else 0 := by
      refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj_iff.mp h))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun i _ => by rw [hval])
    rw [hc1, ← list_count_eq_fin_sum]; exact hcnt

theorem rankWots_unrankWots {l r : Nat} (hr : r < N_HTX l) :
    rankWots l (unrankWots l r) = r := by
  have hr' : r < mitmPref (htW l) (htW l - 2) (htHalfL l) (htV l) (htV l + 1) := by
    rw [mitmPref_total]; exact hr
  have hb : htW l - 2 < htW l := by have := htW_ge_2 l; omega
  obtain ⟨hlen, _, hmem, _, hrk⟩ := unrankMitm_spec (htW l) (htW l - 2) (htHalfL l) (htV l) r hb hr'
  have hlenL : (unrankMitm (htW l) (htW l - 2) (htHalfL l) (htV l) r).length = htL l := by
    rw [hlen, ← htL_eq_two_mul_half]
  unfold rankWots unrankWots
  rw [wotsDigitsToList_listToWotsDigits l _ hlenL (fun x hx => lt_of_lt_of_le (hmem x hx) (htW_le_80 l))]
  exact hrk

theorem unrankWots_inj (l : Nat) {r1 r2 : Nat} (h1 : r1 < N_HTX l) (h2 : r2 < N_HTX l)
    (heq : unrankWots l r1 = unrankWots l r2) : r1 = r2 := by
  have := congrArg (rankWots l) heq
  rwa [rankWots_unrankWots h1, rankWots_unrankWots h2] at this

/-- Exact bijection `Fin (N_HTX l) ≃ {v : WotsDigits // wotsValidX l v}`. -/
noncomputable def unrankWotsEquiv (l : Nat) : Fin (N_HTX l) ≃ {v : WotsDigits // wotsValidX l v} :=
  Equiv.ofBijective
    (fun r => ⟨unrankWots l r.val, unrankWots_validX r.isLt⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => Fin.ext (unrankWots_inj l a.isLt b.isLt (congrArg Subtype.val h)),
       by rw [Fintype.card_fin, Fintype.card_subtype, card_validWotsX]⟩)

theorem rankWots_lt {l : Nat} {v : WotsDigits} (hv : wotsValidX l v) : rankWots l v < N_HTX l := by
  let r := (unrankWotsEquiv l).symm ⟨v, hv⟩
  have hEq : unrankWots l r.val = v := congrArg Subtype.val ((unrankWotsEquiv l).apply_symm_apply ⟨v, hv⟩)
  rw [← hEq, rankWots_unrankWots r.isLt]
  exact r.isLt

theorem unrankWots_rankWots {l : Nat} {v : WotsDigits} (hv : wotsValidX l v) :
    unrankWots l (rankWots l v) = v := by
  let r := (unrankWotsEquiv l).symm ⟨v, hv⟩
  have hEq : unrankWots l r.val = v := congrArg Subtype.val ((unrankWotsEquiv l).apply_symm_apply ⟨v, hv⟩)
  rw [← hEq, rankWots_unrankWots r.isLt]

/-! #### `H_wots` 136-bit Unranked B1 Carry (`decodeHWotsCarry`, `decodeHWotsTarget`, `carryShift`) -/

/-- Low 136 bits of a 256-bit `H_wots` answer. -/
def hWotsX136 (ans : BitVec 256) : Nat := (ans.extractLsb' 0 136).toNat

theorem hWotsX136_lt (ans : BitVec 256) : hWotsX136 ans < 2 ^ 136 := (ans.extractLsb' 0 136).isLt

/-- Assemble a 256-bit `H_wots` answer from top `120` bits and low `136`-bit word `x`. -/
def hwBuild136 (hi : BitVec 120) (x : Nat) : BitVec 256 := hi ++ BitVec.ofNat 136 x

theorem hWotsX136_hwBuild136 (hi : BitVec 120) (x : Nat) :
    hWotsX136 (hwBuild136 hi x) = x % 2 ^ 136 := by
  have : (hwBuild136 hi x).extractLsb' 0 136 = BitVec.ofNat 136 x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [hwBuild136, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
    simp [hi']
  unfold hWotsX136; rw [this, BitVec.toNat_ofNat]

theorem hi_hwBuild136 (hi : BitVec 120) (x : Nat) :
    (hwBuild136 hi x).extractLsb' 136 120 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hwBuild136, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi', show ¬ (136 + i < 136) by omega, show 136 + i - 136 = i by omega]

theorem hwBuild136_eta (a : BitVec 256) :
    hwBuild136 (a.extractLsb' 136 120) (hWotsX136 a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hwBuild136, hWotsX136, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 136
  · simp [h1]
  · simp [h1, show i - 136 < 120 by omega, show 136 + (i - 136) = i by omega]

/-- Unranked WOTS+C B1 range-carry decoder (`C = 1`, `W10_SPEC.md §3.2`):
    accept iff `X136 < WOTS_HIT_K * htCarryT l * N_HTX l`, returning
    `(unrankWots l (X136 % N_HTX l), (X136 / N_HTX l) / WOTS_HIT_K)`
    where `(X136 / N_HTX l) / WOTS_HIT_K = X136 / (WOTS_HIT_K * N_HTX l)`. -/
def decodeHWotsCarry (l : Nat) (ans : BitVec 256) : Option (WotsDigits × Nat) :=
  let x := hWotsX136 ans
  if x < WOTS_HIT_K * htCarryT l * N_HTX l then
    some (unrankWots l (x % N_HTX l), (x / N_HTX l) / WOTS_HIT_K)
  else none

/-- Range-carry identity: `(x / N_HTX l) / WOTS_HIT_K = x / (WOTS_HIT_K * N_HTX l)`. -/
theorem hwotsCarry_div_eq (l x : Nat) :
    (x / N_HTX l) / WOTS_HIT_K = x / (WOTS_HIT_K * N_HTX l) := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm]

/-- Target-carry `H_wots` decoder (accepts iff `decodeHWotsCarry` yields `(v, targetCarry)`). -/
def decodeHWotsTarget (l targetCarry : Nat) (ans : BitVec 256) : Option WotsDigits :=
  match decodeHWotsCarry l ans with
  | some (v, c) => if c = targetCarry then some v else none
  | none => none

private theorem wotsHitK_pos : 0 < WOTS_HIT_K := by decide

theorem decodeHWotsCarry_some_iff (l : Nat) (ans : BitVec 256) (v : WotsDigits) (c : Nat) :
    decodeHWotsCarry l ans = some (v, c) ↔
      wotsValidX l v ∧ c < htCarryT l ∧
      hWotsX136 ans < WOTS_HIT_K * htCarryT l * N_HTX l ∧
      hWotsX136 ans % N_HTX l = rankWots l v ∧
      (hWotsX136 ans / N_HTX l) / WOTS_HIT_K = c := by
  unfold decodeHWotsCarry; dsimp only
  constructor
  · intro h
    split_ifs at h with hlt
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hrm : hWotsX136 ans % N_HTX l < N_HTX l := Nat.mod_lt _ (nHtx_pos l)
      have hclt : (hWotsX136 ans / N_HTX l) / WOTS_HIT_K < htCarryT l := by
        rw [Nat.div_lt_iff_lt_mul wotsHitK_pos, Nat.div_lt_iff_lt_mul (nHtx_pos l)]
        simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hlt
      exact ⟨unrankWots_validX hrm, hclt, hlt, (rankWots_unrankWots hrm).symm, rfl⟩
  · rintro ⟨hv, _, hlt, hmod, hcy⟩
    rw [if_pos hlt, hmod, unrankWots_rankWots hv, hcy]

theorem decodeHWotsCarry_validX {l : Nat} {ans : BitVec 256} {v : WotsDigits} {c : Nat}
    (h : decodeHWotsCarry l ans = some (v, c)) : wotsValidX l v :=
  ((decodeHWotsCarry_some_iff l ans v c).mp h).1

theorem decodeHWotsCarry_valid {l : Nat} {ans : BitVec 256} {v : WotsDigits} {c : Nat}
    (h : decodeHWotsCarry l ans = some (v, c)) : wotsValid l v :=
  (decodeHWotsCarry_validX h).1

theorem decodeHWotsCarry_carry_lt {l : Nat} {ans : BitVec 256} {v : WotsDigits} {c : Nat}
    (h : decodeHWotsCarry l ans = some (v, c)) : c < htCarryT l :=
  ((decodeHWotsCarry_some_iff l ans v c).mp h).2.1

theorem decodeHWotsTarget_some_iff (l c : Nat) (ans : BitVec 256) (v : WotsDigits) :
    decodeHWotsTarget l c ans = some v ↔ decodeHWotsCarry l ans = some (v, c) := by
  unfold decodeHWotsTarget
  cases h : decodeHWotsCarry l ans with
  | none => simp
  | some p =>
    rcases p with ⟨v', c'⟩
    simp only [Option.some.injEq, Prod.mk.injEq]
    by_cases hc : c' = c
    · subst hc; simp
    · simp [hc]

theorem decodeHWotsTarget_validX {l c : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWotsTarget l c ans = some v) : wotsValidX l v :=
  decodeHWotsCarry_validX ((decodeHWotsTarget_some_iff l c ans v).mp h)

theorem decodeHWotsTarget_valid {l c : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWotsTarget l c ans = some v) : wotsValid l v :=
  (decodeHWotsTarget_validX h).1

theorem decodeHWotsCarry_allOnes (l : Nat) : decodeHWotsCarry l (BitVec.allOnes 256) = none := by
  unfold decodeHWotsCarry
  have hx : hWotsX136 (BitVec.allOnes 256) = 2 ^ 136 - 1 := by
    unfold hWotsX136
    have : (BitVec.allOnes 256).extractLsb' 0 136 = BitVec.allOnes 136 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [this, BitVec.toNat_allOnes]
  rw [hx, if_neg (by have := wots_x136_cap l; omega)]

theorem decodeHWotsTarget_allOnes (l c : Nat) : decodeHWotsTarget l c (BitVec.allOnes 256) = none := by
  unfold decodeHWotsTarget; rw [decodeHWotsCarry_allOnes]

theorem decodeHWotsCarry_hwBuild136 (l : Nat) (hi : BitVec 120) {r c j : Nat}
    (hr : r < N_HTX l) (hc : c < htCarryT l) (hj : j < WOTS_HIT_K) :
    decodeHWotsCarry l (hwBuild136 hi (r + (j + WOTS_HIT_K * c) * N_HTX l)) =
      some (unrankWots l r, c) := by
  have hN := nHtx_pos l
  have hK := wotsHitK_pos
  have hq_lt : j + WOTS_HIT_K * c < WOTS_HIT_K * htCarryT l := by
    have : WOTS_HIT_K * c + WOTS_HIT_K ≤ WOTS_HIT_K * htCarryT l := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
    omega
  have hlt : r + (j + WOTS_HIT_K * c) * N_HTX l < WOTS_HIT_K * htCarryT l * N_HTX l := by
    have : (j + WOTS_HIT_K * c) * N_HTX l + N_HTX l ≤ (WOTS_HIT_K * htCarryT l) * N_HTX l := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq_lt
    omega
  have hlt136 : r + (j + WOTS_HIT_K * c) * N_HTX l < 2 ^ 136 :=
    lt_trans hlt (lt_trans (wots_x136_cap l) (by decide))
  unfold decodeHWotsCarry; dsimp only
  rw [hWotsX136_hwBuild136, Nat.mod_eq_of_lt hlt136, if_pos hlt,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hr, Nat.zero_add,
    Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hj, Nat.zero_add]

theorem decodeHWotsTarget_hwBuild136 (l : Nat) (hi : BitVec 120) {r c j : Nat}
    (hr : r < N_HTX l) (hc : c < htCarryT l) (hj : j < WOTS_HIT_K) :
    decodeHWotsTarget l c (hwBuild136 hi (r + (j + WOTS_HIT_K * c) * N_HTX l)) =
      some (unrankWots l r) := by
  rw [decodeHWotsTarget_some_iff]
  exact decodeHWotsCarry_hwBuild136 l hi hr hc hj

/-- For EVERY target carry `c < htCarryT l`, exactly `WOTS_HIT_K · N_HTX l · 2^120` of the `2^256`
    outputs are accepted by `decodeHWotsTarget l c`. -/
theorem card_decodeHWotsTarget_some (l c : Nat) (hc : c < htCarryT l) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsTarget l c a).isSome)).card =
      WOTS_HIT_K * N_HTX l * 2 ^ 120 := by
  rw [← Fintype.card_subtype]
  have hN := nHtx_pos l
  have hK := wotsHitK_pos
  have hspec : ∀ a (ha : (decodeHWotsTarget l c a).isSome = true),
      hWotsX136 a < WOTS_HIT_K * htCarryT l * N_HTX l ∧ (hWotsX136 a / N_HTX l) / WOTS_HIT_K = c := by
    intro a ha
    have h1 := ((decodeHWotsCarry_some_iff l a _ c).mp
      ((decodeHWotsTarget_some_iff l c a _).mp (Option.some_get ha).symm))
    exact ⟨h1.2.2.1, h1.2.2.2.2⟩
  let e : {a : BitVec 256 // (decodeHWotsTarget l c a).isSome = true} ≃
      Fin (N_HTX l) × Fin WOTS_HIT_K × BitVec 120 := {
    toFun := fun ⟨a, _ha⟩ =>
      (⟨hWotsX136 a % N_HTX l, Nat.mod_lt _ hN⟩,
       ⟨(hWotsX136 a / N_HTX l) % WOTS_HIT_K, Nat.mod_lt _ hK⟩,
       a.extractLsb' 136 120)
    invFun := fun ⟨r, j, hi⟩ =>
      ⟨hwBuild136 hi (r.val + (j.val + WOTS_HIT_K * c) * N_HTX l), by
        rw [decodeHWotsTarget_hwBuild136 l hi r.isLt hc j.isLt]; rfl⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      have hcy := (hspec a ha).2
      have hrec : hWotsX136 a % N_HTX l +
          ((hWotsX136 a / N_HTX l) % WOTS_HIT_K + WOTS_HIT_K * c) * N_HTX l = hWotsX136 a := by
        rw [← hcy, Nat.add_comm ((hWotsX136 a / N_HTX l) % WOTS_HIT_K),
          Nat.div_add_mod (hWotsX136 a / N_HTX l) WOTS_HIT_K,
          Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
      rw [hrec, hwBuild136_eta]
    right_inv := fun ⟨r, j, hi⟩ => by
      have hq_lt : j.val + WOTS_HIT_K * c < WOTS_HIT_K * htCarryT l := by
        have : WOTS_HIT_K * c + WOTS_HIT_K ≤ WOTS_HIT_K * htCarryT l := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
        omega
      have hlt : r.val + (j.val + WOTS_HIT_K * c) * N_HTX l < WOTS_HIT_K * htCarryT l * N_HTX l := by
        have : (j.val + WOTS_HIT_K * c) * N_HTX l + N_HTX l ≤ (WOTS_HIT_K * htCarryT l) * N_HTX l := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq_lt
        omega
      have hlt136 : r.val + (j.val + WOTS_HIT_K * c) * N_HTX l < 2 ^ 136 :=
        lt_trans hlt (lt_trans (wots_x136_cap l) (by decide))
      dsimp only
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · apply Fin.ext; dsimp only
        rw [hWotsX136_hwBuild136, Nat.mod_eq_of_lt hlt136,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      · apply Fin.ext; dsimp only
        rw [hWotsX136_hwBuild136, Nat.mod_eq_of_lt hlt136,
          Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt r.isLt, Nat.zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      · exact hi_hwBuild136 hi _
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, card_bitVec_any]
  ring

/-- Total accepted outputs across all carries: `WOTS_HIT_K · htCarryT l · N_HTX l · 2^120`. -/
theorem card_decodeHWotsCarry_some (l : Nat) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsCarry l a).isSome)).card =
      WOTS_HIT_K * htCarryT l * N_HTX l * 2 ^ 120 := by
  have hmaps : ∀ a ∈ Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsCarry l a).isSome),
      (hWotsX136 a / N_HTX l) / WOTS_HIT_K ∈ Finset.range (htCarryT l) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨⟨v, c⟩, hvc⟩ := Option.isSome_iff_exists.mp ha.2
    have hspec := (decodeHWotsCarry_some_iff l a v c).mp hvc
    exact Finset.mem_range.mpr (hspec.2.2.2.2 ▸ hspec.2.1)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ c ∈ Finset.range (htCarryT l),
      (Finset.filter (fun a => (hWotsX136 a / N_HTX l) / WOTS_HIT_K = c)
        (Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsCarry l a).isSome))).card =
      WOTS_HIT_K * N_HTX l * 2 ^ 120 := by
    intro c hc
    have hclt : c < htCarryT l := Finset.mem_range.mp hc
    rw [← card_decodeHWotsTarget_some l c hclt]
    apply congrArg Finset.card; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟨v, c'⟩, hvc⟩, hdiv⟩
      have hc' : c' = c := (((decodeHWotsCarry_some_iff l a v c').mp hvc).2.2.2.2).symm.trans hdiv
      exact ⟨v, (decodeHWotsTarget_some_iff l c a v).mpr (hc' ▸ hvc)⟩
    · rintro ⟨v, hv⟩
      have hvc := (decodeHWotsTarget_some_iff l c a v).mp hv
      exact ⟨⟨(v, c), hvc⟩, ((decodeHWotsCarry_some_iff l a v c).mp hvc).2.2.2.2⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

/-! #### `carryShift`: measure-preserving bijection relating carry `c` to carry `0` -/

def carryShiftX (l d x : Nat) : Nat :=
  if x < WOTS_HIT_K * htCarryT l * N_HTX l then
    let n := N_HTX l
    let k := WOTS_HIT_K
    let t := htCarryT l
    x % n + ((x / n) % k + k * (((x / n) / k + d) % t)) * n
  else x

theorem carryShiftX_lt_cap {l d x : Nat} (hx : x < WOTS_HIT_K * htCarryT l * N_HTX l) :
    carryShiftX l d x < WOTS_HIT_K * htCarryT l * N_HTX l := by
  unfold carryShiftX; rw [if_pos hx]; dsimp only
  have hN := nHtx_pos l; have hT := htCarryT_pos l; have hK := wotsHitK_pos
  have hrm : x % N_HTX l < N_HTX l := Nat.mod_lt _ hN
  have hj : (x / N_HTX l) % WOTS_HIT_K < WOTS_HIT_K := Nat.mod_lt _ hK
  have hcy : ((x / N_HTX l) / WOTS_HIT_K + d) % htCarryT l < htCarryT l := Nat.mod_lt _ hT
  have hq : (x / N_HTX l) % WOTS_HIT_K + WOTS_HIT_K * (((x / N_HTX l) / WOTS_HIT_K + d) % htCarryT l) <
      WOTS_HIT_K * htCarryT l := by
    have : WOTS_HIT_K * (((x / N_HTX l) / WOTS_HIT_K + d) % htCarryT l) + WOTS_HIT_K ≤
        WOTS_HIT_K * htCarryT l := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hcy
    omega
  have : ((x / N_HTX l) % WOTS_HIT_K + WOTS_HIT_K * (((x / N_HTX l) / WOTS_HIT_K + d) % htCarryT l)) * N_HTX l +
      N_HTX l ≤ (WOTS_HIT_K * htCarryT l) * N_HTX l := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
  omega

theorem carryShiftX_lt136 {l d x : Nat} (hx : x < 2 ^ 136) : carryShiftX l d x < 2 ^ 136 := by
  by_cases hc : x < WOTS_HIT_K * htCarryT l * N_HTX l
  · exact lt_trans (carryShiftX_lt_cap hc) (lt_trans (wots_x136_cap l) (by decide))
  · unfold carryShiftX; rw [if_neg hc]; exact hx

theorem carryShiftX_inv (l d x : Nat) :
    carryShiftX l (htCarryT l - d % htCarryT l) (carryShiftX l d x) = x := by
  have hN := nHtx_pos l; have hT := htCarryT_pos l; have hK := wotsHitK_pos
  by_cases hc : x < WOTS_HIT_K * htCarryT l * N_HTX l
  · have hc' := carryShiftX_lt_cap (d := d) hc
    rw [carryShiftX, if_pos hc', carryShiftX, if_pos hc]; dsimp only
    set r := x % N_HTX l
    set q := x / N_HTX l
    set j := q % WOTS_HIT_K
    set cy := (q / WOTS_HIT_K + d) % htCarryT l
    have hrm : r < N_HTX l := Nat.mod_lt _ hN
    have hj : j < WOTS_HIT_K := Nat.mod_lt _ hK
    have hq_div_lt : q / WOTS_HIT_K < htCarryT l := by
      rw [Nat.div_lt_iff_lt_mul hK, Nat.div_lt_iff_lt_mul hN]
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hc
    have hmod : (r + (j + WOTS_HIT_K * cy) * N_HTX l) % N_HTX l = r := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrm]
    have hdiv : (r + (j + WOTS_HIT_K * cy) * N_HTX l) / N_HTX l = j + WOTS_HIT_K * cy := by
      rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hrm, Nat.zero_add]
    have hcy2 : (cy + (htCarryT l - d % htCarryT l)) % htCarryT l = q / WOTS_HIT_K := by
      have hdlt : d % htCarryT l < htCarryT l := Nat.mod_lt _ hT
      rw [Nat.mod_add_mod]
      have heq : q / WOTS_HIT_K + d + (htCarryT l - d % htCarryT l) =
          q / WOTS_HIT_K + htCarryT l * (d / htCarryT l + 1) := by
        have hdm := Nat.div_add_mod d (htCarryT l)
        have : htCarryT l * (d / htCarryT l + 1) = htCarryT l * (d / htCarryT l) + htCarryT l := by ring
        omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq_div_lt]
    rw [hmod, hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj,
      Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hj, Nat.zero_add, hcy2,
      Nat.add_comm j, Nat.div_add_mod q WOTS_HIT_K,
      Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
  · rw [carryShiftX, if_neg (by rw [carryShiftX, if_neg hc]; exact hc), carryShiftX, if_neg hc]

def carryShiftFn (l d : Nat) (y : BitVec 256) : BitVec 256 :=
  hwBuild136 (y.extractLsb' 136 120) (carryShiftX l d (hWotsX136 y))

private theorem carryShiftFn_inv (l d : Nat) (y : BitVec 256) :
    carryShiftFn l (htCarryT l - d % htCarryT l) (carryShiftFn l d y) = y := by
  unfold carryShiftFn
  rw [hi_hwBuild136, hWotsX136_hwBuild136,
    Nat.mod_eq_of_lt (carryShiftX_lt136 (hWotsX136_lt y)),
    carryShiftX_inv, hwBuild136_eta]

/-- Measure-preserving bijection on `BitVec 256` shifting `H_wots` range-carry by `+ c (mod htCarryT l)`. -/
def carryShift (l c : Nat) : BitVec 256 ≃ BitVec 256 where
  toFun := carryShiftFn l c
  invFun := carryShiftFn l (htCarryT l - c % htCarryT l)
  left_inv := carryShiftFn_inv l c
  right_inv y := by
    have hT := htCarryT_pos l
    have h1 := carryShiftFn_inv l (htCarryT l - c % htCarryT l) y
    have hsub : htCarryT l - (htCarryT l - c % htCarryT l) % htCarryT l =
        if c % htCarryT l = 0 then htCarryT l else c % htCarryT l := by
      have hclt : c % htCarryT l < htCarryT l := Nat.mod_lt _ hT
      by_cases h0 : c % htCarryT l = 0
      · simp [h0]
      · rw [if_neg h0, Nat.mod_eq_of_lt (by omega)]; omega
    have hfnEq : ∀ d1 d2 : Nat, d1 % htCarryT l = d2 % htCarryT l →
        carryShiftFn l d1 = carryShiftFn l d2 := by
      intro d1 d2 heq; funext z
      unfold carryShiftFn carryShiftX
      by_cases hc : hWotsX136 z < WOTS_HIT_K * htCarryT l * N_HTX l
      · simp only [if_pos hc]
        have hm : ((hWotsX136 z / N_HTX l) / WOTS_HIT_K + d1) % htCarryT l =
            ((hWotsX136 z / N_HTX l) / WOTS_HIT_K + d2) % htCarryT l := by
          rw [Nat.add_mod, heq, ← Nat.add_mod]
        rw [hm]
      · simp only [if_neg hc]
    have hm2 : (htCarryT l - (htCarryT l - c % htCarryT l) % htCarryT l) % htCarryT l = c % htCarryT l := by
      rw [hsub]; split_ifs with h0
      · rw [Nat.mod_self, h0]
      · exact Nat.mod_mod _ _
    rw [hfnEq _ c hm2] at h1
    exact h1

theorem carryShift_decodeHWotsTarget {l c : Nat} (hc : c < htCarryT l) (y : BitVec 256) :
    decodeHWotsTarget l c (carryShift l c y) = decodeHWotsTarget l 0 y := by
  have hN := nHtx_pos l; have hT := htCarryT_pos l; have hK := wotsHitK_pos
  change decodeHWotsTarget l c (carryShiftFn l c y) = decodeHWotsTarget l 0 y
  unfold decodeHWotsTarget decodeHWotsCarry carryShiftFn
  dsimp only
  rw [hWotsX136_hwBuild136, Nat.mod_eq_of_lt (carryShiftX_lt136 (hWotsX136_lt y))]
  by_cases hlt : hWotsX136 y < WOTS_HIT_K * htCarryT l * N_HTX l
  · have hlt' := carryShiftX_lt_cap (d := c) hlt
    rw [if_pos hlt', if_pos hlt]
    unfold carryShiftX; rw [if_pos hlt]; dsimp only
    set r := hWotsX136 y % N_HTX l
    set q := hWotsX136 y / N_HTX l
    set j := q % WOTS_HIT_K
    have hrm : r < N_HTX l := Nat.mod_lt _ hN
    have hj : j < WOTS_HIT_K := Nat.mod_lt _ hK
    have hq_div_lt : q / WOTS_HIT_K < htCarryT l := by
      rw [Nat.div_lt_iff_lt_mul hK, Nat.div_lt_iff_lt_mul hN]
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hlt
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrm,
      Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hrm, Nat.zero_add,
      Nat.add_mul_div_left _ _ hK, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hiff : (q / WOTS_HIT_K + c) % htCarryT l = c ↔ q / WOTS_HIT_K = 0 := by
      constructor
      · intro h
        by_cases hsum : q / WOTS_HIT_K + c < htCarryT l
        · rw [Nat.mod_eq_of_lt hsum] at h; omega
        · rw [show q / WOTS_HIT_K + c = (q / WOTS_HIT_K + c - htCarryT l) + htCarryT l by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
          omega
      · intro h0; rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hc]
    by_cases h0 : q / WOTS_HIT_K = 0
    · rw [if_pos (hiff.mpr h0), if_pos h0]
    · rw [if_neg (fun h => h0 (hiff.mp h)), if_neg h0]
  · have hlt' : ¬ carryShiftX l c (hWotsX136 y) < WOTS_HIT_K * htCarryT l * N_HTX l := by
      unfold carryShiftX; rw [if_neg hlt]; exact hlt
    rw [if_neg hlt', if_neg hlt]

/-! ### 2. Zero-Cross-Word 4×64-bit `H_msg` Digest (`blocks = 1`) -/

/-- Exact fiber multiplier per `GoodDigest`: `4 * T_GATE * BGS_Q5 * BGS_Q4`
    (2 unused bits in `W1[49..51)`, `gate40 < T_GATE`, `W2` quotient `< BGS_Q5`, `W3` quotient `< BGS_Q4`). -/
def HMSG_FIBER : Nat := T_GATE * BGS_Q5 * BGS_Q4

/-- Effective multiplier on the legacy `2^51 * BGS_NP^8` scale:
    `(2^49 * BGS_NP^9) * HMSG_FIBER = (2^51 * BGS_NP^8) * HMSG_MULT`. -/
def HMSG_MULT : Nat := HMSG_FIBER

/-! #### PCW `{0,1}` per-codeword gate (codebook pruning) -/

/-- The PCW keep bitmap `PcwMask.pcwMaskData` (851 bytes, little-endian) as one `Nat`:
    bit `r` is set iff codeword `bgsUnrank r` is kept (`D180` mask, `BGS_NK = 2300` of `6804`).
    `pcwKeep_eq_testBit` ties it to the byte-level `pcwKeep` read by the machine. -/
def pcwMask : Nat := 0x80000900000001e0000000000001e00000000000000000002c00000000000000020000008e40000000000000000099dc01a677de01d9df7de000000000000000033b8034defbc03ffbefbe03fdf7df7c0000000001e0000000000001e00000000000000000002c0000000000000000000000000000000000000000000010000677de0099df7de00000000000000003120014defbe83ffbefbe87fdf7df7e00000000000000067002bbdf7d07fffdf7d0fff30c77e3bc8218778800000000000000000000000000000000000000000000000000000000001000000000000000000000010001de7102677de70000000000000000000820133bef20edaca6fa1fffdf3ffc40000000000000010412797df61663087fef318430cffe738c31ffe0000000000233883fffffee3fff31dffe6308619ff8c208218fe10410c23c000000000000000000000000000000000000000000013c8000000000000000000020800cef388133befb88000000000000000004100015f7987656517dcffff9cfff2000000000100000c20d8430f38b318411ff98c20863ff3086186ff0000000000001041fa865f796630823ff11841043fc610410c7f08208613e376209bbde61fffffff9ff71867ff318410c7fc61041043f08208211e0820840f00000000004000133bc834cefb800000000000000000cef20d37befa0fdefbef0000000000000000019e4186f7df61ff79cffe3ffce21ff88000000000000073cc3b318fef2cc610c7fe6308218ff8c208619fc00000000000e718766318ffc88c2087fc4210410ff08410410fc208208478498832ef7987ff7bfde490c2087f80000410fe00010410fc00820803c2082103fffffb8fffffffeff38c31ff98c20821fc00820821f801041007041040030410807c00000000dde83fff7d87fffffd87fffdf7d080000000000107ffffb0fffffff8ffffffffffffe38efcc000000000009ffff79ffffeffffe31867ff318410c7fc610430c7e000000041fffbef3ffffdffecc410c7fe22082087f842082087e10410421d6ee41ffffee3ffffdffecc41043fc02082086f000082083c00410401c1041000fffffde7fffffffd9882087f800104105e000004103800020803800820018208001ffffffffff38c73ff80820821bc00000820300000100300004003041000208000

/-- Little-endian bytes of a `Nat`. -/
def natToBytes (m : Nat) : Nat → List Byte
  | 0 => []
  | n + 1 => BitVec.ofNat 8 m :: natToBytes (m >>> 8) n

theorem natToBytes_getD (m : Nat) : ∀ (n i : Nat), i < n →
    (natToBytes m n).getD i 0#8 = BitVec.ofNat 8 (m >>> (8 * i)) := by
  intro n
  induction n generalizing m with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    cases i with
    | zero => simp [natToBytes]
    | succ i =>
      simp only [natToBytes, List.getD_cons_succ]
      rw [ih (m >>> 8) i (by omega), ← Nat.shiftRight_add]
      congr 2; omega

set_option maxRecDepth 100000 in
theorem pcwMaskData_eq : pcwMaskData = natToBytes pcwMask 851 := by decide +kernel

/-- The machine-level byte lookup `pcwKeep r` is bit `r` of `pcwMask`. -/
theorem pcwKeep_eq_testBit (r : Nat) (hr : r < 8 * 851) : pcwKeep r = pcwMask.testBit r := by
  unfold pcwKeep
  rw [pcwMaskData_eq, natToBytes_getD pcwMask 851 (r / 8) (by omega), BitVec.toNat_ofNat]
  have key : ∀ y : Nat, (y % 2 == 1) = y.testBit 0 := by
    intro y; rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h]
  rw [key, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  have hj : r % 8 + 0 < 8 := by omega
  simp only [hj, decide_true, Bool.true_and]
  congr 1; omega

/-- Number of set bits of `m` in `[lo, lo + 2^d)` (balanced recursion, kernel-friendly). -/
def bitCnt (m lo : Nat) : Nat → Nat
  | 0 => if m.testBit lo then 1 else 0
  | d + 1 => bitCnt m lo d + bitCnt m (lo + 2 ^ d) d

theorem bitCnt_eq (m : Nat) : ∀ (d lo : Nat),
    bitCnt m lo d = ∑ i ∈ Finset.range (2 ^ d), if m.testBit (lo + i) then 1 else 0 := by
  intro d
  induction d with
  | zero => intro lo; simp only [bitCnt, pow_zero, Finset.sum_range_one, Nat.add_zero]
  | succ d ih =>
    intro lo
    rw [bitCnt, ih, ih, pow_succ, mul_two, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl; intro i _; rw [Nat.add_assoc]

theorem pcwMask_lt : pcwMask < 2 ^ BGS_N := by decide +kernel

private theorem bitCnt_pcwMask : bitCnt pcwMask 0 13 = BGS_NK := by decide +kernel

/-- Exactly `BGS_NK = 2300` BGS-CC ranks pass the PCW gate. -/
theorem card_pcwKeep : (Finset.univ.filter fun r : Fin BGS_N => pcwKeep r.val = true).card = BGS_NK := by
  rw [Finset.card_filter]
  have h1 : (∑ r : Fin BGS_N, if pcwKeep r.val = true then 1 else 0) =
      ∑ i ∈ Finset.range BGS_N, if pcwMask.testBit i = true then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if pcwMask.testBit i = true then 1 else 0) BGS_N]
    apply Finset.sum_congr rfl; intro r _
    rw [pcwKeep_eq_testBit r.val (lt_of_lt_of_le r.isLt (by decide))]
  rw [h1, ← bitCnt_pcwMask, bitCnt_eq]
  have hsplit : 2 ^ 13 = BGS_N + (2 ^ 13 - BGS_N) := by decide
  rw [hsplit, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range (2 ^ 13 - BGS_N),
      if pcwMask.testBit (0 + (BGS_N + x)) = true then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    rw [Nat.zero_add, Nat.testBit_lt_two_pow (lt_of_lt_of_le pcwMask_lt (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp
  rw [htail, Nat.add_zero]
  simp only [Nat.zero_add]


/-! #### `D180` select table (`d180SelData`, `CONTRACT_2899.md` §4) -/

/-- The select table `D180Sel.d180SelData` (EXT-5, verbatim) (4,600 bytes, little-endian) as one `Nat`: entry `k` is
    `(d180SelNat >>> 16k) % 2^16`. -/
def d180SelNat : Nat := 0x1a931a7f1a7c1a5c1a5b1a5a1a591a241a231a221a2119d119cf19ce198d1973196f196e196d196a19231920191f191c191b191a191819171916190c190b19091906190519021901190018fe18fd18fc18fb18fa18f818f718f618f518ec18eb18ea18e818e718e418e318e218e018df18de18dd18dc18da18d918d818d718d618d418d318d218d1188d188c188918881887188518841883187918781876187318721870186f186e186d186b186a18691868186718651864186318621859185818571856185518541853185218511850184f184d184c184b184a18491847184618451844184318411840183f183e183d183518341833183218311830182f182e182c182b182a18291828182618251824182318221820181f181e181d181c181a181918181817181617ec17eb17ea17e917b417b317b217b11761175f175e16a816961695169216911690168e168d168c168b168a1688168716861685167b167816771674167316721670166f166e166d166c166a16691668166716661664166316621661161d161c161816151608160616031602160015ff15fe15fd15fb15fa15f915f815f715f515f415f315f215f115ef15e915e815e715e615e515e415e315e215e115e015df15dd15dc15db15da15d915d715d615d515d415d315d115d015cf15ce15cd15cb15c615c515c415c315c215c115c015bf15be15bc15bb15ba15b915b815b615b515b415b315b215b015af15ae15ad15ac15aa15a915a815a715a615a5156615651562156115601555155315511550154f154d154c154b154a15481547154615451544154215411540153f153e153c1536153515341533153215311530152f152e152d152c152b152a152915281527152615241523152215211520151e151d151c151b151a15181513151215111510150f150e150d150c150b150a150915081505150414ff14fe14fa14f914f814f614f514f414f314f214f114ed14ec14eb14e914e814e714e614e314dd14d814d714d214d114d014ce14cd14cc14cb14c713d8137c136c136b136a1368136713661365136213611360135c135513521351134e134d134c134a13491348134713461344134313421341133e133d133c12ef12e912e012dd12dc12d912d812d712d512d412d312d212d112cf12ce12cd12cc12c912c312c212c112bf12be12bc12bb12b912b712b612b312b112ae12ad12ab12aa12a912a812a712a512a0129f129e129d129c129b129a129912981297129612951294129312921290128f128e128d128c1289128812871286128512841283128212811280127f127e127a123c12361230122d122a1229122812271224122212211220121f121e121c121b121a12191218121612151210120e120d120a12091205120411ff11fa11f911f811f711f611f511f411f311f211f111ef11ee11ed11ec11e911e811e411e311de11d911d811d311d211cf11ce11cd11cc11cb11ca11c911c811c711c611c511c211c111c011bd11bc11bb11b711b611b111b011ac11ab11aa11a911a811a711a611a511a411a311a211a1117511711170116d116c116b116711611160115f115e115d115c115b115a1159115811571156115511541153115211511150114f114e114d114c114b114a114911471146114511411140113f113e113d113c113b113a11391138113711361135113411311130112c112b112a112811271126112511241123112211211120111f111e111d111a111911151114110f110a110911041103110010ff10fe10fd10fc10fb10fa10f910f810f710f310f210ed10e710e110dc10db10d710d610d510d410d310d210d110cc10c610c010bb10ba10b510b110b010af10ae0ffc0ff90ff80ff70ff60ff30fa10f9b0f8f0f8e0f8b0f8a0f890f870f860f850f840f810f800f7f0f7b0f740f710f700f6d0f6c0f6b0f690f680f670f660f650f630f620f610f600f5f0f5d0f5c0f5b0f570f0e0f080ef80ef60ef40ef30ef20ef10ef00eee0eed0eec0eeb0ee80ee70ee20ee10ee00ede0edd0eda0ed80ed60ed50ed20ed00ecc0eca0ec90ec80ec70ec60ec40ec30ec20ebf0ebe0ebd0ebc0ebb0eba0eb90eb80eb70eb60eb50eb40eb30eb20eb10eb00eaf0eac0eab0eaa0ea70ea60ea50ea40ea30ea20ea10ea00e9f0e9e0e9d0e9c0e990e700e5b0e5a0e550e4f0e4e0e4c0e4b0e460e410e400e3b0e3a0e390e380e350e340e330e2f0e2d0e2c0e290e280e240e230e1e0e180e140e130e120e110e100e0f0e0e0e0d0e0c0e0b0e080e070e030e020dfd0df70df20df10ded0dec0deb0dea0de90de80de70de60de50de40de10de00ddb0dd60dd50dd00dcf0dca0dc90dc70dc60dc50dc40dc30dc20dc10dc00d8c0d860d800d7f0d7e0d7d0d7c0d7b0d790d770d720d710d6e0d6c0d6b0d6a0d690d680d660d650d640d630d600d5e0d5d0d5a0d590d550d540d4f0d490d450d440d430d420d410d400d3f0d3e0d3d0d3c0d380d340d330d2e0d280d220d1d0d1c0d1b0d1a0d190d180d170d160d120d110d0c0d060d000cfb0cfa0cf60cf50cf40cf30cf20cf10cf00ceb0ce50cdf0cda0cd90cd40cd10cd00ccf0cce0ccd0cc90cc80cc60cc50cc40cc20cc10cbd0cb70cb40cb30cb10cb00caf0cad0cac0cab0caa0ca80ca70ca60ca50ca20ca10c9c0c9b0c9a0c990c980c970c960c950c940c930c920c910c900c8f0c8e0c8d0c8c0c8b0c8a0c890c880c870c860c850c840c830c820c810c800c7f0c7c0c7b0c7a0c790c780c770c760c750c740c720c710c700c6c0c6b0c660c650c620c610c600c5f0c5e0c5d0c5c0c5b0c5a0c590c580c550c540c500c4f0c4a0c440c3f0c3e0c3a0c390c380c370c360c350c340c330c320c2e0c2d0c280c220c1c0c160c110c100c0f0c0e0c0d0c0c0c070c010bfb0bf50bf00bec0beb0bea0be90be30bdd0bd70bd20bcb0bca0bc90bc80b9e0b8c0b890b880b850b840b830b810b800b7f0b7e0b7b0b750b740b720b6f0b6e0b6b0b6a0b690b670b660b650b640b630b610b600b5f0b170b160b130b120b110b0f0b0e0b0d0b0c0b090b030b020b000afd0afc0afa0af90af80af70af50af40af30af20af10aef0aee0aed0aec0aeb0ae90ae30ae20ae10ae00adf0ade0adc0adb0ada0ad90ad70ad60ad50ad40ad30ad10ad00acf0ace0acd0acb0aca0ac90ac80a800a7f0a7c0a7b0a7a0a790a760a700a6f0a6a0a690a670a660a650a640a620a610a600a5f0a5e0a5c0a5b0a5a0a590a580a560a550a500a4f0a4e0a4d0a4c0a4b0a4a0a490a480a460a450a440a430a400a3f0a3e0a3b0a3a0a390a380a370a360a350a340a330a320a310a2d0a2c0a2b0a2a0a290a280a270a260a250a240a230a220a1f0a1e0a1d0a190a140a130a120a110a100a0f0a0e0a0d0a0c0a0b0a0709ce09cd09cc09c909c809c709c609c309c209bd09bc09bb09b909b809b509b409b009af09ab09aa09a909a809a709a609a509a309a209a109a0099d099b099a0997099609920991098c09870986098209810980097f097e097d097c097b097a09790976097509710970096b09650960095f095b095a0959095809570956095509540953094f094e09490943093e093d0938093709340933093209310930092f092e08ff08fe08fd08fa08f908f808f408f308ee08ed08ec08ea08e908e608e508e108e008dc08db08d708d608d508d408d308d208d108d008cf08ce08cb08c708c308c208bd08b708b208b108b008af08ae08ad08ac08ab08aa08a608a1089c08960890088b088a088908880887088608850884087f087a0874086e08680863086208610860085f085e08590853084d08470842083e083d083c083b083608330830082f082b082508240821081f081e081d081b081a0819081808160815081408130810080f080a080908080807080608050804080308020801080007fe07fd07fc07fb07f907f807f707f607f507f407f307f207f007ef07ee07ed07ea07e707e407df07de07d907d307ce07cd07cc07cb07ca07c907c807c707b207ac07a707a607a507a407a307a207a10790078a0784077f077e077d077c077b077a076f0769076307590758075707560751074b074507400739073807370736073507340733073207310730072f072e072d072c072b072a072907280727072607250724072307210720071f071b071a0719071807170716071507140713071207110710070f070e070d070c070b070a070907080707070607050704070307020701070006ff06fe06fd06fb06fa06f906f806f706f606f506f406f106f006ef06eb06ea06e506e406e006df06de06dd06dc06db06da06d906d806d706d406d306cf06ce06c906c306bd06b806b706b606b506b406b306b206a706a1069b06950690068f068e068d068c068b0680067a0674066a066906680662065c0656064906480642063c0637062e062d062c062b062a06070606060406030602060005ff05fe05fd05fb05f505f405f305f205f105f005ef05ee05ed05ec05eb05ea05e905e805e605e505e405e305e205e005df05da05d905d805d705d605d505d405d305d205d105d005cf05ce05cd05cc05cb05ca05c905c805c705c605c505c405c305c205c005bf05ba05b905b805b705b605b505b405b305b205b105b005af05ae05ad05ac05ab05aa05a805a705a605a505a405a205a105a0059f059e059c05970568056205610560055f055e055d055c055b055a0559055805570556055505540553055205510550054f054d054c05470546054505440543054205410540053f053e053d053c053b053a0539053805370536053505340533053205310530052f052e052d052c052b05270526052505240523052205210520051f051e051d051c051b051a0519051805170516051505140513051205110510050f050e050d050c050b050a050905080507050605050504050305020501050004ff04fe04fd04fc04fb04fa04f904f804f704f604f504f104f004ef04eb04ea04e904e704e604e504e404e304e204df04de04af04ac04ab04aa04a904a804a704a604a504a404a304a204a104a0049f049e049d049c049a04990498049704940493049204910490048f048e048d048c048b048a048904880487048604850484048304820481047f047e047d047c047b047a0479047804770476047504740473047204710470046f046e046d0469046804640463045e045d045a0459045804570456045504540453045204510450044d044c044804470442043c04370436043204310430042f042e042d042c042b042a042604250420041a04150414040f040e040a0409040804070406040503e603e003df03de03dd03dc03db03da03d903d803d703d603d503d403d303d103d003cf03ce03cd03cb03ca03c903c803c503c403c303c203c103c003bf03be03bd03bc03bb03ba03b903b803b703b603b503b403b303b203b003af03ae03ad03ac03ab03aa03a903a803a703a603a503a303a2039f039e039a0394038f038e038a038903880387038603850384038303820381037d03790373036d0367036203610360035f035e035d035c035b03560351034b0345033f033a033903380337033603350330032a0324031e03190314031303120310030e030d030b030a0309030703060305030202fc02fb02fa02f902f802f702f602f502f402f302f202f102f002ef02ee02ed02ec02eb02ea02e902e702e602e502e102e002df02de02dd02dc02db02da02d902d802d702d602d502d402d302d202d102d002cf02ce02cc02cb02ca02c902c802c702c602c502c402c302c202c102bf02be02bb02ba02b602b002aa02a502a402a302a202a102a0029f029e0295028f02890283027e027d027b027a0279027802670261025b025502540253025202460240023a0230022f022e02280222021c020f020e020d020c020b020a020902080207020602050204020302020201020001ff01fe01fd01fc01fb01fa01f801f701f601f501f201f101f001ef01ee01ed01ec01eb01ea01e901e801e701e601e501e401e301e201e101e001df01de01dd01dc01db01da01d901d801d701d601d501d401d301d201d001cf01cc01cb01c701c101bb01b601b501b401b301b201b101b001af01a0019a0194018e018c018b018a01890172016c0165016401630151014b01410140013f0133012d0120011f011901130104010301020101010000ff00fe00fd00fc00fb00fa00f900f800f700f600f500f400f300f200f100f000ef00ee00ed00ec00eb00ea00e900e800e700e600e500e400e300e200e100e000df00de00dd00dc00d900d800d700d300d200ce00cd00cc00c900c800c700c600c500c400c300c200c100c000bf00b700b100ab00a500a0009f009d009c009b009a0083007d00750074005c00510050003e00310030002a00240015000f

set_option maxRecDepth 100000 in
theorem d180SelData_eq : d180SelData = natToBytes d180SelNat 4600 := by decide +kernel

/-- Natural-number view of select entry `k`. -/
def d180SelN (k : Nat) : Nat := (d180SelNat >>> (16 * k)) % 2 ^ 16

theorem d180SelByte_eq (k : Nat) (hk : k < 2300) : Bgs4.d180Sel k = d180SelN k := by
  unfold Bgs4.d180Sel d180SelN
  rw [d180SelData_eq, natToBytes_getD d180SelNat 4600 (2 * k) (by omega),
    natToBytes_getD d180SelNat 4600 (2 * k + 1) (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show 8 * (2 * k + 1) = 16 * k + 8 by omega, show 8 * (2 * k) = 16 * k by omega, Nat.shiftRight_add,
    Nat.shiftRight_eq_div_pow (d180SelNat >>> (16 * k)) 8]
  generalize d180SelNat >>> (16 * k) = x
  omega

/-- Balanced (log-depth) bounded universal check, kernel friendly. -/
def allBelow (p : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => p lo
  | d + 1 => allBelow p lo d && allBelow p (lo + 2 ^ d) d

theorem allBelow_spec (p : Nat → Bool) : ∀ (d lo : Nat), allBelow p lo d = true →
    ∀ i < 2 ^ d, p (lo + i) = true := by
  intro d
  induction d with
  | zero => intro lo h i hi; simp only [allBelow] at h; rw [show i = 0 by omega, Nat.add_zero]; exact h
  | succ d ih =>
    intro lo h i hi
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases hlt : i < 2 ^ d
    · exact ih lo h.1 i hlt
    · have := ih (lo + 2 ^ d) h.2 (i - 2 ^ d) (by rw [pow_succ] at hi; omega)
      rwa [show lo + 2 ^ d + (i - 2 ^ d) = lo + i by omega] at this

/-- Every entry is a kept rank `< 6804`, and the entries strictly increase. -/
def selOK (k : Nat) : Bool :=
  decide (2300 ≤ k) || (decide (d180SelN k < BGS_N) && pcwMask.testBit (d180SelN k) &&
    (decide (k + 1 = 2300) || decide (d180SelN k < d180SelN (k + 1))))

private theorem allBelow_selOK : allBelow selOK 0 12 = true := by decide +kernel

theorem d180SelN_spec {k : Nat} (hk : k < BGS_NP) :
    d180SelN k < BGS_N ∧ pcwMask.testBit (d180SelN k) = true ∧
      (k + 1 < BGS_NP → d180SelN k < d180SelN (k + 1)) := by
  have h := allBelow_spec selOK 12 0 allBelow_selOK k (by unfold BGS_NP at hk; omega)
  rw [Nat.zero_add] at h
  unfold BGS_NP at hk ⊢
  simp only [selOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · omega
  · refine ⟨h1, h2, fun hk1 => ?_⟩
    rcases h3 with h3 | h3
    · omega
    · exact h3

theorem d180SelN_strictMono {i j : Nat} (hij : i < j) (hj : j < BGS_NP) : d180SelN i < d180SelN j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hs := (d180SelN_spec (k := j) (by omega)).2.2 hj
    by_cases h : i = j
    · subst h; exact hs
    · exact lt_trans (ih (by omega) (by omega)) hs

/-- The select map `Fin 2300 → Fin 6804` (the `k`-th kept rank). -/
def d180SelFin (k : Fin BGS_NP) : Fin BGS_N := ⟨d180SelN k.val, (d180SelN_spec k.isLt).1⟩

theorem d180SelFin_keep (k : Fin BGS_NP) : pcwKeep (d180SelFin k).val = true := by
  rw [pcwKeep_eq_testBit _ (lt_of_lt_of_le (d180SelFin k).isLt (by decide))]
  exact (d180SelN_spec k.isLt).2.1

theorem d180SelFin_strictMono : StrictMono d180SelFin := fun i j hij =>
  d180SelN_strictMono (i := i.val) (j := j.val) hij j.isLt

theorem d180SelFin_inj : Function.Injective d180SelFin := d180SelFin_strictMono.injective

/-- The machine table entry is the select map (`lhu` at `2k`). -/
theorem d180SelByte_d180SelFin (k : Fin BGS_NP) : Bgs4.d180Sel k.val = (d180SelFin k).val :=
  d180SelByte_eq k.val (by have := k.isLt; unfold BGS_NP at this; omega)

/-- The select map hits every kept rank (`2300` kept ranks, injective into the kept set). -/
theorem d180SelFin_surj_kept (r : Fin BGS_N) (hr : pcwKeep r.val = true) : ∃ k, d180SelFin k = r := by
  classical
  let f : Fin BGS_NP → {r : Fin BGS_N // pcwKeep r.val = true} := fun k => ⟨d180SelFin k, d180SelFin_keep k⟩
  have hf : Function.Injective f := fun a b h => d180SelFin_inj (congrArg Subtype.val h)
  have hcard : Fintype.card (Fin BGS_NP) = Fintype.card {r : Fin BGS_N // pcwKeep r.val = true} := by
    rw [Fintype.card_fin, Fintype.card_subtype, card_pcwKeep]; rfl
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩
  obtain ⟨k, hk⟩ := hbij.2 ⟨r, hr⟩
  exact ⟨k, congrArg Subtype.val hk⟩

theorem bgsN_pos : 0 < BGS_N := by decide
theorem bgsNP_pos : 0 < BGS_NP := by decide
theorem bgsN5_eq : BGS_N5 = BGS_NP ^ 5 := by decide
theorem bgsN5_pos : 0 < BGS_N5 := by decide
theorem bgsLim5_eq : BGS_LIM5 = BGS_Q5 * BGS_N5 := by decide
theorem bgsLim5_lt : BGS_LIM5 < 2 ^ 64 := by decide
theorem bgsN4_eq : BGS_N4 = BGS_NP ^ 4 := by decide
theorem bgsN4_pos : 0 < BGS_N4 := by decide
theorem bgsLim4_eq : BGS_LIM4 = BGS_Q4 * BGS_N4 := by decide
theorem bgsLim4_lt : BGS_LIM4 < 2 ^ 64 := by decide
theorem bgsGateT_lt : T_GATE < 2 ^ 27 := by decide

/-- Accepted positions: `pos < 418 · 2^28` (only the top tree is partial). -/
def POS_LIMIT : Nat := HT_INST

theorem posLimit_le : POS_LIMIT ≤ 2 ^ 37 := by decide

/-- The contract predicate `posInRange` is exactly `pos < POS_LIMIT` on 37-bit positions. -/
theorem posInRange_iff {p : Nat} (hp : p < 2 ^ 37) : posInRange p = true ↔ p < POS_LIMIT := by
  simp only [posInRange, List.range, List.range.loop, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, htLeaf, htN, htBitOffset, htHeight, POS_LIMIT, HT_INST]
  omega

/-- Accepted BGS-CC `H_msg` digest (`|GoodDigest| = HT_INST · 2^49 · 2300^9`): the position is in range
    (`pos < 418·2^28`) and the ranks are UNRANKED indices `Fin 2300` (`d180Unrank`). -/
structure GoodDigest where
  pos     : BitVec 37
  uIdx    : Fin BGS_O
  leaves  : Fin BGS_R → Fin BGS_T
  ranks   : Fin BGS_R → Fin BGS_NP
  inRange : pos.toNat < POS_LIMIT

theorem GoodDigest.ext' {a b : GoodDigest} (h1 : a.pos = b.pos) (h2 : a.uIdx = b.uIdx)
    (h3 : a.leaves = b.leaves) (h4 : a.ranks = b.ranks) : a = b := by
  cases a; cases b; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

instance : DecidableEq GoodDigest := fun a b =>
  decidable_of_iff (a.pos = b.pos ∧ a.uIdx = b.uIdx ∧ a.leaves = b.leaves ∧ a.ranks = b.ranks)
    ⟨fun ⟨h1, h2, h3, h4⟩ => GoodDigest.ext' h1 h2 h3 h4, fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩⟩

/-- Butterfly owner index at BGS layer `s`: `uIdx < 16` at layer `0`,
    `leaves (s - 1) + 32 * (openOwner (s - 1) % 4) < 128` at layer `s > 0`. -/
def openOwnerNat (gd : GoodDigest) : Nat → Nat
  | 0 => gd.uIdx.val
  | s + 1 => if h : s < BGS_R then (gd.leaves ⟨s, h⟩).val + 32 * (openOwnerNat gd s % 4) else 0

theorem openOwnerNat_lt (gd : GoodDigest) : ∀ s : Nat, openOwnerNat gd s < BGS_O_MID
  | 0 => lt_trans gd.uIdx.isLt (by decide)
  | s + 1 => by
    unfold openOwnerNat
    split_ifs with hs
    · have h1 := (gd.leaves ⟨s, hs⟩).isLt
      have h2 : openOwnerNat gd s % 4 < 4 := Nat.mod_lt _ (by decide)
      unfold BGS_T at h1; unfold BGS_O_MID; omega
    · decide

/-- Owner tree opened at BGS layer `s ∈ Fin BGS_R`: butterfly index `< BGS_O_MID = 128`. -/
def openOwner (gd : GoodDigest) (s : Fin BGS_R) : Fin BGS_O_MID :=
  ⟨openOwnerNat gd s.val, openOwnerNat_lt gd s.val⟩

/-- Preimage fiber over each `GoodDigest` (`|HMsgFiber| = HMSG_FIBER`). -/
abbrev HMsgFiber := Fin T_GATE × Fin BGS_Q5 × Fin BGS_Q4

/-- In-range 37-bit positions. -/
abbrev GoodPos := {p : BitVec 37 // p.toNat < POS_LIMIT}

def goodDigestEquiv :
    GoodDigest ≃ GoodPos × Fin BGS_O × (Fin BGS_R → Fin BGS_T) × (Fin BGS_R → Fin BGS_NP) where
  toFun gd := (⟨gd.pos, gd.inRange⟩, gd.uIdx, gd.leaves, gd.ranks)
  invFun p := ⟨p.1.1, p.2.1, p.2.2.1, p.2.2.2, p.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype GoodDigest := Fintype.ofEquiv _ goodDigestEquiv.symm

def goodPosEquiv : GoodPos ≃ Fin POS_LIMIT where
  toFun p := ⟨p.1.toNat, p.2⟩
  invFun i := ⟨BitVec.ofNat 37 i.val, by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt posLimit_le)]; exact i.isLt⟩
  left_inv p := Subtype.ext (by simp)
  right_inv i := Fin.ext (by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt posLimit_le))

theorem card_goodPos : Fintype.card GoodPos = POS_LIMIT := by
  rw [Fintype.card_congr goodPosEquiv, Fintype.card_fin]

theorem card_goodDigest [inst : Fintype GoodDigest] :
    @Fintype.card GoodDigest inst = HT_INST * 2 ^ 49 * BGS_NP ^ 9 := by
  rw [Fintype.card_congr goodDigestEquiv]
  simp only [Fintype.card_prod, card_goodPos, Fintype.card_fin, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ]
  change HT_INST * (16 * (32 ^ 9 * BGS_NP ^ 9)) = HT_INST * 2 ^ 49 * BGS_NP ^ 9
  ring

theorem card_hMsgFiber [inst : Fintype HMsgFiber] :
    @Fintype.card HMsgFiber inst = HMSG_FIBER := by
  let i1 : Fintype (Fin T_GATE) := Fin.fintype T_GATE
  let i2 : Fintype (Fin BGS_Q5) := Fin.fintype BGS_Q5
  let i3 : Fintype (Fin BGS_Q4) := Fin.fintype BGS_Q4
  let i23 := @instFintypeProd _ _ i2 i3
  let iAll := @instFintypeProd _ _ i1 i23
  have heq : @Fintype.card HMsgFiber inst = @Fintype.card HMsgFiber iAll :=
    congrArg (@Fintype.card HMsgFiber) (Subsingleton.elim inst iAll)
  rw [heq]
  have hp1 : @Fintype.card _ iAll = @Fintype.card _ i1 * @Fintype.card _ i23 := @Fintype.card_prod _ _ i1 i23
  have hp2 : @Fintype.card _ i23 = @Fintype.card _ i2 * @Fintype.card _ i3 := @Fintype.card_prod _ _ i2 i3
  have h1 : @Fintype.card _ i1 = T_GATE := Fintype.card_fin T_GATE
  have h2 : @Fintype.card _ i2 = BGS_Q5 := Fintype.card_fin BGS_Q5
  have h3 : @Fintype.card _ i3 = BGS_Q4 := Fintype.card_fin BGS_Q4
  rw [hp1, hp2, h1, h2, h3]
  unfold HMSG_FIBER; ring

/-- Extract the 4 little-endian 64-bit words of a 256-bit `H_msg` answer. -/
def hMsgW0 (ans : BitVec 256) : BitVec 64 := ans.extractLsb' 0 64
def hMsgW1 (ans : BitVec 256) : BitVec 64 := ans.extractLsb' 64 64
def hMsgW2 (ans : BitVec 256) : BitVec 64 := ans.extractLsb' 128 64
def hMsgW3 (ans : BitVec 256) : BitVec 64 := ans.extractLsb' 192 64

/-- Low 28 bits of position (`W0[0..28)`). -/
def extractPosLo28 (ans : BitVec 256) : BitVec 28 := ans.extractLsb' 0 28

/-- Low 36 bits of joint `X51` (`W0[28..64)`). -/
def extractX51Lo36 (ans : BitVec 256) : BitVec 36 := ans.extractLsb' 28 36

/-- Layer-0 owner index `uIdx < 16` (`W1[0..4)`). -/
def extractUIdx (ans : BitVec 256) : Fin BGS_O :=
  ⟨(ans.extractLsb' 64 4).toNat, (ans.extractLsb' 64 4).isLt⟩

/-- 9 BGS leaves (`W1[4..49)`, 5 bits each). -/
def extractLeaf (ans : BitVec 256) (s : Fin BGS_R) : Fin BGS_T :=
  ⟨(ans.extractLsb' (68 + 5 * s.val) 5).toNat, (ans.extractLsb' (68 + 5 * s.val) 5).isLt⟩

/-- High 15 bits of joint `X51` (`W1[49..64)`). -/
def extractX51Hi15 (ans : BitVec 256) : BitVec 15 := ans.extractLsb' 113 15

/-- Joint 51-bit value `X51 = x51_lo36 + 2^36 · x51_hi15 < 2^51`. -/
def hMsgX51 (ans : BitVec 256) : Nat :=
  (extractX51Lo36 ans).toNat + 2 ^ 36 * (extractX51Hi15 ans).toNat

/-- Unranked rank indices: 5 base-`2300` digits of `W2 mod 2300^5`, 4 of `W3 mod 2300^4`. -/
def extractRank (ans : BitVec 256) (s : Fin BGS_R) : Fin BGS_NP :=
  if s.val < 5 then
    ⟨(((hMsgW2 ans).toNat % BGS_N5) / BGS_NP ^ s.val) % BGS_NP, Nat.mod_lt _ bgsNP_pos⟩
  else
    ⟨(((hMsgW3 ans).toNat % BGS_N4) / BGS_NP ^ (s.val - 5)) % BGS_NP, Nat.mod_lt _ bgsNP_pos⟩

/-- Construct `GoodDigest` from a 256-bit answer (`leaf3 = X51 % 418`, `pos = pos_lo28 + leaf3 · 2^28`). -/
def mkGoodDigestOfAns (ans : BitVec 256) : GoodDigest :=
  let leaf3 := hMsgX51 ans % htN 3
  let posNat := (extractPosLo28 ans).toNat + leaf3 * 2 ^ 28
  have hlf : leaf3 < htN 3 := Nat.mod_lt _ (by decide)
  have hposLt : posNat < POS_LIMIT := by
    have hlo := (extractPosLo28 ans).isLt
    have h1 : leaf3 * 2 ^ 28 + 2 ^ 28 ≤ htN 3 * 2 ^ 28 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlf
    have h2 : htN 3 * 2 ^ 28 = POS_LIMIT := by decide
    omega
  let pos : BitVec 37 := BitVec.ofNat 37 posNat
  have hposIn : pos.toNat < POS_LIMIT := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hposLt posLimit_le)]; exact hposLt
  { pos := pos, uIdx := extractUIdx ans, leaves := extractLeaf ans,
    ranks := extractRank ans, inRange := hposIn }

/-- Joint `X51` `H_msg` decoder returning `(gd, carry)` where
    `leaf3 = X51 % 418`, `carry = (X51 / 418) % HMSG_CARRY_T`, `g = (X51 / 418) / HMSG_CARRY_T < T_GATE`. -/
def decodeHMsgCarry (ans : BitVec 256) : Option (GoodDigest × Nat) :=
  let x := hMsgX51 ans
  if x < HMSG_X51_LIM ∧ (hMsgW2 ans).toNat < BGS_LIM5 ∧ (hMsgW3 ans).toNat < BGS_LIM4 then
    some (mkGoodDigestOfAns ans, (x / htN 3) % HMSG_CARRY_T)
  else none

/-- Target-carry `H_msg` decoder: accepts iff `decodeHMsgCarry ans = some (gd, targetFn (htLeaf 3 gd.pos.toNat))`. -/
def decodeHMsgTarget (targetFn : Nat → Nat) (ans : BitVec 256) : Option GoodDigest :=
  match decodeHMsgCarry ans with
  | some (gd, c) => if c = targetFn (htLeaf 3 gd.pos.toNat) then some gd else none
  | none => none

/-- Carry-0 `H_msg` decoder (`targetFn := fun _ => 0`). -/
def decodeHMsg0 (ans : BitVec 256) : Option GoodDigest :=
  decodeHMsgTarget (fun _ => 0) ans

theorem decodeHMsgCarry_carry_lt {ans : BitVec 256} {gd : GoodDigest} {c : Nat}
    (h : decodeHMsgCarry ans = some (gd, c)) : c < HMSG_CARRY_T := by
  unfold decodeHMsgCarry at h; dsimp only at h
  split_ifs at h with hcond
  · have hc : c = (hMsgX51 ans / htN 3) % HMSG_CARRY_T := (Prod.mk.inj (Option.some.inj h)).2.symm
    rw [hc]; exact Nat.mod_lt _ hmsgCarryT_pos

theorem decodeHMsgTarget_some_iff (targetFn : Nat → Nat) (ans : BitVec 256) (gd : GoodDigest) :
    decodeHMsgTarget targetFn ans = some gd ↔
      decodeHMsgCarry ans = some (gd, targetFn (htLeaf 3 gd.pos.toNat)) := by
  unfold decodeHMsgTarget
  cases h : decodeHMsgCarry ans with
  | none => simp
  | some p =>
    rcases p with ⟨gd', c⟩
    simp only
    by_cases hc : c = targetFn (htLeaf 3 gd'.pos.toNat)
    · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, _⟩; rfl
    · simp only [hc, ↓reduceIte, reduceCtorEq, Option.some.injEq, Prod.mk.injEq, false_iff]
      rintro ⟨rfl, rfl⟩; exact hc rfl

theorem decodeHMsgCarry_allOnes : decodeHMsgCarry (BitVec.allOnes 256) = none := by
  unfold decodeHMsgCarry
  have hx : hMsgX51 (BitVec.allOnes 256) = 2 ^ 51 - 1 := by
    unfold hMsgX51 extractX51Lo36 extractX51Hi15
    have h1 : (BitVec.allOnes 256).extractLsb' 28 36 = BitVec.allOnes 36 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have h2 : (BitVec.allOnes 256).extractLsb' 113 15 = BitVec.allOnes 15 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [h1, h2, BitVec.toNat_allOnes, BitVec.toNat_allOnes]; decide
  dsimp only
  rw [if_neg (fun h => by have := h.1; rw [hx] at this; exact absurd this (by decide))]

theorem decodeHMsgTarget_allOnes (targetFn : Nat → Nat) :
    decodeHMsgTarget targetFn (BitVec.allOnes 256) = none := by
  unfold decodeHMsgTarget; rw [decodeHMsgCarry_allOnes]

/-- Reconstruct a 64-bit word from quotient `q < Q` and `k` base-`BGS_NP` digits (`N = BGS_NP ^ k`). -/
def packRankWord (k Q N : Nat) (q : Fin Q) (r : Fin k → Fin BGS_NP) : BitVec 64 :=
  BitVec.ofNat 64 (q.val * N + wordNat BGS_NP k (fun i => if h : i < k then (r ⟨i, h⟩).val else 0))

private theorem packRankWord_val_lt (k Q N : Nat) (hN : N = BGS_NP ^ k)
    (q : Fin Q) (r : Fin k → Fin BGS_NP) :
    q.val * N + wordNat BGS_NP k (fun i => if h : i < k then (r ⟨i, h⟩).val else 0) < Q * N := by
  have hrem : wordNat BGS_NP k (fun i => if h : i < k then (r ⟨i, h⟩).val else 0) < N := by
    rw [hN]
    apply wordNat_lt BGS_NP k
    intro i hi; simp [hi]
  have hq : q.val + 1 ≤ Q := q.isLt
  calc
    q.val * N + wordNat BGS_NP k (fun i => if h : i < k then (r ⟨i, h⟩).val else 0)
      < q.val * N + N := Nat.add_lt_add_left hrem _
    _ = (q.val + 1) * N := by ring
    _ ≤ Q * N := Nat.mul_le_mul_right _ hq

theorem packRankWord_toNat (k Q N : Nat) (hN : N = BGS_NP ^ k) (hLim : Q * N < 2 ^ 64)
    (q : Fin Q) (r : Fin k → Fin BGS_NP) :
    (packRankWord k Q N q r).toNat =
      q.val * N + wordNat BGS_NP k (fun i => if h : i < k then (r ⟨i, h⟩).val else 0) := by
  unfold packRankWord
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (packRankWord_val_lt k Q N hN q r) hLim)]

theorem packRankWord_lt_lim (k Q N : Nat) (hN : N = BGS_NP ^ k) (hLim : Q * N < 2 ^ 64)
    (q : Fin Q) (r : Fin k → Fin BGS_NP) :
    (packRankWord k Q N q r).toNat < Q * N := by
  rw [packRankWord_toNat k Q N hN hLim q r]
  exact packRankWord_val_lt k Q N hN q r

theorem packRankWord_div (k Q N : Nat) (hN : N = BGS_NP ^ k) (hNpos : 0 < N) (hLim : Q * N < 2 ^ 64)
    (q : Fin Q) (r : Fin k → Fin BGS_NP) :
    (packRankWord k Q N q r).toNat / N = q.val := by
  have hrem : wordNat BGS_NP k (fun i => if h : i < k then (r ⟨i, h⟩).val else 0) < N := by
    rw [hN]; exact wordNat_lt BGS_NP k _ (fun i hi => by simp [hi])
  rw [packRankWord_toNat k Q N hN hLim q r, Nat.add_comm, Nat.add_mul_div_right _ _ hNpos,
    Nat.div_eq_of_lt hrem, Nat.zero_add]

theorem packRankWord_mod_digit (k Q N : Nat) (hN : N = BGS_NP ^ k) (hLim : Q * N < 2 ^ 64)
    (q : Fin Q) (r : Fin k → Fin BGS_NP) (j : Fin k) :
    (((packRankWord k Q N q r).toNat % N) / BGS_NP ^ j.val) % BGS_NP = (r j).val := by
  have hrem : wordNat BGS_NP k (fun i => if h : i < k then (r ⟨i, h⟩).val else 0) < N := by
    rw [hN]; exact wordNat_lt BGS_NP k _ (fun i hi => by simp [hi])
  rw [packRankWord_toNat k Q N hN hLim q r, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hrem]
  have hd := wordNat_digit BGS_NP k bgsNP_pos (fun i => if h : i < k then (r ⟨i, h⟩).val else 0)
    (fun i hi => by simp [hi]) j.isLt
  simpa [j.isLt] using hd

/-- Constructive encoder `(gd, c, fb) ↦ BitVec 256` inverting `decodeHMsgCarry`. -/
def packW0 (posLo28 : Nat) (x51Lo36 : Nat) : BitVec 64 :=
  BitVec.cast (by decide) (BitVec.ofNat 36 x51Lo36 ++ BitVec.ofNat 28 posLo28)

def packW1 (uIdx : Fin BGS_O) (leaves : Fin BGS_R → Fin BGS_T) (x51Hi15 : Nat) : BitVec 64 :=
  bitVecOfFn 64 fun i =>
    if i < 4 then uIdx.val.testBit i
    else if h1 : i < 49 then (leaves ⟨(i - 4) / 5, by change (i - 4) / 5 < 9; omega⟩).val.testBit ((i - 4) % 5)
    else x51Hi15.testBit (i - 49)

def bv256OfWords (w0 w1 w2 w3 : BitVec 64) : BitVec 256 :=
  BitVec.cast (by decide) ((w3 ++ w2) ++ (w1 ++ w0))

def encodeGoodHMsgCarry (gd : GoodDigest) (c : Nat) (fb : HMsgFiber) : BitVec 256 :=
  let leaf3 := gd.pos.toNat / 2 ^ 28
  let posLo := gd.pos.toNat % 2 ^ 28
  let x51 := leaf3 + htN 3 * (c + HMSG_CARRY_T * fb.1.val)
  bv256OfWords
    (packW0 posLo (x51 % 2 ^ 36))
    (packW1 gd.uIdx gd.leaves (x51 / 2 ^ 36))
    (packRankWord 5 BGS_Q5 BGS_N5 fb.2.1 (fun j => gd.ranks ⟨j.val, by change j.val < 9; omega⟩))
    (packRankWord 4 BGS_Q4 BGS_N4 fb.2.2 (fun j => gd.ranks ⟨j.val + 5, by change j.val + 5 < 9; omega⟩))

private theorem bv256_extract_w0 (w0 w1 w2 w3 : BitVec 64) : hMsgW0 (bv256OfWords w0 w1 w2 w3) = w0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW0, bv256OfWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append, Nat.zero_add, hi, decide_true, Bool.true_and, show i < 128 by omega, ↓reduceIte]

private theorem bv256_extract_w1 (w0 w1 w2 w3 : BitVec 64) : hMsgW1 (bv256OfWords w0 w1 w2 w3) = w1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW1, bv256OfWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and, show 64 + i < 128 by omega,
    show ¬ (64 + i < 64) by omega, ↓reduceIte, show 64 + i - 64 = i by omega]

private theorem bv256_extract_w2 (w0 w1 w2 w3 : BitVec 64) : hMsgW2 (bv256OfWords w0 w1 w2 w3) = w2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW2, bv256OfWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and, show ¬ (128 + i < 128) by omega,
    show 128 + i - 128 = i by omega, ↓reduceIte]

private theorem bv256_extract_w3 (w0 w1 w2 w3 : BitVec 64) : hMsgW3 (bv256OfWords w0 w1 w2 w3) = w3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW3, bv256OfWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append, hi, decide_true, Bool.true_and, show ¬ (192 + i < 128) by omega,
    show ¬ (192 + i - 128 < 64) by omega, show 192 + i - 128 - 64 = i by omega, ↓reduceIte]

private theorem bv256_ext_words {a b : BitVec 256}
    (h0 : hMsgW0 a = hMsgW0 b) (h1 : hMsgW1 a = hMsgW1 b)
    (h2 : hMsgW2 a = hMsgW2 b) (h3 : hMsgW3 a = hMsgW3 b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases c0 : i < 64
  · have := congrArg (fun v : BitVec 64 => v.getLsbD i) h0; simpa [hMsgW0, c0] using this
  · by_cases c1 : i < 128
    · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 64)) h1
      simpa [hMsgW1, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega] using this
    · by_cases c2 : i < 192
      · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 128)) h2
        simpa [hMsgW2, show i - 128 < 64 by omega, show 128 + (i - 128) = i by omega] using this
      · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 192)) h3
        simpa [hMsgW3, show i - 192 < 64 by omega, show 192 + (i - 192) = i by omega] using this

theorem goodDigest_leaf3_lt (gd : GoodDigest) : gd.pos.toNat / 2 ^ 28 < htN 3 := by
  have h1 : gd.pos.toNat < htN 3 * 2 ^ 28 := by simpa [POS_LIMIT, HT_INST, htN] using gd.inRange
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h1)

theorem htLeaf3_of_goodDigest (gd : GoodDigest) :
    htLeaf 3 gd.pos.toNat = gd.pos.toNat / 2 ^ 28 := by
  unfold htLeaf htBitOffset htHeight
  exact Nat.mod_eq_of_lt (lt_trans (goodDigest_leaf3_lt gd) (by decide))

private theorem x51_val_lt (gd : GoodDigest) {c : Nat} (hc : c < HMSG_CARRY_T) (fb : HMsgFiber) :
    gd.pos.toNat / 2 ^ 28 + htN 3 * (c + HMSG_CARRY_T * fb.1.val) < HMSG_X51_LIM := by
  have hlf : gd.pos.toNat / 2 ^ 28 < htN 3 := goodDigest_leaf3_lt gd
  have hg : fb.1.val < T_GATE := fb.1.isLt
  have hc1 : c + HMSG_CARRY_T * fb.1.val < HMSG_CARRY_T * T_GATE := by
    have h : HMSG_CARRY_T * fb.1.val + HMSG_CARRY_T ≤ HMSG_CARRY_T * T_GATE := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hg
    omega
  have h2 : htN 3 * (c + HMSG_CARRY_T * fb.1.val) + htN 3 ≤ htN 3 * (HMSG_CARRY_T * T_GATE) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc1
  have hlim : HMSG_X51_LIM = htN 3 * (HMSG_CARRY_T * T_GATE) := by
    unfold HMSG_X51_LIM; ring
  omega

private theorem extractPosLo28_encode (gd : GoodDigest) (c : Nat) (fb : HMsgFiber) :
    (extractPosLo28 (encodeGoodHMsgCarry gd c fb)).toNat = gd.pos.toNat % 2 ^ 28 := by
  have hw0 : hMsgW0 (encodeGoodHMsgCarry gd c fb) =
      packW0 (gd.pos.toNat % 2 ^ 28) ((gd.pos.toNat / 2 ^ 28 + htN 3 * (c + HMSG_CARRY_T * fb.1.val)) % 2 ^ 36) :=
    bv256_extract_w0 _ _ _ _
  have hbv : extractPosLo28 (encodeGoodHMsgCarry gd c fb) = BitVec.ofNat 28 (gd.pos.toNat % 2 ^ 28) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbit := congrArg (fun v : BitVec 64 => v.getLsbD i) hw0
    simp only [hMsgW0, BitVec.getLsbD_extractLsb', show i < 64 by omega, decide_true, Bool.true_and,
      Nat.zero_add] at hbit
    rw [extractPosLo28, BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and, Nat.zero_add, hbit, packW0, BitVec.getLsbD_cast,
      BitVec.getLsbD_append, ↓reduceIte]
  rw [hbv, BitVec.toNat_ofNat, Nat.mod_mod]

private theorem hMsgX51_encode (gd : GoodDigest) {c : Nat} (hc : c < HMSG_CARRY_T) (fb : HMsgFiber) :
    hMsgX51 (encodeGoodHMsgCarry gd c fb) = gd.pos.toNat / 2 ^ 28 + htN 3 * (c + HMSG_CARRY_T * fb.1.val) := by
  let x := gd.pos.toNat / 2 ^ 28 + htN 3 * (c + HMSG_CARRY_T * fb.1.val)
  have hxlt : x < 2 ^ 51 := lt_trans (x51_val_lt gd hc fb) hmsgX51Lim_lt
  have hw0 : hMsgW0 (encodeGoodHMsgCarry gd c fb) = packW0 (gd.pos.toNat % 2 ^ 28) (x % 2 ^ 36) :=
    bv256_extract_w0 _ _ _ _
  have hw1 : hMsgW1 (encodeGoodHMsgCarry gd c fb) = packW1 gd.uIdx gd.leaves (x / 2 ^ 36) :=
    bv256_extract_w1 _ _ _ _
  have hlo : extractX51Lo36 (encodeGoodHMsgCarry gd c fb) = BitVec.ofNat 36 (x % 2 ^ 36) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbit := congrArg (fun v : BitVec 64 => v.getLsbD (28 + i)) hw0
    simp only [hMsgW0, BitVec.getLsbD_extractLsb', show 28 + i < 64 by omega, decide_true, Bool.true_and,
      Nat.zero_add] at hbit
    rw [extractX51Lo36, BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and, hbit, packW0, BitVec.getLsbD_cast, BitVec.getLsbD_append,
      show ¬ (28 + i < 28) by omega, ↓reduceIte, show 28 + i - 28 = i by omega]
  have hhi : extractX51Hi15 (encodeGoodHMsgCarry gd c fb) = BitVec.ofNat 15 (x / 2 ^ 36) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hbit := congrArg (fun v : BitVec 64 => v.getLsbD (49 + i)) hw1
    simp only [hMsgW1, BitVec.getLsbD_extractLsb', show 49 + i < 64 by omega, decide_true, Bool.true_and,
      show 64 + (49 + i) = 113 + i by omega] at hbit
    rw [extractX51Hi15, BitVec.getLsbD_extractLsb']
    simp only [hi, decide_true, Bool.true_and, hbit, packW1, getLsbD_bitVecOfFn 64 _ (49 + i) (by omega),
      show ¬ (49 + i < 4) by omega, show ¬ (49 + i < 49) by omega, ↓reduceIte, ↓reduceDIte,
      show 49 + i - 49 = i by omega, BitVec.getLsbD_ofNat]
  unfold hMsgX51
  rw [hlo, hhi, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod,
    Nat.mod_eq_of_lt (by omega : x / 2 ^ 36 < 2 ^ 15), Nat.add_comm]
  exact Nat.div_add_mod x (2 ^ 36)

theorem decodeHMsgCarry_encodeGoodHMsgCarry (gd : GoodDigest) {c : Nat} (hc : c < HMSG_CARRY_T)
    (fb : HMsgFiber) :
    decodeHMsgCarry (encodeGoodHMsgCarry gd c fb) = some (gd, c) := by
  let a := encodeGoodHMsgCarry gd c fb
  have hx := hMsgX51_encode gd hc fb
  have hxlt : hMsgX51 a < HMSG_X51_LIM := by rw [hx]; exact x51_val_lt gd hc fb
  have hw1 : hMsgW1 a = packW1 gd.uIdx gd.leaves (hMsgX51 a / 2 ^ 36) := by
    rw [hx]; exact bv256_extract_w1 _ _ _ _
  have hw2 : hMsgW2 a = packRankWord 5 BGS_Q5 BGS_N5 fb.2.1 (fun j => gd.ranks ⟨j.val, by change j.val < 9; omega⟩) :=
    bv256_extract_w2 _ _ _ _
  have hw3 : hMsgW3 a = packRankWord 4 BGS_Q4 BGS_N4 fb.2.2 (fun j => gd.ranks ⟨j.val + 5, by change j.val + 5 < 9; omega⟩) :=
    bv256_extract_w3 _ _ _ _
  have hlim5 : (hMsgW2 a).toNat < BGS_LIM5 := by
    rw [hw2, bgsLim5_eq]
    exact packRankWord_lt_lim 5 BGS_Q5 BGS_N5 bgsN5_eq (by rw [← bgsLim5_eq]; exact bgsLim5_lt) _ _
  have hlim4 : (hMsgW3 a).toNat < BGS_LIM4 := by
    rw [hw3, bgsLim4_eq]
    exact packRankWord_lt_lim 4 BGS_Q4 BGS_N4 bgsN4_eq (by rw [← bgsLim4_eq]; exact bgsLim4_lt) _ _
  have hlf_lt : gd.pos.toNat / 2 ^ 28 < htN 3 := goodDigest_leaf3_lt gd
  have hlf : hMsgX51 a % htN 3 = gd.pos.toNat / 2 ^ 28 := by
    rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlf_lt]
  have hdiv : hMsgX51 a / htN 3 = c + HMSG_CARRY_T * fb.1.val := by
    rw [hx, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlf_lt, Nat.zero_add]
  have hcarry : (hMsgX51 a / htN 3) % HMSG_CARRY_T = c := by
    rw [hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  unfold decodeHMsgCarry; dsimp only
  rw [if_pos ⟨hxlt, hlim5, hlim4⟩, hcarry]
  congr 1; refine Prod.ext ?_ rfl
  apply GoodDigest.ext'
  · dsimp only [mkGoodDigestOfAns]
    apply BitVec.eq_of_toNat_eq
    rw [extractPosLo28_encode, hlf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    · rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    · rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]; exact gd.pos.isLt
  · dsimp only [mkGoodDigestOfAns]; apply Fin.ext; unfold extractUIdx; dsimp only
    have hbv : a.extractLsb' 64 4 = BitVec.ofNat 4 gd.uIdx.val := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hbit := congrArg (fun v : BitVec 64 => v.getLsbD i) hw1
      simp only [hMsgW1, BitVec.getLsbD_extractLsb', show i < 64 by omega, decide_true, Bool.true_and] at hbit
      rw [BitVec.getLsbD_extractLsb']
      simp only [hi, decide_true, Bool.true_and, hbit, packW1, getLsbD_bitVecOfFn 64 _ i (by omega),
        ↓reduceIte, BitVec.getLsbD_ofNat]
    have hu : gd.uIdx.val < 2 ^ 4 := gd.uIdx.isLt
    rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]
  · dsimp only [mkGoodDigestOfAns]; funext s; apply Fin.ext; unfold extractLeaf; dsimp only
    have hbv : a.extractLsb' (68 + 5 * s.val) 5 = BitVec.ofNat 5 (gd.leaves s).val := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hidx : 4 + 5 * s.val + i < 49 := by have := s.isLt; unfold BGS_R at this; omega
      have hbit := congrArg (fun v : BitVec 64 => v.getLsbD (4 + 5 * s.val + i)) hw1
      simp only [hMsgW1, BitVec.getLsbD_extractLsb', show 4 + 5 * s.val + i < 64 by omega, decide_true,
        Bool.true_and, show 64 + (4 + 5 * s.val + i) = 68 + 5 * s.val + i by omega] at hbit
      rw [BitVec.getLsbD_extractLsb']
      simp only [hi, decide_true, Bool.true_and, hbit, packW1,
        getLsbD_bitVecOfFn 64 _ (4 + 5 * s.val + i) (by omega),
        show ¬ (4 + 5 * s.val + i < 4) by omega, hidx, ↓reduceIte, ↓reduceDIte,
        show (4 + 5 * s.val + i - 4) / 5 = s.val by omega,
        show (4 + 5 * s.val + i - 4) % 5 = i by omega, BitVec.getLsbD_ofNat]
    have hl : (gd.leaves s).val < 2 ^ 5 := (gd.leaves s).isLt
    rw [hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  · dsimp only [mkGoodDigestOfAns]; funext s; apply Fin.ext
    change (extractRank a s).val = (gd.ranks s).val; unfold extractRank
    by_cases hs : s.val < 5
    · simp only [hs, ↓reduceIte, hw2]
      exact packRankWord_mod_digit 5 BGS_Q5 BGS_N5 bgsN5_eq (by rw [← bgsLim5_eq]; exact bgsLim5_lt) _ _ ⟨s.val, hs⟩
    · simp only [hs, ↓reduceIte, hw3]
      have hs' : s.val - 5 < 4 := by have := s.isLt; unfold BGS_R at this; omega
      have h := packRankWord_mod_digit 4 BGS_Q4 BGS_N4 bgsN4_eq (by rw [← bgsLim4_eq]; exact bgsLim4_lt)
        fb.2.2 (fun j => gd.ranks ⟨j.val + 5, by change j.val + 5 < 9; omega⟩) ⟨s.val - 5, hs'⟩
      have hfin : (⟨s.val - 5 + 5, by change s.val - 5 + 5 < 9; omega⟩ : Fin BGS_R) = s := Fin.ext (by dsimp only; omega)
      simpa [hfin] using h

private theorem hMsgX51_lt_of_isSome {a : BitVec 256} (ha : (decodeHMsgCarry a).isSome = true) :
    hMsgX51 a < HMSG_X51_LIM ∧ (hMsgW2 a).toNat < BGS_LIM5 ∧ (hMsgW3 a).toNat < BGS_LIM4 := by
  unfold decodeHMsgCarry at ha; dsimp only at ha
  split_ifs at ha with hcond
  · exact hcond
  · simp at ha

/-- Extract the fiber `(g, q2, q3)` from an accepted `BitVec 256`. -/
def extractHMsgCarryFiber (a : BitVec 256) (ha : (decodeHMsgCarry a).isSome = true) : HMsgFiber :=
  have hc := hMsgX51_lt_of_isSome ha
  (⟨(hMsgX51 a / htN 3) / HMSG_CARRY_T, by
      have h1 : hMsgX51 a / htN 3 < HMSG_CARRY_T * T_GATE := by
        apply Nat.div_lt_of_lt_mul
        simpa [HMSG_X51_LIM, Nat.mul_assoc] using hc.1
      exact Nat.div_lt_of_lt_mul h1⟩,
   ⟨(hMsgW2 a).toNat / BGS_N5, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← bgsLim5_eq]; exact hc.2.1)⟩,
   ⟨(hMsgW3 a).toNat / BGS_N4, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← bgsLim4_eq]; exact hc.2.2)⟩)

private theorem encodeGoodHMsgCarry_of_decode {a : BitVec 256} {gd : GoodDigest} {c : Nat}
    (hdec : decodeHMsgCarry a = some (gd, c)) (ha : (decodeHMsgCarry a).isSome = true) :
    encodeGoodHMsgCarry gd c (extractHMsgCarryFiber a ha) = a := by
  have hcond := hMsgX51_lt_of_isSome ha
  unfold decodeHMsgCarry at hdec; dsimp only at hdec
  rw [if_pos hcond] at hdec
  have hp := Prod.mk.inj (Option.some.inj hdec)
  have hgdEq : gd = mkGoodDigestOfAns a := hp.1.symm
  have hcEq : c = (hMsgX51 a / htN 3) % HMSG_CARRY_T := hp.2.symm
  have hgdPos : gd.pos.toNat = (extractPosLo28 a).toNat + (hMsgX51 a % htN 3) * 2 ^ 28 := by
    rw [hgdEq]
    dsimp only [mkGoodDigestOfAns]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have hlo := (extractPosLo28 a).isLt
    have hlf : hMsgX51 a % htN 3 < htN 3 := Nat.mod_lt _ (by decide)
    have h1 : hMsgX51 a % htN 3 * 2 ^ 28 + 2 ^ 28 ≤ htN 3 * 2 ^ 28 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlf
    have h2 : htN 3 * 2 ^ 28 ≤ 2 ^ 37 := by decide
    omega
  have hgdUIdx : gd.uIdx = extractUIdx a := by rw [hgdEq]; rfl
  have hgdLeaves : gd.leaves = extractLeaf a := by rw [hgdEq]; rfl
  have hgdRanks : gd.ranks = extractRank a := by rw [hgdEq]; rfl
  have hposLo : gd.pos.toNat % 2 ^ 28 = (extractPosLo28 a).toNat := by
    rw [hgdPos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (extractPosLo28 a).isLt]
  have hposHi : gd.pos.toNat / 2 ^ 28 = hMsgX51 a % htN 3 := by
    rw [hgdPos, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (extractPosLo28 a).isLt, Nat.zero_add]
  have hxRec : gd.pos.toNat / 2 ^ 28 + htN 3 * (c + HMSG_CARRY_T * ((hMsgX51 a / htN 3) / HMSG_CARRY_T)) = hMsgX51 a := by
    rw [hposHi, hcEq, Nat.add_comm ((hMsgX51 a / htN 3) % HMSG_CARRY_T), Nat.div_add_mod, Nat.add_comm, Nat.div_add_mod]
  have hxMod : hMsgX51 a % 2 ^ 36 = (extractX51Lo36 a).toNat := by
    unfold hMsgX51
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (extractX51Lo36 a).isLt]
  have hxDiv : hMsgX51 a / 2 ^ 36 = (extractX51Hi15 a).toNat := by
    unfold hMsgX51
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (extractX51Lo36 a).isLt, Nat.zero_add]
  apply bv256_ext_words
  · rw [encodeGoodHMsgCarry, bv256_extract_w0]
    dsimp only [extractHMsgCarryFiber]
    rw [hxRec, hposLo, hxMod]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [packW0, hMsgW0, BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      hi, decide_true, Bool.true_and, Nat.zero_add]
    by_cases h28 : i < 28
    · simp only [h28, ↓reduceIte, BitVec.getLsbD_ofNat, decide_true, Bool.true_and, BitVec.testBit_toNat]
      rw [extractPosLo28, BitVec.getLsbD_extractLsb']; simp [h28]
    · simp only [h28, ↓reduceIte, BitVec.getLsbD_ofNat, show i - 28 < 36 by omega,
        decide_true, Bool.true_and, BitVec.testBit_toNat]
      rw [extractX51Lo36, BitVec.getLsbD_extractLsb']
      simp [show i - 28 < 36 by omega, show 28 + (i - 28) = i by omega]
  · rw [encodeGoodHMsgCarry, bv256_extract_w1]
    dsimp only [extractHMsgCarryFiber]
    rw [hxRec, hxDiv, hgdUIdx, hgdLeaves]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [packW1, getLsbD_bitVecOfFn 64 _ i hi]
    simp only [hMsgW1, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h4 : i < 4
    · simp only [h4, ↓reduceIte, extractUIdx]
      change (a.extractLsb' 64 4).getLsbD i = a.getLsbD (64 + i)
      rw [BitVec.getLsbD_extractLsb']; simp [h4]
    · by_cases h49 : i < 49
      · simp only [h4, h49, ↓reduceIte, ↓reduceDIte, extractLeaf]
        change (a.extractLsb' (68 + 5 * ((i - 4) / 5)) 5).getLsbD ((i - 4) % 5) = a.getLsbD (64 + i)
        rw [BitVec.getLsbD_extractLsb']
        simp [Nat.mod_lt _ (by decide : 0 < 5), show 68 + 5 * ((i - 4) / 5) + (i - 4) % 5 = 64 + i by omega]
      · simp only [h4, h49, ↓reduceIte, ↓reduceDIte, BitVec.testBit_toNat, extractX51Hi15,
          BitVec.getLsbD_extractLsb', show i - 49 < 15 by omega, decide_true, Bool.true_and,
          show 113 + (i - 49) = 64 + i by omega]
  · rw [encodeGoodHMsgCarry, bv256_extract_w2]
    apply BitVec.eq_of_toNat_eq
    rw [packRankWord_toNat 5 BGS_Q5 BGS_N5 bgsN5_eq (by rw [← bgsLim5_eq]; exact bgsLim5_lt), hgdRanks]
    dsimp only [extractHMsgCarryFiber]
    have hrec : wordNat BGS_NP 5 (fun i => if h : i < 5 then (extractRank a ⟨i, by change i < 9; omega⟩).val else 0) =
        (hMsgW2 a).toNat % BGS_N5 := by
      conv_rhs => rw [← wordNat_reconstruct BGS_NP 5 ((hMsgW2 a).toNat % BGS_N5) bgsNP_pos
        (by rw [← bgsN5_eq]; exact Nat.mod_lt _ bgsN5_pos)]
      unfold wordNat
      apply Finset.sum_congr rfl; intro i hi
      have hi' : i < 5 := Finset.mem_range.mp hi
      simp [hi', extractRank]
    rw [hrec, Nat.mul_comm, Nat.div_add_mod]
  · rw [encodeGoodHMsgCarry, bv256_extract_w3]
    apply BitVec.eq_of_toNat_eq
    rw [packRankWord_toNat 4 BGS_Q4 BGS_N4 bgsN4_eq (by rw [← bgsLim4_eq]; exact bgsLim4_lt), hgdRanks]
    dsimp only [extractHMsgCarryFiber]
    have hrec : wordNat BGS_NP 4 (fun i => if h : i < 4 then (extractRank a ⟨i + 5, by change i + 5 < 9; omega⟩).val else 0) =
        (hMsgW3 a).toNat % BGS_N4 := by
      conv_rhs => rw [← wordNat_reconstruct BGS_NP 4 ((hMsgW3 a).toNat % BGS_N4) bgsNP_pos
        (by rw [← bgsN4_eq]; exact Nat.mod_lt _ bgsN4_pos)]
      unfold wordNat
      apply Finset.sum_congr rfl; intro i hi
      have hi' : i < 4 := Finset.mem_range.mp hi
      simp [hi', extractRank, show ¬ (i + 5 < 5) by omega]
    rw [hrec, Nat.mul_comm, Nat.div_add_mod]

private theorem extractHMsgCarryFiber_encode (gd : GoodDigest) {c : Nat} (hc : c < HMSG_CARRY_T)
    (fb : HMsgFiber) (ha : (decodeHMsgCarry (encodeGoodHMsgCarry gd c fb)).isSome = true) :
    extractHMsgCarryFiber (encodeGoodHMsgCarry gd c fb) ha = fb := by
  rcases fb with ⟨gate, q2, q3⟩
  let a := encodeGoodHMsgCarry gd c (gate, q2, q3)
  have hw2 : hMsgW2 a = packRankWord 5 BGS_Q5 BGS_N5 q2 (fun j => gd.ranks ⟨j.val, by change j.val < 9; omega⟩) :=
    bv256_extract_w2 _ _ _ _
  have hw3 : hMsgW3 a = packRankWord 4 BGS_Q4 BGS_N4 q3 (fun j => gd.ranks ⟨j.val + 5, by change j.val + 5 < 9; omega⟩) :=
    bv256_extract_w3 _ _ _ _
  change extractHMsgCarryFiber a ha = (gate, q2, q3)
  unfold extractHMsgCarryFiber
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply Fin.ext; dsimp only
    have hlf_lt : gd.pos.toNat / 2 ^ 28 < htN 3 := goodDigest_leaf3_lt gd
    rw [hMsgX51_encode gd hc (gate, q2, q3), Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hlf_lt, Nat.zero_add, Nat.add_mul_div_left _ _ hmsgCarryT_pos,
      Nat.div_eq_of_lt hc, Nat.zero_add]
  · apply Fin.ext; simp only [hw2]
    exact packRankWord_div 5 BGS_Q5 BGS_N5 bgsN5_eq bgsN5_pos (by rw [← bgsLim5_eq]; exact bgsLim5_lt) q2 _
  · apply Fin.ext; simp only [hw3]
    exact packRankWord_div 4 BGS_Q4 BGS_N4 bgsN4_eq bgsN4_pos (by rw [← bgsLim4_eq]; exact bgsLim4_lt) q3 _

private theorem option_get_eq_of_eq_some {α : Type*} {o : Option α} {x : α}
    (h : o = some x) (hs : o.isSome = true) : o.get hs = x :=
  Option.some.inj ((Option.some_get hs).trans h)

private def decodeHMsgCarryToFun (a : BitVec 256) (ha : (decodeHMsgCarry a).isSome = true) :
    (GoodDigest × Fin HMSG_CARRY_T) × HMsgFiber :=
  match h : decodeHMsgCarry a with
  | some (gd, c) => ((gd, ⟨c, decodeHMsgCarry_carry_lt h⟩), extractHMsgCarryFiber a ha)
  | none => False.elim (by rw [h] at ha; exact Bool.false_ne_true ha)

private theorem decodeHMsgCarryToFun_eq (a : BitVec 256) (gd : GoodDigest) (c : Fin HMSG_CARRY_T)
    (fb : HMsgFiber) (hdec : decodeHMsgCarry a = some (gd, c.val))
    (hfb : ∀ ha, extractHMsgCarryFiber a ha = fb) (ha : (decodeHMsgCarry a).isSome = true) :
    decodeHMsgCarryToFun a ha = ((gd, c), fb) := by
  unfold decodeHMsgCarryToFun
  split
  · rename_i gd' c' h'
    rw [hdec] at h'
    rcases Prod.mk.inj (Option.some.inj h') with ⟨rfl, hc⟩
    exact Prod.ext (Prod.ext rfl (Fin.ext hc.symm)) (hfb ha)
  · rename_i h'; rw [hdec] at h'; cases h'

private theorem decodeHMsgCarryToFun_left (a : BitVec 256) (ha : (decodeHMsgCarry a).isSome = true) :
    let p := decodeHMsgCarryToFun a ha
    encodeGoodHMsgCarry p.1.1 p.1.2.val p.2 = a := by
  unfold decodeHMsgCarryToFun
  split
  · rename_i gd c h
    exact encodeGoodHMsgCarry_of_decode h ha
  · rename_i h; rw [h] at ha; exact False.elim (Bool.false_ne_true ha)

/-- Exact constructive bijection `{a // (decodeHMsgCarry a).isSome} ≃ (GoodDigest × Fin HMSG_CARRY_T) × HMsgFiber`. -/
def decodeHMsgCarryEquiv :
    {a : BitVec 256 // (decodeHMsgCarry a).isSome = true} ≃ (GoodDigest × Fin HMSG_CARRY_T) × HMsgFiber where
  toFun a := decodeHMsgCarryToFun a.1 a.2
  invFun p := ⟨encodeGoodHMsgCarry p.1.1 p.1.2.val p.2, by
    rw [decodeHMsgCarry_encodeGoodHMsgCarry p.1.1 p.1.2.isLt p.2]; rfl⟩
  left_inv a := Subtype.ext (decodeHMsgCarryToFun_left a.1 a.2)
  right_inv := fun ⟨⟨gd, c⟩, fb⟩ =>
    decodeHMsgCarryToFun_eq (encodeGoodHMsgCarry gd c.val fb) gd c fb
      (decodeHMsgCarry_encodeGoodHMsgCarry gd c.isLt fb)
      (extractHMsgCarryFiber_encode gd c.isLt fb) _

theorem decodeHMsgCarry_some_iff (a : BitVec 256) (gd : GoodDigest) (c : Nat) :
    decodeHMsgCarry a = some (gd, c) ↔
      c < HMSG_CARRY_T ∧ ∃ fb : HMsgFiber, a = encodeGoodHMsgCarry gd c fb := by
  constructor
  · intro h
    have ha : (decodeHMsgCarry a).isSome = true := by rw [h]; rfl
    exact ⟨decodeHMsgCarry_carry_lt h, extractHMsgCarryFiber a ha, (encodeGoodHMsgCarry_of_decode h ha).symm⟩
  · rintro ⟨hc, fb, rfl⟩
    exact decodeHMsgCarry_encodeGoodHMsgCarry gd hc fb

private theorem hmsgTarget_right_inv (targetFn : Nat → Nat) (gd : GoodDigest) (fb : HMsgFiber)
    (a : BitVec 256) (hdecT : decodeHMsgTarget targetFn a = some gd)
    (hfb : ∀ haC, extractHMsgCarryFiber a haC = fb)
    (haT : (decodeHMsgTarget targetFn a).isSome = true) :
    (let gd' := Option.get _ haT
     have hcarry : decodeHMsgCarry a = some (gd', targetFn (htLeaf 3 gd'.pos.toNat)) :=
       (decodeHMsgTarget_some_iff targetFn a gd').mp (Option.some_get haT).symm
     (gd', extractHMsgCarryFiber a (by rw [hcarry]; rfl))) = (gd, fb) :=
  let gd' := Option.get _ haT
  have hcarry : decodeHMsgCarry a = some (gd', targetFn (htLeaf 3 gd'.pos.toNat)) :=
    (decodeHMsgTarget_some_iff targetFn a gd').mp (Option.some_get haT).symm
  Prod.ext (option_get_eq_of_eq_some hdecT haT) (hfb (by rw [hcarry]; rfl))

/-- Exact constructive bijection for ANY fixed target-carry function `targetFn : Nat → Nat`
    (`∀ lf < 418, targetFn lf < HMSG_CARRY_T`): every `GoodDigest` has exact multiplicity `HMSG_MULT`! -/
def decodeHMsgTargetEquiv (targetFn : Nat → Nat) (ht : ∀ lf < htN 3, targetFn lf < HMSG_CARRY_T) :
    {a : BitVec 256 // (decodeHMsgTarget targetFn a).isSome = true} ≃ GoodDigest × HMsgFiber where
  toFun a :=
    let gd := Option.get _ a.2
    have hcarry : decodeHMsgCarry a.1 = some (gd, targetFn (htLeaf 3 gd.pos.toNat)) :=
      (decodeHMsgTarget_some_iff targetFn a.1 gd).mp (Option.some_get a.2).symm
    (gd, extractHMsgCarryFiber a.1 (by rw [hcarry]; rfl))
  invFun p :=
    have hlf : htLeaf 3 p.1.pos.toNat < htN 3 := by rw [htLeaf3_of_goodDigest]; exact goodDigest_leaf3_lt p.1
    ⟨encodeGoodHMsgCarry p.1 (targetFn (htLeaf 3 p.1.pos.toNat)) p.2, by
      rw [show decodeHMsgTarget targetFn (encodeGoodHMsgCarry p.1 (targetFn (htLeaf 3 p.1.pos.toNat)) p.2) =
        some p.1 from (decodeHMsgTarget_some_iff _ _ _).mpr
          (decodeHMsgCarry_encodeGoodHMsgCarry p.1 (ht _ hlf) p.2)]
      rfl⟩
  left_inv a :=
    let gd := Option.get _ a.2
    have hcarry : decodeHMsgCarry a.1 = some (gd, targetFn (htLeaf 3 gd.pos.toNat)) :=
      (decodeHMsgTarget_some_iff targetFn a.1 gd).mp (Option.some_get a.2).symm
    Subtype.ext (encodeGoodHMsgCarry_of_decode hcarry (by rw [hcarry]; rfl))
  right_inv := fun ⟨gd, fb⟩ =>
    let hlf : htLeaf 3 gd.pos.toNat < htN 3 := by rw [htLeaf3_of_goodDigest]; exact goodDigest_leaf3_lt gd
    hmsgTarget_right_inv targetFn gd fb (encodeGoodHMsgCarry gd (targetFn (htLeaf 3 gd.pos.toNat)) fb)
      ((decodeHMsgTarget_some_iff _ _ _).mpr (decodeHMsgCarry_encodeGoodHMsgCarry gd (ht _ hlf) fb))
      (extractHMsgCarryFiber_encode gd (ht _ hlf) fb) _

theorem card_decodeHMsgTarget_some_eq_fiber (targetFn : Nat → Nat)
    (ht : ∀ lf < htN 3, targetFn lf < HMSG_CARRY_T) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHMsgTarget targetFn a).isSome)).card =
      HT_INST * 2 ^ 49 * BGS_NP ^ 9 * HMSG_FIBER := by
  rw [← Fintype.card_subtype]
  let i1 : Fintype GoodDigest := inferInstance
  let i2 : Fintype HMsgFiber := inferInstance
  let instP : Fintype (GoodDigest × HMsgFiber) := @instFintypeProd _ _ i1 i2
  have hprod : @Fintype.card (GoodDigest × HMsgFiber) instP =
      @Fintype.card GoodDigest i1 * @Fintype.card HMsgFiber i2 :=
    @Fintype.card_prod _ _ i1 i2
  rw [@Fintype.card_congr _ _ _ instP (decodeHMsgTargetEquiv targetFn ht), hprod, card_goodDigest, card_hMsgFiber]

theorem card_decodeHMsgTarget_some_eq_mult (targetFn : Nat → Nat)
    (ht : ∀ lf < htN 3, targetFn lf < HMSG_CARRY_T) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHMsgTarget targetFn a).isSome)).card =
      HT_INST * 2 ^ 49 * BGS_NP ^ 9 * HMSG_MULT :=
  card_decodeHMsgTarget_some_eq_fiber targetFn ht

private theorem hmsg_card_arith :
    HT_INST * 2 ^ 49 * BGS_NP ^ 9 * HMSG_FIBER = T_GATE * HT_INST * 2 ^ 49 * BGS_Q5 * BGS_Q4 * BGS_NP ^ 9 := by
  unfold HMSG_FIBER; ring

theorem card_decodeHMsgTarget_some (targetFn : Nat → Nat)
    (ht : ∀ lf < htN 3, targetFn lf < HMSG_CARRY_T) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHMsgTarget targetFn a).isSome)).card =
      T_GATE * HT_INST * 2 ^ 49 * BGS_Q5 * BGS_Q4 * BGS_NP ^ 9 :=
  (card_decodeHMsgTarget_some_eq_fiber targetFn ht).trans hmsg_card_arith

theorem card_decodeHMsgTarget_fiber (targetFn : Nat → Nat)
    (ht : ∀ lf < htN 3, targetFn lf < HMSG_CARRY_T) (gd : GoodDigest) :
    (Finset.univ.filter (fun a : BitVec 256 => decodeHMsgTarget targetFn a = some gd)).card = HMSG_FIBER := by
  rw [← Fintype.card_subtype]
  have hlf : htLeaf 3 gd.pos.toNat < htN 3 := by rw [htLeaf3_of_goodDigest]; exact goodDigest_leaf3_lt gd
  let c := targetFn (htLeaf 3 gd.pos.toNat)
  have hc : c < HMSG_CARRY_T := ht _ hlf
  let e : {a : BitVec 256 // decodeHMsgTarget targetFn a = some gd} ≃ HMsgFiber := {
    toFun := fun ⟨a, ha⟩ =>
      extractHMsgCarryFiber a (by rw [(decodeHMsgTarget_some_iff _ _ _).mp ha]; rfl)
    invFun := fun fb => ⟨encodeGoodHMsgCarry gd c fb,
      (decodeHMsgTarget_some_iff _ _ _).mpr (decodeHMsgCarry_encodeGoodHMsgCarry gd hc fb)⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      exact encodeGoodHMsgCarry_of_decode ((decodeHMsgTarget_some_iff _ _ _).mp ha) _
    right_inv := fun fb => extractHMsgCarryFiber_encode gd hc fb _
  }
  rw [Fintype.card_congr e, card_hMsgFiber]

theorem sum_decodeHMsgTarget_eq {α : Type*} [AddCommMonoid α]
    (targetFn : Nat → Nat) (ht : ∀ lf < htN 3, targetFn lf < HMSG_CARRY_T) (g : GoodDigest → α)
    [instBV : Fintype (BitVec 256)] [instGD : Fintype GoodDigest] :
    @Finset.sum (BitVec 256) α _ (@Finset.univ (BitVec 256) instBV)
      (fun a => match decodeHMsgTarget targetFn a with | some gd => g gd | none => 0) =
    HMSG_FIBER • @Finset.sum GoodDigest α _ (@Finset.univ GoodDigest instGD) g := by
  let s : Finset (BitVec 256) := (@Finset.univ (BitVec 256) instBV).filter (fun a => (decodeHMsgTarget targetFn a).isSome)
  have hfilter :
      @Finset.sum (BitVec 256) α _ (@Finset.univ (BitVec 256) instBV)
        (fun a => match decodeHMsgTarget targetFn a with | some gd => g gd | none => 0) =
      ∑ a ∈ s, match decodeHMsgTarget targetFn a with | some gd => g gd | none => 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _
    cases h : decodeHMsgTarget targetFn a <;> simp
  rw [hfilter, ← Finset.sum_attach s]
  let iF : Fintype HMsgFiber := inferInstance
  let instP : Fintype (GoodDigest × HMsgFiber) := @instFintypeProd _ _ instGD iF
  let eqv := decodeHMsgTargetEquiv targetFn ht
  have hbij :
      ∑ a ∈ s.attach, (match decodeHMsgTarget targetFn a.1 with | some gd => g gd | none => 0) =
      @Finset.sum (GoodDigest × HMsgFiber) α _ (@Finset.univ (GoodDigest × HMsgFiber) instP) (fun p => g p.1) := by
    refine Finset.sum_bij
      (fun (a : {x // x ∈ s}) _ => eqv ⟨a.1, (Finset.mem_filter.mp a.2).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a1 _ a2 _ h => by
        have hsub := eqv.injective h
        exact Subtype.ext (congrArg (fun z : {x : BitVec 256 // (decodeHMsgTarget targetFn x).isSome = true} => z.1) hsub))
      (fun p _ => by
        let q := eqv.symm p
        have hmem : q.1 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.2⟩
        exact ⟨⟨q.1, hmem⟩, Finset.mem_attach _ _, by simp [q]⟩)
      (fun a _ => by
        have ha : (decodeHMsgTarget targetFn a.1).isSome = true := (Finset.mem_filter.mp a.2).2
        dsimp only [eqv, decodeHMsgTargetEquiv]
        change (match decodeHMsgTarget targetFn a.1 with | some gd => g gd | none => 0) = g (Option.get _ ha)
        revert ha
        cases decodeHMsgTarget targetFn a.1 with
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

/-! ### 3. Variable-Capacity BGS-CC Suffix DP & Lexicographic Unranking (`N = 6804`) -/

abbrev BgsDigits := Fin 6 → Fin 10

def bgsSum (v : BgsDigits) : Nat := ∑ j : Fin 6, (v j).val

def bgsValid (v : BgsDigits) : Prop :=
  (∀ j : Fin 6, (v j).val ≤ bgsCap j.val) ∧ bgsSum v = BGS_E

instance : DecidablePred bgsValid := fun v => by
  unfold bgsValid; infer_instance

theorem bgsCap_le_nine (j : Nat) : bgsCap j ≤ 9 := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 => decide
  | _ + 6 => simp [bgsCap]

/-- Suffix DP: `bgsDp m s` = number of length-`m` suffix vectors `(e_{6-m}, …, e_5)`
    with `0 ≤ e_j ≤ bgsCap j` summing to `s`. -/
def bgsDp : Nat → Nat → Nat
  | 0, s => if s = 0 then 1 else 0
  | m + 1, s => convSpec (bgsCap (5 - m) + 1) (bgsDp m) s

def bgsDpFast : Nat → List Nat
  | 0 => 1 :: List.replicate BGS_E 0
  | m + 1 => convWin (bgsCap (5 - m) + 1) BGS_E (bgsDpFast m)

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
    exact convWin_spec (bgsCap (5 - m) + 1) BGS_E (Nat.succ_pos _) _ (bgsDp m) ih.2 h0

theorem bgsDp_eq_fast (m s : Nat) (hs : s ≤ BGS_E) :
    bgsDp m s = (bgsDpFast m).getD s 0 :=
  ((bgsDpFast_spec m).2 s hs).symm

theorem bgsDp_6_E : bgsDp 6 BGS_E = BGS_N := by
  rw [bgsDp_eq_fast 6 BGS_E le_rfl]; rfl

/-- Exact cardinality of suffix vectors of length `m ≤ 6` with capacities `bgsCap (6 - m + i)`. -/
theorem card_bgsSuffix_eq : ∀ (m : Nat), m ≤ 6 → ∀ (s : Nat),
    (Finset.univ.filter (fun v : Fin m → Fin 10 =>
      (∀ i : Fin m, (v i).val ≤ bgsCap (6 - m + i.val)) ∧ ∑ i : Fin m, (v i).val = s)).card =
      bgsDp m s := by
  intro m
  induction m with
  | zero =>
    intro _ s; cases s <;> simp [bgsDp]
  | succ m ih =>
    intro hm s
    simp only [bgsDp, convSpec]
    let firstVal : (Fin (m + 1) → Fin 10) → Nat := fun v => (v 0).val
    have hmaps : ∀ v ∈ Finset.univ.filter (fun v : Fin (m + 1) → Fin 10 =>
        (∀ i : Fin (m + 1), (v i).val ≤ bgsCap (6 - (m + 1) + i.val)) ∧ ∑ i, (v i).val = s),
        firstVal v ∈ Finset.range (bgsCap (5 - m) + 1) := by
      intro v hv
      have h0 := (Finset.mem_filter.mp hv).2.1 0
      simp only [Fin.val_zero, Nat.add_zero, show 6 - (m + 1) = 5 - m by omega] at h0
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le h0)
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    apply Finset.sum_congr rfl
    intro d hd
    have hdw : d ≤ bgsCap (5 - m) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    have hd6 : d < 10 := lt_of_le_of_lt (le_trans hdw (bgsCap_le_nine _)) (by decide)
    by_cases hds : d ≤ s
    · simp only [hds, ↓reduceIte, ← ih (by omega) (s - d)]
      apply Finset.card_bij (fun (v : Fin (m + 1) → Fin 10) _ => fun i : Fin m => v i.succ)
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [Fin.sum_univ_succ] at hv
        refine ⟨fun i => ?_, ?_⟩
        · have hi := hv.1.1 i.succ
          rwa [show 6 - (m + 1) + i.succ.val = 6 - m + i.val by simp; omega] at hi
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
          · simp [show 6 - (m + 1) = 5 - m by omega, hdw]
          · have hj := hu.1 j
            rwa [show 6 - (m + 1) + j.succ.val = 6 - m + j.val by simp; omega]
        · funext j; simp
    · simp only [hds, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv hfirst
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rw [Fin.sum_univ_succ] at hv
      change (v 0).val = d at hfirst
      omega

theorem card_bgsValid : (Finset.univ.filter bgsValid).card = BGS_N := by
  have h := card_bgsSuffix_eq 6 le_rfl BGS_E
  simp only [Nat.sub_self, Nat.zero_add] at h
  rw [← bgsDp_6_E, ← h]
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
    let cap := bgsCap (5 - (m + 1))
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

private theorem bgsUnrankRec_spec : ∀ (m : Nat), m ≤ 6 → ∀ (rem r : Nat),
    r < bgsDp m rem →
    (∀ i : Fin m, bgsUnrankRec m rem r i ≤ bgsCap (6 - m + i.val)) ∧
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
      have hdp : bgsDp 1 rem = if rem ≤ bgsCap 5 then 1 else 0 := by
        simp only [bgsDp, convSpec, Nat.sub_zero]
        by_cases h : rem ≤ bgsCap 5
        · rw [Finset.sum_eq_single rem]
          · simp [h]
          · intro b hb hne; by_cases hle : b ≤ rem
            · simp [hle, show rem - b ≠ 0 by omega]
            · simp [hle]
          · intro hmem; exfalso; exact hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
        · simp only [h, ↓reduceIte]
          apply Finset.sum_eq_zero; intro b hb
          have hbw : b ≤ bgsCap 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
          simp [show b ≤ rem by omega, show rem - b ≠ 0 by omega]
      rw [hdp] at hr
      have hle : rem ≤ bgsCap 5 := by by_contra hc; simp [hc] at hr
      simp only [hle, ↓reduceIte] at hr
      have hr0 : r = 0 := by omega
      exact ⟨fun i => by simp [bgsUnrankRec, Fin.eq_zero i, hle], by simp [bgsUnrankRec], by simp [bgsRankRec, hr0]⟩
    | succ m' =>
      intro hm rem r hr
      have hst := bgsUnrankStep_spec (m' + 1) rem (bgsCap (5 - (m' + 1))) (bgsCap (5 - (m' + 1)) + 1) 0 r
        (by omega) (by simpa [bgsDp, convSpec] using hr)
      set p := bgsUnrankStep (m' + 1) rem r 0 (bgsCap (5 - (m' + 1)) + 1)
      obtain ⟨_, hp1c, hp1rem, hp2, hreq⟩ := hst
      obtain ⟨ih_le, ih_sum, ih_rank⟩ := ih (by omega) (rem - p.1) p.2 hp2
      have h0 : bgsUnrankRec (m' + 2) rem r 0 = p.1 := by simp [bgsUnrankRec, p]
      have hsucc : ∀ j : Fin (m' + 1), bgsUnrankRec (m' + 2) rem r j.succ =
          bgsUnrankRec (m' + 1) (rem - p.1) p.2 j := by
        intro j; simp [bgsUnrankRec, p]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [h0, show 6 - (m' + 2) + (0 : Fin (m' + 2)).val = 5 - (m' + 1) by simp]
          exact hp1c
        · rw [hsucc j, show 6 - (m' + 2) + j.succ.val = 6 - (m' + 1) + j.val by simp; omega]
          exact ih_le j
      · rw [Fin.sum_univ_succ, h0]
        simp_rw [hsucc]
        rw [ih_sum]; omega
      · simp only [bgsRankRec, h0]
        simp_rw [hsucc]
        rw [ih_rank]
        simp only [Nat.sub_zero, Nat.zero_add] at hreq
        omega

/-- Lexicographic unranking `Fin 6804 → BgsDigits`. -/
def bgsUnrank (r : Fin BGS_N) : BgsDigits :=
  fun j =>
    ⟨bgsUnrankRec 6 BGS_E r.val j,
     lt_of_le_of_lt
       (le_trans ((bgsUnrankRec_spec 6 le_rfl BGS_E r.val (by rw [bgsDp_6_E]; exact r.isLt)).1 j)
         (by simpa using bgsCap_le_nine j.val))
       (by decide)⟩

theorem bgsUnrank_cap (r : Fin BGS_N) (j : Fin 6) : (bgsUnrank r j).val ≤ bgsCap j.val := by
  simpa [bgsUnrank] using
    (bgsUnrankRec_spec 6 le_rfl BGS_E r.val (by rw [bgsDp_6_E]; exact r.isLt)).1 j

theorem bgsUnrank_sum (r : Fin BGS_N) : (∑ j : Fin 6, (bgsUnrank r j).val) = BGS_E :=
  (bgsUnrankRec_spec 6 le_rfl BGS_E r.val (by rw [bgsDp_6_E]; exact r.isLt)).2.1

theorem bgsUnrank_bgsSum (r : Fin BGS_N) : bgsSum (bgsUnrank r) = BGS_E :=
  bgsUnrank_sum r

theorem bgsUnrank_valid (r : Fin BGS_N) : bgsValid (bgsUnrank r) :=
  ⟨bgsUnrank_cap r, bgsUnrank_sum r⟩

theorem bgsUnrank_inj : Function.Injective bgsUnrank := by
  intro r1 r2 h
  apply Fin.ext
  have h1 := (bgsUnrankRec_spec 6 le_rfl BGS_E r1.val (by rw [bgsDp_6_E]; exact r1.isLt)).2.2
  have h2 := (bgsUnrankRec_spec 6 le_rfl BGS_E r2.val (by rw [bgsDp_6_E]; exact r2.isLt)).2.2
  have hfun : bgsUnrankRec 6 BGS_E r1.val = bgsUnrankRec 6 BGS_E r2.val := by
    funext j; exact congrArg Fin.val (congrFun h j)
  rw [← h1, ← h2, hfun]

/-- Bijection between `Fin 6804` and valid BGS-CC codewords `{v : BgsDigits // bgsValid v}`. -/
noncomputable def bgsUnrankEquiv : Fin BGS_N ≃ {v : BgsDigits // bgsValid v} :=
  Equiv.ofBijective
    (fun r => ⟨bgsUnrank r, bgsUnrank_valid r⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => bgsUnrank_inj (congrArg Subtype.val h),
       by rw [Fintype.card_fin, Fintype.card_subtype, card_bgsValid]⟩)

/-- `bgsRankRec` inverts `bgsUnrank` (lexicographic rank of the unranked digits). -/
private theorem bgsUnrank_val_fun (r : Fin BGS_N) :
    (fun j : Fin 6 => (bgsUnrank r j).val) = bgsUnrankRec 6 BGS_E r.val := by
  funext j; rfl

theorem bgsRankRec_bgsUnrank (r : Fin BGS_N) :
    bgsRankRec 6 BGS_E (fun j => (bgsUnrank r j).val) = r.val := by
  rw [bgsUnrank_val_fun]
  exact (bgsUnrankRec_spec 6 le_rfl BGS_E r.val (by rw [bgsDp_6_E]; exact r.isLt)).2.2

/-- A valid digit vector of lexicographic rank `r` is `bgsUnrank r`. -/
theorem bgsUnrank_of_rank (u : BgsDigits) (hu : bgsValid u) (r : Fin BGS_N)
    (h : bgsRankRec 6 BGS_E (fun j => (u j).val) = r.val) : bgsUnrank r = u := by
  obtain ⟨r', hr'⟩ : ∃ r', bgsUnrank r' = u :=
    ⟨bgsUnrankEquiv.symm ⟨u, hu⟩, congrArg Subtype.val (bgsUnrankEquiv.apply_symm_apply ⟨u, hu⟩)⟩
  have h1 := bgsRankRec_bgsUnrank r'
  rw [hr', h] at h1
  have : r' = r := Fin.ext h1.symm
  rw [← this, hr']

/-! ### 4. `D180` unranking `d180Unrank : Fin 2300 → BgsDigits` -/

/-- Unranked forest codeword: the `k`-th kept codeword in lexicographic order. -/
def d180Unrank (k : Fin BGS_NP) : BgsDigits := bgsUnrank (d180SelFin k)

theorem d180Unrank_valid (k : Fin BGS_NP) : bgsValid (d180Unrank k) := bgsUnrank_valid _

theorem d180Unrank_cap (k : Fin BGS_NP) (j : Fin 6) : (d180Unrank k j).val ≤ bgsCap j.val :=
  bgsUnrank_cap _ j

theorem d180Unrank_inj : Function.Injective d180Unrank := fun _ _ h => d180SelFin_inj (bgsUnrank_inj h)

/-- Every kept codeword is reached by exactly one index. -/
theorem d180Unrank_surj_kept (r : Fin BGS_N) (hr : pcwKeep r.val = true) :
    ∃ k, d180Unrank k = bgsUnrank r := by
  obtain ⟨k, hk⟩ := d180SelFin_surj_kept r hr
  exact ⟨k, by rw [d180Unrank, hk]⟩

end ShrincsGolfCandidate.Bgs4.Codebook
