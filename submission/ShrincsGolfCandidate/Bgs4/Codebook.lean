import ShrincsGolfCandidate.Bgs4.Params
import ShrincsGolfCandidate.Bgs4.PcwMask
import ShrincsGolfCandidate.Bgs4.D180Sel
import ShrincsGolfCandidate.Bgs4.Security.WaveD.HitMult
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# `S = 2,899 B` Codebooks (EXT-6 port of the Wave D 2,925 B `Codebook.lean`)

1. Shared 1D sliding-window convolution `convWin` and bounded-radix cardinality `card_fin_sum_eq` (unchanged).
2. Two-word WOTS+C, hit `489 / 2^136` (`w1' : BitVec 72`), `≤ 1` step-1 digit, exact accepted counts
   (`decide +kernel` on the proven DP): layers 0, 1 `(20, 65, 524)`:
   `N_HTX_0 = 3322680921384263066808867597085975`; layers 2, 3 `(22, 43, 402)`:
   `N_HTX_2 = N_HTX_3 = 3361878186677697584292042842708536`; `card_decodeHWots_some = 489 · N_HTX · 2^120`.
3. 4×64-bit `H_msg` digest (`u = 3`): `W0 = gate_lo27 | pos37`, `W1 = leaves 8×6 | uIdx 3 | gate_hi13`,
   40-bit gate `< T_GATE = 15,441,834`, `pos < 416·2^28`, `W2, W3 < 22483·5352^4` unpack `4 + 4` UNRANKED
   indices `Fin 5352`. Exact bijection `decodeHMsgEquiv : {a // (decodeHMsg a).isSome} ≃ GoodDigest × HMsgFiber`.
4. `D180` keep bitmap + select table (`d180SelFin : Fin 5352 → Fin 27567`, strictly monotone onto the kept set,
   `= D180Sel.d180Sel`, the machine `lhu` table) and `d180Unrank = bgsUnrank ∘ d180SelFin`.
5. Variable-capacity BGS-CC suffix DP `bgsDp` (`c = [3,4,5,6,7,7,8], E = 16, N = 27567`) and bijective
   lexicographic unranking `bgsUnrank : Fin 27567 → BgsDigits` (`bgsUnrankEquiv`).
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

/-! ### 1. Unranked WOTS+C B1 Digest Carry (`C = 1`, `496 / 2^136`, Meet-in-the-Middle `10+10` / `11+11`) -/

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
def N_HTX_0 : Nat := 3540613495127784913712703755507705
def N_HTX_2 : Nat := 3418442899356925308610134861219004
def N_HTX_3 : Nat := 3418442899356925308610134861219004

def N_HTX (l : Nat) : Nat :=
  if l = 0 then N_HTX_0 else if l = 1 then N_HTX_0 else if l = 2 then N_HTX_2 else N_HTX_3

private theorem dpRows_eval_0 :
    (dpRows 65 63 528 20).1.getD 528 0 + (dpRows 65 63 528 20).2.getD 528 0 = N_HTX_0 := by
  decide +kernel

private theorem dpRows_eval_2 :
    (dpRows 43 41 403 22).1.getD 403 0 + (dpRows 43 41 403 22).2.getD 403 0 = N_HTX_2 := by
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


private theorem dpCnt_num_0 : dpCnt 65 63 20 0 528 + dpCnt 65 63 20 1 528 = N_HTX_0 := by
  have h := (dpRows_spec 65 63 528 (by decide) (by decide) 20).2.2 528 le_rfl
  rw [← h.1, ← h.2]; exact dpRows_eval_0

private theorem dpCnt_num_2 : dpCnt 43 41 22 0 403 + dpCnt 43 41 22 1 403 = N_HTX_2 := by
  have h := (dpRows_spec 43 41 403 (by decide) (by decide) 22).2.2 403 le_rfl
  rw [← h.1, ← h.2]; exact dpRows_eval_2

private theorem dpCnt_num_3 : dpCnt 43 41 22 0 403 + dpCnt 43 41 22 1 403 = N_HTX_3 := dpCnt_num_2

/-- Exact accepted-codeword counts `N_HTX l` (kernel-checked DP, `≤ 1` step-1 digit). -/
theorem card_validWotsX (l : Nat) : (Finset.univ.filter (wotsValidX l)).card = N_HTX l := by
  rw [card_validWotsX_gen]
  match l with
  | 0 =>
    rw [show htW 0 = 65 from rfl, show htL 0 = 20 from rfl, show htV 0 = 528 from rfl,
      show (65 : Nat) - 2 = 63 from rfl, show N_HTX 0 = N_HTX_0 from rfl]
    exact dpCnt_num_0
  | 1 =>
    rw [show htW 1 = 65 from rfl, show htL 1 = 20 from rfl, show htV 1 = 528 from rfl,
      show (65 : Nat) - 2 = 63 from rfl, show N_HTX 1 = N_HTX_0 from rfl]
    exact dpCnt_num_0
  | 2 =>
    rw [show htW 2 = 43 from rfl, show htL 2 = 22 from rfl, show htV 2 = 403 from rfl,
      show (43 : Nat) - 2 = 41 from rfl, show N_HTX 2 = N_HTX_2 from rfl]
    exact dpCnt_num_2
  | k + 3 =>
    have hN : N_HTX (k + 3) = N_HTX_3 := by simp [N_HTX]
    rw [show htW (k + 3) = 43 from rfl, show htL (k + 3) = 22 from rfl, show htV (k + 3) = 403 from rfl,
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

/-- Unranked WOTS+C B1 digest-carry decoder (`C = 1`):
    accept iff `X136 < WOTS_HIT_K * htCarryT l * N_HTX l`, returning `(unrankWots l (X136 % N_HTX l), (X136 / N_HTX l) % htCarryT l)`. -/
def decodeHWotsCarry (l : Nat) (ans : BitVec 256) : Option (WotsDigits × Nat) :=
  let x := hWotsX136 ans
  if x < WOTS_HIT_K * htCarryT l * N_HTX l then
    some (unrankWots l (x % N_HTX l), (x / N_HTX l) % htCarryT l)
  else none

/-- Target-carry `H_wots` decoder (accepts iff `decodeHWotsCarry` yields `(v, targetCarry)`). -/
def decodeHWotsTarget (l targetCarry : Nat) (ans : BitVec 256) : Option WotsDigits :=
  match decodeHWotsCarry l ans with
  | some (v, c) => if c = targetCarry then some v else none
  | none => none

theorem decodeHWotsCarry_some_iff (l : Nat) (ans : BitVec 256) (v : WotsDigits) (c : Nat) :
    decodeHWotsCarry l ans = some (v, c) ↔
      wotsValidX l v ∧ c < htCarryT l ∧
      hWotsX136 ans < WOTS_HIT_K * htCarryT l * N_HTX l ∧
      hWotsX136 ans % N_HTX l = rankWots l v ∧
      (hWotsX136 ans / N_HTX l) % htCarryT l = c := by
  unfold decodeHWotsCarry; dsimp only
  constructor
  · intro h
    split_ifs at h with hlt
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hrm : hWotsX136 ans % N_HTX l < N_HTX l := Nat.mod_lt _ (nHtx_pos l)
      exact ⟨unrankWots_validX hrm, Nat.mod_lt _ (htCarryT_pos l), hlt,
        (rankWots_unrankWots hrm).symm, rfl⟩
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
    decodeHWotsCarry l (hwBuild136 hi (r + (c + htCarryT l * j) * N_HTX l)) =
      some (unrankWots l r, c) := by
  have hN := nHtx_pos l
  have hT := htCarryT_pos l
  have hq_lt : c + htCarryT l * j < WOTS_HIT_K * htCarryT l := by
    have : htCarryT l * j + htCarryT l ≤ htCarryT l * WOTS_HIT_K := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    rw [Nat.mul_comm WOTS_HIT_K]; omega
  have hlt : r + (c + htCarryT l * j) * N_HTX l < WOTS_HIT_K * htCarryT l * N_HTX l := by
    have : (c + htCarryT l * j) * N_HTX l + N_HTX l ≤ (WOTS_HIT_K * htCarryT l) * N_HTX l := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq_lt
    omega
  have hlt136 : r + (c + htCarryT l * j) * N_HTX l < 2 ^ 136 :=
    lt_trans hlt (lt_trans (wots_x136_cap l) (by decide))
  unfold decodeHWotsCarry
  rw [hWotsX136_hwBuild136, Nat.mod_eq_of_lt hlt136, if_pos hlt,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr,
    Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hr, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

theorem decodeHWotsTarget_hwBuild136 (l : Nat) (hi : BitVec 120) {r c j : Nat}
    (hr : r < N_HTX l) (hc : c < htCarryT l) (hj : j < WOTS_HIT_K) :
    decodeHWotsTarget l c (hwBuild136 hi (r + (c + htCarryT l * j) * N_HTX l)) =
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
  have hT := htCarryT_pos l
  have hspec : ∀ a (ha : (decodeHWotsTarget l c a).isSome = true),
      hWotsX136 a < WOTS_HIT_K * htCarryT l * N_HTX l ∧ (hWotsX136 a / N_HTX l) % htCarryT l = c := by
    intro a ha
    have h1 := ((decodeHWotsCarry_some_iff l a _ c).mp
      ((decodeHWotsTarget_some_iff l c a _).mp (Option.some_get ha).symm))
    exact ⟨h1.2.2.1, h1.2.2.2.2⟩
  let e : {a : BitVec 256 // (decodeHWotsTarget l c a).isSome = true} ≃
      Fin (N_HTX l) × Fin WOTS_HIT_K × BitVec 120 := {
    toFun := fun ⟨a, ha⟩ =>
      (⟨hWotsX136 a % N_HTX l, Nat.mod_lt _ hN⟩,
       ⟨(hWotsX136 a / N_HTX l) / htCarryT l, by
         have hlt := (hspec a ha).1
         rw [Nat.div_lt_iff_lt_mul hT, Nat.div_lt_iff_lt_mul hN]
         simpa [Nat.mul_assoc] using hlt⟩,
       a.extractLsb' 136 120)
    invFun := fun ⟨r, j, hi⟩ =>
      ⟨hwBuild136 hi (r.val + (c + htCarryT l * j.val) * N_HTX l), by
        rw [decodeHWotsTarget_hwBuild136 l hi r.isLt hc j.isLt]; rfl⟩
    left_inv := fun ⟨a, ha⟩ => by
      apply Subtype.ext; dsimp only
      have hcy := (hspec a ha).2
      have hrec : hWotsX136 a % N_HTX l +
          (c + htCarryT l * ((hWotsX136 a / N_HTX l) / htCarryT l)) * N_HTX l = hWotsX136 a := by
        rw [← hcy, Nat.add_comm ((hWotsX136 a / N_HTX l) % htCarryT l),
          Nat.div_add_mod (hWotsX136 a / N_HTX l) (htCarryT l),
          Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
      rw [hrec, hwBuild136_eta]
    right_inv := fun ⟨r, j, hi⟩ => by
      have hq_lt : c + htCarryT l * j.val < WOTS_HIT_K * htCarryT l := by
        have : htCarryT l * j.val + htCarryT l ≤ htCarryT l * WOTS_HIT_K := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ j.isLt
        rw [Nat.mul_comm WOTS_HIT_K]; omega
      have hlt : r.val + (c + htCarryT l * j.val) * N_HTX l < WOTS_HIT_K * htCarryT l * N_HTX l := by
        have : (c + htCarryT l * j.val) * N_HTX l + N_HTX l ≤ (WOTS_HIT_K * htCarryT l) * N_HTX l := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq_lt
        omega
      have hlt136 : r.val + (c + htCarryT l * j.val) * N_HTX l < 2 ^ 136 :=
        lt_trans hlt (lt_trans (wots_x136_cap l) (by decide))
      dsimp only
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · apply Fin.ext; dsimp only
        rw [hWotsX136_hwBuild136, Nat.mod_eq_of_lt hlt136,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
      · apply Fin.ext; dsimp only
        rw [hWotsX136_hwBuild136, Nat.mod_eq_of_lt hlt136,
          Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt r.isLt, Nat.zero_add,
          Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt hc, Nat.zero_add]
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
      (hWotsX136 a / N_HTX l) % htCarryT l ∈ Finset.range (htCarryT l) :=
    fun _ _ => Finset.mem_range.mpr (Nat.mod_lt _ (htCarryT_pos l))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ c ∈ Finset.range (htCarryT l),
      (Finset.filter (fun a => (hWotsX136 a / N_HTX l) % htCarryT l = c)
        (Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsCarry l a).isSome))).card =
      WOTS_HIT_K * N_HTX l * 2 ^ 120 := by
    intro c hc
    have hclt : c < htCarryT l := Finset.mem_range.mp hc
    rw [← card_decodeHWotsTarget_some l c hclt]
    apply congrArg Finset.card; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨⟨v, c'⟩, hvc⟩, hmod⟩
      have hc' : c' = c := (((decodeHWotsCarry_some_iff l a v c').mp hvc).2.2.2.2).symm.trans hmod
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
    let t := htCarryT l
    x % n + (((x / n) % t + d) % t + t * ((x / n) / t)) * n
  else x

theorem carryShiftX_lt_cap {l d x : Nat} (hx : x < WOTS_HIT_K * htCarryT l * N_HTX l) :
    carryShiftX l d x < WOTS_HIT_K * htCarryT l * N_HTX l := by
  unfold carryShiftX; rw [if_pos hx]; dsimp only
  have hN := nHtx_pos l; have hT := htCarryT_pos l
  have hrm : x % N_HTX l < N_HTX l := Nat.mod_lt _ hN
  have hcy : ((x / N_HTX l) % htCarryT l + d) % htCarryT l < htCarryT l := Nat.mod_lt _ hT
  have hj : (x / N_HTX l) / htCarryT l < WOTS_HIT_K := by
    rw [Nat.div_lt_iff_lt_mul hT, Nat.div_lt_iff_lt_mul hN]; simpa [Nat.mul_assoc] using hx
  have hq : ((x / N_HTX l) % htCarryT l + d) % htCarryT l + htCarryT l * ((x / N_HTX l) / htCarryT l) <
      WOTS_HIT_K * htCarryT l := by
    have : htCarryT l * ((x / N_HTX l) / htCarryT l) + htCarryT l ≤ htCarryT l * WOTS_HIT_K := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    rw [Nat.mul_comm WOTS_HIT_K]; omega
  have : (((x / N_HTX l) % htCarryT l + d) % htCarryT l + htCarryT l * ((x / N_HTX l) / htCarryT l)) * N_HTX l +
      N_HTX l ≤ (WOTS_HIT_K * htCarryT l) * N_HTX l := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hq
  omega

theorem carryShiftX_lt136 {l d x : Nat} (hx : x < 2 ^ 136) : carryShiftX l d x < 2 ^ 136 := by
  by_cases hc : x < WOTS_HIT_K * htCarryT l * N_HTX l
  · exact lt_trans (carryShiftX_lt_cap hc) (lt_trans (wots_x136_cap l) (by decide))
  · unfold carryShiftX; rw [if_neg hc]; exact hx

theorem carryShiftX_inv (l d x : Nat) :
    carryShiftX l (htCarryT l - d % htCarryT l) (carryShiftX l d x) = x := by
  have hN := nHtx_pos l; have hT := htCarryT_pos l
  by_cases hc : x < WOTS_HIT_K * htCarryT l * N_HTX l
  · have hc' : carryShiftX l d x < WOTS_HIT_K * htCarryT l * N_HTX l := carryShiftX_lt_cap hc
    unfold carryShiftX at hc' ⊢
    rw [if_pos hc] at hc' ⊢
    rw [if_pos hc']
    dsimp only
    set r := x % N_HTX l
    set q := x / N_HTX l
    set cy := (q % htCarryT l + d) % htCarryT l
    have hrm : r < N_HTX l := Nat.mod_lt _ hN
    have hcy : cy < htCarryT l := Nat.mod_lt _ hT
    have hmod : (r + (cy + htCarryT l * (q / htCarryT l)) * N_HTX l) % N_HTX l = r := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrm]
    have hdiv : (r + (cy + htCarryT l * (q / htCarryT l)) * N_HTX l) / N_HTX l =
        cy + htCarryT l * (q / htCarryT l) := by
      rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hrm, Nat.zero_add]
    have hcy2 : (cy + (htCarryT l - d % htCarryT l)) % htCarryT l = q % htCarryT l := by
      have hdlt : d % htCarryT l < htCarryT l := Nat.mod_lt _ hT
      rw [Nat.mod_add_mod]
      have heq : q % htCarryT l + d + (htCarryT l - d % htCarryT l) =
          q % htCarryT l + htCarryT l * (d / htCarryT l + 1) := by
        have hdm := Nat.div_add_mod d (htCarryT l)
        have : htCarryT l * (d / htCarryT l + 1) = htCarryT l * (d / htCarryT l) + htCarryT l := by ring
        omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_mod]
    rw [hmod, hdiv, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcy, hcy2,
      Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt hcy, Nat.zero_add,
      Nat.add_comm (q % htCarryT l), Nat.div_add_mod q (htCarryT l),
      Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
  · unfold carryShiftX; rw [if_neg hc, if_neg hc]

def carryShiftFn (l d : Nat) (y : BitVec 256) : BitVec 256 :=
  hwBuild136 (y.extractLsb' 136 120) (carryShiftX l d (hWotsX136 y))

private theorem carryShiftFn_inv (l d : Nat) (y : BitVec 256) :
    carryShiftFn l (htCarryT l - d % htCarryT l) (carryShiftFn l d y) = y := by
  unfold carryShiftFn
  rw [hi_hwBuild136, hWotsX136_hwBuild136,
    Nat.mod_eq_of_lt (carryShiftX_lt136 (hWotsX136_lt y)),
    carryShiftX_inv, hwBuild136_eta]

/-- Measure-preserving bijection on `BitVec 256` shifting `H_wots` carry by `+ c (mod htCarryT l)`. -/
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
        have hm : ((hWotsX136 z / N_HTX l) % htCarryT l + d1) % htCarryT l =
            ((hWotsX136 z / N_HTX l) % htCarryT l + d2) % htCarryT l := by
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
  have hN := nHtx_pos l; have hT := htCarryT_pos l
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
    have hrm : r < N_HTX l := Nat.mod_lt _ hN
    have hcy : (q % htCarryT l + c) % htCarryT l < htCarryT l := Nat.mod_lt _ hT
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrm,
      Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hrm, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcy]
    have hiff : (q % htCarryT l + c) % htCarryT l = c ↔ q % htCarryT l = 0 := by
      have hqlt : q % htCarryT l < htCarryT l := Nat.mod_lt _ hT
      constructor
      · intro h
        by_cases hsum : q % htCarryT l + c < htCarryT l
        · rw [Nat.mod_eq_of_lt hsum] at h; omega
        · rw [show q % htCarryT l + c = (q % htCarryT l + c - htCarryT l) + htCarryT l by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
          omega
      · intro h0; rw [h0, Nat.zero_add, Nat.mod_eq_of_lt hc]
    by_cases h0 : q % htCarryT l = 0
    · rw [if_pos (hiff.mpr h0), if_pos h0]
    · rw [if_neg (fun h => h0 (hiff.mp h)), if_neg h0]
  · have hlt' : ¬ carryShiftX l c (hWotsX136 y) < WOTS_HIT_K * htCarryT l * N_HTX l := by
      unfold carryShiftX; rw [if_neg hlt]; exact hlt
    rw [if_neg hlt', if_neg hlt]

/-! ### 2. Zero-Cross-Word 4×64-bit `H_msg` Digest (`blocks = 1`) -/

def HMSG_MULT : Nat := T_GATE * BGS_Q4 ^ 2

/-! #### PCW `{0,1}` per-codeword gate (codebook pruning) -/

/-- The PCW keep bitmap `PcwMask.pcwMaskData` (3,446 bytes, little-endian) as one `Nat`:
    bit `r` is set iff codeword `bgsUnrank r` is kept (`D180` mask, `BGS_NK = 5352` of `27567`).
    `pcwKeep_eq_testBit` ties it to the byte-level `pcwKeep` read by the machine. -/
def pcwMask : Nat := 0x21840800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031c71c00000000000080000000000000000000000000000000000000463cf3e3000739e7df9f98006000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031cf9f10001184280040000000000000000000000000000079e00006ef7dfbfb6007ef6cd9dfdf40738918303840000000000000000000031c7000013bdf7efef8017bcb3634f7f0279e286071ff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000800008c73e7c60004638f3e3c00000000000000000000000000073cf9c000bbdf7efefc01ffdb3677f7f01cf3e649c7f40000000000041000001defbe7e007ffeffbfbf804c63870e1efe08c30e0c1c3bf0cf16303873fa00231c00000673cf1c00377befdfdf802671c382077e04618306060cf843060c0c082f081000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031c60c00000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c30608000400000040000000000000000000000000000000000001231c78f180019cf3c7cf8e003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008008000c00003070400000000000000000000000000000000000000001b9a00004102861cf0079e59d080c20000000000000000000000e1800002ce7bf7f7c0099c58a183ff811ca14103877c19008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000832a2000231c38f1c10000000000000000000000000000000808000000040684000000a081fec18493730ebfe6000000000000000000000002020000000105ff000208103031f88210206060cf8c38e0c0c18ff80010400000239e79c00163fb66fefc8031861c1819fc210c10103021fe18302060401cc18001020000000000000000000000000000000000010400000010c70600000000000000000000000000000000071c40000673cf3f3800339c79f9f10000000000000000000000000104b7cf08029edb77f7e4099c50a187dfc1949163070f20000000000000000000053df3f303dce1870effc0630c103031ffc210206060c7fc38e0c0c186f80118c0080d37bef9f101ee70c3837fe001040808187fc00810101001fe08302020000fc1830302001fffbdf7ef880fffdf36f7f4098c306040c1f1186080808003e001010100003e0c080800001e040400000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000221c60000199ce7cf8c000c43043060400000000000000000000000000638e0000333befdf9e003dcf7efefef001000081000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020f0c0000430e7c784000000000000000000000000000004000000080050db00040142860ff6061e59c0b0e70000000000000000000018f3c30000defb77f7e009cc50a081df8118614103873c10008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000002c2020110c39f1e1820000000000000000000000000000080800000000008c0000008081d7c31c936b0f9ffe0000000000000000000000010200000000001f8400001010307d800020206043fc30e0c1c38ff9000000000833bef9e1016471c3cefde00104080818ffc00810101021fe18302020000de1c3810200020000000000000000000000000000000000000000008300000000000000000000000000000000000000400000638f3f3000210439f1e18000000000000000000000000000000c080000001030ec0000008081c7c3188143038ff6000000000000000008000000020000000002078c00000010107f800000202043fc1060c0c1867f800000080d00000101000000000101ce00000008081fc000001010007c000020200007c1810302004fffbdf7cf8c0f7386041fff910820404040fe000080808003e000010100003e04080800001fce0c0801038000000000000000008c700007bbdf7ef880fdefbf7f7c00f73df3f3e3000000000000000000000000d77befdf981fffbe7de7fc1338e1c387bf82314282070e6800000000000180203f779efff78190820c0c7ff80410202061ff00204040c00ff860c081810073b23180101ff7cda3d380804102060ffc00001010103f8000002020007800004040000f83020200000ffffbefdf1814420818303fe00000008080fc000000010003c000000000007800001000003e0c08100007ffbcf1e3ffff98820604040fe000080808003e000000100003c00000800001e0404000001f9f10000380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010c70800000c71c78400000000000000000000010c0000177befde001ffdf7efef801ee7be7e7e6000000000000000067bc70016effdfbf203fffffffdff03ff9e7cf1fff06feeded7efff00004000008e708001bbdf7efc00ffffff7f7f00fde70e1c3dfc11cf1c183877e10c08000021800000000000000000000000000000000000000000000000000000000000000000000000010620000031c71e10000000000000000000000000000008e7be78407ef7dfbf3c20639efdf8f8c000000000000000008000007bbdf7efcc0bfbcf3c7fff099c70e1c3dfe31cf1c3878f7e000000000231c2101efffffbfb02cce3870effc4630c103030ffc218202060c7fc38f0c1c186fd099ce7880f77fefdf981fff1c3877fe031860808187f410c10103021fe18302020400fc18103020002000000000000000000000000000004638e20001031c79f10000000000000000000000000000008e7be78405ef7dfbf3e204b96fdf9f9e000000000000000000000407ab5b7efee03338e3879ffd08c70c0c3c7ff1861c1838f3e00000000001080101fbdcf3ffbe0084102061ffc00081010307f801020202000fc1060c0c0807ff918c6080fffefddf9c04420810107fe00040808080fc000001010003c000020200007c1810100000fffffffefcc0f71860c18fff000204040407e000080808001e000010100003c00080800001f040c000001800000000000000001def20007bbdf7efc80ffefbf7f7e40f72d9b33f3c000000000000000029e1880f77fffdfd806671c70f7fc1318e181839fa630c282030e7c000000000a7790303d738e3fffe81082040c1ff80010202020df000040404001f820c08080007ff2398c101ff9830fb3840001020206fc00000010100780000000200078000000400007830202000007ffca0c5f1824400800103fe000000080803c000000000000c000000000003800000000003c0808000003ff1861c1dfff10800404040fe000000008001e000000000000c00000000000e0004000001fbff7000381c0004ef78036fffffa03ffffffffe07ffefbfffff0fef3870e1eff18c30e0c0c39f00bb80005fffffec0ffffffffff86630c3031f7e118408081877c30810103021fe183020200016fffffbe607fff9e7fffd0010408081bf000000040401e000000008001e000000100001e0c080800001fff38e3fff09000204040df8000000002007000000000000300000000000000000000000070202000000ecc41830207fc000000001003800000000000180000000000000000000000000000000000702000000331860c08183fc000000010001c00000000000180000000000040000000001010000001fffffff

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
theorem pcwMaskData_eq : pcwMaskData = natToBytes pcwMask 3446 := by decide +kernel

/-- The machine-level byte lookup `pcwKeep r` is bit `r` of `pcwMask`. -/
theorem pcwKeep_eq_testBit (r : Nat) (hr : r < 8 * 3446) : pcwKeep r = pcwMask.testBit r := by
  unfold pcwKeep
  rw [pcwMaskData_eq, natToBytes_getD pcwMask 3446 (r / 8) (by omega), BitVec.toNat_ofNat]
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

private theorem bitCnt_pcwMask : bitCnt pcwMask 0 15 = BGS_NK := by decide +kernel

/-- Exactly `BGS_NK = 5352` BGS-CC ranks pass the PCW gate. -/
theorem card_pcwKeep : (Finset.univ.filter fun r : Fin BGS_N => pcwKeep r.val = true).card = BGS_NK := by
  rw [Finset.card_filter]
  have h1 : (∑ r : Fin BGS_N, if pcwKeep r.val = true then 1 else 0) =
      ∑ i ∈ Finset.range BGS_N, if pcwMask.testBit i = true then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if pcwMask.testBit i = true then 1 else 0) BGS_N]
    apply Finset.sum_congr rfl; intro r _
    rw [pcwKeep_eq_testBit r.val (lt_of_lt_of_le r.isLt (by decide))]
  rw [h1, ← bitCnt_pcwMask, bitCnt_eq]
  have hsplit : 2 ^ 15 = BGS_N + (2 ^ 15 - BGS_N) := by decide
  rw [hsplit, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range (2 ^ 15 - BGS_N),
      if pcwMask.testBit (0 + (BGS_N + x)) = true then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    rw [Nat.zero_add, Nat.testBit_lt_two_pow (lt_of_lt_of_le pcwMask_lt (Nat.pow_le_pow_right (by decide) (by omega)))]
    simp
  rw [htail, Nat.add_zero]
  simp only [Nat.zero_add]


/-! #### `D180` select table (`d180SelData`, `CONTRACT_2899.md` §4) -/

/-- The select table `D180Sel.d180SelData` (EXT-5, verbatim) (10,704 bytes, little-endian) as one `Nat`: entry `k` is
    `(d180SelNat >>> 16k) % 2^16`. -/
def d180SelNat : Nat := 0x661d661866176612660b62f962f862f462f362f262ee62ed62ec62e862e762e662b3621a6216621562116210620f620e620b620a620962086205620462036202620161fd61fc61ee61ed61ec61e961e861e761e461e361e261e161de61dd61dc61db61da61d861d761d661d561d461d361d061cf61ce61cd61cc61cb61c861c761ba61b961995f115f105f0c5f0b5f0a5f075f065f055f045f035f005eff5efe5efd5efc5ef85ee85ee45ee35ede5ed95ed75eca5e525e515e505e4f5e4c5e4b5e4a5e495e365e355e335e325e315e2f5e2e5e2d5e2c5e2a5e295e285e275e265e245e235e225e215e205e1f5e1d5e1c5e1b5e1a5e195e185e175e155e145e125e115e065e055e045e035e025e015dff5dfe5dfd5dfc5dfa5df95df75df65df35df25df05def5dec5deb5dea5de85de75de65de55de45de35de25de05ddf5dde5ddd5ddc5dda5dd25dd15dd05dcd5dcc5dcb5dc75dc45dc05dbf5db95db85db15db05daf5daa5d555d545d505d4f5d4e5d4a5d495d485d345d315d305d2f5d2d5d2c5d2b5d2a5d285d275d265d255d245d225d215d205d1f5d1e5d1d5d1b5d1a5d195d185d175d165d155d135d125d115d105d0f5d045d025d015d005cff5cfd5cfc5cfb5cfa5cf75cf55cf45cf15cf05cee5ced5ce95ce85ce65ce35ce25ce15ce05cde5cdd5cdc5cdb5cda5cd95cd85cd15cce5ccd5ccc5ccb5cc85cc75cc65cc55cc15cbf5cba5cb95cb25cb15cb05cac5cab5caa5ca95ca85ca75ca65ca55ca45ca35a835a6f5a6b5a6a5a665a655a645a615a605a5f5a5e5a5d5a5a5a595a585a575a565a525a515a425a3e5a3d5a395a385a375a335a325a315a305a2d5a2c5a2b5a2a5a295a255a245a235a2259b259b159b059ad59ac59ab59aa59a759a659a559a459a359a0599f599e598f598d598c598b598959885987598659845983598259815980597e597d597c597b597a59795977597659755974597359725971596f596e596d596c596b596a5960595f595e595d595c595b595a59595958595759565954595359515950594d594c594a5949594659455944594259415940593f593e593d593c593a593959385937593659355934592c592b592a592759265925592459215920591f591e591d591a5919591659135910590f590e590a590959085907590659055904590258d258cc58b458b358b258b058af58ae58ad58ab58aa58a958a858a758a558a458a358a258a1589e589d589c589b589a5899588e588d588c588b588a588958885887588658855884588358825881587f587e587d587c587b587a587958785877587558745873587258715870586f586d586c586b586a586958685867585e585b585a5856585558515850584f584a58495848584358425841583c583b583a58395837583658355834583358325831582b5827582658215820581b581a581958135812580c580b580a5805580458035801580057ff57fe57fd57fc57f757f657f357f257f157f057ec57ea57e957e557e457dd57dc57db57d657d557d457d157d057cf57ce57cd57cc57cb57c957bd57b957b857b457b357b2579a579957965795579457915790578f578e578b578a5789578857845783578257755774577257715770576e576d576c576b576957685767576657655763576257615760575f575e575c575b575a575957585757575657545753575257515750574f574557425741573e573d573c57385737573657315730572f5729572257215720571e571d571c571b571a57195712570e570d570857075701570056fa56f956f256f156eb56ea56e756e656e556e456e356de56d956d856d256d156cb56ca56c356c256bb56b556b356b256b156b056ab56a453795378537453735372536e536d5367536653335053504f504e5049504850425041503b502a500e4f784f754f714f704f6c4f6b4f6a4f664f654f644f634f5f4f5e4f5d4f5c4f584f574f484f474f444f434f424f3f4f3e4f3d4f3c4f394f384f374f364f324f314f304f2f4f2e4f2b4f2a4f294f284f274f234f224f214f154f144c5f4c534c434c424c2d4c2c4c264c254c244c1e4b784b774b754b744b734b704b6f4b6d4b5a4b544b4d4b4b4b464b454b404b3f4b3e4b3b4b3a4b394b384b2e4b2d4b2c4b2b4b284b274b264b254b224b204b1f4b1c4b1b4b1a4b184b134b0b4b0a4b054aab4aaa4aa94aa44aa34a8d4a8b4a8a4a874a864a854a824a814a804a7f4a7d4a7c4a7b4a7a4a794a784a764a754a744a734a724a714a704a6e4a6d4a6c4a6b4a6a4a5f4a5c4a5b4a584a574a564a524a504a4f4a4b4a494a444a434a3d4a3c4a3b4a3a4a394a384a374a364a354a344a334a2c4a284a274a264a234a214a1c4a1a4a144a0d4a0c4a0b4a064a054a044a024a014a0049ff49fe49f849f749f449eb47bf47b947b847b547b347b147ad479d47994798479447934792478d478c478b47874786478547844780477f477e477846fb46f346d246ca46c946c746c246a746a5469f46984697469646954694469346924691468f468e468846874682467f467c4679467846764675467446714670466b466a46694667466546644663466246614660465f465e465d465a465945f945f145d045ca45c845c745c645c545c445c345c245c145c045b145ab45a4459d459c459545944590458f458e458d458c458b45874581457c4575456e456d45664565455f455e455b455a45594558455745534552454d454c454b454745464545453f453e453745364530452f452b452a45294528452745264525452445234514450e44f544f144f044ef44ec44eb44ea44e944e644e544e444e344e044df44de44d044ce44cd44c944c844c744c644c544c444c344c144c044be44bd44ba44b944b744b644b544b444b344b244b144af44ae44ad44ac44ab44aa44a7449d449c4498449744924491448c448b448a44844483447c447b4478447744764475447444734472446d446844634462445c4454444d444c44454440443f443e443d443c443b443a443944344433442d442c4425441e441d4416440c440b440a44074406440043ff43f043e9435843524334432f432e432a4329432843224321429a42994298429442934292428e427a427942764275427442714270426f426e426b426a42694268426542644263426242614260425d425c425b424d424c424942484247424442434242423e423d423c423b4238423742364235423442334230422f422e422d422c422841c041ba41b741b541b441b241b141b041af41ae41ab41aa41a941a841a3419941974194419341924191418f418e418c418b41894188418641854184418241814180417f417e417d417c417a417941784177417641754172416b41684167416441634162415e415c415741554150414f414a414941484147414641444143414241414140413f413e4138413741344132412f412c41284126412541214120411a411941184113411241114110410d40ba40b840b540b440b340b240b040af40ae40ad40ac40a940a840a740a640a540a440a140a04099409840974096409440934092408f408e408d40884087408240814080407b407a407940774076407540744073407240714070406f406e4066406540614060405b405a4054404d404c404540444040403f403e403d403c403b403a40394038403740364031402c4025401e401d40164015400f400e400a400940084007400640054004400340023ffd3ffc3ffb3ff73ff63ff53fef3fee3fe73fe63fe03fdf3fda3fd93fd73fd63fd53fd43fd33fc83fc43fc33fbf3fbe3fb33fab3faa3fa83fa53fa43fa23fa13fa03f9f3f9d3f9c3f9b3f9a3f993f973f963f953f943f933f903f8f3f8e3f8d3f8c3f883f803f7f3f7e3f7d3f7b3f7a3f793f763f753f743f6f3f6e3f693f683f673f613f603f5e3f5d3f5c3f5b3f5a3f593f583f573f563f553f483f423f3b3f333f2c3f2b3f263f253f243f233f223f213f203f1f3f1e3f133f0c3f043efc3ef03eef3eee3eed3eec3eeb3eea3ee93ee33edd3edc3ed53ecd3ebb3eba3eb93eb83eb73eb63eb03eaf3ea93ea83ea13ea03e993e8c3e8b3e8a3e893e883e873e863e853e843e833e823e813e803e7f3e7d3e7c3e7b3e7a3e783e773e763e753e743e723e713e703e6f3e6e3e6d3e6b3e6a3e693e683e673e633e5b3e5a3e593e583e573e563e553e543e533e523e513e503e4f3e4e3e4c3e4b3e4a3e493e483e453e443e423e413e3f3e3e3e3d3e3c3e3a3e393e383e373e363e353e343e323e2b3e283e273e233e223e1d3e1c3e163e153e0e3e073e063e003dff3dfe3dfd3dfc3df83df43df33dee3ded3de73ddf3dd73dc93dc83dc73dc63dc53db83db03da83d953d943d933d923d913d8b3d8a3d833d7b3d643d633d623d613d5a3d523d383d373a993a953a903a8f3a8e3a8a3a893a743a733a703a6f3a6c3a6b3a6a3a673a663a653a623a613a603a5f3a5e3a5b3a5a3a593a583a573a533a523a433a423a3e3a393a383a323a2d3a2c3a263a253a1e39b239b139ad39ac39ab39a739a639a539913990398d398c39893988398739853984398339823981397f397e397d397c397b397a3978397739763975397439733970396f396e396d39613960395f395e395c395b395a3957395639553954395239513950394f394e394d394b394a394939483947394639453943394239413940393f393e393d393b393a39393938392c391b391436793673367236713670366b366a365636513650364b364a364936463645364436433642363e363d363c363b363635be359f35923590358b358a35883587358535843576356c356a35653563355e355d35573556355535543553355235513550354e354d354635453540353f353e353d353a35383537353435333532352b35293528352335223521351e351d351c34c834c734c334c234c134c034bd34bc34bb34ba34b534b434a334a234a0349f349e349d349b349a34993498349734953494349234913490348e348d348c348b348a348934883486348534843483348234813477347434733472346f346e346a346834633461345b3454345334523450344f344e344d344c344b34443440343f343a343934343432342c342534243423341e341d341c34193418341734163410340331f631cd31cb31ca31c531bd31b431b031ab31aa31a531a431a331a0319f319e319d319c31983197319631953190318f31893113310b30df30db30da30bf30b730b030af30ae30ac30aa30a930a830a730a630a130a0309c309b309a3097309430913090308e308d308b308930883083308230813080307f307c307b307a307930783077307630753074307330723071301030092fdc2fdb2fda2fd92fd82fd72fd22fbc2fb42fad2fac2fa62fa52fa42fa32fa22fa02f9f2f8d2f852f7e2f7d2f762f712f702f6f2f6e2f6d2f6c2f6b2f6a2f652f642f5f2f5e2f5d2f572f562f502f4f2f4e2f492f482f472f432f422f412f402f3f2f3e2f3d2f3c2f3b2f382f132f0d2f0c2f092f082f072f052f042f032f022f012eff2efe2efd2efc2efb2ef82ef72ef62ef52ef02ee82ee62ee52ee22ede2edd2edc2ed82ed72ed62ed12ed02ecf2ece2ecb2eca2ec92ec72ec62ec52ec42ec32ec22ec02ebf2ebe2ebd2eb02eaa2ea32e9b2e942e932e8f2e8e2e8d2e8c2e8b2e8a2e892e882e872e862e7b2e742e6c2e642e5d2e582e572e562e552e542e532e522e512e4c2e4b2e452e442e3d2e352e232e222e202e1f2e1e2e1d2e182e172e162e112e102e0f2e082e012df12d472d412d402ca62c8e2c8d2c892c882c872c832c822c812c802c7d2c7c2c7b2c7a2c792c782c752c742c652c602c5a2c552c542c532c502c4f2c4e2c4d2c4c2c482c472c462c452c402c3f2bc32bc22bbb2b9c2b952b942b8f2b8e2b8d2b8b2b8a2b6f2b672b602b5f2b5e2b5a2b592b582b572b562b512b502b4c2b4b2b472b402b3e2b392b382b312b302b2f2b2b2b2a2b292b282b272b262b252b242b222b212adb2ab92a912a8a2a892a882a872a832a822a642a5c2a562a552a542a532a522a512a502a4f2a352a2d2a262a212a202a1f2a1e2a1d2a1c2a1b2a1a2a142a0e2a0d2a072a0629ff29fe29f829f729f229f129ee29ed29ec29eb29ea29e929e829e729cb29c329c229c029a829a029782970296f296e296b296a2969294b2943293c293b293a2939293829372936291c29142906290529042903290228ed28e528d228d128d028cf28ce28c828c728c028b928b828b128a628a328a228a128a0289f289e289d289c289b289a28992898289728952894289328922890288f288e288d288c288a28892888288728862883288228812880287f287b287a2873287228712870286e286d286c28692868286728622861285a28542853285228512850284f284e284d284c284b284a28492848284728442840283b2835282e2826281e281728162815281428132812281127ff27f727ef27e127e027df27de27dd27c827c027ad27ac27ab27aa27a927a2279b2793277c277b277a2779277827772776277327722771276b276a2763275827512750274f27072703270226fe26fd26fc26ea26e926e826e726e526e426e326e126e026df26de26dc26db26da26d926d826d626d526d426d326d226d126cf26ce26cd26cc26cb26c726bf26be26bd26bc26bb26ba26b826b726b626b526b326b226b126b026af26ad26ac26ab26aa26a926a826a626a526a426a326a226a126a0269e269d269c269b269a268f268e268d268c268a2689268826852684268326822680267f267e267d267c26792678267726762675267426712670266f266e266d2669266826072606260426022601260025fe25fd25fc25fb25f925f825f725f625f525f325f225f125f025ef25ee25ec25eb25ea25e925e825e725e425e325dc25db25da25d925d825d725d625d525d425d325d225d125d025cf25cd25cc25cb25ca25c925c625c525c425c325c225c025bf25be25bd25ba25b925b825b725b625b525b425b325b225ac25a925a825a525a425a3259f259e259d25982597259625912590258f258a258925882587258525842583258225812580257f2579257525742570256e256925672561255a25592558255325522551254e254d254b25182517250d25052504250325022501250024fe24fd24fc24fa24f924f824f724f424f324f224f124ef24ee24ed24ec24eb24ea24e924e824e724e624e524e424e224e124e024df24d824d724d424cf24c924c324c224bb24ba24b624b524b424b324b224b124b024af24ae24ad24ac24ab24a2249c2495248d248624852480247f247e247d247c247b247a24792478246d2466245e24572456244b244a2449244824472446244524442443243e243d24372436242f24282427242024162415241424112410240f240d240c240924052404240023ff23f423ec23eb23ea23e923e823e723e623e523e423e223e123e023df23de23db23da23d823d723d523d123d023cf23ce23cc23c923c823c723bf23b623b023a923a223a1239b239a23992398239723962395239423932392237c2374236c236523642363236223612360235f2345233d232e232d232c232b2316230e22fb22fa22f922f822f722f122f022e922e122cb22ca22c922c822c722c622c522c422c322c222c122c022bf22be22bd22bc22bb22b922b822b722b622b522b322b222b122b022af22ae22ac22ab22aa22a922a822a422a3229c229a22962291228b22842283227d227c227522742273227222712270226f226e226d224f2247223f223e223d223c223b223a2218220922082207220621d621d521d421d321bc21a521a421a321a221a1219b219a2193218c217a2179217821772176217521742173217221712170216f216d216c216b216a21672166216521642160215f215e215d2159215821572156215521542153215221512150214f214e214d214c214b214a21492148214721442143213f213921322131212a2122211b211a21192118211721162115210320fb20f320e520e420e320e220e120c420b120b020af20ae20972080207f207e207d2076206e20542053205220512050204f204c204b204a20492048204420312030202f1ea01e9b1e9a1e961e951e941e8f1e771e761e721e711e701e6c1e6b1e6a1e661e651e641e631e5e1e041dff1dfe1de81de61de51de41de21de11de01ddf1ddd1ddc1ddb1dda1dd91dd71dd61dd51dd41dd31dd21dd01dcf1dce1dcd1dc01dbf1dbe1dbd1dbc1dbb1dba1db91db81db71db61db41db31db21db11db01dae1dad1dac1dab1daa1da91da71da61da51da41da31da21da11d9f1d9e1d9d1d9c1d9b1d901d8f1d8e1d8d1d8b1d8a1d891d861d851d841d831d811d801d7f1d7e1d7d1d7a1d791d781d771d761d751d721d711d701d6f1d6e1d6d1d6a1d691d261d251d221d211d201d1f1d1d1d1c1d1b1d1a1d161d151d141d081d061d051d031d021d011cff1cfe1cfd1cfc1cfb1cfa1cf91cf81cf71cf61cf41cf31cf21cf11cf01cef1ced1cec1ceb1cea1ce91ce81ce51cdd1cdc1cdb1cda1cd91cd81cd71cd61cd51cd41cd31cd21cd11cd01ccf1cce1ccd1ccc1ccb1cca1cc91cc81cc71cc61cc51cc41cc31cc21cc11cc01cbf1cbe1cbc1cbb1cba1cb91cb81cb71cb61cb51cb41cad1cac1cab1caa1ca91ca81ca71ca61ca51ca41ca31ca01c9f1c9e1c9d1c9a1c991c981c971c961c931c921c911c901c8c1c8b1c8a1c891c881c871c861c851c841c831c821c811c801c7a1c791c771c761c751c741c731c721c711c6f1c6e1c6d1c6b1c6a1c681c671c661c651c631c621c601c5e1c5d1c5c1c5b1c5a1c591c571c561c551c541c531c521c511c501c4f1c4e1c4d1c4c1c3a1c231c1f1c1e1c1d1c1a1c191c181c131c041c031c011c001bff1bfd1bfc1bfb1bfa1bf81bf71bf61bf51bf41bf21bf11bf01bef1bee1bed1beb1bea1be91be81be71be61bdb1bda1bd91bd81bd71bd61bd51bd41bd31bd21bd11bd01bcf1bce1bcd1bcc1bcb1bca1bc91bc81bc71bc61bc51bc41bc21bc11bc01bbf1bbe1bbd1bbc1bba1bb91bb81bb71bb61bb51bb41bab1baa1ba91ba81ba71ba61ba41ba31ba21ba11b9e1b9d1b9c1b971b961b951b901b8f1b8e1b891b881b871b861b841b831b821b811b801b7f1b7e1b781b741b731b721b6f1b6e1b6d1b6c1b681b671b661b601b5f1b591b581b571b521b511b501b4e1b4d1b4c1b4b1b4a1b491b441b3f1b3e1b371b211b1c1b1b19f419ee19ed19e919d119d019cc19cb19ca19c619c519c419c019bf19be19bd19b8193f193b193a1939193619351934193319311930192f192e192d192a1929192819271922191a191919181917191619151913191219111910190e190d190c190b190a1908190719061905190419031901190018ff18fe18fd18fc18f918f818f718f618f118ea18e918e518e418e318e018df18de18dd18db18da18d918d818d718d618d418d318d218d118d018cf18cb18ca18c918c818c718c318c2187b186218611860185f185d185c185b185918581857185618541853185218511850184e184d184c184b184a1849184718461845184418431842183f183e1837183518341833183218311830182f182d182c182b182a182718261825182418211820181f181e181a1819181818171816181518141813181218111810180f180e180d180c180718041803180017ff17fe17fa17f917f817f317f217f117ec17eb17ea17e517e417e317e217e017df17de17dd17dc17db17da17d917d517d417d017cf17ce17cb17ca17c917c817c417c317c217bd17bc17bb17b617b517b417b317af17ae17ad17ac17aa17a917a817a717a617a5177d17791778177417731772176d17681760175f175e175d175b175a1759175817571756175517541753175217511750174f174e174d174c174b174a174917481747174517441743174217411740173f173d173c173517331732172f172e172b172a1729172517241723171e171d171c1717171617151713171217111710170f170e170d170c170b170a17061702170116fd16fc16f716f616f016e916e816e116e016db16da16d916d816d716d616d516d416d316d216cd16c816c716c116b916b216b116ab16aa16a616a516a416a316a216a116a0169f169e1699169816971693169216911690168b168a168416831682167c167b167616751673167216711670166f166e166c1667166416631660165f165e165b165a16591656165516541653164f1647164616451644164216411640163e163d163c163b163a163916381637163616351633163216311630162f162e162c162b162a16291628162716241623161c161b161a1619161816171616161516141613161216111610160c160b160a16051604160315fe15fd15fc15fa15f915f815f715f615f515f415f315f215f115e915e815e415e315de15dd15d715cf15c815c715c215c115c015bf15be15bd15bc15ba15b415af15ae15a815a0159915981591158c158b158a158915881587158615851580157f15791578157115691562155715561555155415531552154c154b1544153d153c1535152514ae14aa14a914a514a414a3149f149e149d1499148814811480147c147b147a14761475147414731470146f146e146d146c146813ef13eb13ea13e913e613e513e413e313e113e013df13de13dd13da13d913d813d713d213ca13c813c713c613c513c313c213c113c013be13bd13bc13bb13ba13b813b713b613b513b413b313b113b013af13ae13ad13ac13a913a813a713a613a513a1139a13971395139413931390138e138d138b138a138913881387138613841383138213811380137f137c137b137a1379137813771374137313721371131a131213111310130f130d130b130913081306130413031301130012fe12fd12fc12fb12fa12f912f712f612f512f412f312f212f112ef12ee12ed12e512e412e112e012dd12dc12db12d712d612d512d112d012cf12ca12c912c812c712c412c312c212c112c012bf12be12bd12bc12bb12ba12b812b312af12ae12aa12a912a812a312a2129b129a1295129412931292128e128d128c128b128a1289128812871286128512841280127f127a1279127412731272126c126b126512641263125f125e125d125c125912581257125612551228122312181210120f120e120d120c120b120912081207120612041203120211ff11fe11fd11fc11f911f811f711f611f511f411f311f211f111f011ef11ed11ec11eb11ea11e911df11da11d411cd11c611c511c011bf11be11bd11bc11bb11ba11b911b811b711b611a711a0119811911190118a118911881187118611851184118311781171116911611153115211511150114f114e114811421141113b113a11331132112b112211211120111f111e111d111c111b111a11191118111711141110110f110b110a1106110510ff10f710f610f510f410f310f210f110f010ef10ee10ed10ec10eb10ea10e910e710e610e510e410e310e210e010df10de10dc10db10da10d910d810d710d410d310d210ca10c610c110bb10b410ac10a610a510a410a310a210a110a0109f109e109d108e1087107f1077106f106e106d106c106b106a10501048103910381037103610211019100610051004100310020ffc0ffb0ff40fec0fd70fd60fd50fd40fd30fd20fd10fd00fcf0fce0fcd0fcc0fcb0fca0fc90fc80fc70fc60fc50fc40fc30fc20fc10fc00fbf0fbe0fbd0fbc0fbb0fba0fb90fb70fb60fb50fb40fb30fb20faf0fae0fa70fa60fa50fa40fa20fa10fa00f9c0f9b0f960f950f8f0f8e0f880f870f830f820f810f800f7f0f7e0f7d0f7c0f7b0f7a0f790f780f690f620f5a0f520f4a0f490f480f470f460f450f330f2b0f230f140f130f120f110efc0ef40ee10ee00edf0ede0ecf0ec70eb00eaf0eae0ead0eac0ea60e9f0e9e0e840e830e3c0e3b0e3a0e380e370e360e350e330e320e310e300e2d0e1e0e1d0e1c0e1b0e190e180e170e150e140e130e120e100e0f0e0e0e0d0e0c0e0a0e090e080e070e060e050e030e020e010e000dff0dfe0dfb0df30df20df10df00def0dee0ded0dec0deb0dea0de90de70de60de50de40de30de10de00ddf0dde0ddd0ddc0dda0dd90dd80dd70dd60dd50dd40dd20dd10dd00dcf0dce0dcd0dca0dc30dc20dc10dc00dbe0dbd0dbc0db90db70db60db40db30db00daf0dad0dac0da90da80da50da40da30da20da10da00d9d0d9c0d9b0d9a0d550d530d500d4f0d4e0d4d0d480d470d430d3b0d3a0d390d380d360d350d340d320d310d300d2f0d2e0d2d0d2c0d2b0d2a0d290d280d270d260d250d240d230d220d200d1f0d1e0d1d0d1c0d1b0d1a0d180d170d0e0d0d0d0a0d090d060d050d040d000cff0cfe0cfa0cf90cf80cf30cf20cf10cf00cee0ced0cec0ceb0cea0ce90ce80ce70ce60ce00cdd0cdc0cd80cd70cd30cd20cd10ccc0ccb0cc40cc30cbd0cbc0cbb0cb80cb70cb60cb50cb40cb30cb10cae0cad0ca90ca80ca30ca20c9d0c9b0c950c8d0c8c0c870c860c850c820c810c800c7f0c7e0c570c550c520c510c500c4e0c4d0c4c0c4b0c480c410c400c390c380c370c360c340c320c310c300c2d0c2c0c2b0c270c260c250c210c200c1f0c1e0c1d0c1c0c1b0c1a0c190c180c170c160c150c140c130c120c110c0f0c080c030bfd0bf60bef0bee0be80be70be60be50be40be30be20be10be00bdf0bd00bc90bc10bb90bb30bb20bb00baf0bae0bad0bac0b9a0b920b8a0b7c0b7b0b7a0b790b780b770b710b6b0b6a0b630b5b0b4a0b490b480b470b460b450b440b430b420b410b400b3d0b390b380b370b340b330b2f0b2e0b280b200b1f0b1e0b1d0b1c0b1b0b1a0b190b180b170b140b130b0d0b0c0b070b060b050b040b030b010b000afd0afc0afb0af60ae40add0ad50ace0acd0acb0aca0ac90ac80ac70ac60aa80aa00a960a950a940a930a710a620a610a600a5f0a420a2e0a2d0a2c0a2b0a250a240a1d0a1509fe09fd09fc09fb09fa09f909f809f709f609f509f409f309f209ef09ed09e709e609e209e009df09de09dd09dc09d809d709d109ce09ca09bf09b009a909a809a709a609a509a409a309a209a10983097b09710970096f096e093b093a09090908090708d908d808d708d608cf08c708ad08ac08ab08aa08a908a808a708a608a508a408a0089f089a0899089408930892088c088b088a088808870886088508840883088208810880087f087e087d087c087808730866085e0856084f084e084d084c084b084a08490827081808170816081507e307e207b307b207b107a207880787078607850784078307810780077f077e077d077c077b077a07790778077607750774076507640763075c075b075a074a0747074607450743074207410740073e073d073c073b07310730072e072d072b072a0729072807270726072507240723072207210720071f071e071d071c071b071a0719071807170715070d070c070b070a070907080707070607050704070307020701070006ff06fe06fd06fc06fb06fa06f906f806f706f606f506f406f306f206f106f006ef06ee06ed06ec06eb06ea06e906e206e106e006df06de06dd06dc06db06da06d906d806d706d606d506d306d206d106d006cf06cd06cc06cb06ca06c906c806c706c606c506c406c306c206c106c006bf06be06bd06bc06bb06ba06b906b806b306b206b106b006af06ae06ad06ab06aa06a906a806a506a406a3069e069d069c0697069606950690068f068e068d068b068a0689068806870686068506840680067f067b067a06750674066f066e066d06670666065f065e06590658065706540653065206510650064706450644064306410640063f062e062c062b062a0629062806270626062506240623062206210620061f061e061d061c061b061a0619061806170616061506130612060b060a060906080607060606050604060306020601060005ff05fe05fd05fc05fb05fa05f905f805f705f605f505f405f305f205f105f005ef05ee05ed05ec05eb05ea05e905e805e705e605e505e405e305de05dd05da05d905d505d405cf05ce05c905c805c105c005bc05bb05ba05b905b805b605b505b405b305b205b105ac05a805a705a2059b0593058c058b058605850584058205810580057f057e057905780573056c0564055d055c05550550054f054e054d054c054b054a054905440543053d053c0535052d051c051a051905170516051505140513051205110510050f050e050d050c050b050a05090508050705060505050405030501050004ff04fe04fd04fa04f904f204f104f004ef04ee04ed04ec04eb04ea04e904e804e704e604e504e404e304e004df04de04dd04da04d904d804d704d604d504d404d304d204d104d004cf04ce04cd04cc04cb04ca04c804bc04b604af04a704a0049f049d049c049b049a04990498047a04720468046704660465044304340433043204310414040003ff03fe03fd03f703f603ef03e703d003cf03ce03cd03cc03cb03ca03c903c803c703c603c503c403c103c003bf03bb03ba03b903b503b403b303b203b103b003af03ae03ad03ac03ab03aa03a903a803a303a00391038a0382037b037a037803770376037503740373034d034203410340030d030c02aa02a902a802a10299027f027e027d027b027a027702760272026c026b02650264025d0256025502540253025202510250024f024e0228021d021c021b01e801e7015a0159015801510135013401310130012c012b01260125011f011e01170110010f0109010801070106010501040103010200e000d000cf00ce009c009b006a00400038001c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a0009000800070006000500040003000200010000

set_option maxRecDepth 100000 in
theorem d180SelData_eq : d180SelData = natToBytes d180SelNat 10704 := by decide +kernel

/-- Natural-number view of select entry `k`. -/
def d180SelN (k : Nat) : Nat := (d180SelNat >>> (16 * k)) % 2 ^ 16

theorem d180SelByte_eq (k : Nat) (hk : k < 5352) : Bgs4.d180Sel k = d180SelN k := by
  unfold Bgs4.d180Sel d180SelN
  rw [d180SelData_eq, natToBytes_getD d180SelNat 10704 (2 * k) (by omega),
    natToBytes_getD d180SelNat 10704 (2 * k + 1) (by omega), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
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

/-- Every entry is a kept rank `< 27567`, and the entries strictly increase. -/
def selOK (k : Nat) : Bool :=
  decide (5352 ≤ k) || (decide (d180SelN k < BGS_N) && pcwMask.testBit (d180SelN k) &&
    (decide (k + 1 = 5352) || decide (d180SelN k < d180SelN (k + 1))))

private theorem allBelow_selOK : allBelow selOK 0 13 = true := by decide +kernel

theorem d180SelN_spec {k : Nat} (hk : k < BGS_NP) :
    d180SelN k < BGS_N ∧ pcwMask.testBit (d180SelN k) = true ∧
      (k + 1 < BGS_NP → d180SelN k < d180SelN (k + 1)) := by
  have h := allBelow_spec selOK 13 0 allBelow_selOK k (by unfold BGS_NP at hk; omega)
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

/-- The select map `Fin 5352 → Fin 27567` (the `k`-th kept rank). -/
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

/-- The select map hits every kept rank (`5352` kept ranks, injective into the kept set). -/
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
theorem bgsN4_eq : BGS_N4 = BGS_NP ^ 4 := by decide
theorem bgsN4_pos : 0 < BGS_N4 := by decide
theorem bgsLim4_eq : BGS_LIM4 = BGS_Q4 * BGS_N4 := by decide
theorem bgsLim4_lt : BGS_LIM4 < 2 ^ 64 := by decide
theorem bgsGateT_lt : T_GATE < 2 ^ 27 := by decide

/-- Accepted positions: `pos < 416 · 2^28` (only the top tree is partial). -/
def POS_LIMIT : Nat := HT_INST

theorem posLimit_le : POS_LIMIT ≤ 2 ^ 37 := by decide

/-- The contract predicate `posInRange` is exactly `pos < POS_LIMIT` on 37-bit positions. -/
theorem posInRange_iff {p : Nat} (hp : p < 2 ^ 37) : posInRange p = true ↔ p < POS_LIMIT := by
  simp only [posInRange, List.range, List.range.loop, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq, htLeaf, htN, htBitOffset, htHeight, POS_LIMIT, HT_INST]
  omega

/-- Accepted BGS-CC `H_msg` digest (`|GoodDigest| = HT_INST · 2^51 · 5352^8`): the position is in range
    (`pos < 416·2^28`) and the ranks are UNRANKED indices `Fin 5352` (`d180Unrank`). -/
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

/-- Owner tree opened at BGS layer `s ∈ Fin BGS_R`: `uIdx < BGS_O = 8` at layer `0`,
    `leaves (s - 1) < BGS_T = 64` at `s > 0` (common codomain `Fin BGS_T`). -/
def openOwner (gd : GoodDigest) (s : Fin BGS_R) : Fin BGS_T :=
  if h : s.val = 0 then ⟨gd.uIdx.val, lt_of_lt_of_le gd.uIdx.isLt (by decide)⟩
  else gd.leaves ⟨s.val - 1, by omega⟩

/-- Preimage fiber over each `(GoodDigest, carry_msg)` (`|HMsgFiber| = HMSG_MULT`). -/
abbrev HMsgFiber := Fin T_GATE × Fin BGS_Q4 × Fin BGS_Q4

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
    @Fintype.card GoodDigest inst = HT_INST * 2 ^ 51 * BGS_NP ^ 8 := by
  rw [Fintype.card_congr goodDigestEquiv]
  simp only [Fintype.card_prod, card_goodPos, Fintype.card_fin, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ]
  change HT_INST * (8 * (64 ^ 8 * BGS_NP ^ 8)) = HT_INST * 2 ^ 51 * BGS_NP ^ 8
  ring

theorem card_hMsgFiber [inst : Fintype HMsgFiber] :
    @Fintype.card HMsgFiber inst = HMSG_MULT := by
  let i1 : Fintype (Fin T_GATE) := Fin.fintype T_GATE
  let i3 : Fintype (Fin BGS_Q4) := Fin.fintype BGS_Q4
  let i4 : Fintype (Fin BGS_Q4) := Fin.fintype BGS_Q4
  let i34 := @instFintypeProd _ _ i3 i4
  let iAll := @instFintypeProd _ _ i1 i34
  have heq : @Fintype.card HMsgFiber inst = @Fintype.card HMsgFiber iAll :=
    congrArg (@Fintype.card HMsgFiber) (Subsingleton.elim inst iAll)
  rw [heq]
  have hp1 : @Fintype.card _ iAll = @Fintype.card _ i1 * @Fintype.card _ i34 := @Fintype.card_prod _ _ i1 i34
  have hp3 : @Fintype.card _ i34 = @Fintype.card _ i3 * @Fintype.card _ i4 := @Fintype.card_prod _ _ i3 i4
  have h1 : @Fintype.card _ i1 = T_GATE := Fintype.card_fin T_GATE
  have h3 : @Fintype.card _ i3 = BGS_Q4 := Fintype.card_fin BGS_Q4
  rw [hp1, hp3, h1, h3]
  unfold HMSG_MULT; rw [Nat.pow_two]

/-- Extract the 4 little-endian 64-bit words of a 256-bit `H_msg` answer. -/
def hMsgW0 (ans : BitVec 256) : BitVec 64 := ans.extractLsb' 0 64
def hMsgW1 (ans : BitVec 256) : BitVec 64 := ans.extractLsb' 64 64
def hMsgW2 (ans : BitVec 256) : BitVec 64 := ans.extractLsb' 128 64
def hMsgW3 (ans : BitVec 256) : BitVec 64 := ans.extractLsb' 192 64

/-- Joint `X49` bit layout (`W9B_SPEC.json`):
    - `W0[0..28)` = `pos_lo28` (28 bits: HT layers `0..2`),
    - `W0[28..64)` = `x49_lo36` (low 36 bits of `X49`),
    - `W1[0..48)` = `leaves` (`8 × 6` bits),
    - `W1[48..51)` = `uIdx` (3 bits),
    - `W1[51..64)` = `x49_hi13` (high 13 bits of `X49`). -/
def extractPosLo28 (ans : BitVec 256) : BitVec 28 := ans.extractLsb' 0 28
def extractX49Lo36 (ans : BitVec 256) : BitVec 36 := ans.extractLsb' 28 36
def extractX49Hi13 (ans : BitVec 256) : BitVec 13 := ans.extractLsb' 115 13

/-- 49-bit joint `(gate, leaf3, carry_msg)` word `X49 = x49_lo36 + 2^36 * x49_hi13`. -/
def hMsgX49 (ans : BitVec 256) : Nat :=
  (extractX49Lo36 ans).toNat + 2 ^ 36 * (extractX49Hi13 ans).toNat

theorem hMsgX49_lt (ans : BitVec 256) : hMsgX49 ans < 2 ^ 49 := by
  unfold hMsgX49
  have h1 := (extractX49Lo36 ans).isLt
  have h2 := (extractX49Hi13 ans).isLt
  omega

def extractLeaf (ans : BitVec 256) (s : Fin BGS_R) : Fin BGS_T :=
  ⟨(ans.extractLsb' (64 + 6 * s.val) 6).toNat, (ans.extractLsb' (64 + 6 * s.val) 6).isLt⟩

def extractUIdx (ans : BitVec 256) : Fin BGS_O :=
  ⟨(ans.extractLsb' 112 3).toNat, (ans.extractLsb' 112 3).isLt⟩

/-- Unranked rank indices: `W2 % 5352^4` unpacked in base `5352` for layers `0..3`, `W3 % 5352^4` for `4..7`. -/
def extractRank (ans : BitVec 256) (s : Fin BGS_R) : Fin BGS_NP :=
  let w := if s.val < 4 then (hMsgW2 ans).toNat % BGS_N4 else (hMsgW3 ans).toNat % BGS_N4
  let j := if s.val < 4 then s.val else s.val - 4
  ⟨(w / BGS_NP ^ j) % BGS_NP, Nat.mod_lt _ bgsNP_pos⟩

/-- Construct `GoodDigest` from a 256-bit answer (helper avoiding proof-term reduction inside `decodeHMsgCarry`). -/
def mkGoodDigestOfAns (ans : BitVec 256) : GoodDigest :=
  let leaf3 := (hMsgX49 ans / T_GATE) % htN 3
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
  ⟨pos, extractUIdx ans, extractLeaf ans, extractRank ans, hposIn⟩

/-- Joint `X49` `H_msg` decoder returning `(gd, carry_msg)` (`carry_msg < HMSG_CARRY_T`). -/
def decodeHMsgCarry (ans : BitVec 256) : Option (GoodDigest × Nat) :=
  if hMsgX49 ans < HMSG_X49_LIM ∧ (hMsgW2 ans).toNat < BGS_LIM4 ∧ (hMsgW3 ans).toNat < BGS_LIM4 then
    some (mkGoodDigestOfAns ans, (hMsgX49 ans / T_GATE) / htN 3)
  else none

/-- Target-carry `H_msg` decoder: accepts iff `decodeHMsgCarry` yields `(gd, c)` with
    `c = targetFn (htLeaf 3 gd.pos.toNat)`. -/
def decodeHMsgTarget (targetFn : Nat → Nat) (ans : BitVec 256) : Option GoodDigest :=
  match decodeHMsgCarry ans with
  | some (gd, c) => if c = targetFn (htLeaf 3 gd.pos.toNat) then some gd else none
  | none => none

/-- Reference carry-0 `H_msg` decoder. -/
def decodeHMsg0 (ans : BitVec 256) : Option GoodDigest :=
  decodeHMsgTarget (fun _ => 0) ans

theorem decodeHMsgCarry_carry_lt {ans : BitVec 256} {gd : GoodDigest} {c : Nat}
    (h : decodeHMsgCarry ans = some (gd, c)) : c < HMSG_CARRY_T := by
  unfold decodeHMsgCarry at h
  by_cases hcnd : hMsgX49 ans < HMSG_X49_LIM ∧ (hMsgW2 ans).toNat < BGS_LIM4 ∧ (hMsgW3 ans).toNat < BGS_LIM4
  · rw [if_pos hcnd] at h
    have hc : (hMsgX49 ans / T_GATE) / htN 3 = c := congrArg Prod.snd (Option.some.inj h)
    rw [← hc]
    have hq : hMsgX49 ans / T_GATE < htN 3 * HMSG_CARRY_T :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < T_GATE)).mpr (by simpa [HMSG_X49_LIM] using hcnd.1)
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < htN 3)).mpr (by rw [Nat.mul_comm]; exact hq)
  · rw [if_neg hcnd] at h; cases h

theorem decodeHMsgTarget_some_iff (targetFn : Nat → Nat) (ans : BitVec 256) (gd : GoodDigest) :
    decodeHMsgTarget targetFn ans = some gd ↔
      decodeHMsgCarry ans = some (gd, targetFn (htLeaf 3 gd.pos.toNat)) := by
  unfold decodeHMsgTarget
  cases h : decodeHMsgCarry ans with
  | none => simp
  | some p =>
    rcases p with ⟨gd', c'⟩
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro h1
      split_ifs at h1 with hc
      injection h1 with hgd; subst hgd; exact ⟨rfl, hc⟩
    · rintro ⟨rfl, rfl⟩; simp

theorem decodeHMsgCarry_allOnes : decodeHMsgCarry (BitVec.allOnes 256) = none := by
  unfold decodeHMsgCarry
  have hx : hMsgX49 (BitVec.allOnes 256) = 2 ^ 49 - 1 := by
    unfold hMsgX49 extractX49Lo36 extractX49Hi13
    have h1 : (BitVec.allOnes 256).extractLsb' 28 36 = BitVec.allOnes 36 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    have h2 : (BitVec.allOnes 256).extractLsb' 115 13 = BitVec.allOnes 13 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [h1, h2, BitVec.toNat_allOnes, BitVec.toNat_allOnes]; decide
  rw [if_neg (fun h => by have := h.1; rw [hx] at this; exact absurd this (by decide))]

theorem decodeHMsgTarget_allOnes (targetFn : Nat → Nat) :
    decodeHMsgTarget targetFn (BitVec.allOnes 256) = none := by
  unfold decodeHMsgTarget; rw [decodeHMsgCarry_allOnes]

/-- Constructive encoder `(gd, c, fb) ↦ BitVec 256` inverting `decodeHMsgCarry`. -/
def packW0 (posLo28 : Nat) (x49Lo36 : Nat) : BitVec 64 :=
  BitVec.cast (by decide) (BitVec.ofNat 36 x49Lo36 ++ BitVec.ofNat 28 posLo28)

def packW1 (leaves : Fin BGS_R → Fin BGS_T) (uIdx : Fin BGS_O) (x49Hi13 : Nat) : BitVec 64 :=
  bitVecOfFn 64 fun i =>
    if h1 : i < 48 then (leaves ⟨i / 6, by change i / 6 < 8; omega⟩).val.testBit (i % 6)
    else if i < 51 then uIdx.val.testBit (i - 48)
    else x49Hi13.testBit (i - 51)

def packRankWord (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_NP) : BitVec 64 :=
  BitVec.ofNat 64 (q.val * BGS_N4 + wordNat BGS_NP 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0))

def bv256OfWords (w0 w1 w2 w3 : BitVec 64) : BitVec 256 :=
  BitVec.cast (by decide) ((w3 ++ w2) ++ (w1 ++ w0))

def encodeGoodHMsgCarry (gd : GoodDigest) (c : Nat) (fb : HMsgFiber) : BitVec 256 :=
  let leaf3 := gd.pos.toNat / 2 ^ 28
  let posLo := gd.pos.toNat % 2 ^ 28
  let x49 := fb.1.val + T_GATE * (leaf3 + htN 3 * c)
  bv256OfWords
    (packW0 posLo (x49 % 2 ^ 36))
    (packW1 gd.leaves gd.uIdx (x49 / 2 ^ 36))
    (packRankWord fb.2.1 (fun j => gd.ranks ⟨j.val, by change j.val < 8; omega⟩))
    (packRankWord fb.2.2 (fun j => gd.ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩))

private theorem packRankWord_lt_lim (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_NP) :
    (packRankWord q r).toNat < BGS_LIM4 := by
  unfold packRankWord
  have hwn : wordNat BGS_NP 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) < BGS_N4 := by
    rw [bgsN4_eq]
    exact wordNat_lt BGS_NP 4 _ (fun i hi => by simp [hi, (r ⟨i, hi⟩).isLt])
  have hsum : q.val * BGS_N4 + wordNat BGS_NP 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) < BGS_LIM4 := by
    rw [bgsLim4_eq]
    have hq : q.val * BGS_N4 + BGS_N4 ≤ BGS_Q4 * BGS_N4 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ q.isLt
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hsum bgsLim4_lt)]
  exact hsum

private theorem packRankWord_toNat (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_NP) :
    (packRankWord q r).toNat =
      q.val * BGS_N4 + wordNat BGS_NP 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) := by
  have hlim := packRankWord_lt_lim q r
  unfold packRankWord at hlim ⊢
  have hwn : wordNat BGS_NP 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) < BGS_N4 := by
    rw [bgsN4_eq]
    exact wordNat_lt BGS_NP 4 _ (fun i hi => by simp [hi, (r ⟨i, hi⟩).isLt])
  have hsum : q.val * BGS_N4 + wordNat BGS_NP 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) < 2 ^ 64 := by
    have hq : q.val * BGS_N4 + BGS_N4 ≤ BGS_LIM4 := by
      rw [bgsLim4_eq, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ q.isLt
    exact lt_trans (by omega) bgsLim4_lt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]

private theorem packRankWord_div (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_NP) :
    (packRankWord q r).toNat / BGS_N4 = q.val := by
  have hwn : wordNat BGS_NP 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) < BGS_N4 := by
    rw [bgsN4_eq]
    exact wordNat_lt BGS_NP 4 _ (fun i hi => by simp [hi, (r ⟨i, hi⟩).isLt])
  rw [packRankWord_toNat, Nat.add_comm, Nat.add_mul_div_right _ _ bgsN4_pos, Nat.div_eq_of_lt hwn, Nat.zero_add]

private theorem packRankWord_mod_digit (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_NP) (j : Fin 4) :
    ((packRankWord q r).toNat % BGS_N4 / BGS_NP ^ j.val) % BGS_NP = (r j).val := by
  have hwn : wordNat BGS_NP 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) < BGS_N4 := by
    rw [bgsN4_eq]
    exact wordNat_lt BGS_NP 4 _ (fun i hi => by simp [hi, (r ⟨i, hi⟩).isLt])
  rw [packRankWord_toNat, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hwn]
  have hd := wordNat_digit BGS_NP 4 bgsNP_pos (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0)
    (fun i hi => by simp [hi, (r ⟨i, hi⟩).isLt]) j.isLt
  simpa [j.isLt] using hd

private theorem bv256_extract_w0 (w0 w1 w2 w3 : BitVec 64) : hMsgW0 (bv256OfWords w0 w1 w2 w3) = w0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW0, bv256OfWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append, Nat.zero_add]
  simp [hi, show i < 128 by omega]

private theorem bv256_extract_w1 (w0 w1 w2 w3 : BitVec 64) : hMsgW1 (bv256OfWords w0 w1 w2 w3) = w1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW1, bv256OfWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append]
  simp [hi, show 64 + i < 128 by omega, show ¬ (64 + i < 64) by omega, show 64 + i - 64 = i by omega]

private theorem bv256_extract_w2 (w0 w1 w2 w3 : BitVec 64) : hMsgW2 (bv256OfWords w0 w1 w2 w3) = w2 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW2, bv256OfWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append]
  simp [hi, show ¬ (128 + i < 128) by omega, show 128 + i - 128 = i by omega]

private theorem bv256_extract_w3 (w0 w1 w2 w3 : BitVec 64) : hMsgW3 (bv256OfWords w0 w1 w2 w3) = w3 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hMsgW3, bv256OfWords, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
    BitVec.getLsbD_append]
  simp [hi, show ¬ (192 + i < 128) by omega, show ¬ (192 + i - 128 < 64) by omega,
    show 192 + i - 128 - 64 = i by omega]

private theorem bv256_ext_words {a b : BitVec 256}
    (h0 : hMsgW0 a = hMsgW0 b) (h1 : hMsgW1 a = hMsgW1 b)
    (h2 : hMsgW2 a = hMsgW2 b) (h3 : hMsgW3 a = hMsgW3 b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases c0 : i < 64
  · have := congrArg (fun v : BitVec 64 => v.getLsbD i) h0
    simpa [hMsgW0, c0] using this
  · by_cases c1 : i < 128
    · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 64)) h1
      have hsub : 64 + (i - 64) = i := by omega
      simpa [hMsgW1, show i - 64 < 64 by omega, hsub] using this
    · by_cases c2 : i < 192
      · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 128)) h2
        have hsub : 128 + (i - 128) = i := by omega
        simpa [hMsgW2, show i - 128 < 64 by omega, hsub] using this
      · have := congrArg (fun v : BitVec 64 => v.getLsbD (i - 192)) h3
        have hsub : 192 + (i - 192) = i := by omega
        simpa [hMsgW3, show i - 192 < 64 by omega, hsub] using this

theorem htLeaf3_of_goodDigest (gd : GoodDigest) : htLeaf 3 gd.pos.toNat = gd.pos.toNat / 2 ^ 28 := by
  change (gd.pos.toNat / 2 ^ 28) % 2 ^ 9 = gd.pos.toNat / 2 ^ 28
  have hlt : gd.pos.toNat / 2 ^ 28 < 418 := by
    have := gd.inRange; unfold POS_LIMIT HT_INST at this; omega
  exact Nat.mod_eq_of_lt (by omega)

theorem goodDigest_leaf3_lt (gd : GoodDigest) : gd.pos.toNat / 2 ^ 28 < htN 3 := by
  change gd.pos.toNat / 2 ^ 28 < 418
  have := gd.inRange; unfold POS_LIMIT HT_INST at this; omega

private theorem x49_encode_lt (gd : GoodDigest) {c : Nat} (hc : c < HMSG_CARRY_T) (fb : HMsgFiber) :
    fb.1.val + T_GATE * (gd.pos.toNat / 2 ^ 28 + htN 3 * c) < HMSG_X49_LIM := by
  have hlf : gd.pos.toNat / 2 ^ 28 < htN 3 := goodDigest_leaf3_lt gd
  have hq : gd.pos.toNat / 2 ^ 28 + htN 3 * c < htN 3 * HMSG_CARRY_T := by
    have : htN 3 * c + htN 3 ≤ htN 3 * HMSG_CARRY_T := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
    omega
  have h1 : T_GATE * (gd.pos.toNat / 2 ^ 28 + htN 3 * c) + T_GATE ≤ T_GATE * (htN 3 * HMSG_CARRY_T) := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq
  have h2 : T_GATE * (htN 3 * HMSG_CARRY_T) = HMSG_X49_LIM := by unfold HMSG_X49_LIM; ring
  have hfb := fb.1.isLt
  omega

private theorem hMsgX49_encode (gd : GoodDigest) {c : Nat} (hc : c < HMSG_CARRY_T) (fb : HMsgFiber) :
    hMsgX49 (encodeGoodHMsgCarry gd c fb) = fb.1.val + T_GATE * (gd.pos.toNat / 2 ^ 28 + htN 3 * c) := by
  set x := fb.1.val + T_GATE * (gd.pos.toNat / 2 ^ 28 + htN 3 * c)
  have hx49 : x < 2 ^ 49 := lt_trans (x49_encode_lt gd hc fb) hmsgX49Lim_lt
  have hlo : extractX49Lo36 (encodeGoodHMsgCarry gd c fb) = BitVec.ofNat 36 (x % 2 ^ 36) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun v : BitVec 64 => v.getLsbD (28 + i))
      (bv256_extract_w0 (packW0 (gd.pos.toNat % 2 ^ 28) (x % 2 ^ 36))
        (packW1 gd.leaves gd.uIdx (x / 2 ^ 36))
        (packRankWord fb.2.1 (fun j => gd.ranks ⟨j.val, by change j.val < 8; omega⟩))
        (packRankWord fb.2.2 (fun j => gd.ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩)))
    simp only [hMsgW0, packW0, extractX49Lo36, encodeGoodHMsgCarry, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_cast, BitVec.getLsbD_append, Nat.zero_add,
      show 28 + i < 64 by omega, hi, decide_true, Bool.true_and, show ¬ (28 + i < 28) by omega,
      ↓reduceIte, show 28 + i - 28 = i by omega] at h0 ⊢
    exact h0
  have hhi : extractX49Hi13 (encodeGoodHMsgCarry gd c fb) = BitVec.ofNat 13 (x / 2 ^ 36) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 := congrArg (fun v : BitVec 64 => v.getLsbD (51 + i))
      (bv256_extract_w1 (packW0 (gd.pos.toNat % 2 ^ 28) (x % 2 ^ 36))
        (packW1 gd.leaves gd.uIdx (x / 2 ^ 36))
        (packRankWord fb.2.1 (fun j => gd.ranks ⟨j.val, by change j.val < 8; omega⟩))
        (packRankWord fb.2.2 (fun j => gd.ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩)))
    rw [packW1, getLsbD_bitVecOfFn 64 _ (51 + i) (by omega)] at h1
    simp only [hMsgW1, extractX49Hi13, encodeGoodHMsgCarry, BitVec.getLsbD_extractLsb',
      show 51 + i < 64 by omega, hi, decide_true, Bool.true_and,
      show ¬ (51 + i < 48) by omega, show ¬ (51 + i < 51) by omega,
      ↓reduceDIte, ↓reduceIte, show 64 + (51 + i) = 115 + i by omega, show 51 + i - 51 = i by omega] at h1 ⊢
    change (bv256OfWords (packW0 (gd.pos.toNat % 2 ^ 28) (x % 2 ^ 36))
      (packW1 gd.leaves gd.uIdx (x / 2 ^ 36))
      (packRankWord fb.2.1 (fun j => gd.ranks ⟨j.val, by change j.val < 8; omega⟩))
      (packRankWord fb.2.2 (fun j => gd.ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩))).getLsbD (115 + i) =
      (BitVec.ofNat 13 (x / 2 ^ 36)).getLsbD i
    rw [packW1]
    rw [h1, BitVec.getLsbD_ofNat]; simp [hi]
  unfold hMsgX49
  rw [hlo, hhi, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
    Nat.mod_eq_of_lt (by omega : x / 2 ^ 36 < 2 ^ 13),
    Nat.add_comm, Nat.div_add_mod]

private theorem extractPosLo28_encode (gd : GoodDigest) (c : Nat) (fb : HMsgFiber) :
    (extractPosLo28 (encodeGoodHMsgCarry gd c fb)).toNat = gd.pos.toNat % 2 ^ 28 := by
  have heq : extractPosLo28 (encodeGoodHMsgCarry gd c fb) = BitVec.ofNat 28 (gd.pos.toNat % 2 ^ 28) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun v : BitVec 64 => v.getLsbD i)
      (bv256_extract_w0 (packW0 (gd.pos.toNat % 2 ^ 28) ((fb.1.val + T_GATE * (gd.pos.toNat / 2 ^ 28 + htN 3 * c)) % 2 ^ 36))
        (packW1 gd.leaves gd.uIdx ((fb.1.val + T_GATE * (gd.pos.toNat / 2 ^ 28 + htN 3 * c)) / 2 ^ 36))
        (packRankWord fb.2.1 (fun j => gd.ranks ⟨j.val, by change j.val < 8; omega⟩))
        (packRankWord fb.2.2 (fun j => gd.ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩)))
    simp only [hMsgW0, packW0, extractPosLo28, encodeGoodHMsgCarry, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_cast, BitVec.getLsbD_append, Nat.zero_add,
      show i < 64 by omega, hi, decide_true, Bool.true_and, ↓reduceIte] at h0 ⊢
    exact h0
  rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]

private theorem extractRank_encodeCarry (gd : GoodDigest) (c : Nat) (fb : HMsgFiber) :
    extractRank (encodeGoodHMsgCarry gd c fb) = gd.ranks := by
  set a := encodeGoodHMsgCarry gd c fb
  have hw2 : hMsgW2 a = packRankWord fb.2.1 (fun j => gd.ranks ⟨j.val, by change j.val < 8; omega⟩) := bv256_extract_w2 _ _ _ _
  have hw3 : hMsgW3 a = packRankWord fb.2.2 (fun j => gd.ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩) := bv256_extract_w3 _ _ _ _
  funext s
  have hs8 : s.val < 8 := s.isLt
  apply Fin.ext
  unfold extractRank
  by_cases hs : s.val < 4
  · simp only [hs, ↓reduceIte, hw2]
    exact packRankWord_mod_digit fb.2.1 (fun j => gd.ranks ⟨j.val, by change j.val < 8; omega⟩) ⟨s.val, hs⟩
  · simp only [hs, ↓reduceIte, hw3]
    have hsub : s.val - 4 < 4 := by omega
    have h := packRankWord_mod_digit fb.2.2 (fun j => gd.ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩) ⟨s.val - 4, hsub⟩
    simpa [show s.val - 4 + 4 = s.val by omega] using h

private theorem nat_eq_of_testBit_lt {x y n : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : ∀ k < n, x.testBit k = y.testBit k) : x = y := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < n
  · exact h k hk
  · have h1 : x.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    have h2 : y.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h1, h2]

theorem decodeHMsgCarry_encodeGoodHMsgCarry (gd : GoodDigest) {c : Nat} (hc : c < HMSG_CARRY_T)
    (fb : HMsgFiber) : decodeHMsgCarry (encodeGoodHMsgCarry gd c fb) = some (gd, c) := by
  set a := encodeGoodHMsgCarry gd c fb
  have hxEq := hMsgX49_encode gd hc fb
  have hxLt : hMsgX49 a < HMSG_X49_LIM := by rw [hxEq]; exact x49_encode_lt gd hc fb
  have hw1 : hMsgW1 a = packW1 gd.leaves gd.uIdx ((fb.1.val + T_GATE * (gd.pos.toNat / 2 ^ 28 + htN 3 * c)) / 2 ^ 36) :=
    bv256_extract_w1 _ _ _ _
  have hw2 : hMsgW2 a = packRankWord fb.2.1 (fun j => gd.ranks ⟨j.val, by change j.val < 8; omega⟩) :=
    bv256_extract_w2 _ _ _ _
  have hw3 : hMsgW3 a = packRankWord fb.2.2 (fun j => gd.ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩) :=
    bv256_extract_w3 _ _ _ _
  have hlim2 : (hMsgW2 a).toNat < BGS_LIM4 := by rw [hw2]; exact packRankWord_lt_lim _ _
  have hlim3 : (hMsgW3 a).toNat < BGS_LIM4 := by rw [hw3]; exact packRankWord_lt_lim _ _
  have hlf : gd.pos.toNat / 2 ^ 28 < htN 3 := goodDigest_leaf3_lt gd
  have hqEq : hMsgX49 a / T_GATE = gd.pos.toNat / 2 ^ 28 + htN 3 * c := by
    rw [hxEq, Nat.add_mul_div_left _ _ (by decide : 0 < T_GATE), Nat.div_eq_of_lt fb.1.isLt, Nat.zero_add]
  have hlfEq : (hMsgX49 a / T_GATE) % htN 3 = gd.pos.toNat / 2 ^ 28 := by
    rw [hqEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlf]
  have hcyEq : (hMsgX49 a / T_GATE) / htN 3 = c := by
    rw [hqEq, Nat.add_mul_div_left _ _ (by decide : 0 < htN 3), Nat.div_eq_of_lt hlf, Nat.zero_add]
  have hpos : BitVec.ofNat 37 ((extractPosLo28 a).toNat + ((hMsgX49 a / T_GATE) % htN 3) * 2 ^ 28) = gd.pos := by
    rw [extractPosLo28_encode, hlfEq]
    apply BitVec.eq_of_toNat_eq
    have hrec : gd.pos.toNat % 2 ^ 28 + gd.pos.toNat / 2 ^ 28 * 2 ^ 28 = gd.pos.toNat := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.div_add_mod]
    rw [BitVec.toNat_ofNat, hrec, Nat.mod_eq_of_lt gd.pos.isLt]
  have huIdx : extractUIdx a = gd.uIdx := by
    apply Fin.ext
    apply nat_eq_of_testBit_lt (n := 3) (extractUIdx a).isLt gd.uIdx.isLt
    intro k hk
    have h1 := congrArg (fun v : BitVec 64 => v.getLsbD (48 + k)) hw1
    rw [packW1, getLsbD_bitVecOfFn 64 _ (48 + k) (by omega)] at h1
    simp only [hMsgW1, BitVec.getLsbD_extractLsb', show 48 + k < 64 by omega,
      decide_true, Bool.true_and, show ¬ (48 + k < 48) by omega, show 48 + k < 51 by omega,
      ↓reduceDIte, ↓reduceIte, show 64 + (48 + k) = 112 + k by omega, show 48 + k - 48 = k by omega] at h1
    change (a.extractLsb' 112 3).toNat.testBit k = (gd.uIdx).val.testBit k
    rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
    simp [hk, h1]
  have hleaves : extractLeaf a = gd.leaves := by
    funext s; apply Fin.ext
    apply nat_eq_of_testBit_lt (n := 6) (extractLeaf a s).isLt (gd.leaves s).isLt
    intro k hk
    have hs8 : s.val < 8 := s.isLt
    have h1 := congrArg (fun v : BitVec 64 => v.getLsbD (6 * s.val + k)) hw1
    rw [packW1, getLsbD_bitVecOfFn 64 _ (6 * s.val + k) (by omega)] at h1
    simp only [hMsgW1, BitVec.getLsbD_extractLsb', show 6 * s.val + k < 64 by omega,
      show 6 * s.val + k < 48 by omega, decide_true, Bool.true_and, ↓reduceDIte,
      show (6 * s.val + k) / 6 = s.val by omega, show (6 * s.val + k) % 6 = k by omega] at h1
    change (a.extractLsb' (64 + 6 * s.val) 6).toNat.testBit k = (gd.leaves s).val.testBit k
    rw [BitVec.testBit_toNat, BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and, show 64 + 6 * s.val + k = 64 + (6 * s.val + k) by omega, h1]
  unfold decodeHMsgCarry
  rw [if_pos ⟨hxLt, hlim2, hlim3⟩]
  simp only [Option.some.injEq, Prod.mk.injEq]
  exact ⟨GoodDigest.ext' hpos huIdx hleaves (extractRank_encodeCarry gd c fb), hcyEq⟩

private theorem decodeHMsgCarry_cond {a : BitVec 256} (ha : (decodeHMsgCarry a).isSome = true) :
    hMsgX49 a < HMSG_X49_LIM ∧ (hMsgW2 a).toNat < BGS_LIM4 ∧ (hMsgW3 a).toNat < BGS_LIM4 := by
  unfold decodeHMsgCarry at ha
  by_cases hc : hMsgX49 a < HMSG_X49_LIM ∧ (hMsgW2 a).toNat < BGS_LIM4 ∧ (hMsgW3 a).toNat < BGS_LIM4
  · exact hc
  · rw [if_neg hc] at ha; simp at ha

def extractHMsgCarryFiber (a : BitVec 256) (ha : (decodeHMsgCarry a).isSome = true) : HMsgFiber :=
  have hlim : (hMsgW2 a).toNat < BGS_LIM4 ∧ (hMsgW3 a).toNat < BGS_LIM4 := (decodeHMsgCarry_cond ha).2
  (⟨hMsgX49 a % T_GATE, Nat.mod_lt _ (by decide)⟩,
   ⟨(hMsgW2 a).toNat / BGS_N4, by rw [bgsLim4_eq] at hlim; exact (Nat.div_lt_iff_lt_mul bgsN4_pos).mpr hlim.1⟩,
   ⟨(hMsgW3 a).toNat / BGS_N4, by rw [bgsLim4_eq] at hlim; exact (Nat.div_lt_iff_lt_mul bgsN4_pos).mpr hlim.2⟩)

private theorem encodeGoodHMsgCarry_of_decode {a : BitVec 256} {gd : GoodDigest} {c : Nat}
    (hdec : decodeHMsgCarry a = some (gd, c)) (ha : (decodeHMsgCarry a).isSome = true) :
    encodeGoodHMsgCarry gd c (extractHMsgCarryFiber a ha) = a := by
  have hcond := decodeHMsgCarry_cond ha
  have hpair : (mkGoodDigestOfAns a, (hMsgX49 a / T_GATE) / htN 3) = (gd, c) := by
    have h1 : decodeHMsgCarry a = some (mkGoodDigestOfAns a, (hMsgX49 a / T_GATE) / htN 3) := by
      unfold decodeHMsgCarry; rw [if_pos hcond]
    exact Option.some.inj (h1.symm.trans hdec)
  have hgdEq : gd = mkGoodDigestOfAns a := (congrArg Prod.fst hpair).symm
  have hcEq : c = (hMsgX49 a / T_GATE) / htN 3 := (congrArg Prod.snd hpair).symm
  have hgdPos : gd.pos.toNat = (extractPosLo28 a).toNat + ((hMsgX49 a / T_GATE) % htN 3) * 2 ^ 28 := by
    rw [hgdEq]
    dsimp only [mkGoodDigestOfAns]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have hlo := (extractPosLo28 a).isLt
    have hlf : (hMsgX49 a / T_GATE) % htN 3 < htN 3 := Nat.mod_lt _ (by decide)
    have h1 : (hMsgX49 a / T_GATE) % htN 3 * 2 ^ 28 + 2 ^ 28 ≤ htN 3 * 2 ^ 28 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlf
    have h2 : htN 3 * 2 ^ 28 ≤ 2 ^ 37 := by decide
    omega
  have hgdLeaves : gd.leaves = extractLeaf a := by rw [hgdEq]; rfl
  have hgdUIdx : gd.uIdx = extractUIdx a := by rw [hgdEq]; rfl
  have hgdRanks : gd.ranks = extractRank a := by rw [hgdEq]; rfl
  have hposLo : gd.pos.toNat % 2 ^ 28 = (extractPosLo28 a).toNat := by
    rw [hgdPos, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (extractPosLo28 a).isLt]
  have hposHi : gd.pos.toNat / 2 ^ 28 = (hMsgX49 a / T_GATE) % htN 3 := by
    rw [hgdPos, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (extractPosLo28 a).isLt, Nat.zero_add]
  have hxRec : hMsgX49 a % T_GATE + T_GATE * (gd.pos.toNat / 2 ^ 28 + htN 3 * c) = hMsgX49 a := by
    rw [hposHi, hcEq, Nat.add_comm ((hMsgX49 a / T_GATE) % htN 3), Nat.div_add_mod, Nat.add_comm, Nat.div_add_mod]
  have hxMod : hMsgX49 a % 2 ^ 36 = (extractX49Lo36 a).toNat := by
    unfold hMsgX49
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (extractX49Lo36 a).isLt]
  have hxDiv : hMsgX49 a / 2 ^ 36 = (extractX49Hi13 a).toNat := by
    unfold hMsgX49
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (extractX49Lo36 a).isLt, Nat.zero_add]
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
      rw [extractX49Lo36, BitVec.getLsbD_extractLsb']
      simp [show i - 28 < 36 by omega, show 28 + (i - 28) = i by omega]
  · rw [encodeGoodHMsgCarry, bv256_extract_w1]
    dsimp only [extractHMsgCarryFiber]
    rw [hxRec, hxDiv, hgdLeaves, hgdUIdx]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [packW1, getLsbD_bitVecOfFn 64 _ i hi]
    simp only [hMsgW1, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h48 : i < 48
    · simp only [h48, ↓reduceDIte, extractLeaf]
      change (a.extractLsb' (64 + 6 * (i / 6)) 6).getLsbD (i % 6) = a.getLsbD (64 + i)
      rw [BitVec.getLsbD_extractLsb']
      simp [Nat.mod_lt _ (by decide : 0 < 6), show 64 + 6 * (i / 6) + i % 6 = 64 + i by omega]
    · by_cases h51 : i < 51
      · simp only [h48, ↓reduceDIte, h51, ↓reduceIte, extractUIdx]
        change (a.extractLsb' 112 3).getLsbD (i - 48) = a.getLsbD (64 + i)
        rw [BitVec.getLsbD_extractLsb']
        simp [show i - 48 < 3 by omega, show 112 + (i - 48) = 64 + i by omega]
      · simp only [h48, ↓reduceDIte, h51, ↓reduceIte, BitVec.testBit_toNat, extractX49Hi13,
          BitVec.getLsbD_extractLsb', show i - 51 < 13 by omega, decide_true, Bool.true_and,
          show 115 + (i - 51) = 64 + i by omega]
  · rw [encodeGoodHMsgCarry, bv256_extract_w2]
    apply BitVec.eq_of_toNat_eq
    rw [packRankWord_toNat, hgdRanks]
    dsimp only [extractHMsgCarryFiber]
    have hrec : wordNat BGS_NP 4 (fun i => if h : i < 4 then (extractRank a ⟨i, by change i < 8; omega⟩).val else 0) =
        (hMsgW2 a).toNat % BGS_N4 := by
      conv_rhs => rw [← wordNat_reconstruct BGS_NP 4 ((hMsgW2 a).toNat % BGS_N4) bgsNP_pos
        (by rw [← bgsN4_eq]; exact Nat.mod_lt _ bgsN4_pos)]
      unfold wordNat
      apply Finset.sum_congr rfl; intro i hi
      have hi' : i < 4 := Finset.mem_range.mp hi
      simp [hi', extractRank]
    rw [hrec, Nat.mul_comm, Nat.div_add_mod]
  · rw [encodeGoodHMsgCarry, bv256_extract_w3]
    apply BitVec.eq_of_toNat_eq
    rw [packRankWord_toNat, hgdRanks]
    dsimp only [extractHMsgCarryFiber]
    have hrec : wordNat BGS_NP 4 (fun i => if h : i < 4 then (extractRank a ⟨i + 4, by change i + 4 < 8; omega⟩).val else 0) =
        (hMsgW3 a).toNat % BGS_N4 := by
      conv_rhs => rw [← wordNat_reconstruct BGS_NP 4 ((hMsgW3 a).toNat % BGS_N4) bgsNP_pos
        (by rw [← bgsN4_eq]; exact Nat.mod_lt _ bgsN4_pos)]
      unfold wordNat
      apply Finset.sum_congr rfl; intro i hi
      have hi' : i < 4 := Finset.mem_range.mp hi
      simp [hi', extractRank, show ¬ (i + 4 < 4) by omega]
    rw [hrec, Nat.mul_comm, Nat.div_add_mod]

private theorem extractHMsgCarryFiber_encode (gd : GoodDigest) {c : Nat} (hc : c < HMSG_CARRY_T)
    (fb : HMsgFiber) (ha : (decodeHMsgCarry (encodeGoodHMsgCarry gd c fb)).isSome = true) :
    extractHMsgCarryFiber (encodeGoodHMsgCarry gd c fb) ha = fb := by
  rcases fb with ⟨gate, q2, q3⟩
  let a := encodeGoodHMsgCarry gd c (gate, q2, q3)
  have hw2 : hMsgW2 a = packRankWord q2 (fun j => gd.ranks ⟨j.val, by change j.val < 8; omega⟩) := bv256_extract_w2 _ _ _ _
  have hw3 : hMsgW3 a = packRankWord q3 (fun j => gd.ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩) := bv256_extract_w3 _ _ _ _
  change extractHMsgCarryFiber a ha = (gate, q2, q3)
  unfold extractHMsgCarryFiber
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply Fin.ext; dsimp only
    rw [hMsgX49_encode gd hc (gate, q2, q3), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt gate.isLt]
  · apply Fin.ext; simp only [hw2]; exact packRankWord_div q2 _
  · apply Fin.ext; simp only [hw3]; exact packRankWord_div q3 _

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
    (`∀ lf < 416, targetFn lf < HMSG_CARRY_T`): every `GoodDigest` has exact multiplicity `HMSG_MULT`! -/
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

theorem card_decodeHMsgTarget_some_eq_mult (targetFn : Nat → Nat)
    (ht : ∀ lf < htN 3, targetFn lf < HMSG_CARRY_T) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHMsgTarget targetFn a).isSome)).card =
      HT_INST * 2 ^ 51 * BGS_NP ^ 8 * HMSG_MULT := by
  rw [← Fintype.card_subtype]
  let i1 : Fintype GoodDigest := inferInstance
  let i2 : Fintype HMsgFiber := inferInstance
  let instP : Fintype (GoodDigest × HMsgFiber) := @instFintypeProd _ _ i1 i2
  have hprod : @Fintype.card (GoodDigest × HMsgFiber) instP =
      @Fintype.card GoodDigest i1 * @Fintype.card HMsgFiber i2 :=
    @Fintype.card_prod _ _ i1 i2
  rw [@Fintype.card_congr _ _ _ instP (decodeHMsgTargetEquiv targetFn ht), hprod, card_goodDigest, card_hMsgFiber]

private theorem hmsg_card_arith :
    HT_INST * 2 ^ 51 * BGS_NP ^ 8 * HMSG_MULT = T_GATE * HT_INST * 2 ^ 51 * BGS_Q4 ^ 2 * BGS_NP ^ 8 := by
  unfold HMSG_MULT; ring

theorem card_decodeHMsgTarget_some (targetFn : Nat → Nat)
    (ht : ∀ lf < htN 3, targetFn lf < HMSG_CARRY_T) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHMsgTarget targetFn a).isSome)).card =
      T_GATE * HT_INST * 2 ^ 51 * BGS_Q4 ^ 2 * BGS_NP ^ 8 :=
  (card_decodeHMsgTarget_some_eq_mult targetFn ht).trans hmsg_card_arith

theorem card_decodeHMsgTarget_fiber (targetFn : Nat → Nat)
    (ht : ∀ lf < htN 3, targetFn lf < HMSG_CARRY_T) (gd : GoodDigest) :
    (Finset.univ.filter (fun a : BitVec 256 => decodeHMsgTarget targetFn a = some gd)).card = HMSG_MULT := by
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
    HMSG_MULT • @Finset.sum GoodDigest α _ (@Finset.univ GoodDigest instGD) g := by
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

/-! ### 3. Variable-Capacity BGS-CC Suffix DP & Lexicographic Unranking (`N = 27567`) -/

abbrev BgsDigits := Fin 7 → Fin 10

def bgsSum (v : BgsDigits) : Nat := ∑ j : Fin 7, (v j).val

def bgsValid (v : BgsDigits) : Prop :=
  (∀ j : Fin 7, (v j).val ≤ bgsCap j.val) ∧ bgsSum v = BGS_E

instance : DecidablePred bgsValid := fun v => by
  unfold bgsValid; infer_instance

theorem bgsCap_le_nine (j : Nat) : bgsCap j ≤ 9 := by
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

theorem bgsDp_7_E : bgsDp 7 BGS_E = BGS_N := by
  rw [bgsDp_eq_fast 7 BGS_E le_rfl]; rfl

/-- Exact cardinality of suffix vectors of length `m ≤ 7` with capacities `bgsCap (7 - m + i)`. -/
theorem card_bgsSuffix_eq : ∀ (m : Nat), m ≤ 7 → ∀ (s : Nat),
    (Finset.univ.filter (fun v : Fin m → Fin 10 =>
      (∀ i : Fin m, (v i).val ≤ bgsCap (7 - m + i.val)) ∧ ∑ i : Fin m, (v i).val = s)).card =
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
    have hd6 : d < 10 := lt_of_le_of_lt (le_trans hdw (bgsCap_le_nine _)) (by decide)
    by_cases hds : d ≤ s
    · simp only [hds, ↓reduceIte, ← ih (by omega) (s - d)]
      apply Finset.card_bij (fun (v : Fin (m + 1) → Fin 10) _ => fun i : Fin m => v i.succ)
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
  rw [← bgsDp_7_E, ← h]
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

/-- Lexicographic unranking `Fin 27567 → BgsDigits`. -/
def bgsUnrank (r : Fin BGS_N) : BgsDigits :=
  fun j =>
    ⟨bgsUnrankRec 7 BGS_E r.val j,
     lt_of_le_of_lt
       (le_trans ((bgsUnrankRec_spec 7 le_rfl BGS_E r.val (by rw [bgsDp_7_E]; exact r.isLt)).1 j)
         (by simpa using bgsCap_le_nine j.val))
       (by decide)⟩

theorem bgsUnrank_cap (r : Fin BGS_N) (j : Fin 7) : (bgsUnrank r j).val ≤ bgsCap j.val := by
  simpa [bgsUnrank] using
    (bgsUnrankRec_spec 7 le_rfl BGS_E r.val (by rw [bgsDp_7_E]; exact r.isLt)).1 j

theorem bgsUnrank_sum (r : Fin BGS_N) : (∑ j : Fin 7, (bgsUnrank r j).val) = BGS_E :=
  (bgsUnrankRec_spec 7 le_rfl BGS_E r.val (by rw [bgsDp_7_E]; exact r.isLt)).2.1

theorem bgsUnrank_bgsSum (r : Fin BGS_N) : bgsSum (bgsUnrank r) = BGS_E :=
  bgsUnrank_sum r

theorem bgsUnrank_valid (r : Fin BGS_N) : bgsValid (bgsUnrank r) :=
  ⟨bgsUnrank_cap r, bgsUnrank_sum r⟩

theorem bgsUnrank_inj : Function.Injective bgsUnrank := by
  intro r1 r2 h
  apply Fin.ext
  have h1 := (bgsUnrankRec_spec 7 le_rfl BGS_E r1.val (by rw [bgsDp_7_E]; exact r1.isLt)).2.2
  have h2 := (bgsUnrankRec_spec 7 le_rfl BGS_E r2.val (by rw [bgsDp_7_E]; exact r2.isLt)).2.2
  have hfun : bgsUnrankRec 7 BGS_E r1.val = bgsUnrankRec 7 BGS_E r2.val := by
    funext j; exact congrArg Fin.val (congrFun h j)
  rw [← h1, ← h2, hfun]

/-- Bijection between `Fin 27567` and valid BGS-CC codewords `{v : BgsDigits // bgsValid v}`. -/
noncomputable def bgsUnrankEquiv : Fin BGS_N ≃ {v : BgsDigits // bgsValid v} :=
  Equiv.ofBijective
    (fun r => ⟨bgsUnrank r, bgsUnrank_valid r⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => bgsUnrank_inj (congrArg Subtype.val h),
       by rw [Fintype.card_fin, Fintype.card_subtype, card_bgsValid]⟩)

/-- `bgsRankRec` inverts `bgsUnrank` (lexicographic rank of the unranked digits). -/
private theorem bgsUnrank_val_fun (r : Fin BGS_N) :
    (fun j : Fin 7 => (bgsUnrank r j).val) = bgsUnrankRec 7 BGS_E r.val := by
  funext j; rfl

theorem bgsRankRec_bgsUnrank (r : Fin BGS_N) :
    bgsRankRec 7 BGS_E (fun j => (bgsUnrank r j).val) = r.val := by
  rw [bgsUnrank_val_fun]
  exact (bgsUnrankRec_spec 7 le_rfl BGS_E r.val (by rw [bgsDp_7_E]; exact r.isLt)).2.2

/-- A valid digit vector of lexicographic rank `r` is `bgsUnrank r`. -/
theorem bgsUnrank_of_rank (u : BgsDigits) (hu : bgsValid u) (r : Fin BGS_N)
    (h : bgsRankRec 7 BGS_E (fun j => (u j).val) = r.val) : bgsUnrank r = u := by
  obtain ⟨r', hr'⟩ : ∃ r', bgsUnrank r' = u :=
    ⟨bgsUnrankEquiv.symm ⟨u, hu⟩, congrArg Subtype.val (bgsUnrankEquiv.apply_symm_apply ⟨u, hu⟩)⟩
  have h1 := bgsRankRec_bgsUnrank r'
  rw [hr', h] at h1
  have : r' = r := Fin.ext h1.symm
  rw [← this, hr']

/-! ### 4. `D180` unranking `d180Unrank : Fin 5352 → BgsDigits` -/

/-- Unranked forest codeword: the `k`-th kept codeword in lexicographic order. -/
def d180Unrank (k : Fin BGS_NP) : BgsDigits := bgsUnrank (d180SelFin k)

theorem d180Unrank_valid (k : Fin BGS_NP) : bgsValid (d180Unrank k) := bgsUnrank_valid _

theorem d180Unrank_cap (k : Fin BGS_NP) (j : Fin 7) : (d180Unrank k j).val ≤ bgsCap j.val :=
  bgsUnrank_cap _ j

theorem d180Unrank_inj : Function.Injective d180Unrank := fun _ _ h => d180SelFin_inj (bgsUnrank_inj h)

/-- Every kept codeword is reached by exactly one index. -/
theorem d180Unrank_surj_kept (r : Fin BGS_N) (hr : pcwKeep r.val = true) :
    ∃ k, d180Unrank k = bgsUnrank r := by
  obtain ⟨k, hk⟩ := d180SelFin_surj_kept r hr
  exact ⟨k, by rw [d180Unrank, hk]⟩

end ShrincsGolfCandidate.Bgs4.Codebook
