import ShrincsGolfCandidate.Bgs4.Params
import ShrincsGolfCandidate.Bgs4.PcwMask
import ShrincsGolfCandidate.Bgs4.D180Sel
import ShrincsGolfCandidate.Bgs4.WotsCntTab
import ShrincsGolfCandidate.Bgs4.Security.WaveD.HitMult
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# `S = 2,899 B` Codebooks (EXT-6 port of the Wave D 2,925 B `Codebook.lean`)

1. Shared 1D sliding-window convolution `convWin` and bounded-radix cardinality `card_fin_sum_eq` (unchanged).
2. Direct-rank WOTS+C, hit `489 / 2^136`: `A = ans[0, 136)`, accept iff `A < T · 489 · N_HTX`, carry `A / M`,
   codeword `unrankWotsX l (A % N_HTX)` (table-driven lexicographic unrank, `≤ 1` step-1 digit); exact counts
   (`decide +kernel` on the proven DP): layers 0, 1 `(20, 65, 524)`: `N_HTX_0 = 3322680921384263066808867597085975`;
   layers 2, 3 `(22, 43, 402)`: `N_HTX_2 = N_HTX_3 = 3361878186677697584292042842708536`; `card = 489 · N_HTX · 2^120`.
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

/-! ### 1. Direct-rank WOTS+C with `489 / 2^136` Hit Multiplicity (`Fin 24 → Fin 80`)

`H_wots` decoder: `A = w0 + 2^64·w1' = ans[0, 136)` (`hWotsA`), `M = 489 · N_HTX l` (`drM`). Accept iff
`A < T · M`; the carry is `A / M` and the codeword is `unrankWotsX l (A % N_HTX l)`, the table-driven
lexicographic unrank (`wotsCnt`, `drScanDigit`, `drUnrankList`) over the `N_HTX l` valid codewords with at most one
digit equal to `w - 2` (`wotsStep1Count ≤ 1`). The copy index `(A / N_HTX l) % 489` is not used. -/

abbrev WotsDigits := Fin 24 → Fin 80

def wotsSum (v : WotsDigits) : Nat := ∑ i : Fin 24, (v i).val

theorem htL_eq_l0_add_l1_add_one (l : Nat) : htL l = htL0 l + htL1 l + 1 := by
  match l with
  | 0 | 1 | 2 => decide
  | _ + 3 => simp [htL, htL0, htL1]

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

theorem htW0_pos (l : Nat) : 0 < htW0 l := pow_pos (htW_pos l) _
theorem htW1_pos (l : Nat) : 0 < htW1 l := pow_pos (htW_pos l) _

/-- Valid layer-`l` WOTS+C codewords: digits `< htW l`, zero at `i ≥ htL l`, digit sum `htV l`. -/
def wotsValid (l : Nat) (v : WotsDigits) : Prop :=
  (∀ i : Fin 24, (v i).val < htW l) ∧ (∀ i : Fin 24, htL l ≤ i.val → (v i).val = 0) ∧
    wotsSum v = htV l

instance (l : Nat) : DecidablePred (wotsValid l) := fun v => by
  unfold wotsValid; infer_instance

/-- Natural-number view of a digit vector (`0` outside `Fin 24`). -/
def wotsNat (v : WotsDigits) (i : Nat) : Nat := if h : i < 24 then (v ⟨i, h⟩).val else 0

/-- Number of the first `htL l` digits equal to `htW l - 2` (chains whose signature node is a raw
    129-bit step-1 output). -/
def wotsStep1Count (l : Nat) (v : WotsDigits) : Nat :=
  ∑ i : Fin 24, if i.val < htL l ∧ (v i).val = htW l - 2 then 1 else 0

/-- Accepted layer-`l` codewords: valid and at most one step-1 digit. -/
def wotsValidX (l : Nat) (v : WotsDigits) : Prop := wotsValid l v ∧ wotsStep1Count l v ≤ 1

instance (l : Nat) : DecidablePred (wotsValidX l) := fun v => by
  unfold wotsValidX; infer_instance

/-- First `H_wots` word `w0 = ans[0..63]`. -/
def hWotsW0 (ans : BitVec 256) : BitVec 64 := ans.extractLsb' 0 64
/-- Second `H_wots` word `w1' = ans[64..135]` (`72` bits = `word1` + low 8 bits of `word2`). -/
def hWotsW1 (ans : BitVec 256) : BitVec 72 := ans.extractLsb' 64 72

/-- Exact per-layer accepted WOTS+C codeword counts (valid, `≤ 1` digit equal to `w - 2`):
    layers 0, 1: `(20, 65, 524)`; layers 2, 3: `(22, 43, 402)` (`N_HTX_3 = N_HTX_2`). -/
def N_HTX_0 : Nat := 3322680921384263066808867597085975
def N_HTX_2 : Nat := 3361878186677697584292042842708536
def N_HTX_3 : Nat := 3361878186677697584292042842708536

def N_HTX (l : Nat) : Nat :=
  if l = 0 then N_HTX_0 else if l = 1 then N_HTX_0 else if l = 2 then N_HTX_2 else N_HTX_3

/-- Direct-rank answer value `A = w0 + 2^64 · w1' = ans[0, 136)`. -/
def hWotsA (ans : BitVec 256) : Nat := (hWotsW0 ans).toNat + 2 ^ 64 * (hWotsW1 ans).toNat

/-- Per-carry block `M = 489 · N_HTX l`. -/
def drM (l : Nat) : Nat := WOTS_HIT_K * N_HTX l

/-- Count table `C[k][s][b]` (`WotsCntTab` row `k`, little-endian 128-bit entry `2s + b`); it equals
    `Σ_{c ≤ b} dpCnt w (w-2) k c s` for `k < L`, `s ≤ V`, `b ≤ 1` (`wotsCnt_eq_cntD`). -/
def wotsCnt (l k s b : Nat) : Nat :=
  ((if l < 2 then WotsCntTab.wotsCntRow01 k else WotsCntTab.wotsCntRow23 k) >>> (128 * (2 * s + b))) % 2 ^ 128

/-- One digit of the table-driven unrank (`k` digits follow, remaining sum `s`, step-1 budget `b`): scan
    `d = 0, 1, …`, take `d` when `r < C`, and take the last candidate `min (w-1) s` without a test. -/
def drScanDigit (l k s b : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, d, r => (d, r)
  | fuel + 1, d, r =>
      if d = s ∨ d = htW l - 1 then (d, r)
      else
        let cnt := if d = htW l - 2 then (if b = 0 then 0 else wotsCnt l k (s - d) (b - 1)) else wotsCnt l k (s - d) b
        if r < cnt then (d, r) else drScanDigit l k s b fuel (d + 1) (r - cnt)

/-- Table-driven lexicographic unrank of `r` among the `n`-digit suffixes (sum `s`, budget `b`). -/
def drUnrankList (l : Nat) : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | n + 1, s, b, r =>
      let dr := drScanDigit l n s b (htW l) 0 r
      dr.1 :: drUnrankList l n (s - dr.1) (if dr.1 = htW l - 2 then b - 1 else b) dr.2

/-- Layer-`l` codeword of rank `r < N_HTX l` (lexicographic over `wotsValidX l`). -/
def unrankWotsX (l r : Nat) : WotsDigits :=
  fun i => ⟨min ((drUnrankList l (htL l) (htV l) 1 r).getD i.val 0) 79, by omega⟩

/-- Direct-rank `H_wots` decoder: returns `(v, carry)` with `wotsValidX l v` and `carry < htCarryT l`. -/
def decodeHWotsCarry (l : Nat) (ans : BitVec 256) : Option (WotsDigits × Nat) :=
  if hWotsA ans < htCarryT l * drM l then some (unrankWotsX l (hWotsA ans % N_HTX l), hWotsA ans / drM l) else none

/-- Target-carry `H_wots` decoder (used by signer for `targetCarry = auth0Carry l auth0`):
    accepts iff `decodeHWotsCarry l ans = some (v, targetCarry)`. -/
def decodeHWotsTarget (l targetCarry : Nat) (ans : BitVec 256) : Option WotsDigits :=
  match decodeHWotsCarry l ans with
  | some (v, c) => if c = targetCarry then some v else none
  | none => none

theorem decodeHWotsTarget_some_iff (l c : Nat) (ans : BitVec 256) (v : WotsDigits) :
    decodeHWotsTarget l c ans = some v ↔ decodeHWotsCarry l ans = some (v, c) := by
  unfold decodeHWotsTarget
  cases hd : decodeHWotsCarry l ans with
  | none => simp
  | some p =>
    rcases p with ⟨v', c'⟩
    by_cases he : c' = c
    · subst he; simp
    · simp [he]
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
    simp [List.getElem?_replicate, show s < b by omega]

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
  by_cases hbs : b ≤ s <;> simp only [hbs, ↓reduceIte] <;> omega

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
      simp [dpRows, dpCnt, List.getD_eq_getElem?_getD, List.getElem?_replicate,
        show s' < V by omega, show s' + 1 < V + 1 by omega]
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

private theorem dpRows_eval_0 :
    (dpRows 65 63 524 20).1.getD 524 0 + (dpRows 65 63 524 20).2.getD 524 0 = N_HTX_0 := by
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

private theorem dpCnt_num_0 : dpCnt 65 63 20 0 524 + dpCnt 65 63 20 1 524 = N_HTX_0 := by
  have h := (dpRows_spec 65 63 524 (by decide) (by decide) 20).2.2 524 le_rfl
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
    rw [show htW 0 = 65 from rfl, show htL 0 = 20 from rfl, show htV 0 = 524 from rfl,
      show (65 : Nat) - 2 = 63 from rfl, show N_HTX 0 = N_HTX_0 from rfl]
    exact dpCnt_num_0
  | 1 =>
    rw [show htW 1 = 65 from rfl, show htL 1 = 20 from rfl, show htV 1 = 524 from rfl,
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

/-! #### Direct-rank unrank: count-table certificate, digit scan, rank bijection -/

/-- Semantic count `Σ_{c ≤ b} dpCnt w (w-2) k c s`: `k`-digit vectors with sum `s` and at most `b` digits
    equal to `w - 2`. -/
def wotsCntD (l k s b : Nat) : Nat := ∑ c ∈ Finset.range (b + 1), dpCnt (htW l) (htW l - 2) k c s

/-- Valid completions of a prefix whose next digit is `d` (`k` digits follow, sum `s`, budget `b`). -/
def wotsBr (l k s b d : Nat) : Nat :=
  if d ≤ s then (if d = htW l - 2 then (if b = 0 then 0 else wotsCntD l k (s - d) (b - 1))
    else wotsCntD l k (s - d) b) else 0

/-- Lexicographic rank of an `n`-digit suffix (sum `s`, budget `b`). -/
def drRankList (l : Nat) : Nat → Nat → Nat → List Nat → Nat
  | 0, _, _, _ => 0
  | n + 1, s, b, ds =>
    (∑ e ∈ Finset.range (ds.headD 0), wotsBr l n s b e) +
      drRankList l n (s - ds.headD 0) (if ds.headD 0 = htW l - 2 then b - 1 else b) ds.tail

/-- Lexicographic rank of a layer-`l` codeword (the inverse of `unrankWotsX` on `wotsValidX l`). -/
def rankWotsX (l : Nat) (v : WotsDigits) : Nat :=
  drRankList l (htL l) (htV l) 1 ((List.range (htL l)).map (wotsNat v))

theorem drRankList_cons (l n s b d : Nat) (ds : List Nat) :
    drRankList l (n + 1) s b (d :: ds) =
      (∑ e ∈ Finset.range d, wotsBr l n s b e) +
        drRankList l n (s - d) (if d = htW l - 2 then b - 1 else b) ds := rfl

/-- Count-table row packing: entry `2s` is `x_s` (`b = 0`), entry `2s + 1` is `x_s + y_s` (`b = 1`). -/
def packRow : List Nat → List Nat → Nat
  | x :: xs, y :: ys => x + 2 ^ 128 * ((x + y) + 2 ^ 128 * packRow xs ys)
  | _, _ => 0

/-- Every packed entry fits in 128 bits. -/
def packRowOK : List Nat → List Nat → Bool
  | x :: xs, y :: ys => decide (x + y < 2 ^ 128) && packRowOK xs ys
  | _, _ => true

/-- Count-table certificate (layers 0-1): row `k` is the packed DP row `dpRows 65 63 524 k`. -/
theorem wotsCntRow01_eq : (List.range 20).all (fun k => WotsCntTab.wotsCntRow01 k ==
    packRow (dpRows 65 63 524 k).1 (dpRows 65 63 524 k).2) = true := by
  decide +kernel

/-- Count-table certificate (layers 2-3): row `k` is the packed DP row `dpRows 43 41 402 k`. -/
theorem wotsCntRow23_eq : (List.range 22).all (fun k => WotsCntTab.wotsCntRow23 k ==
    packRow (dpRows 43 41 402 k).1 (dpRows 43 41 402 k).2) = true := by
  decide +kernel

theorem dpRows01_ok : (List.range 20).all (fun k =>
    packRowOK (dpRows 65 63 524 k).1 (dpRows 65 63 524 k).2) = true := by
  decide +kernel

theorem dpRows23_ok : (List.range 22).all (fun k =>
    packRowOK (dpRows 43 41 402 k).1 (dpRows 43 41 402 k).2) = true := by
  decide +kernel

theorem packRow_entry : ∀ (xs ys : List Nat) (s b : Nat), xs.length = ys.length → s < xs.length →
    b ≤ 1 → packRowOK xs ys = true →
    (packRow xs ys >>> (128 * (2 * s + b))) % 2 ^ 128 =
      if b = 0 then xs.getD s 0 else xs.getD s 0 + ys.getD s 0 := by
  intro xs
  induction xs with
  | nil => intro ys s b _ hs; simp at hs
  | cons x xs ih =>
    intro ys s b hl hs hb hok
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [packRowOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨hxy, hok⟩ := hok
      have hx : x < 2 ^ 128 := lt_of_le_of_lt (Nat.le_add_right x y) hxy
      have hP : packRow (x :: xs) (y :: ys) = x + 2 ^ 128 * ((x + y) + 2 ^ 128 * packRow xs ys) := rfl
      rw [Nat.shiftRight_eq_div_pow, hP]
      cases s with
      | zero =>
        rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
        · simp only [Nat.mul_zero, Nat.add_zero, pow_zero, Nat.div_one, ↓reduceIte, List.getD_cons_zero]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
        · simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, one_ne_zero, ↓reduceIte, List.getD_cons_zero]
          rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, Nat.zero_add,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hxy]
      | succ s =>
        have ih' := ih ys s b (by simpa using hl) (by simpa using hs) hb hok
        rw [Nat.shiftRight_eq_div_pow] at ih'
        have hdiv : (x + 2 ^ 128 * ((x + y) + 2 ^ 128 * packRow xs ys)) / 2 ^ (128 * (2 * (s + 1) + b)) =
            packRow xs ys / 2 ^ (128 * (2 * s + b)) := by
          rw [show 128 * (2 * (s + 1) + b) = 128 + (128 + 128 * (2 * s + b)) by ring, pow_add, pow_add,
            ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx, Nat.zero_add,
            Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hxy, Nat.zero_add]
        rw [hdiv, ih']
        simp only [List.getD_cons_succ]

private theorem wotsCnt_row_eq (w β V L k s b : Nat) (row : Nat → Nat) (hw : 0 < w) (hβ : β < w)
    (hrow : (List.range L).all (fun k => row k == packRow (dpRows w β V k).1 (dpRows w β V k).2) = true)
    (hok : (List.range L).all (fun k => packRowOK (dpRows w β V k).1 (dpRows w β V k).2) = true)
    (hk : k < L) (hs : s ≤ V) (hb : b ≤ 1) :
    (row k >>> (128 * (2 * s + b))) % 2 ^ 128 = ∑ c ∈ Finset.range (b + 1), dpCnt w β k c s := by
  have h1 := List.all_eq_true.mp hrow k (List.mem_range.mpr hk)
  have h2 := List.all_eq_true.mp hok k (List.mem_range.mpr hk)
  rw [beq_iff_eq] at h1
  obtain ⟨hl0, hl1, hget⟩ := dpRows_spec w β V hw hβ k
  rw [h1, packRow_entry _ _ s b (by rw [hl0, hl1]) (by rw [hl0]; omega) hb h2]
  obtain ⟨g0, g1⟩ := hget s hs
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · rw [if_pos rfl, g0]; simp
  · rw [if_neg one_ne_zero, g0, g1]; simp [Finset.sum_range_succ]

/-- The count table is the DP count: `C[k][s][b] = Σ_{c ≤ b} dpCnt w (w-2) k c s` inside the table. -/
theorem wotsCnt_eq_cntD {l k s b : Nat} (hk : k < htL l) (hs : s ≤ htV l) (hb : b ≤ 1) :
    wotsCnt l k s b = wotsCntD l k s b := by
  unfold wotsCnt wotsCntD
  match l with
  | 0 =>
    rw [if_pos (by decide)]
    exact wotsCnt_row_eq 65 63 524 20 k s b _ (by decide) (by decide) wotsCntRow01_eq dpRows01_ok hk hs hb
  | 1 =>
    rw [if_pos (by decide)]
    exact wotsCnt_row_eq 65 63 524 20 k s b _ (by decide) (by decide) wotsCntRow01_eq dpRows01_ok hk hs hb
  | 2 =>
    rw [if_neg (by decide)]
    exact wotsCnt_row_eq 43 41 402 22 k s b _ (by decide) (by decide) wotsCntRow23_eq dpRows23_ok hk hs hb
  | l + 3 =>
    rw [if_neg (by omega)]
    exact wotsCnt_row_eq 43 41 402 22 k s b _ (by decide) (by decide) wotsCntRow23_eq dpRows23_ok hk hs hb

theorem wotsCntD_zero (l s b : Nat) : wotsCntD l 0 s b = if s = 0 then 1 else 0 := by
  unfold wotsCntD
  rw [Finset.sum_range_succ']
  have hz : ∑ c ∈ Finset.range b, dpCnt (htW l) (htW l - 2) 0 (c + 1) s = 0 :=
    Finset.sum_eq_zero fun c _ => by simp [dpCnt]
  rw [hz, Nat.zero_add]
  by_cases hs : s = 0 <;> simp [dpCnt, hs]

/-- First-digit recurrence of the count. -/
theorem wotsCntD_succ (l k s b : Nat) (hb : b ≤ 1) :
    wotsCntD l (k + 1) s b = ∑ d ∈ Finset.range (htW l), wotsBr l k s b d := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp only [wotsCntD, Nat.zero_add, Finset.sum_range_one, dpCnt]
    apply Finset.sum_congr rfl; intro d _
    unfold wotsBr
    simp only [wotsCntD, Nat.zero_add, Finset.sum_range_one]
    split_ifs <;> rfl
  · simp only [wotsCntD, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add, dpCnt]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d _
    unfold wotsBr
    simp only [wotsCntD, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
    split_ifs <;> simp_all

/-- The DP-literal control: the full count is `N_HTX l`. -/
theorem wotsCntD_top (l : Nat) : wotsCntD l (htL l) (htV l) 1 = N_HTX l := by
  rw [← card_validWotsX, card_validWotsX_gen]
  simp [wotsCntD, Finset.sum_range_succ]

private theorem drScanDigit_gen {l k s b : Nat} (hk : k < htL l) (hs : s ≤ htV l) (hb : b ≤ 1) :
    ∀ (fuel d r : Nat), d ≤ min (htW l - 1) s → min (htW l - 1) s - d < fuel →
      r < ∑ e ∈ Finset.Ico d (min (htW l - 1) s + 1), wotsBr l k s b e →
      d ≤ (drScanDigit l k s b fuel d r).1 ∧ (drScanDigit l k s b fuel d r).1 ≤ min (htW l - 1) s ∧
      (drScanDigit l k s b fuel d r).2 < wotsBr l k s b (drScanDigit l k s b fuel d r).1 ∧
      r = (∑ e ∈ Finset.Ico d (drScanDigit l k s b fuel d r).1, wotsBr l k s b e) +
        (drScanDigit l k s b fuel d r).2 := by
  intro fuel
  induction fuel with
  | zero => intro d r _ h; omega
  | succ fuel ih =>
    intro d r hd hfuel hr
    have hds : d ≤ s := le_trans hd (min_le_right _ _)
    have hcnt : (if d = htW l - 2 then (if b = 0 then 0 else wotsCnt l k (s - d) (b - 1))
        else wotsCnt l k (s - d) b) = wotsBr l k s b d := by
      unfold wotsBr; rw [if_pos hds]
      split_ifs with h1 h2
      · rfl
      · exact wotsCnt_eq_cntD hk (by omega) (by omega)
      · exact wotsCnt_eq_cntD hk (by omega) hb
    unfold drScanDigit
    by_cases hstop : d = s ∨ d = htW l - 1
    · rw [if_pos hstop]
      have hdm : min (htW l - 1) s = d := by omega
      rw [hdm] at hr
      refine ⟨le_rfl, by omega, ?_, by simp⟩
      simpa using hr
    · rw [if_neg hstop]
      dsimp only
      rw [hcnt]
      have hdlt : d < min (htW l - 1) s := by omega
      by_cases hlt : r < wotsBr l k s b d
      · rw [if_pos hlt]; exact ⟨le_rfl, hd, hlt, by simp⟩
      · rw [if_neg hlt]
        rw [Finset.sum_eq_sum_Ico_succ_bot (show d < min (htW l - 1) s + 1 by omega)] at hr
        obtain ⟨h1, h2, h3, h4⟩ := ih (d + 1) (r - wotsBr l k s b d) (by omega) (by omega) (by omega)
        refine ⟨by omega, h2, h3, ?_⟩
        rw [Finset.sum_eq_sum_Ico_succ_bot (show d < (drScanDigit l k s b fuel (d + 1)
          (r - wotsBr l k s b d)).1 by omega)]
        omega

/-- The machine digit scan picks the lexicographic digit: for `r` below the count, it returns `d < w`, `d ≤ s`,
    and the residual rank `r' < wotsBr d` with `r = Σ_{e < d} wotsBr e + r'`. -/
theorem drScanDigit_lex {l k s b : Nat} (hk : k < htL l) (hs : s ≤ htV l) (hb : b ≤ 1) {r : Nat}
    (hr : r < wotsCntD l (k + 1) s b) :
    (drScanDigit l k s b (htW l) 0 r).1 < htW l ∧ (drScanDigit l k s b (htW l) 0 r).1 ≤ s ∧
      (drScanDigit l k s b (htW l) 0 r).2 < wotsBr l k s b (drScanDigit l k s b (htW l) 0 r).1 ∧
      r = (∑ e ∈ Finset.range (drScanDigit l k s b (htW l) 0 r).1, wotsBr l k s b e) +
        (drScanDigit l k s b (htW l) 0 r).2 := by
  have hw := htW_ge_2 l
  rw [wotsCntD_succ l k s b hb] at hr
  have hsum : ∑ d ∈ Finset.range (htW l), wotsBr l k s b d =
      ∑ d ∈ Finset.Ico 0 (min (htW l - 1) s + 1), wotsBr l k s b d := by
    rw [Finset.range_eq_Ico]
    have hm : min (htW l - 1) s + 1 ≤ htW l := by omega
    rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le _) hm]
    have hz : ∑ d ∈ Finset.Ico (min (htW l - 1) s + 1) (htW l), wotsBr l k s b d = 0 := by
      apply Finset.sum_eq_zero; intro d hd
      rw [Finset.mem_Ico] at hd
      unfold wotsBr; rw [if_neg (by omega)]
    rw [hz, Nat.add_zero]
  rw [hsum] at hr
  obtain ⟨_, h2, h3, h4⟩ := drScanDigit_gen hk hs hb (htW l) 0 r (Nat.zero_le _) (by omega) hr
  refine ⟨by omega, by omega, h3, ?_⟩
  rw [Finset.range_eq_Ico]; exact h4

/-- Unrank invariant: for `r` below the count, the unranked suffix is valid and `drRankList` inverts it. -/
theorem drUnrankList_spec (l : Nat) : ∀ (n s b r : Nat), n ≤ htL l → s ≤ htV l → b ≤ 1 →
    r < wotsCntD l n s b →
    (drUnrankList l n s b r).length = n ∧ (∀ x ∈ drUnrankList l n s b r, x < htW l) ∧
      (drUnrankList l n s b r).sum = s ∧ (drUnrankList l n s b r).count (htW l - 2) ≤ b ∧
      drRankList l n s b (drUnrankList l n s b r) = r := by
  intro n
  induction n with
  | zero =>
    intro s b r _ _ _ hr
    rw [wotsCntD_zero] at hr
    split_ifs at hr with hs0
    · refine ⟨rfl, by simp [drUnrankList], by simp [drUnrankList, hs0], by simp [drUnrankList], ?_⟩
      simp only [drRankList]; omega
    · omega
  | succ n ih =>
    intro s b r hn hs hb hr
    obtain ⟨hd1, hd2, hd3, hd4⟩ := drScanDigit_lex (k := n) (by omega) hs hb hr
    have hlist : drUnrankList l (n + 1) s b r =
        (drScanDigit l n s b (htW l) 0 r).1 :: drUnrankList l n (s - (drScanDigit l n s b (htW l) 0 r).1)
          (if (drScanDigit l n s b (htW l) 0 r).1 = htW l - 2 then b - 1 else b)
          (drScanDigit l n s b (htW l) 0 r).2 := rfl
    rw [hlist]
    generalize hD : (drScanDigit l n s b (htW l) 0 r).1 = d at hd1 hd2 hd3 hd4 ⊢
    generalize hR : (drScanDigit l n s b (htW l) 0 r).2 = r' at hd3 hd4 ⊢
    have hbr : ∃ b', b' ≤ 1 ∧ (if d = htW l - 2 then b - 1 else b) = b' ∧
        wotsBr l n s b d = wotsCntD l n (s - d) b' ∧ (if d = htW l - 2 then 1 else 0) + b' ≤ b := by
      by_cases hdβ : d = htW l - 2
      · have hb0 : b ≠ 0 := by
          intro hb0; unfold wotsBr at hd3; rw [if_pos hd2, if_pos hdβ, if_pos hb0] at hd3; omega
        refine ⟨b - 1, by omega, by rw [if_pos hdβ], ?_, by rw [if_pos hdβ]; omega⟩
        unfold wotsBr; rw [if_pos hd2, if_pos hdβ, if_neg hb0]
      · refine ⟨b, hb, by rw [if_neg hdβ], ?_, by rw [if_neg hdβ]; omega⟩
        unfold wotsBr; rw [if_pos hd2, if_neg hdβ]
    obtain ⟨b', hb'1, hb'eq, hbrEq, hbud⟩ := hbr
    rw [hb'eq]
    rw [hbrEq] at hd3
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih (s - d) b' r' (by omega) (by omega) hb'1 hd3
    refine ⟨by simp [i1], ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hd1
      · exact i2 x hx
    · rw [List.sum_cons, i3]; omega
    · rw [List.count_cons]
      by_cases hdβ : d = htW l - 2
      · rw [if_pos (beq_iff_eq.mpr hdβ)]; rw [if_pos hdβ] at hbud; omega
      · rw [if_neg (fun h => hdβ (beq_iff_eq.mp h))]; rw [if_neg hdβ] at hbud; omega
    · rw [drRankList_cons]
      simp only [hb'eq]
      rw [i5]; omega

private theorem getD_of_lt (u : List Nat) {i : Nat} (h : i < u.length) : u.getD i 0 = u[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

private theorem getD_of_ge (u : List Nat) {i : Nat} (h : u.length ≤ i) : u.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

private theorem sum_range_getD (u : List Nat) : ∀ n, u.length ≤ n →
    ∑ i ∈ Finset.range n, u.getD i 0 = u.sum := by
  induction u with
  | nil => intro n _; simp
  | cons x u ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
    rw [ih m (by simp at hn; omega)]; ring

private theorem count_range_getD (u : List Nat) (a : Nat) :
    ∑ i ∈ Finset.range u.length, (if u.getD i 0 = a then 1 else 0) = u.count a := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih, List.count_cons]
    by_cases hx : x = a <;> simp [hx]

/-- Digit view of the unrank: `wotsNat (unrankWotsX l r) i` is entry `i` of the unranked list. -/
theorem wotsNat_unrankWotsX_valid {l r : Nat} (hr : r < N_HTX l) (i : Nat) :
    wotsNat (unrankWotsX l r) i = (drUnrankList l (htL l) (htV l) 1 r).getD i 0 := by
  have hspec := drUnrankList_spec l (htL l) (htV l) 1 r le_rfl le_rfl le_rfl (by rw [wotsCntD_top]; exact hr)
  obtain ⟨hlen, hlt, _, _, _⟩ := hspec
  have hL := htL_le_24 l
  have hw := htW_le_80 l
  unfold wotsNat unrankWotsX
  split_ifs with hi
  · dsimp only
    by_cases hiL : i < htL l
    · have hmem : (drUnrankList l (htL l) (htV l) 1 r).getD i 0 ∈ drUnrankList l (htL l) (htV l) 1 r := by
        rw [getD_of_lt _ (by omega)]; exact List.getElem_mem _
      have := hlt _ hmem
      omega
    · rw [getD_of_ge _ (by omega)]; simp
  · rw [getD_of_ge _ (by omega)]

/-- `unrankWotsX` emits only accepted codewords. -/
theorem unrankWotsX_validX {l r : Nat} (hr : r < N_HTX l) : wotsValidX l (unrankWotsX l r) := by
  obtain ⟨hlen, hlt, hsum, hcnt, _⟩ :=
    drUnrankList_spec l (htL l) (htV l) 1 r le_rfl le_rfl le_rfl (by rw [wotsCntD_top]; exact hr)
  set u := drUnrankList l (htL l) (htV l) 1 r with hu
  have hL := htL_le_24 l
  have hw0 := htW_pos l
  have hval : ∀ i : Fin 24, ((unrankWotsX l r) i).val = u.getD i.val 0 := by
    intro i
    have := wotsNat_unrankWotsX_valid hr i.val
    simpa [wotsNat, i.isLt] using this
  refine ⟨⟨fun i => ?_, fun i hi => ?_, ?_⟩, ?_⟩
  · rw [hval]
    by_cases hiL : i.val < htL l
    · exact hlt _ (by rw [getD_of_lt _ (by omega)]; exact List.getElem_mem _)
    · rw [getD_of_ge _ (by omega)]; exact hw0
  · rw [hval, getD_of_ge _ (by omega)]
  · unfold wotsSum
    rw [show (∑ i : Fin 24, ((unrankWotsX l r) i).val) = ∑ i : Fin 24, u.getD i.val 0 from
      Finset.sum_congr rfl fun i _ => hval i, Fin.sum_univ_eq_sum_range (fun i => u.getD i 0) 24,
      sum_range_getD u 24 (by omega), hsum]
  · unfold wotsStep1Count
    have h1 : (∑ i : Fin 24, if i.val < htL l ∧ ((unrankWotsX l r) i).val = htW l - 2 then 1 else 0) =
        ∑ i ∈ Finset.range 24, if i < htL l ∧ u.getD i 0 = htW l - 2 then 1 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => if i < htL l ∧ u.getD i 0 = htW l - 2 then 1 else 0) 24]
      exact Finset.sum_congr rfl fun i _ => by rw [hval]
    rw [h1, show (24 : Nat) = htL l + (24 - htL l) by omega, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range (24 - htL l),
        (if htL l + x < htL l ∧ u.getD (htL l + x) 0 = htW l - 2 then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega)]
    have hhead : ∑ x ∈ Finset.range (htL l), (if x < htL l ∧ u.getD x 0 = htW l - 2 then 1 else 0) =
        ∑ x ∈ Finset.range u.length, (if u.getD x 0 = htW l - 2 then 1 else 0) := by
      rw [hlen]
      exact Finset.sum_congr rfl fun x hx => by
        rw [if_congr (show (x < htL l ∧ u.getD x 0 = htW l - 2) ↔ u.getD x 0 = htW l - 2 from
          ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp hx, h⟩⟩) rfl rfl]
    rw [htail, Nat.add_zero, hhead, count_range_getD]
    exact hcnt

/-- `rankWotsX` inverts `unrankWotsX` below `N_HTX l`. -/
theorem rankWotsX_unrankWotsX {l r : Nat} (hr : r < N_HTX l) : rankWotsX l (unrankWotsX l r) = r := by
  obtain ⟨hlen, _, _, _, hrank⟩ :=
    drUnrankList_spec l (htL l) (htV l) 1 r le_rfl le_rfl le_rfl (by rw [wotsCntD_top]; exact hr)
  unfold rankWotsX
  have hmap : (List.range (htL l)).map (wotsNat (unrankWotsX l r)) = drUnrankList l (htL l) (htV l) 1 r := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range, wotsNat_unrankWotsX_valid hr, getD_of_lt _ h2]
  rw [hmap, hrank]

/-- Every accepted codeword has a rank below `N_HTX l` (the unrank is onto, by cardinality). -/
theorem unrankWotsX_surj {l : Nat} {v : WotsDigits} (hv : wotsValidX l v) :
    ∃ r < N_HTX l, unrankWotsX l r = v := by
  let f : Fin (N_HTX l) → {u : WotsDigits // wotsValidX l u} :=
    fun r => ⟨unrankWotsX l r.val, unrankWotsX_validX r.isLt⟩
  have hinj : Function.Injective f := by
    intro r1 r2 h
    have h' : rankWotsX l (unrankWotsX l r1.val) = rankWotsX l (unrankWotsX l r2.val) :=
      congrArg (fun u => rankWotsX l u.val) h
    rw [rankWotsX_unrankWotsX r1.isLt, rankWotsX_unrankWotsX r2.isLt] at h'
    exact Fin.ext h'
  have hcard : Fintype.card (Fin (N_HTX l)) = Fintype.card {u : WotsDigits // wotsValidX l u} := by
    rw [Fintype.card_fin, Fintype.card_subtype]
    exact (card_validWotsX l).symm
  obtain ⟨r, hr⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2 ⟨v, hv⟩
  exact ⟨r.val, r.isLt, congrArg Subtype.val hr⟩

theorem rankWotsX_lt {l : Nat} {v : WotsDigits} (hv : wotsValidX l v) : rankWotsX l v < N_HTX l := by
  obtain ⟨r, hr, rfl⟩ := unrankWotsX_surj hv
  rw [rankWotsX_unrankWotsX hr]; exact hr

theorem unrankWotsX_rankWotsX {l : Nat} {v : WotsDigits} (hv : wotsValidX l v) :
    unrankWotsX l (rankWotsX l v) = v := by
  obtain ⟨r, hr, rfl⟩ := unrankWotsX_surj hv
  rw [rankWotsX_unrankWotsX hr]

/-! #### Direct-rank decoder lemmas -/

theorem wotsN_pos (l : Nat) : 0 < N_HTX l := by
  unfold N_HTX; split_ifs <;> decide

theorem drM_pos (l : Nat) : 0 < drM l := Nat.mul_pos (by decide) (wotsN_pos l)

theorem decodeHWotsCarry_validX {l : Nat} {ans : BitVec 256} {v : WotsDigits} {c : Nat}
    (h : decodeHWotsCarry l ans = some (v, c)) : wotsValidX l v := by
  unfold decodeHWotsCarry at h
  split_ifs at h with hA
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.1]; exact unrankWotsX_validX (Nat.mod_lt _ (wotsN_pos l))

theorem decodeHWotsCarry_valid {l : Nat} {ans : BitVec 256} {v : WotsDigits} {c : Nat}
    (h : decodeHWotsCarry l ans = some (v, c)) : wotsValid l v :=
  (decodeHWotsCarry_validX h).1

theorem decodeHWotsCarry_carry_lt {l : Nat} {ans : BitVec 256} {v : WotsDigits} {c : Nat}
    (h : decodeHWotsCarry l ans = some (v, c)) : c < htCarryT l := by
  unfold decodeHWotsCarry at h
  split_ifs at h with hA
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rw [← h.2]; exact (Nat.div_lt_iff_lt_mul (drM_pos l)).mpr hA

/-- Direct-rank characterization: `A = rank v + N · (j + 489 · c)` with copy index `j < 489`. -/
theorem decodeHWotsCarry_some_iff (l : Nat) (ans : BitVec 256) (v : WotsDigits) (c : Nat) :
    decodeHWotsCarry l ans = some (v, c) ↔
      wotsValidX l v ∧ c < htCarryT l ∧
        ∃ j < WOTS_HIT_K, hWotsA ans = rankWotsX l v + N_HTX l * (j + WOTS_HIT_K * c) := by
  have hN := wotsN_pos l
  have hK : 0 < WOTS_HIT_K := by decide
  constructor
  · intro h
    refine ⟨decodeHWotsCarry_validX h, decodeHWotsCarry_carry_lt h, ?_⟩
    unfold decodeHWotsCarry at h
    split_ifs at h with hA
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hv, hc⟩ := h
    refine ⟨(hWotsA ans / N_HTX l) % WOTS_HIT_K, Nat.mod_lt _ hK, ?_⟩
    rw [← hv, rankWotsX_unrankWotsX (Nat.mod_lt _ hN), ← hc]
    have h3 : hWotsA ans / drM l = hWotsA ans / N_HTX l / WOTS_HIT_K := by
      rw [drM, Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [h3, Nat.mod_add_div, Nat.mod_add_div]
  · rintro ⟨hv, hc, j, hj, hA⟩
    have hr := rankWotsX_lt hv
    have hlt : rankWotsX l v + N_HTX l * j < drM l := by
      unfold drM
      have : N_HTX l * j + N_HTX l ≤ WOTS_HIT_K * N_HTX l := by
        rw [Nat.mul_comm WOTS_HIT_K, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
      omega
    have hsplit : hWotsA ans = (rankWotsX l v + N_HTX l * j) + drM l * c := by
      rw [hA, drM]; ring
    have hdiv : hWotsA ans / drM l = c := by
      rw [hsplit, Nat.add_mul_div_left _ _ (drM_pos l), Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hmod : hWotsA ans % N_HTX l = rankWotsX l v := by
      rw [hA, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have hAlt : hWotsA ans < htCarryT l * drM l := by
      rw [hsplit]
      have : drM l * c + drM l ≤ htCarryT l * drM l := by
        rw [Nat.mul_comm (htCarryT l), ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
      omega
    unfold decodeHWotsCarry
    rw [if_pos hAlt, hmod, unrankWotsX_rankWotsX hv, hdiv]

/-- Carry window: `c < T ∧ c·M ≤ X < (c+1)·M ↔ X < T·M ∧ X / M = c`. -/
theorem drRange_iff (l c X : Nat) :
    (c < htCarryT l ∧ c * drM l ≤ X ∧ X < (c + 1) * drM l) ↔ (X < htCarryT l * drM l ∧ X / drM l = c) := by
  have hM := drM_pos l
  constructor
  · rintro ⟨hc, h1, h2⟩
    exact ⟨lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ hc), Nat.div_eq_of_lt_le h1 h2⟩
  · rintro ⟨hX, rfl⟩
    refine ⟨(Nat.div_lt_iff_lt_mul hM).mpr hX, Nat.div_mul_le_self _ _, ?_⟩
    have h1 := Nat.mod_add_div X (drM l)
    have h2 := Nat.mod_lt X hM
    rw [Nat.succ_mul, Nat.mul_comm (X / drM l)]
    omega

/-- Range form of the target decoder (signer per-trial test): accept iff `c·M ≤ A < (c+1)·M`, `c < T`. -/
theorem decodeHWotsTarget_eq (l c : Nat) (ans : BitVec 256) :
    decodeHWotsTarget l c ans =
      if c < htCarryT l ∧ c * drM l ≤ hWotsA ans ∧ hWotsA ans < (c + 1) * drM l then
        some (unrankWotsX l (hWotsA ans % N_HTX l)) else none := by
  have hM := drM_pos l
  unfold decodeHWotsTarget decodeHWotsCarry
  by_cases hA : hWotsA ans < htCarryT l * drM l
  · rw [if_pos hA]
    dsimp only
    by_cases hc : hWotsA ans / drM l = c
    · have h1 : c * drM l ≤ hWotsA ans := by rw [← hc]; exact Nat.div_mul_le_self _ _
      have h2 : hWotsA ans < (c + 1) * drM l := by
        rw [← hc, Nat.succ_mul]
        have h1' := Nat.mod_add_div (hWotsA ans) (drM l)
        have h2' := Nat.mod_lt (hWotsA ans) hM
        rw [Nat.mul_comm (hWotsA ans / drM l)]
        omega
      have h3 : c < htCarryT l := by rw [← hc]; exact (Nat.div_lt_iff_lt_mul hM).mpr hA
      rw [if_pos hc, if_pos ⟨h3, h1, h2⟩]
    · rw [if_neg hc, if_neg]
      rintro ⟨_, h1, h2⟩
      exact hc (Nat.div_eq_of_lt_le h1 h2)
  · rw [if_neg hA]
    dsimp only
    rw [if_neg]
    rintro ⟨hc, _, h2⟩
    apply hA
    calc hWotsA ans < (c + 1) * drM l := h2
      _ ≤ htCarryT l * drM l := Nat.mul_le_mul_right _ hc

/-- Single-division acceptance test (machine `dr_full`): `A / N < T · 489 ↔ A < T · M`. -/
theorem drQ_lt_iff (l A : Nat) : A / N_HTX l < htCarryT l * WOTS_HIT_K ↔ A < htCarryT l * drM l := by
  rw [Nat.div_lt_iff_lt_mul (wotsN_pos l), drM, Nat.mul_assoc]

/-- Single-division carry: `(A / N) / 489 = A / M`. -/
theorem drQ_div (l A : Nat) : A / N_HTX l / WOTS_HIT_K = A / drM l := by
  rw [Nat.div_div_eq_div_mul, drM, Nat.mul_comm]

/-- Single-division rank: `A - (A / N) · N = A % N`. -/
theorem drQ_rank (l A : Nat) : A - A / N_HTX l * N_HTX l = A % N_HTX l := by
  have h := Nat.mod_add_div A (N_HTX l)
  rw [Nat.mul_comm]
  omega

/-- Every count-table read fits in 128 bits. -/
theorem wotsCnt_lt (l k s b : Nat) : wotsCnt l k s b < 2 ^ 128 := Nat.mod_lt _ (by positivity)

/-- The unranked digit list of a rank `r < N_HTX l`: length `L`, digits `< w`, sum `V`, `≤ 1` step-1 digit. -/
theorem drUnrankList_top {l r : Nat} (hr : r < N_HTX l) :
    (drUnrankList l (htL l) (htV l) 1 r).length = htL l ∧
      (∀ x ∈ drUnrankList l (htL l) (htV l) 1 r, x < htW l) ∧
      (drUnrankList l (htL l) (htV l) 1 r).sum = htV l ∧
      (drUnrankList l (htL l) (htV l) 1 r).count (htW l - 2) ≤ 1 := by
  obtain ⟨h1, h2, h3, h4, _⟩ :=
    drUnrankList_spec l (htL l) (htV l) 1 r le_rfl le_rfl le_rfl (by rw [wotsCntD_top]; exact hr)
  exact ⟨h1, h2, h3, h4⟩

theorem decodeHWotsTarget_validX {l c : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWotsTarget l c ans = some v) : wotsValidX l v :=
  decodeHWotsCarry_validX ((decodeHWotsTarget_some_iff l c ans v).mp h)

theorem decodeHWotsTarget_valid {l c : Nat} {ans : BitVec 256} {v : WotsDigits}
    (h : decodeHWotsTarget l c ans = some v) : wotsValid l v :=
  (decodeHWotsTarget_validX h).1
/-! #### `H_wots` output box: `card_decodeHWots_some = 489 · N_HTX · 2^120` -/

/-- Assemble a 256-bit `H_wots` answer from the top `120` bits, `w1'` and `w0`. -/
def hwBuild (hi : BitVec 120) (x0 x1 : Nat) : BitVec 256 :=
  hi ++ BitVec.ofNat 72 x1 ++ BitVec.ofNat 64 x0

theorem hWotsW0_hwBuild (hi : BitVec 120) (x0 x1 : Nat) :
    (hWotsW0 (hwBuild hi x0 x1)).toNat = x0 % 2 ^ 64 := by
  have : hWotsW0 (hwBuild hi x0 x1) = BitVec.ofNat 64 x0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [hWotsW0, hwBuild, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, Nat.zero_add]
    simp [hi']
  rw [this, BitVec.toNat_ofNat]

theorem hWotsW1_hwBuild (hi : BitVec 120) (x0 x1 : Nat) :
    (hWotsW1 (hwBuild hi x0 x1)).toNat = x1 % 2 ^ 72 := by
  have : hWotsW1 (hwBuild hi x0 x1) = BitVec.ofNat 72 x1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [hWotsW1, hwBuild, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi', show ¬ (64 + i < 64) by omega, show 64 + i - 64 = i by omega]
  rw [this, BitVec.toNat_ofNat]

theorem hi_hwBuild (hi : BitVec 120) (x0 x1 : Nat) : (hwBuild hi x0 x1).extractLsb' 136 120 = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [hwBuild, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [hi', show ¬ (136 + i < 64) by omega, show ¬ (136 + i - 64 < 72) by omega,
    show 136 + i - 64 - 72 = i by omega]

theorem hwBuild_eta (a : BitVec 256) :
    hwBuild (a.extractLsb' 136 120) (hWotsW0 a).toNat (hWotsW1 a).toNat = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [hwBuild, hWotsW0, hWotsW1, BitVec.ofNat_toNat, BitVec.setWidth_eq,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 64
  · simp [h1]
  · by_cases h2 : i - 64 < 72
    · simp [h1, h2, show 64 + (i - 64) = i by omega]
    · simp [h1, h2, show i - 64 - 72 < 120 by omega, show 136 + (i - 64 - 72) = i by omega]

theorem hWotsA_eq (ans : BitVec 256) : hWotsA ans = ans.toNat % 2 ^ 136 := by
  have h0 : (hWotsW0 ans).toNat = ans.toNat % 2 ^ 64 := by
    simp [hWotsW0, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  have h1 : (hWotsW1 ans).toNat = ans.toNat / 2 ^ 64 % 2 ^ 72 := by
    simp [hWotsW1, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
  unfold hWotsA
  rw [h0, h1, show (2 : Nat) ^ 136 = 2 ^ 64 * 2 ^ 72 by norm_num, Nat.mod_mul]

theorem hWotsA_lt (ans : BitVec 256) : hWotsA ans < 2 ^ 136 := by
  rw [hWotsA_eq]; exact Nat.mod_lt _ (by positivity)

/-- Direct-rank cap: `T · M < 2^136` on every layer (so `A = 2^136 - 1` is never accepted). -/
theorem wots_capA (l : Nat) : htCarryT l * drM l < 2 ^ 136 := by
  unfold drM
  match l with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | l + 3 =>
    have hN : N_HTX (l + 3) = N_HTX_3 := by simp [N_HTX]
    rw [hN, show htCarryT (l + 3) = 52989 * 1 from rfl]
    decide +kernel

/-- Assemble a 256-bit `H_wots` answer from the top `120` bits and `A = ans[0, 136)`. -/
def hwBuildA (hi : BitVec 120) (A : Nat) : BitVec 256 := hwBuild hi (A % 2 ^ 64) (A / 2 ^ 64)

theorem hWotsA_hwBuildA (hi : BitVec 120) {A : Nat} (hA : A < 2 ^ 136) : hWotsA (hwBuildA hi A) = A := by
  unfold hWotsA hwBuildA
  have hq : A / 2 ^ 64 < 2 ^ 72 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc A < 2 ^ 136 := hA
      _ = 2 ^ 72 * 2 ^ 64 := by norm_num
  rw [hWotsW0_hwBuild, hWotsW1_hwBuild, Nat.mod_mod, Nat.mod_eq_of_lt hq, Nat.mod_add_div]

theorem hi_hwBuildA (hi : BitVec 120) (A : Nat) : (hwBuildA hi A).extractLsb' 136 120 = hi :=
  hi_hwBuild hi _ _

theorem hwBuildA_eta (a : BitVec 256) : hwBuildA (a.extractLsb' 136 120) (hWotsA a) = a := by
  have h0 := (hWotsW0 a).isLt
  have h1 := (hWotsW1 a).isLt
  have hm : hWotsA a % 2 ^ 64 = (hWotsW0 a).toNat := by
    unfold hWotsA; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
  have hd : hWotsA a / 2 ^ 64 = (hWotsW1 a).toNat := by
    unfold hWotsA; rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, Nat.zero_add]
  unfold hwBuildA
  rw [hm, hd]
  exact hwBuild_eta a

theorem decodeHWotsCarry_hwBuildA (l : Nat) (hi : BitVec 120) {v : WotsDigits} (hv : wotsValidX l v)
    {c j : Nat} (hc : c < htCarryT l) (hj : j < WOTS_HIT_K) :
    decodeHWotsCarry l (hwBuildA hi (rankWotsX l v + N_HTX l * (j + WOTS_HIT_K * c))) = some (v, c) := by
  have hr := rankWotsX_lt hv
  have hlt : rankWotsX l v + N_HTX l * j < drM l := by
    unfold drM
    have : N_HTX l * j + N_HTX l ≤ WOTS_HIT_K * N_HTX l := by
      rw [Nat.mul_comm WOTS_HIT_K, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
    omega
  have hsplit : rankWotsX l v + N_HTX l * (j + WOTS_HIT_K * c) = (rankWotsX l v + N_HTX l * j) + drM l * c := by
    rw [drM]; ring
  have hA : rankWotsX l v + N_HTX l * (j + WOTS_HIT_K * c) < 2 ^ 136 := by
    rw [hsplit]
    have : drM l * c + drM l ≤ htCarryT l * drM l := by
      rw [Nat.mul_comm (htCarryT l), ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
    have := wots_capA l
    omega
  rw [decodeHWotsCarry_some_iff, hWotsA_hwBuildA hi hA]
  exact ⟨hv, hc, j, hj, rfl⟩

theorem decodeHWotsTarget_hwBuildA (l : Nat) (hi : BitVec 120) {v : WotsDigits} (hv : wotsValidX l v)
    {c j : Nat} (hc : c < htCarryT l) (hj : j < WOTS_HIT_K) :
    decodeHWotsTarget l c (hwBuildA hi (rankWotsX l v + N_HTX l * (j + WOTS_HIT_K * c))) = some v := by
  rw [decodeHWotsTarget_some_iff]
  exact decodeHWotsCarry_hwBuildA l hi hv hc hj

/-- For EVERY target carry `c < htCarryT l`, exactly `489 · N_HTX l · 2^120` of the `2^256` outputs
    are accepted by `decodeHWotsTarget l c` (exact `p_hit` invariance!). -/
theorem card_decodeHWotsTarget_some (l c : Nat) (hc : c < htCarryT l) :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHWotsTarget l c a).isSome)).card =
      WOTS_HIT_K * N_HTX l * 2 ^ 120 := by
  rw [← Fintype.card_subtype]
  have hM := drM_pos l
  have hcap := wots_capA l
  have hiff : ∀ a : BitVec 256, (decodeHWotsTarget l c a).isSome = true ↔
      c * drM l ≤ hWotsA a ∧ hWotsA a < c * drM l + drM l := by
    intro a
    rw [decodeHWotsTarget_eq, Nat.succ_mul]
    split_ifs with h
    · simp only [Option.isSome_some, true_iff]; exact h.2
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro h'; exact h ⟨hc, h'⟩
  have htop : c * drM l + drM l ≤ 2 ^ 136 := by
    have : c * drM l + drM l ≤ htCarryT l * drM l := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
    omega
  let e : {a : BitVec 256 // (decodeHWotsTarget l c a).isSome = true} ≃ Fin (drM l) × BitVec 120 := {
    toFun := fun a => (⟨hWotsA a.1 - c * drM l, by have := (hiff a.1).mp a.2; omega⟩, a.1.extractLsb' 136 120)
    invFun := fun p => ⟨hwBuildA p.2 (c * drM l + p.1.val), by
      have hx := p.1.isLt
      rw [hiff, hWotsA_hwBuildA p.2 (by omega)]; omega⟩
    left_inv := fun a => by
      apply Subtype.ext
      have := (hiff a.1).mp a.2
      show hwBuildA (a.1.extractLsb' 136 120) (c * drM l + (hWotsA a.1 - c * drM l)) = a.1
      rw [show c * drM l + (hWotsA a.1 - c * drM l) = hWotsA a.1 by omega]
      exact hwBuildA_eta a.1
    right_inv := fun p => by
      have hx := p.1.isLt
      refine Prod.ext ?_ ?_
      · apply Fin.ext
        show hWotsA (hwBuildA p.2 (c * drM l + p.1.val)) - c * drM l = p.1.val
        rw [hWotsA_hwBuildA p.2 (by omega)]; omega
      · exact hi_hwBuildA p.2 _
  }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, card_bitVec_any, drM]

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

/-- Owner tree opened at BGS layer `s ∈ Fin BGS_R`: `uIdx < BGS_O = 4` at layer `0`,
    `leaves (s - 1) < BGS_T = 64` at `s > 0` (`uIdx < BGS_O = 8`) (common codomain `Fin BGS_T`). -/
def openOwner (gd : GoodDigest) (s : Fin BGS_R) : Fin BGS_T :=
  if h : s.val = 0 then ⟨gd.uIdx.val, lt_of_lt_of_le gd.uIdx.isLt (by decide)⟩
  else gd.leaves ⟨s.val - 1, by omega⟩

/-- Preimage fiber over each `GoodDigest` (`|HMsgFiber| = HMSG_MULT`). -/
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

def extractPos (ans : BitVec 256) : BitVec 37 := ans.extractLsb' 27 37

def extractLeaf (ans : BitVec 256) (s : Fin BGS_R) : Fin BGS_T :=
  ⟨(ans.extractLsb' (64 + 6 * s.val) 6).toNat, (ans.extractLsb' (64 + 6 * s.val) 6).isLt⟩

def extractUIdx (ans : BitVec 256) : Fin BGS_O :=
  ⟨(ans.extractLsb' 112 3).toNat, (ans.extractLsb' 112 3).isLt⟩

/-- High 13 bits of the 40-bit gate (`W1[51..64)`). -/
def extractGateHi (ans : BitVec 256) : BitVec 13 := ans.extractLsb' 115 13

/-- 40-bit gate `gate_lo27 + 2^27 * gate_hi13` (`W0[0..27)`, `W1[51..64)`). -/
def gate40 (ans : BitVec 256) : Nat :=
  (ans.extractLsb' 0 27).toNat + 2 ^ 27 * (extractGateHi ans).toNat

/-- Unranked rank indices: 4 base-`5352` digits of `W2 mod 5352^4`, 4 of `W3 mod 5352^4`. -/
def extractRank (ans : BitVec 256) (s : Fin BGS_R) : Fin BGS_NP :=
  if s.val < 4 then
    ⟨(((hMsgW2 ans).toNat % BGS_N4) / BGS_NP ^ s.val) % BGS_NP, Nat.mod_lt _ bgsNP_pos⟩
  else
    ⟨(((hMsgW3 ans).toNat % BGS_N4) / BGS_NP ^ (s.val - 4)) % BGS_NP, Nat.mod_lt _ bgsNP_pos⟩

/-- Acceptance: 40-bit gate `< T_GATE`, both rank words `< BGS_LIM4`, and `pos < 416·2^28`. -/
def decodeHMsg (ans : BitVec 256) : Option GoodDigest :=
  if h : gate40 ans < T_GATE ∧ (hMsgW2 ans).toNat < BGS_LIM4 ∧ (hMsgW3 ans).toNat < BGS_LIM4 ∧
      (extractPos ans).toNat < POS_LIMIT then
    some {
      pos := extractPos ans
      uIdx := extractUIdx ans
      leaves := extractLeaf ans
      ranks := extractRank ans
      inRange := h.2.2.2
    }
  else none

/-- Reconstruct a 64-bit word from quotient `q < BGS_Q4` and 4 base-`BGS_NP` digits. -/
def packRankWord (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_NP) : BitVec 64 :=
  BitVec.ofNat 64 (q.val * BGS_N4 + wordNat BGS_NP 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0))

private theorem packRankWord_val_lt (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_NP) :
    q.val * BGS_N4 + wordNat BGS_NP 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) < BGS_LIM4 := by
  have hrem : wordNat BGS_NP 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) < BGS_N4 := by
    rw [bgsN4_eq]
    apply wordNat_lt BGS_NP 4
    intro i hi; simp [hi]
  have hq : q.val + 1 ≤ BGS_Q4 := q.isLt
  rw [bgsLim4_eq]
  calc
    q.val * BGS_N4 + wordNat BGS_NP 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0)
      < q.val * BGS_N4 + BGS_N4 := Nat.add_lt_add_left hrem _
    _ = (q.val + 1) * BGS_N4 := by ring
    _ ≤ BGS_Q4 * BGS_N4 := Nat.mul_le_mul_right _ hq

theorem packRankWord_toNat (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_NP) :
    (packRankWord q r).toNat =
      q.val * BGS_N4 + wordNat BGS_NP 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) := by
  rw [packRankWord, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_trans (packRankWord_val_lt q r) bgsLim4_lt)

theorem packRankWord_lt_lim (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_NP) :
    (packRankWord q r).toNat < BGS_LIM4 := by
  rw [packRankWord_toNat]; exact packRankWord_val_lt q r

theorem packRankWord_div (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_NP) :
    (packRankWord q r).toNat / BGS_N4 = q.val := by
  rw [packRankWord_toNat]
  have hrem : wordNat BGS_NP 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) < BGS_N4 := by
    rw [bgsN4_eq]; exact wordNat_lt BGS_NP 4 _ (fun i hi => by simp [hi])
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ bgsN4_pos, Nat.div_eq_of_lt hrem, Nat.zero_add]

theorem packRankWord_mod_digit (q : Fin BGS_Q4) (r : Fin 4 → Fin BGS_NP) (j : Fin 4) :
    (((packRankWord q r).toNat % BGS_N4) / BGS_NP ^ j.val) % BGS_NP = (r j).val := by
  rw [packRankWord_toNat]
  have hf : ∀ i < 4, (if h : i < 4 then (r ⟨i, h⟩).val else 0) < BGS_NP := fun i hi => by simp [hi]
  have hrem : wordNat BGS_NP 4 (fun i => if h : i < 4 then (r ⟨i, h⟩).val else 0) < BGS_N4 := by
    rw [bgsN4_eq]; exact wordNat_lt BGS_NP 4 _ hf
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem]
  rw [wordNat_digit BGS_NP 4 bgsNP_pos _ hf j.isLt]
  simp [j.isLt]

/-- Pack `W1` (`leaves[0..7]` in `[0..48)`, `uIdx` in `[48..51)`, `gate_hi13` in `[51..64)`). -/
def packW1 (leaves : Fin BGS_R → Fin BGS_T) (uIdx : Fin BGS_O) (ghi : Nat) : BitVec 64 :=
  bitVecOfFn 64 fun i =>
    if h : i < 48 then (leaves ⟨i / 6, by change i / 6 < 8; omega⟩).val.testBit (i % 6)
    else if i < 51 then uIdx.val.testBit (i - 48)
    else ghi.testBit (i - 51)

/-- Pack `W0` (`gate_lo27` in `[0..27)`, `pos` in `[27..64)`). -/
def packW0 (glo : Nat) (pos : BitVec 37) : BitVec 64 :=
  BitVec.cast (by decide) (pos ++ BitVec.ofNat 27 glo)

/-- Constructive encoder `(GoodDigest, HMsgFiber) → BitVec 256`. -/
def encodeGoodHMsg (gd : GoodDigest) (fb : HMsgFiber) : BitVec 256 :=
  let w0 := packW0 (fb.1.val % 2 ^ 27) gd.pos
  let w1 := packW1 gd.leaves gd.uIdx (fb.1.val / 2 ^ 27)
  let w2 := packRankWord fb.2.1 (fun j => gd.ranks ⟨j.val, by change j.val < 8; omega⟩)
  let w3 := packRankWord fb.2.2 (fun j => gd.ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩)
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

private theorem gate_split_lt (g : Nat) (hg : g < T_GATE) : g / 2 ^ 27 < 2 ^ 13 := by
  have := lt_trans hg bgsGateT_lt
  omega

theorem encodeGoodHMsg_w0 (gd : GoodDigest) (fb : HMsgFiber) :
    hMsgW0 (encodeGoodHMsg gd fb) = packW0 (fb.1.val % 2 ^ 27) gd.pos := bv256_extract_w0 _ _ _ _

theorem encodeGoodHMsg_w1 (gd : GoodDigest) (fb : HMsgFiber) :
    hMsgW1 (encodeGoodHMsg gd fb) = packW1 gd.leaves gd.uIdx (fb.1.val / 2 ^ 27) := bv256_extract_w1 _ _ _ _

private theorem encode_gateLo (gd : GoodDigest) (fb : HMsgFiber) :
    (encodeGoodHMsg gd fb).extractLsb' 0 27 = BitVec.ofNat 27 (fb.1.val % 2 ^ 27) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h0 := congrArg (fun v : BitVec 64 => v.getLsbD i) (encodeGoodHMsg_w0 gd fb)
  simp only [hMsgW0, packW0, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append,
    Nat.zero_add, show i < 64 by omega, hi, decide_true, Bool.true_and, ↓reduceIte] at h0 ⊢
  exact h0

private theorem encode_gateHi (gd : GoodDigest) (fb : HMsgFiber) :
    extractGateHi (encodeGoodHMsg gd fb) = BitVec.ofNat 13 (fb.1.val / 2 ^ 27) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have h1 := congrArg (fun v : BitVec 64 => v.getLsbD (51 + k)) (encodeGoodHMsg_w1 gd fb)
  rw [packW1, getLsbD_bitVecOfFn 64 _ (51 + k) (by omega)] at h1
  simp only [hMsgW1, BitVec.getLsbD_extractLsb', show 51 + k < 64 by omega,
    decide_true, Bool.true_and, show ¬ (51 + k < 48) by omega, show ¬ (51 + k < 51) by omega,
    ↓reduceDIte, ↓reduceIte, show 64 + (51 + k) = 115 + k by omega, show 51 + k - 51 = k by omega] at h1
  simp only [extractGateHi, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, h1,
    BitVec.getLsbD_ofNat]

theorem gate40_encode (gd : GoodDigest) (fb : HMsgFiber) :
    gate40 (encodeGoodHMsg gd fb) = fb.1.val := by
  unfold gate40
  rw [encode_gateLo, encode_gateHi, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt (gate_split_lt _ fb.1.isLt)]
  exact Nat.mod_add_div _ _

theorem extractRank_encode (gd : GoodDigest) (fb : HMsgFiber) :
    extractRank (encodeGoodHMsg gd fb) = gd.ranks := by
  set a := encodeGoodHMsg gd fb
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

theorem decodeHMsg_encodeGoodHMsg (gd : GoodDigest) (fb : HMsgFiber) :
    decodeHMsg (encodeGoodHMsg gd fb) = some gd := by
  set a := encodeGoodHMsg gd fb
  have hw0 : hMsgW0 a = packW0 (fb.1.val % 2 ^ 27) gd.pos := bv256_extract_w0 _ _ _ _
  have hw1 : hMsgW1 a = packW1 gd.leaves gd.uIdx (fb.1.val / 2 ^ 27) := bv256_extract_w1 _ _ _ _
  have hw2 : hMsgW2 a = packRankWord fb.2.1 (fun j => gd.ranks ⟨j.val, by change j.val < 8; omega⟩) := bv256_extract_w2 _ _ _ _
  have hw3 : hMsgW3 a = packRankWord fb.2.2 (fun j => gd.ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩) := bv256_extract_w3 _ _ _ _
  have hg41 : gate40 a < T_GATE := by rw [gate40_encode]; exact fb.1.isLt
  have hlim2 : (hMsgW2 a).toNat < BGS_LIM4 := by rw [hw2]; exact packRankWord_lt_lim _ _
  have hlim3 : (hMsgW3 a).toNat < BGS_LIM4 := by rw [hw3]; exact packRankWord_lt_lim _ _
  have hranks : extractRank a = gd.ranks := extractRank_encode gd fb
  have hpos : extractPos a = gd.pos := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 := congrArg (fun v : BitVec 64 => v.getLsbD (27 + i)) hw0
    simp only [hMsgW0, packW0, extractPos, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast,
      BitVec.getLsbD_append, Nat.zero_add, show 27 + i < 64 by omega, hi, decide_true, Bool.true_and,
      show ¬ (27 + i < 27) by omega, ↓reduceIte, show 27 + i - 27 = i by omega] at h0 ⊢
    exact h0
  have huIdx : extractUIdx a = gd.uIdx := by
    apply Fin.ext
    apply nat_eq_of_testBit_lt (n := 3) (extractUIdx a).isLt gd.uIdx.isLt
    intro k hk
    have h1 := congrArg (fun v : BitVec 64 => v.getLsbD (48 + k)) hw1
    rw [packW1, getLsbD_bitVecOfFn 64 _ (48 + k) (by omega)] at h1
    simp only [hMsgW1, BitVec.getLsbD_extractLsb', show 48 + k < 64 by omega,
      decide_true, Bool.true_and, show ¬ (48 + k < 48) by omega, show 48 + k < 51 by omega,
      ↓reduceDIte, ↓reduceIte, show 48 + k - 48 = k by omega,
      show 64 + (48 + k) = 112 + k by omega] at h1
    change (a.extractLsb' 112 3).getLsbD k = gd.uIdx.val.testBit k
    rw [BitVec.getLsbD_extractLsb']; simp [hk, h1]
  have hleaves : extractLeaf a = gd.leaves := by
    funext s
    have hs8 : s.val < 8 := s.isLt
    apply Fin.ext
    apply nat_eq_of_testBit_lt (n := 6) (extractLeaf a s).isLt (gd.leaves s).isLt
    intro k hk
    have h1 := congrArg (fun v : BitVec 64 => v.getLsbD (6 * s.val + k)) hw1
    rw [packW1, getLsbD_bitVecOfFn 64 _ (6 * s.val + k) (by omega)] at h1
    have hdiv : (6 * s.val + k) / 6 = s.val := by omega
    have hmod : (6 * s.val + k) % 6 = k := by omega
    simp only [hMsgW1, BitVec.getLsbD_extractLsb', show 6 * s.val + k < 64 by omega,
      decide_true, Bool.true_and, show 6 * s.val + k < 48 by omega, ↓reduceDIte, hdiv, hmod,
      Fin.eta] at h1
    change (a.extractLsb' (64 + 6 * s.val) 6).getLsbD k = (gd.leaves s).val.testBit k
    rw [BitVec.getLsbD_extractLsb']
    simp only [hk, decide_true, Bool.true_and]
    rw [show 64 + 6 * s.val + k = 64 + (6 * s.val + k) by omega, h1]
  have hkept : (extractPos a).toNat < POS_LIMIT := by rw [hpos]; exact gd.inRange
  unfold decodeHMsg
  rw [dif_pos ⟨hg41, hlim2, hlim3, hkept⟩]
  exact congrArg some (GoodDigest.ext' hpos huIdx hleaves hranks)

private theorem decodeHMsg_cond {a : BitVec 256} (ha : (decodeHMsg a).isSome = true) :
    gate40 a < T_GATE ∧ (hMsgW2 a).toNat < BGS_LIM4 ∧ (hMsgW3 a).toNat < BGS_LIM4 ∧
      (extractPos a).toNat < POS_LIMIT := by
  unfold decodeHMsg at ha
  split_ifs at ha with h
  · exact h
  · simp at ha

/-- Extract the fiber element from an accepted 256-bit `H_msg` answer. -/
def extractHMsgFiber (a : BitVec 256) (ha : (decodeHMsg a).isSome = true) : HMsgFiber :=
  (⟨gate40 a, (decodeHMsg_cond ha).1⟩,
   ⟨(hMsgW2 a).toNat / BGS_N4, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← bgsLim4_eq]; exact (decodeHMsg_cond ha).2.1)⟩,
   ⟨(hMsgW3 a).toNat / BGS_N4, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← bgsLim4_eq]; exact (decodeHMsg_cond ha).2.2.1)⟩)

private theorem gate40_mod (a : BitVec 256) : gate40 a % 2 ^ 27 = (a.extractLsb' 0 27).toNat := by
  unfold gate40
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (a.extractLsb' 0 27).isLt]

private theorem gate40_div (a : BitVec 256) : gate40 a / 2 ^ 27 = (extractGateHi a).toNat := by
  unfold gate40
  rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt (a.extractLsb' 0 27).isLt, Nat.zero_add]

private theorem encodeGoodHMsg_extract (a : BitVec 256) (ha : (decodeHMsg a).isSome = true) :
    encodeGoodHMsg (Option.get _ ha) (extractHMsgFiber a ha) = a := by
  have hcond := decodeHMsg_cond ha
  have hget : Option.get _ ha =
      GoodDigest.mk (extractPos a) (extractUIdx a) (extractLeaf a) (extractRank a) hcond.2.2.2 := by
    have hdec : decodeHMsg a =
        some (GoodDigest.mk (extractPos a) (extractUIdx a) (extractLeaf a) (extractRank a) hcond.2.2.2) := by
      unfold decodeHMsg; rw [dif_pos hcond]
    exact Option.some.inj ((Option.some_get ha).trans hdec)
  rw [hget]
  apply bv256_eq_of_words
  · rw [encodeGoodHMsg, bv256_extract_w0]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [packW0, extractHMsgFiber, extractPos, hMsgW0, BitVec.getLsbD_cast,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add,
      gate40_mod]
    by_cases h27 : i < 27
    · simp only [h27, ↓reduceIte, BitVec.getLsbD_ofNat, decide_true, Bool.true_and, BitVec.testBit_toNat]
      rw [BitVec.getLsbD_extractLsb']; simp [h27]
    · simp [h27, show i - 27 < 37 by omega, show 27 + (i - 27) = i by omega]
  · rw [encodeGoodHMsg, bv256_extract_w1]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [packW1, getLsbD_bitVecOfFn 64 _ i hi]
    simp only [hMsgW1, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    by_cases h48 : i < 48
    · simp only [h48, ↓reduceDIte, extractLeaf]
      change (a.extractLsb' (64 + 6 * (i / 6)) 6).getLsbD (i % 6) = a.getLsbD (64 + i)
      rw [BitVec.getLsbD_extractLsb']
      simp [Nat.mod_lt _ (by decide : 0 < 6), show 64 + 6 * (i / 6) + i % 6 = 64 + i by omega]
    · by_cases h50 : i < 51
      · simp only [h48, ↓reduceDIte, h50, ↓reduceIte, extractUIdx]
        change (a.extractLsb' 112 3).getLsbD (i - 48) = a.getLsbD (64 + i)
        rw [BitVec.getLsbD_extractLsb']
        simp [show i - 48 < 3 by omega, show 112 + (i - 48) = 64 + i by omega]
      · simp only [h48, ↓reduceDIte, h50, ↓reduceIte, extractHMsgFiber, gate40_div, BitVec.testBit_toNat]
        simp only [extractGateHi, BitVec.getLsbD_extractLsb', show i - 51 < 13 by omega,
          decide_true, Bool.true_and, show 115 + (i - 51) = 64 + i by omega]
  · rw [encodeGoodHMsg, bv256_extract_w2]
    apply BitVec.eq_of_toNat_eq
    rw [packRankWord_toNat]
    simp only [extractHMsgFiber]
    have hrec : wordNat BGS_NP 4 (fun i => if h : i < 4 then (extractRank a ⟨i, by change i < 8; omega⟩).val else 0) =
        (hMsgW2 a).toNat % BGS_N4 := by
      conv_rhs => rw [← wordNat_reconstruct BGS_NP 4 ((hMsgW2 a).toNat % BGS_N4) bgsNP_pos (by rw [← bgsN4_eq]; exact Nat.mod_lt _ bgsN4_pos)]
      unfold wordNat
      apply Finset.sum_congr rfl; intro i hi
      have hi' : i < 4 := Finset.mem_range.mp hi
      simp [hi', extractRank]
    rw [hrec, Nat.mul_comm, Nat.div_add_mod]
  · rw [encodeGoodHMsg, bv256_extract_w3]
    apply BitVec.eq_of_toNat_eq
    rw [packRankWord_toNat]
    simp only [extractHMsgFiber]
    have hrec : wordNat BGS_NP 4 (fun i => if h : i < 4 then (extractRank a ⟨i + 4, by change i + 4 < 8; omega⟩).val else 0) =
        (hMsgW3 a).toNat % BGS_N4 := by
      conv_rhs => rw [← wordNat_reconstruct BGS_NP 4 ((hMsgW3 a).toNat % BGS_N4) bgsNP_pos (by rw [← bgsN4_eq]; exact Nat.mod_lt _ bgsN4_pos)]
      unfold wordNat
      apply Finset.sum_congr rfl; intro i hi
      have hi' : i < 4 := Finset.mem_range.mp hi
      simp [hi', extractRank, show ¬ (i + 4 < 4) by omega]
    rw [hrec, Nat.mul_comm, Nat.div_add_mod]

private theorem extractHMsgFiber_encode (gd : GoodDigest) (fb : HMsgFiber)
    (ha : (decodeHMsg (encodeGoodHMsg gd fb)).isSome = true) :
    extractHMsgFiber (encodeGoodHMsg gd fb) ha = fb := by
  rcases fb with ⟨gate, q2, q3⟩
  let a := encodeGoodHMsg gd (gate, q2, q3)
  have hw2 : hMsgW2 a = packRankWord q2 (fun j => gd.ranks ⟨j.val, by change j.val < 8; omega⟩) := bv256_extract_w2 _ _ _ _
  have hw3 : hMsgW3 a = packRankWord q3 (fun j => gd.ranks ⟨j.val + 4, by change j.val + 4 < 8; omega⟩) := bv256_extract_w3 _ _ _ _
  change extractHMsgFiber a ha = (gate, q2, q3)
  unfold extractHMsgFiber
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply Fin.ext; exact gate40_encode gd (gate, q2, q3)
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
      HT_INST * 2 ^ 51 * BGS_NP ^ 8 * HMSG_MULT := by
  rw [← Fintype.card_subtype]
  let i1 : Fintype GoodDigest := inferInstance
  let i2 : Fintype HMsgFiber := inferInstance
  let instP : Fintype (GoodDigest × HMsgFiber) := @instFintypeProd _ _ i1 i2
  have hprod : @Fintype.card (GoodDigest × HMsgFiber) instP =
      @Fintype.card GoodDigest i1 * @Fintype.card HMsgFiber i2 :=
    @Fintype.card_prod _ _ i1 i2
  rw [@Fintype.card_congr _ _ _ instP decodeHMsgEquiv, hprod, card_goodDigest, card_hMsgFiber]

private theorem hmsg_card_arith :
    HT_INST * 2 ^ 51 * BGS_NP ^ 8 * HMSG_MULT = T_GATE * HT_INST * 2 ^ 51 * BGS_Q4 ^ 2 * BGS_NP ^ 8 := by
  unfold HMSG_MULT; ring

/-- `|{a | decodeHMsg a ≠ none}| = T_GATE · HT_INST (pos) · 2^51 (leaves, uIdx) · (Q4 · N'^4)²`
    (each rank word `w < Q4 · N'^4` maps uniformly onto 4 unranked indices). -/
theorem card_decodeHMsg_some :
    (Finset.univ.filter (fun a : BitVec 256 => (decodeHMsg a).isSome)).card =
      T_GATE * HT_INST * 2 ^ 51 * BGS_Q4 ^ 2 * BGS_NP ^ 8 :=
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
