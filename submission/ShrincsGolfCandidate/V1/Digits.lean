import ShrincsGolf
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# V1 WOTS+C digit extraction, incomparability, and exact target-sum count

128-bit digest `(d_lo, d_hi : BitVec 64)` bijectively encodes 21 digits:
- `c = 0..9`: 6-bit slices of `d_lo` at bits `6*c .. 6*c+5`
- `c = 10..18`: 6-bit slices of `d_hi` at bits `6*(c-10)+7 .. 6*(c-10)+12`
- `c = 19`: 7-bit digit `d_hi &&& 127` (bits `0..6` of `d_hi`)
- `c = 20`: 7-bit digit `((d_lo >>> 60) <<< 3) ||| (d_hi >>> 61)`
-/

namespace ShrincsGolfCandidate.V1.Digits
set_option linter.constructorNameAsVariable false

def TARGET_SUM : Nat := 726

def digitMax (c : Fin 21) : Nat :=
  if c.val < 19 then 63 else 127

def extractDigit (d_lo d_hi : BitVec 64) (c : Fin 21) : Nat :=
  if c.val < 10 then
    ((d_lo >>> (6 * c.val)) &&& 63#64).toNat
  else if c.val < 19 then
    ((d_hi >>> (6 * (c.val - 10) + 7)) &&& 63#64).toNat
  else if c.val = 19 then
    (d_hi &&& 127#64).toNat
  else
    (((d_lo >>> 60) <<< 3) ||| (d_hi >>> 61)).toNat

def digitSum (d_lo d_hi : BitVec 64) : Nat :=
  ∑ c : Fin 21, extractDigit d_lo d_hi c

private theorem bv_and_63_le (x : BitVec 64) : (x &&& 63#64).toNat ≤ 63 := by
  have h : (x &&& 63#64).toNat < 2 ^ 6 := by
    rw [BitVec.toNat_and]
    exact Nat.and_lt_two_pow x.toNat (by decide : (63#64).toNat < 2 ^ 6)
  omega

private theorem bv_and_127_le (x : BitVec 64) : (x &&& 127#64).toNat ≤ 127 := by
  have h : (x &&& 127#64).toNat < 2 ^ 7 := by
    rw [BitVec.toNat_and]
    exact Nat.and_lt_two_pow x.toNat (by decide : (127#64).toNat < 2 ^ 7)
  omega

private theorem bv_d20_le (a b : BitVec 64) :
    (((a >>> 60) <<< 3) ||| (b >>> 61)).toNat ≤ 127 := by
  have ha : (a >>> 60).toNat < 2 ^ 4 := by
    rw [BitVec.toNat_ushiftRight]; have := a.isLt; omega
  have hb : (b >>> 61).toNat < 2 ^ 3 := by
    rw [BitVec.toNat_ushiftRight]; have := b.isLt; omega
  have hsh : ((a >>> 60) <<< 3).toNat < 2 ^ 7 := by
    rw [BitVec.toNat_shiftLeft]; omega
  have hor : (((a >>> 60) <<< 3) ||| (b >>> 61)).toNat < 2 ^ 7 := by
    rw [BitVec.toNat_or]
    exact Nat.or_lt_two_pow hsh (by omega)
  omega

theorem extractDigit_le_max (d_lo d_hi : BitVec 64) (c : Fin 21) :
    extractDigit d_lo d_hi c ≤ digitMax c := by
  fin_cases c <;> simp only [extractDigit, digitMax]
  all_goals first | exact bv_and_63_le _ | exact bv_and_127_le _ | exact bv_d20_le _ _ |
    (norm_num; first | exact bv_and_63_le _ | exact bv_and_127_le _ | exact bv_d20_le _ _)

theorem sum_digitMax : (∑ c : Fin 21, digitMax c) = 1451 := by
  decide

theorem verify_steps_sum (d_lo d_hi : BitVec 64) (h : digitSum d_lo d_hi = TARGET_SUM) :
    (∑ c : Fin 21, (digitMax c - extractDigit d_lo d_hi c)) = 725 := by
  have hle : ∀ c : Fin 21, extractDigit d_lo d_hi c ≤ digitMax c :=
    extractDigit_le_max d_lo d_hi
  have hadd :
      (∑ c : Fin 21, (digitMax c - extractDigit d_lo d_hi c)) +
      (∑ c : Fin 21, extractDigit d_lo d_hi c) =
      ∑ c : Fin 21, digitMax c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hle c)
  rw [sum_digitMax] at hadd
  change _ + digitSum d_lo d_hi = 1451 at hadd
  rw [h, TARGET_SUM] at hadd
  omega

private theorem slice6_bit {x y : BitVec 64} {sh : Nat}
    (h : ((x >>> sh) &&& 63#64).toNat = ((y >>> sh) &&& 63#64).toNat)
    {j : Nat} (hj : j < 6) (hsh : sh + j < 64) :
    x.getLsbD (sh + j) = y.getLsbD (sh + j) := by
  have hb := congrArg (fun n => n.testBit j) h
  simp only [BitVec.testBit_toNat, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] at hb
  have h63 : (63#64).getLsbD j = true := by interval_cases j <;> decide
  simpa [h63, hsh, Nat.add_comm] using hb

private theorem high_bit_false (x : BitVec 64) {k : Nat} (hk : 64 ≤ k) : x.getLsbD k = false := by
  rw [← BitVec.testBit_toNat]
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hk))

private theorem d20_bit (a b : BitVec 64) (j : Nat) (hj : j < 7) :
    (((a >>> 60) <<< 3) ||| (b >>> 61)).toNat.testBit j =
      ((decide (3 ≤ j) && a.getLsbD (57 + j)) || b.getLsbD (61 + j)) := by
  simp only [BitVec.testBit_toNat, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  by_cases h3 : j < 3
  · have : ¬ (3 ≤ j) := by omega
    simp [h3, this]
  · have : 3 ≤ j := by omega
    have e : 60 + (j - 3) = 57 + j := by omega
    simp [h3, this, e, show j < 64 by omega]

theorem extractDigit_injective {a b a' b' : BitVec 64}
    (h : ∀ c : Fin 21, extractDigit a b c = extractDigit a' b' c) :
    a = a' ∧ b = b' := by
  have h19 : (b &&& 127#64).toNat = (b' &&& 127#64).toNat := by
    simpa [extractDigit] using h ⟨19, by decide⟩
  have h20 : (((a >>> 60) <<< 3) ||| (b >>> 61)).toNat =
      (((a' >>> 60) <<< 3) ||| (b' >>> 61)).toNat := by
    simpa [extractDigit] using h ⟨20, by decide⟩
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    by_cases hlt : k < 60
    · let c : Fin 21 := ⟨k / 6, by omega⟩
      have hc : ((a >>> (6 * (k / 6))) &&& 63#64).toNat = ((a' >>> (6 * (k / 6))) &&& 63#64).toNat := by
        have := h c
        simp only [extractDigit, c] at this
        have hc10 : k / 6 < 10 := by omega
        simpa [hc10] using this
      have hbit := slice6_bit hc (j := k % 6) (by omega) (by omega)
      have heq : 6 * (k / 6) + k % 6 = k := by omega
      simpa [heq] using hbit
    · have hb := congrArg (fun n => n.testBit (k - 57)) h20

      rw [d20_bit _ _ _ (by omega), d20_bit _ _ _ (by omega)] at hb
      have e1 : 57 + (k - 57) = k := by omega
      have e2 : 64 ≤ 61 + (k - 57) := by omega
      have h3 : 3 ≤ k - 57 := by omega
      simpa [e1, high_bit_false b e2, high_bit_false b' e2, h3] using hb
  · apply BitVec.eq_of_getLsbD_eq
    intro k hk
    by_cases hlt7 : k < 7
    · have hb := congrArg (fun n => n.testBit k) h19
      simp only [BitVec.testBit_toNat, BitVec.getLsbD_and] at hb
      have h127 : (127#64).getLsbD k = true := by interval_cases k <;> decide
      simpa [h127] using hb
    · by_cases hlt : k < 61
      · let c : Fin 21 := ⟨(k - 7) / 6 + 10, by omega⟩
        have hc : ((b >>> (6 * ((k - 7) / 6) + 7)) &&& 63#64).toNat =
            ((b' >>> (6 * ((k - 7) / 6) + 7)) &&& 63#64).toNat := by
          have := h c
          simp only [extractDigit, c] at this
          have h1 : ¬ ((k - 7) / 6 + 10 < 10) := by omega
          have h2 : (k - 7) / 6 + 10 < 19 := by omega
          have h3 : (k - 7) / 6 + 10 - 10 = (k - 7) / 6 := by omega
          simpa [h1, h2, h3] using this
        have hbit := slice6_bit hc (j := (k - 7) % 6) (by omega) (by omega)
        have heq : 6 * ((k - 7) / 6) + 7 + (k - 7) % 6 = k := by omega
        simpa [heq] using hbit
      · have hb := congrArg (fun n => n.testBit (k - 61)) h20

        rw [d20_bit _ _ _ (by omega), d20_bit _ _ _ (by omega)] at hb
        have e1 : 61 + (k - 61) = k := by omega
        have h3 : ¬ (3 ≤ k - 61) := by omega
        simpa [e1, h3] using hb

/-- WOTS+C incomparability: two distinct 128-bit digests with equal sum 726
must differ with at least one strictly smaller digit in the first digest. -/
theorem wotsC_incomparable {a b a' b' : BitVec 64}
    (h1 : digitSum a b = TARGET_SUM) (h2 : digitSum a' b' = TARGET_SUM)
    (hne : (a, b) ≠ (a', b')) :
    ∃ c : Fin 21, extractDigit a b c < extractDigit a' b' c := by
  by_contra hall
  push Not at hall
  have heq : ∀ c : Fin 21, extractDigit a b c = extractDigit a' b' c := by
    intro c
    by_contra hc
    have hgt : extractDigit a' b' c < extractDigit a b c := lt_of_le_of_ne (hall c) (Ne.symm hc)
    have hsum : digitSum a' b' < digitSum a b :=
      Finset.sum_lt_sum (fun i _ => hall i) ⟨c, Finset.mem_univ c, hgt⟩
    omega
  obtain ⟨ha, hb⟩ := extractDigit_injective heq
  exact hne (Prod.ext ha hb)

/-! ### Exact count of 128-bit digests with `digitSum = 726` via O(n*s) sliding-window DP -/

/-- Exact value of `f` padded with 0 outside `xs`. -/
def getZ (xs : List Nat) (i : Nat) : Nat := xs[i]?.getD 0

/-- Linear-time sliding-window convolution with `{0, ..., m-1}`:
`(windowStep m xs)[s] = ∑ d : Fin m, if d ≤ s then getZ xs (s - d) else 0`.
Uses only `O(xs.length + m)` Nat ops with zero random indexing (instant in Lean kernel!). -/
def windowLoop (running : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, [] => (running + a) :: windowLoop (running + a) as []
  | a :: as, b :: bs => (running + a - b) :: windowLoop (running + a - b) as bs

def windowStep (m : Nat) (xs : List Nat) : List Nat :=
  windowLoop 0 (xs ++ List.replicate (m - 1) 0) (List.replicate m 0 ++ xs)

def sumCount64 : Nat → List Nat
  | 0 => [1]
  | n + 1 => windowStep 64 (sumCount64 n)

def sumCount128 : List Nat :=
  windowStep 128 (sumCount64 19)

def sumCountFinal : List Nat :=
  windowStep 128 sumCount128

def GOOD_DIGEST_COUNT : Nat := 1398649954056958761055170255204794880

theorem sumCountFinal_726 :
    getZ sumCountFinal 726 = GOOD_DIGEST_COUNT := by
  decide +kernel

/-- Prefix sum `prefSum xs k = ∑ i ∈ range k, getZ xs i`. -/
def prefSum (xs : List Nat) (k : Nat) : Nat :=
  ∑ i ∈ Finset.range k, getZ xs i

theorem prefSum_succ (xs : List Nat) (k : Nat) :
    prefSum xs (k + 1) = prefSum xs k + getZ xs k := by
  simp [prefSum, Finset.sum_range_succ]

theorem prefSum_sub_eq_window (xs : List Nat) (m s : Nat) (_hm : 0 < m) :
    prefSum xs (s + 1) - prefSum xs (s + 1 - m) =
      ∑ d : Fin m, if d.val ≤ s then getZ xs (s - d.val) else 0 := by
  have h1 : prefSum xs (s + 1) =
      prefSum xs (s + 1 - m) + ∑ i ∈ Finset.Ico (s + 1 - m) (s + 1), getZ xs i := by
    simp only [prefSum]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.sub_le (s + 1) m)]
  rw [h1, Nat.add_sub_cancel_left]
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun d _ => s - d.val) ?_ ?_ ?_ ?_
  · intro d hd
    have hle : d.val ≤ s := (Finset.mem_filter.mp hd).2
    have hlt : d.val < m := d.isLt
    simp only [Finset.mem_Ico]; omega
  · intro d₁ hd₁ d₂ hd₂ h
    have h1 := (Finset.mem_filter.mp hd₁).2
    have h2 := (Finset.mem_filter.mp hd₂).2
    exact Fin.ext (by omega)
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    refine ⟨⟨s - i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩
  · intro _ _; rfl

private theorem list_getZ_append_rep (xs : List Nat) (r k : Nat) :
    getZ (xs ++ List.replicate r 0) k = getZ xs k := by
  simp only [getZ, List.getElem?_append]
  split_ifs with h
  · rfl
  · by_cases h2 : k - xs.length < r
    · rw [List.getElem?_replicate, if_pos h2, List.getElem?_eq_none (by omega)]; rfl
    · rw [List.getElem?_replicate, if_neg h2, List.getElem?_eq_none (by omega)]

private theorem list_getZ_rep_append (xs : List Nat) (m k : Nat) :
    getZ (List.replicate m 0 ++ xs) k = if k < m then 0 else getZ xs (k - m) := by
  simp only [getZ, List.getElem?_append, List.length_replicate]
  split_ifs with h
  · rw [List.getElem?_replicate, if_pos h]; rfl
  · rfl

private theorem windowLoop_getZ (xs : List Nat) (m : Nat) (hm : 0 < m) :
    ∀ (k : Nat) (n : Nat) (j : Nat),
      k + n = xs.length + (m - 1) →
      j < n →
      getZ (windowLoop (prefSum xs k - prefSum xs (k - m))
              ((xs ++ List.replicate (m - 1) 0).drop k)
              ((List.replicate m 0 ++ xs).drop k)) j =
      prefSum xs (k + j + 1) - prefSum xs (k + j + 1 - m) := by
  intro k n
  induction n generalizing k with
  | zero => intro j _ hj; omega
  | succ n ih =>
    intro j hlen hj
    have hadd_lt : k < (xs ++ List.replicate (m - 1) 0).length := by
      simp [List.length_append, List.length_replicate]; omega
    have hsub_lt : k < (List.replicate m 0 ++ xs).length := by
      simp [List.length_append, List.length_replicate]; omega
    rw [List.drop_eq_getElem_cons hadd_lt, List.drop_eq_getElem_cons hsub_lt]
    simp only [windowLoop]
    have ha : (xs ++ List.replicate (m - 1) 0)[k] = getZ xs k := by
      have := list_getZ_append_rep xs (m - 1) k
      rwa [getZ, List.getElem?_eq_getElem hadd_lt] at this
    have hb : (List.replicate m 0 ++ xs)[k] = if k < m then 0 else getZ xs (k - m) := by
      have := list_getZ_rep_append xs m k
      rwa [getZ, List.getElem?_eq_getElem hsub_lt] at this
    have hstep_run :
        prefSum xs k - prefSum xs (k - m) + (xs ++ List.replicate (m - 1) 0)[k] -
          (List.replicate m 0 ++ xs)[k] =
        prefSum xs (k + 1) - prefSum xs (k + 1 - m) := by
      rw [ha, hb, prefSum_succ]
      have hmono : prefSum xs (k - m) ≤ prefSum xs k :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.sub_le k m))
      by_cases hk : k < m
      · have h1 : k - m = 0 := by omega
        have h2 : k + 1 - m = 0 := by omega
        rw [if_pos hk, h1, h2]
        simp [prefSum]
      · have h1 : k + 1 - m = (k - m) + 1 := by omega
        rw [if_neg hk, h1, prefSum_succ]
        omega
    rw [hstep_run]
    cases j with
    | zero => simp [getZ]
    | succ j =>
      have hih := ih (k + 1) j (by omega) (by omega)
      have heq : k + (j + 1) + 1 = k + 1 + j + 1 := by omega
      simpa [getZ, heq] using hih

theorem windowStep_length (m : Nat) (xs : List Nat) :
    (windowStep m xs).length = xs.length + (m - 1) := by
  have hlen : ∀ (r : Nat) (as bs : List Nat), (windowLoop r as bs).length = as.length := by
    intro r as
    induction as generalizing r with
    | nil => intro bs; cases bs <;> simp [windowLoop]
    | cons a as ih => intro bs; cases bs <;> simp [windowLoop, ih]
  simp [windowStep, hlen]

theorem windowStep_getZ (m : Nat) (hm : 0 < m) (xs : List Nat) (s : Nat) :
    getZ (windowStep m xs) s =
      ∑ d : Fin m, if d.val ≤ s then getZ xs (s - d.val) else 0 := by
  by_cases hs : s < xs.length + (m - 1)
  · have h := windowLoop_getZ xs m hm 0 (xs.length + (m - 1)) s (by omega) hs
    have h0 : prefSum xs 0 - prefSum xs (0 - m) = 0 := by simp [prefSum]
    rw [h0, List.drop_zero, List.drop_zero, Nat.zero_add] at h
    rw [windowStep, h, ← prefSum_sub_eq_window xs m s hm]
  · have hnone : getZ (windowStep m xs) s = 0 := by
      have hge : (windowStep m xs).length ≤ s := by rw [windowStep_length]; omega
      simp [getZ, List.getElem?_eq_none hge]
    rw [hnone]
    symm
    refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs with hd
    · have hge : xs.length ≤ s - d.val := by have := d.isLt; omega
      simp [getZ, List.getElem?_eq_none hge]
    · rfl

def toTuple (p : BitVec 64 × BitVec 64) : (Fin 19 → Fin 64) × Fin 128 × Fin 128 :=
  (fun i => ⟨extractDigit p.1 p.2 ⟨i.val, by omega⟩, by
      have h := extractDigit_le_max p.1 p.2 ⟨i.val, by omega⟩
      simp only [digitMax, i.isLt, reduceIte] at h; omega⟩,
   ⟨extractDigit p.1 p.2 ⟨19, by decide⟩, by
      have h := extractDigit_le_max p.1 p.2 ⟨19, by decide⟩
      simp only [digitMax, lt_self_iff_false, reduceIte] at h
      omega⟩,
   ⟨extractDigit p.1 p.2 ⟨20, by decide⟩, by
      have h := extractDigit_le_max p.1 p.2 ⟨20, by decide⟩
      simp only [digitMax] at h
      norm_num at h
      omega⟩)

theorem toTuple_injective : Function.Injective toTuple := by
  intro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 : ∀ i : Fin 19, extractDigit a b ⟨i.val, by omega⟩ = extractDigit a' b' ⟨i.val, by omega⟩ := by
    intro i; exact congrArg (fun x => (x.1 i).val) h
  have h19 : extractDigit a b ⟨19, by decide⟩ = extractDigit a' b' ⟨19, by decide⟩ :=
    congrArg (fun x => x.2.1.val) h
  have h20 : extractDigit a b ⟨20, by decide⟩ = extractDigit a' b' ⟨20, by decide⟩ :=
    congrArg (fun x => x.2.2.val) h
  have hall : ∀ c : Fin 21, extractDigit a b c = extractDigit a' b' c := by
    intro c
    by_cases hc : c.val < 19
    · exact h1 ⟨c.val, hc⟩
    · by_cases hc' : c.val = 19
      · have heq : c = ⟨19, by decide⟩ := Fin.ext hc'
        subst heq; exact h19
      · have hcv : c.val = 20 := by have := c.isLt; omega
        have heq : c = ⟨20, by decide⟩ := Fin.ext hcv
        subst heq; exact h20
  obtain ⟨ha, hb⟩ := extractDigit_injective hall
  exact Prod.ext ha hb

theorem toTuple_bijective : Function.Bijective toTuple := by
  refine (Fintype.bijective_iff_injective_and_card toTuple).mpr ⟨toTuple_injective, ?_⟩
  simp [Fintype.card_prod, Fintype.card_pi]

def tupleSum (t : (Fin 19 → Fin 64) × Fin 128 × Fin 128) : Nat :=
  (∑ i : Fin 19, (t.1 i).val) + t.2.1.val + t.2.2.val

theorem digitSum_eq_tupleSum (p : BitVec 64 × BitVec 64) :
    digitSum p.1 p.2 = tupleSum (toTuple p) := by
  have e1 : ∀ i : Fin 19, ((toTuple p).1 i).val =
      extractDigit p.1 p.2 (Fin.castSucc (Fin.castSucc i)) := fun i => rfl
  have e2 : (toTuple p).2.1.val = extractDigit p.1 p.2 (Fin.castSucc (Fin.last 19)) := rfl
  have e3 : (toTuple p).2.2.val = extractDigit p.1 p.2 (Fin.last 20) := rfl
  rw [tupleSum, e2, e3, Finset.sum_congr rfl (fun i _ => e1 i), digitSum, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc]

theorem card_fin64_sum (n s : Nat) :
    (Finset.univ.filter (fun t : Fin n → Fin 64 => (∑ i : Fin n, (t i).val) = s)).card =
      getZ (sumCount64 n) s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | zero => simp [sumCount64, getZ]
    | succ s => simp [sumCount64, getZ]
  | succ n ih =>
    let split : (Fin (n + 1) → Fin 64) ≃ (Fin n → Fin 64) × Fin 64 :=
      { toFun := fun t => (fun i => t i.castSucc, t (Fin.last n))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun t => by ext i; cases i using Fin.lastCases <;> simp
        right_inv := fun ⟨f, d⟩ => by ext <;> simp }
    have hcard :
        (Finset.univ.filter (fun t : Fin (n + 1) → Fin 64 => (∑ i, (t i).val) = s)).card =
        (Finset.univ.filter (fun p : (Fin n → Fin 64) × Fin 64 =>
          (∑ i, (p.1 i).val) + p.2.val = s)).card := by
      refine Finset.card_bij (fun t _ => split t) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        simpa [split, Fin.sum_univ_castSucc] using ht
      · intro t₁ _ t₂ _ h; exact split.injective h
      · intro p hp
        refine ⟨split.symm p, ?_, split.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        simpa [split, Fin.sum_univ_castSucc] using hp
    rw [hcard, sumCount64, windowStep_getZ 64 (by decide)]
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d.val ≤ s
    · rw [if_pos hd, ← ih (s - d.val), Finset.card_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      dsimp only
      by_cases h : (∑ i, (f i).val) + d.val = s
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    · rw [if_neg hd]
      refine Finset.sum_eq_zero fun f _ => ?_
      dsimp only
      rw [if_neg (by omega)]

private theorem card_prod128 (n s : Nat) :
    (Finset.univ.filter (fun t : (Fin n → Fin 64) × Fin 128 =>
        (∑ i : Fin n, (t.1 i).val) + t.2.val = s)).card =
      getZ (windowStep 128 (sumCount64 n)) s := by
  rw [windowStep_getZ 128 (by decide)]
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : d.val ≤ s
  · rw [if_pos hd, ← card_fin64_sum n (s - d.val), Finset.card_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only
    by_cases h : (∑ i, (f i).val) + d.val = s
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun f _ => ?_
    dsimp only
    rw [if_neg (by omega)]

theorem card_good_digests :
    (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 => digitSum p.1 p.2 = TARGET_SUM)).card =
      GOOD_DIGEST_COUNT := by
  have hbij :
      (Finset.univ.filter (fun p : BitVec 64 × BitVec 64 => digitSum p.1 p.2 = TARGET_SUM)).card =
      (Finset.univ.filter (fun t : (Fin 19 → Fin 64) × Fin 128 × Fin 128 =>
        tupleSum t = TARGET_SUM)).card := by
    refine Finset.card_bij (fun p _ => toTuple p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rwa [← digitSum_eq_tupleSum]
    · intro p₁ _ p₂ _ h; exact toTuple_injective h
    · intro t ht
      obtain ⟨p, rfl⟩ := toTuple_bijective.2 t
      refine ⟨p, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rwa [digitSum_eq_tupleSum]
  let assoc : (Fin 19 → Fin 64) × Fin 128 × Fin 128 ≃ ((Fin 19 → Fin 64) × Fin 128) × Fin 128 :=
    (Equiv.prodAssoc _ _ _).symm
  have hassoc :
      (Finset.univ.filter (fun t : (Fin 19 → Fin 64) × Fin 128 × Fin 128 =>
        tupleSum t = TARGET_SUM)).card =
      (Finset.univ.filter (fun t : ((Fin 19 → Fin 64) × Fin 128) × Fin 128 =>
        (∑ i : Fin 19, (t.1.1 i).val) + t.1.2.val + t.2.val = TARGET_SUM)).card := by
    refine Finset.card_bij (fun t _ => assoc t) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht
    · intro t₁ _ t₂ _ h; exact assoc.injective h
    · intro t ht
      refine ⟨assoc.symm t, ?_, assoc.apply_symm_apply t⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ht
  rw [hbij, hassoc, ← sumCountFinal_726, sumCountFinal, windowStep_getZ 128 (by decide)]
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hd : d.val ≤ 726 := by have := d.isLt; omega
  rw [if_pos hd, sumCount128, ← card_prod128 19 (726 - d.val), Finset.card_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [TARGET_SUM]
  by_cases h : (∑ i, (f.1 i).val) + f.2.val + d.val = 726
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]

theorem good_digest_count_gt : 41 * 2 ^ 128 ≤ 10000 * GOOD_DIGEST_COUNT := by
  decide

end ShrincsGolfCandidate.V1.Digits
