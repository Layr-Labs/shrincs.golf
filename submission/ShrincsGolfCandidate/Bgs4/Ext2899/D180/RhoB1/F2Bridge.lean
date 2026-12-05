import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Sem
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.F2Eval

/-!
# RHO-B1 · Semantic bridge for `F2` (`9L5`, `K = 2300`)

Connects `f2EvalList f2Lvl2All` to `ieF2Sum` for all `34` pairs `(m, v)`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1

open ShrincsGolfCandidate.Bgs4.Ext2899.D180
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.Codebook
open ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocal
open scoped BigOperators

/-! ### 1. Slot indexing & `f2SpecOf` algebra -/

def f2Idx (m v : Nat) : Nat :=
  match v with
  | 1 => m - 1
  | 2 => 10 + (m - 2)
  | 3 => 19 + (m - 3)
  | _ => 27 + (m - 4)

def f2SpecOf (g : Nat → Nat → Int) (i : Nat) : Int :=
  if i < 10 then g (i + 1) 1
  else if i < 19 then g (i - 10 + 2) 2
  else if i < 27 then g (i - 19 + 3) 3
  else g (i - 27 + 4) 4

theorem f2SpecOf_zero (i : Nat) : f2SpecOf (fun _ _ => 0) i = 0 := by
  unfold f2SpecOf; split_ifs <;> rfl

theorem f2SpecOf_add (g1 g2 : Nat → Nat → Int) (i : Nat) :
    f2SpecOf (fun m v => g1 m v + g2 m v) i = f2SpecOf g1 i + f2SpecOf g2 i := by
  unfold f2SpecOf; split_ifs <;> rfl

theorem f2SpecOf_sub (g1 g2 : Nat → Nat → Int) (i : Nat) :
    f2SpecOf (fun m v => g1 m v - g2 m v) i = f2SpecOf g1 i - f2SpecOf g2 i := by
  unfold f2SpecOf; split_ifs <;> rfl

theorem f2SpecOf_neg (g : Nat → Nat → Int) (i : Nat) :
    f2SpecOf (fun m v => - g m v) i = - f2SpecOf g i := by
  unfold f2SpecOf; split_ifs <;> rfl

theorem f2SpecOf_smul (c : Int) (g : Nat → Nat → Int) (i : Nat) :
    f2SpecOf (fun m v => c * g m v) i = c * f2SpecOf g i := by
  unfold f2SpecOf; split_ifs <;> rfl

theorem f2SpecOf_list_sum {α : Type} (l : List α) (f : α → Nat → Nat → Int) (i : Nat) :
    f2SpecOf (fun m v => (l.map fun x => f x m v).sum) i = (l.map fun x => f2SpecOf (f x) i).sum := by
  unfold f2SpecOf; split_ifs <;> rfl

theorem f2SpecOf_f2Idx (g : Nat → Nat → Int) {m v : Nat}
    (hm1 : 1 ≤ m) (hm10 : m ≤ 10) (hv1 : 1 ≤ v) (hvm : v ≤ m) (hv4 : v ≤ 4) :
    f2SpecOf g (f2Idx m v) = g m v := by
  have hcases : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simp only [f2Idx, f2SpecOf]; rw [if_pos (by omega)]; congr 1; omega
  · simp only [f2Idx, f2SpecOf]; rw [if_neg (by omega), if_pos (by omega)]; congr 1; omega
  · simp only [f2Idx, f2SpecOf]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; congr 1; omega
  · simp only [f2Idx, f2SpecOf]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; congr 1; omega

theorem f2Idx_lt_34 {m v : Nat} (hm10 : m ≤ 10) (hv1 : 1 ≤ v) (hv4 : v ≤ 4) :
    f2Idx m v < 34 := by
  have hcases : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> simp only [f2Idx] <;> omega

theorem nat_beq_false {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases heq : a == b
  · rfl
  · exact absurd (beq_iff_eq.mp heq) h

/-! ### 2. `packF2Vec` & `PairBound` arithmetic -/

private theorem pack_split {A B : Nat} (f : Nat → Nat) :
    pack (A + B) f = pack A f + XB ^ A * pack B (fun i => f (A + i)) := by
  unfold pack
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro i _; rw [pow_add]; ring

def hornerSpec (k D : Nat) : Nat := ∑ j ∈ Finset.range k, D ^ j * XB ^ j

theorem hornerSpec_succ (k D : Nat) :
    hornerSpec (k + 1) D = 1 + (D * XB) * hornerSpec k D := by
  unfold hornerSpec
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one, pow_succ]
  rw [add_comm]; congr 1
  apply Finset.sum_congr rfl; intro j _; ring

theorem hornerSpec_zero : ∀ k, 1 ≤ k → hornerSpec k 0 = 1
  | 0, hk => by omega
  | k + 1, _ => by rw [hornerSpec_succ]; simp only [zero_mul, add_zero]

private def hornerN (x : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => 1 + x * hornerN x k

private theorem hornerN_eq (D : Nat) : ∀ k, hornerN (D * XB) k = hornerSpec (k + 1) D
  | 0 => by simp only [hornerN, hornerSpec, Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
  | k + 1 => by rw [hornerN, hornerN_eq D k, ← hornerSpec_succ]

private theorem horner10_eq (D : Nat) :
    horner10 (D * XB) = (hornerSpec 7 D, hornerSpec 8 D, hornerSpec 9 D, hornerSpec 10 D) := by
  have h : horner10 (D * XB) =
      (hornerN (D * XB) 6, hornerN (D * XB) 7, hornerN (D * XB) 8, hornerN (D * XB) 9) := rfl
  rw [h, hornerN_eq D 6, hornerN_eq D 7, hornerN_eq D 8, hornerN_eq D 9]

private def f2LimbFn (pA D i : Nat) : Nat :=
  if i < 10 then pA * D ^ i
  else if i < 19 then pA ^ 2 * D ^ (i - 10)
  else if i < 27 then pA ^ 3 * D ^ (i - 19)
  else pA ^ 4 * D ^ (i - 27)

section IrredDefs
attribute [local irreducible] BASE320 XB

private theorem XB8_eq : XB8 = XB ^ 8 := by unfold XB8; rfl
private theorem XB9_eq : XB9 = XB ^ 9 := by unfold XB9; rfl
private theorem XB10_eq : XB10 = XB ^ 10 := by unfold XB10; rfl

theorem packF2Vec_eq (pA D : Nat) :
    packF2Vec pA D = pack 34 (f2LimbFn pA D) := by
  have hRHS : pack 34 (f2LimbFn pA D) =
      pA * (hornerSpec 10 D + XB ^ 10 * (pA * (hornerSpec 9 D + XB ^ 9 * (pA * (hornerSpec 8 D + XB ^ 8 * (pA * hornerSpec 7 D)))))) := by
    rw [show (34 : Nat) = 10 + 24 by rfl, pack_split]
    rw [show (24 : Nat) = 9 + 15 by rfl, pack_split]
    rw [show (15 : Nat) = 8 + 7 by rfl, pack_split]
    have hs : ∀ (k : Nat) (f : Nat → Nat), (∀ i < k, f i = D ^ i) →
        pack k (fun i => pA * f i) = pA * hornerSpec k D := by
      intro k f hf; rw [← pack_smul]; congr 1
      unfold pack hornerSpec; apply Finset.sum_congr rfl; intro i hi
      rw [hf i (Finset.mem_range.mp hi)]
    have c10 : pack 10 (f2LimbFn pA D) = pA * hornerSpec 10 D := by
      calc pack 10 (f2LimbFn pA D) = pack 10 (fun i => pA * D ^ i) := by
            apply pack_congr; intro i hi; simp only [f2LimbFn, hi, ↓reduceIte]
        _ = pA * hornerSpec 10 D := hs 10 (fun i => D ^ i) (fun _ _ => rfl)
    have c9 : pack 9 (fun i => f2LimbFn pA D (10 + i)) = pA ^ 2 * hornerSpec 9 D := by
      calc pack 9 (fun i => f2LimbFn pA D (10 + i)) = pack 9 (fun i => pA * (pA * D ^ i)) := by
            apply pack_congr; intro i hi
            simp only [f2LimbFn, show ¬ (10 + i < 10) by omega, show 10 + i < 19 by omega, ↓reduceIte,
              Nat.add_sub_cancel_left]; ring
        _ = pA ^ 2 * hornerSpec 9 D := by
            rw [← pack_smul, hs 9 (fun i => D ^ i) (fun _ _ => rfl)]; ring
    have c8 : pack 8 (fun i => f2LimbFn pA D (10 + (9 + i))) = pA ^ 3 * hornerSpec 8 D := by
      calc pack 8 (fun i => f2LimbFn pA D (10 + (9 + i))) = pack 8 (fun i => pA * (pA * (pA * D ^ i))) := by
            apply pack_congr; intro i hi
            simp only [f2LimbFn, show ¬ (10 + (9 + i) < 10) by omega,
              show ¬ (10 + (9 + i) < 19) by omega, show 10 + (9 + i) < 27 by omega, ↓reduceIte,
              show 10 + (9 + i) - 19 = i by omega]; ring
        _ = pA ^ 3 * hornerSpec 8 D := by
            rw [← pack_smul, ← pack_smul, hs 8 (fun i => D ^ i) (fun _ _ => rfl)]; ring
    have c7 : pack 7 (fun i => f2LimbFn pA D (10 + (9 + (8 + i)))) = pA ^ 4 * hornerSpec 7 D := by
      calc pack 7 (fun i => f2LimbFn pA D (10 + (9 + (8 + i)))) =
              pack 7 (fun i => pA * (pA * (pA * (pA * D ^ i)))) := by
            apply pack_congr; intro i hi
            simp only [f2LimbFn, show ¬ (10 + (9 + (8 + i)) < 10) by omega,
              show ¬ (10 + (9 + (8 + i)) < 19) by omega,
              show ¬ (10 + (9 + (8 + i)) < 27) by omega, ↓reduceIte,
              show 10 + (9 + (8 + i)) - 27 = i by omega]; ring
        _ = pA ^ 4 * hornerSpec 7 D := by
            rw [← pack_smul, ← pack_smul, ← pack_smul, hs 7 (fun i => D ^ i) (fun _ _ => rfl)]; ring
    rw [c10, c9, c8, c7]; ring
  rw [hRHS]; unfold packF2Vec
  by_cases hD : D = 0
  · simp only [hD, beq_self_eq_true, ↓reduceIte]
    rw [hornerSpec_zero 7 (by omega), hornerSpec_zero 8 (by omega),
      hornerSpec_zero 9 (by omega), hornerSpec_zero 10 (by omega), XB8_eq, XB9_eq, XB10_eq]
    ring
  · rw [if_neg (by simp only [nat_beq_false hD]; decide)]
    rw [horner10_eq D, XB8_eq, XB9_eq, XB10_eq]

private theorem pow_mul_pow_le_10 {a b v w : Nat} (hvw : v + w ≤ 10) :
    a ^ v * b ^ w ≤ (a + b + 1) ^ 10 := by
  have ha : a ≤ a + b + 1 := by omega
  have hb : b ≤ a + b + 1 := by omega
  calc a ^ v * b ^ w
      ≤ (a + b + 1) ^ v * (a + b + 1) ^ w :=
        Nat.mul_le_mul (Nat.pow_le_pow_left ha v) (Nat.pow_le_pow_left hb w)
    _ = (a + b + 1) ^ (v + w) := (Nat.pow_add _ _ _).symm
    _ ≤ (a + b + 1) ^ 10 := Nat.pow_le_pow_right (by omega) hvw

theorem packF2Vec_pairBound (pA D : Nat) :
    PairBound 34 (packF2Vec pA D, 0) ((pA + D + 1) ^ 10)
      (f2SpecOf (fun m v => (pA : Int) ^ v * (D : Int) ^ (m - v))) := by
  refine ⟨f2LimbFn pA D, fun _ => 0, packF2Vec_eq pA D, (pack_zero 34).symm, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, Nat.zero_le _⟩
    unfold f2LimbFn
    by_cases h1 : i < 10
    · simp only [h1, ↓reduceIte]; simpa using pow_mul_pow_le_10 (a := pA) (b := D) (v := 1) (w := i) (by omega)
    · by_cases h2 : i < 19
      · simp only [h1, h2, ↓reduceIte]; exact pow_mul_pow_le_10 (a := pA) (b := D) (v := 2) (w := i - 10) (by omega)
      · by_cases h3 : i < 27
        · simp only [h1, h2, h3, ↓reduceIte]; exact pow_mul_pow_le_10 (a := pA) (b := D) (v := 3) (w := i - 19) (by omega)
        · simp only [h1, h2, h3, ↓reduceIte]; exact pow_mul_pow_le_10 (a := pA) (b := D) (v := 4) (w := i - 27) (by omega)
  · intro i _
    unfold f2LimbFn f2SpecOf
    by_cases h1 : i < 10
    · simp only [h1, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, sub_zero, pow_one,
        Nat.add_sub_cancel]
    · by_cases h2 : i < 19
      · simp only [h1, h2, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, sub_zero,
          show i - 10 + 2 - 2 = i - 10 by omega]
      · by_cases h3 : i < 27
        · simp only [h1, h2, h3, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, sub_zero,
            show i - 19 + 3 - 3 = i - 19 by omega]
        · simp only [h1, h2, h3, ↓reduceIte, Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, sub_zero,
            show i - 27 + 4 - 4 = i - 27 by omega]

end IrredDefs

/-! ### 3. Bitset helpers -/

theorem pqP_pqLit {k c : Nat} (hk : k < 6) (hc1 : 1 ≤ c) (hc : c ≤ bgsCap k) :
    pqP pqLit k c = bitsOf keptList (fun r => decide (digNat r k < c)) :=
  pqP_mkPQ tbLit_valid hk hc1 hc

theorem pqQ_pqLit {k c : Nat} (hk : k < 6) (hc1 : 1 ≤ c) (hc : c ≤ bgsCap k) :
    pqQ pqLit k c = bitsOf keptList (fun r => decide (digNat r k = c)) :=
  pqQ_mkPQ tbLit_valid hk hc1 hc

section MaskAndSpec
attribute [local irreducible] keptRanks tbLit pqLit bgsUnrank BASE320 XB

theorem countP_zero_of_bitsOf_eq_zero {p : Nat → Bool}
    (h : bitsOf keptList p = 0) : keptList.countP p = 0 := by
  rw [← pop_bitsOf keptList p (by rw [keptList_length]; decide), h]; rfl

theorem pop_and_Qle {pE : Nat → Bool} {k c : Nat} (hk : k < 6) (hc : c ≤ bgsCap k) :
    pop (bitsOf keptList pE &&& pqLE pqLit tbLit.ones k c) =
      keptList.countP (fun r => pE r && decide (digNat r k ≤ c)) := by
  rw [pqLE_pqLit hk hc, bitsOf_land, pop_bitsOf _ _ (by rw [keptList_length]; decide)]

theorem pop_and_Q5 {pE : Nat → Bool} {c : Nat} (hc1 : 1 ≤ c) (hc : c ≤ bgsCap 5) :
    pop (bitsOf keptList pE &&& pqQ pqLit 5 c) =
      keptList.countP (fun r => pE r && decide (digNat r 5 = c)) := by
  rw [pqQ_pqLit (by omega) hc1 hc, bitsOf_land, pop_bitsOf _ _ (by rw [keptList_length]; decide)]

theorem pop_and_P {pA : Nat → Bool} {k c : Nat} (hk : k < 6) (hc1 : 1 ≤ c) (hc : c ≤ bgsCap k) :
    pop (bitsOf keptList pA &&& pqP pqLit k c) =
      keptList.countP (fun r => pA r && decide (digNat r k < c)) := by
  rw [pqP_pqLit hk hc1 hc, bitsOf_land, pop_bitsOf _ _ (by rw [keptList_length]; decide)]

private theorem countP_le_add_eq (pE : Nat → Bool) {c : Nat} (hc1 : 1 ≤ c) :
    keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c - 1)) +
      keptList.countP (fun r => pE r && decide (digNat r 5 = c)) =
      keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c)) := by
  obtain ⟨c', rfl⟩ := (show ∃ c', c = c' + 1 from ⟨c - 1, by omega⟩)
  simp only [Nat.add_sub_cancel]
  induction keptList with
  | nil => simp only [List.countP_nil]
  | cons a t ih =>
    simp only [List.countP_cons]
    have hstep : (if (pE a && decide (digNat a 5 ≤ c')) = true then 1 else 0) +
        (if (pE a && decide (digNat a 5 = c' + 1)) = true then 1 else 0) =
        if (pE a && decide (digNat a 5 ≤ c' + 1)) = true then 1 else 0 := by
      cases pE a
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · simp only [Bool.true_and, decide_eq_true_eq]
        split_ifs <;> omega
    omega

/-! ### 4. Intermediate semantic recursion `stepF2Spec` -/

def stepF2Spec (k : Nat) (pA pE : Nat → Bool) (D m v : Nat) : Int :=
  if hk : k < 6 then
    let d0 := if k < 5 then wt5 k * keptList.countP pA else 0
    stepF2Spec (k + 1) pA pE (D + d0) m v +
      ∑ c ∈ Finset.Icc 1 (bgsCap k),
        (- stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
            (fun r => pE r && decide (digNat r k ≤ c)) D m v +
          stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
            (fun r => pE r && decide (digNat r k ≤ c - 1)) D m v)
  else
    (keptList.countP pE : Int) ^ 2 * (keptList.countP pA : Int) ^ v * (D : Int) ^ (m - v)
termination_by 6 - k

private theorem stepF2Spec_6 (pA pE : Nat → Bool) (D m v : Nat) :
    stepF2Spec 6 pA pE D m v =
      (keptList.countP pE : Int) ^ 2 * (keptList.countP pA : Int) ^ v * (D : Int) ^ (m - v) := by
  rw [stepF2Spec, dif_neg (by omega)]

private theorem stepF2Spec_lt6 {k : Nat} (hk : k < 6) (pA pE : Nat → Bool) (D m v : Nat) :
    stepF2Spec k pA pE D m v =
      stepF2Spec (k + 1) pA pE (D + if k < 5 then wt5 k * keptList.countP pA else 0) m v +
        ∑ c ∈ Finset.Icc 1 (bgsCap k),
          (- stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
              (fun r => pE r && decide (digNat r k ≤ c)) D m v +
            stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
              (fun r => pE r && decide (digNat r k ≤ c - 1)) D m v) := by
  rw [stepF2Spec, dif_pos hk]

private theorem stepF2Spec_zero_left {k : Nat} (hk : k ≤ 6) {pA pE : Nat → Bool}
    (hA : keptList.countP pA = 0) (D m v : Nat) (hv : 1 ≤ v) :
    stepF2Spec k pA pE D m v = 0 := by
  induction n : 6 - k generalizing k pA pE D with
  | zero =>
    have hk6 : k = 6 := by omega
    subst hk6
    rw [stepF2Spec_6, hA, Nat.cast_zero, zero_pow (Nat.ne_of_gt hv), mul_zero, zero_mul]
  | succ d ih =>
    have hk6 : k < 6 := by omega
    rw [stepF2Spec_lt6 hk6]
    have ha0 : ∀ r ∈ keptList, pA r = false := fun r hr => by
      by_contra ht
      have hpos : 0 < keptList.countP pA :=
        List.countP_pos_iff.mpr ⟨r, hr, Bool.eq_true_of_not_eq_false ht⟩
      omega
    have h0 := ih (k := k + 1) (by omega) (pE := pE) hA (D + if k < 5 then wt5 k * keptList.countP pA else 0) (by omega)
    have hsum : ∑ c ∈ Finset.Icc 1 (bgsCap k),
        (- stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
            (fun r => pE r && decide (digNat r k ≤ c)) D m v +
          stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
            (fun r => pE r && decide (digNat r k ≤ c - 1)) D m v) = 0 := by
      apply Finset.sum_eq_zero; intro c _
      have hc0 : keptList.countP (fun r => pA r && decide (digNat r k < c)) = 0 :=
        List.countP_eq_zero.mpr (fun r hr => by simp only [ha0 r hr, Bool.false_and, Bool.false_eq_true, not_false_eq_true])
      rw [ih (k := k + 1) (by omega) (pE := fun r => pE r && decide (digNat r k ≤ c)) hc0 D (by omega),
          ih (k := k + 1) (by omega) (pE := fun r => pE r && decide (digNat r k ≤ c - 1)) hc0 D (by omega)]; ring
    rw [h0, hsum, add_zero]

private theorem stepF2Spec_zero_right {k : Nat} (hk : k ≤ 6) {pA pE : Nat → Bool}
    (hE : keptList.countP pE = 0) (D m v : Nat) :
    stepF2Spec k pA pE D m v = 0 := by
  induction n : 6 - k generalizing k pA pE D with
  | zero =>
    have hk6 : k = 6 := by omega
    subst hk6
    rw [stepF2Spec_6, hE, Nat.cast_zero, zero_pow (by omega), zero_mul, zero_mul]
  | succ d ih =>
    have hk6 : k < 6 := by omega
    rw [stepF2Spec_lt6 hk6]
    have he0 : ∀ r ∈ keptList, pE r = false := fun r hr => by
      by_contra ht
      have hpos : 0 < keptList.countP pE :=
        List.countP_pos_iff.mpr ⟨r, hr, Bool.eq_true_of_not_eq_false ht⟩
      omega
    have h0 := ih (k := k + 1) (by omega) (pA := pA) hE (D + if k < 5 then wt5 k * keptList.countP pA else 0) (by omega)
    have hsum : ∑ c ∈ Finset.Icc 1 (bgsCap k),
        (- stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
            (fun r => pE r && decide (digNat r k ≤ c)) D m v +
          stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
            (fun r => pE r && decide (digNat r k ≤ c - 1)) D m v) = 0 := by
      apply Finset.sum_eq_zero; intro c _
      have hc1 : keptList.countP (fun r => pE r && decide (digNat r k ≤ c)) = 0 :=
        List.countP_eq_zero.mpr (fun r hr => by simp only [he0 r hr, Bool.false_and, Bool.false_eq_true, not_false_eq_true])
      have hc2 : keptList.countP (fun r => pE r && decide (digNat r k ≤ c - 1)) = 0 :=
        List.countP_eq_zero.mpr (fun r hr => by simp only [he0 r hr, Bool.false_and, Bool.false_eq_true, not_false_eq_true])
      rw [ih (k := k + 1) (by omega) (pA := fun r => pA r && decide (digNat r k < c)) hc1 D (by omega),
          ih (k := k + 1) (by omega) (pA := fun r => pA r && decide (digNat r k < c)) hc2 D (by omega)]; ring
    rw [h0, hsum, add_zero]

private theorem f2SpecOf_zero_left {k : Nat} (hk : k ≤ 6) {pA pE : Nat → Bool}
    (hA : keptList.countP pA = 0) (D i : Nat) :
    f2SpecOf (stepF2Spec k pA pE D) i = 0 := by
  unfold f2SpecOf
  by_cases h1 : i < 10
  · rw [if_pos h1, stepF2Spec_zero_left hk hA D _ _ (by omega)]
  · by_cases h2 : i < 19
    · rw [if_neg h1, if_pos h2, stepF2Spec_zero_left hk hA D _ _ (by omega)]
    · by_cases h3 : i < 27
      · rw [if_neg h1, if_neg h2, if_pos h3, stepF2Spec_zero_left hk hA D _ _ (by omega)]
      · rw [if_neg h1, if_neg h2, if_neg h3, stepF2Spec_zero_left hk hA D _ _ (by omega)]

private theorem f2SpecOf_zero_right {k : Nat} (hk : k ≤ 6) {pA pE : Nat → Bool}
    (hE : keptList.countP pE = 0) (D i : Nat) :
    f2SpecOf (stepF2Spec k pA pE D) i = 0 := by
  unfold f2SpecOf
  by_cases h1 : i < 10
  · rw [if_pos h1, stepF2Spec_zero_right hk hE D _ _]
  · by_cases h2 : i < 19
    · rw [if_neg h1, if_pos h2, stepF2Spec_zero_right hk hE D _ _]
    · by_cases h3 : i < 27
      · rw [if_neg h1, if_neg h2, if_pos h3, stepF2Spec_zero_right hk hE D _ _]
      · rw [if_neg h1, if_neg h2, if_neg h3, stepF2Spec_zero_right hk hE D _ _]

/-! ### 5. Proof (B): `PairBound 34` from `f2Leaf` up to `f2EvalList f2Lvl2All` -/

private def leafC0Spec (pA pE : Nat → Bool) (D m v : Nat) : Int :=
  (keptList.countP pE : Int) ^ 2 * (keptList.countP pA : Int) ^ v * (D : Int) ^ (m - v)

private def leafLoopSpec (pA pE : Nat → Bool) (D lo cnt m v : Nat) : Int :=
  ∑ c ∈ Finset.Ico lo (lo + cnt),
    (((keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c)) : Int) ^ 2 -
      (keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c - 1)) : Int) ^ 2) *
      (keptList.countP (fun r => pA r && decide (digNat r 5 < c)) : Int) ^ v * (D : Int) ^ (m - v))

private theorem f2LeafLoop_pairBound (Am Em D : Nat) (pA pE : Nat → Bool)
    (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE)
    (hD : D ≤ 71300) :
    ∀ cnt c q0 acc (Bacc : Nat) (sAcc : Nat → Int),
      1 ≤ c → c + cnt ≤ 9 →
      q0 = keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c - 1)) →
      PairBound 34 (0, acc) Bacc sAcc →
      PairBound 34 (0, f2LeafLoop Am Em D cnt c q0 acc)
        (Bacc + cnt * (2300 * 2300 * (2300 + 71300 + 1) ^ 10))
        (fun i => sAcc i - f2SpecOf (leafLoopSpec pA pE D c cnt) i)
  | 0, c, q0, acc, Bacc, sAcc, _, _, _, hacc => by
    refine pairBound_congr (pairBound_mono (by simp only [Nat.zero_mul, Nat.add_zero]; exact le_rfl) hacc) fun i _ => ?_
    have hspec : leafLoopSpec pA pE D c 0 = fun _ _ => 0 := by
      funext m v; simp only [leafLoopSpec, Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
    rw [hspec, f2SpecOf_zero, sub_zero]
  | n + 1, c, q0, acc, Bacc, sAcc, hc1, hcn, hq0, hacc => by
    have hc8 : c ≤ bgsCap 5 := by change c ≤ 8; omega
    have hdq : pop (Em &&& pqQ pqLit 5 c) =
        keptList.countP (fun r => pE r && decide (digNat r 5 = c)) := by
      rw [hEm]; exact pop_and_Q5 hc1 hc8
    have hq_next : q0 + keptList.countP (fun r => pE r && decide (digNat r 5 = c)) =
        keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c)) := by
      rw [hq0]; exact countP_le_add_eq pE hc1
    have hico : Finset.Ico c (c + (n + 1)) = insert c (Finset.Ico (c + 1) (c + 1 + n)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : c ∉ Finset.Ico (c + 1) (c + 1 + n) := by simp only [Finset.mem_Ico]; omega
    let termFn := fun m v =>
      ((keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c)) : Int) ^ 2 -
        (keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c - 1)) : Int) ^ 2) *
        (keptList.countP (fun r => pA r && decide (digNat r 5 < c)) : Int) ^ v * (D : Int) ^ (m - v)
    have hsplitSpec : ∀ i, f2SpecOf (leafLoopSpec pA pE D c (n + 1)) i =
        f2SpecOf termFn i + f2SpecOf (leafLoopSpec pA pE D (c + 1) n) i := by
      intro i
      have hfn : leafLoopSpec pA pE D c (n + 1) = fun m v => termFn m v + leafLoopSpec pA pE D (c + 1) n m v := by
        funext m v; unfold leafLoopSpec termFn; rw [hico, Finset.sum_insert hnot]
      rw [hfn, f2SpecOf_add]
    rw [f2LeafLoop]; dsimp only
    by_cases hdqz : pop (Em &&& pqQ pqLit 5 c) = 0
    · rw [if_pos (beq_iff_eq.mpr hdqz)]
      have hd0 : keptList.countP (fun r => pE r && decide (digNat r 5 = c)) = 0 := by rw [← hdq, hdqz]
      have hq_eq : keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c)) =
          keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c - 1)) := by
        rw [← hq_next, hq0, hd0, add_zero]
      have hq_c1 : q0 = keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c + 1 - 1)) := by
        rw [Nat.add_sub_cancel, hq_eq, hq0]
      have ih := f2LeafLoop_pairBound Am Em D pA pE hAm hEm hD n (c + 1) q0 acc Bacc sAcc
        (by omega) (by omega) hq_c1 hacc
      refine pairBound_mono (by ring_nf; omega) (pairBound_congr ih fun i _ => ?_)
      have ht0 : termFn = fun _ _ => 0 := by
        funext m v; dsimp only [termFn]; rw [hq_eq]; ring
      rw [hsplitSpec i, ht0, f2SpecOf_zero, zero_add]
    · rw [if_neg (by simp only [nat_beq_false hdqz]; decide)]
      have hAm5 : Am &&& pqP pqLit 5 c = bitsOf keptList (fun r => pA r && decide (digNat r 5 < c)) := by
        rw [hAm, pqP_pqLit (by omega) hc1 hc8, bitsOf_land]
      have hq_next' : q0 + pop (Em &&& pqQ pqLit 5 c) =
          keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c + 1 - 1)) := by
        rw [Nat.add_sub_cancel, hdq]; exact hq_next
      by_cases hAz : (Am &&& pqP pqLit 5 c) = 0
      · rw [if_pos (beq_iff_eq.mpr hAz)]
        have hA50 : keptList.countP (fun r => pA r && decide (digNat r 5 < c)) = 0 :=
          countP_zero_of_bitsOf_eq_zero (hAm5 ▸ hAz)
        have ih := f2LeafLoop_pairBound Am Em D pA pE hAm hEm hD n (c + 1)
          (q0 + pop (Em &&& pqQ pqLit 5 c)) acc Bacc sAcc (by omega) (by omega) hq_next' hacc
        refine pairBound_mono (by ring_nf; omega) (pairBound_congr ih fun i _ => ?_)
        have ht0 : ∀ m v, 1 ≤ v → termFn m v = 0 := fun m v hv => by
          dsimp only [termFn]; rw [hA50, Nat.cast_zero, zero_pow (Nat.ne_of_gt hv), mul_zero, zero_mul]
        have hf0 : f2SpecOf termFn i = 0 := by
          unfold f2SpecOf
          by_cases h1 : i < 10
          · rw [if_pos h1, ht0 _ 1 (by omega)]
          · by_cases h2 : i < 19
            · rw [if_neg h1, if_pos h2, ht0 _ 2 (by omega)]
            · by_cases h3 : i < 27
              · rw [if_neg h1, if_neg h2, if_pos h3, ht0 _ 3 (by omega)]
              · rw [if_neg h1, if_neg h2, if_neg h3, ht0 _ 4 (by omega)]
        rw [hsplitSpec i, hf0, zero_add]
      · rw [if_neg (by simp only [nat_beq_false hAz]; decide)]
        have hpopA : pop (Am &&& pqP pqLit 5 c) =
            keptList.countP (fun r => pA r && decide (digNat r 5 < c)) := by
          rw [hAm]; exact pop_and_P (by omega) hc1 hc8
        let dq := pop (Em &&& pqQ pqLit 5 c)
        let pA5 := pop (Am &&& pqP pqLit 5 c)
        have hqdiff_bound : dq * (2 * q0 + dq) ≤ 2300 * 2300 := by
          have hq1_le : q0 + dq ≤ 2300 := by
            rw [show q0 + dq = keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c)) by rw [← hq_next]; dsimp [dq]; rw [hdq]]
            exact le_trans List.countP_le_length (by rw [keptList_length])
          have hid : dq * (2 * q0 + dq) + q0 * q0 = (q0 + dq) * (q0 + dq) := by ring
          have hsq : (q0 + dq) * (q0 + dq) ≤ 2300 * 2300 := Nat.mul_le_mul hq1_le hq1_le
          omega
        have hpA_le : pA5 ≤ 2300 := by
          dsimp [pA5]; rw [hpopA]; exact le_trans List.countP_le_length (by rw [keptList_length])
        have hstepB : PairBound 34 (0, dq * (2 * q0 + dq) * packF2Vec pA5 D)
            (2300 * 2300 * (2300 + 71300 + 1) ^ 10) (fun i => - f2SpecOf termFn i) := by
          have hsw := pairBound_swap (pairBound_smul (c := dq * (2 * q0 + dq)) (packF2Vec_pairBound pA5 D))
          have hmulB : dq * (2 * q0 + dq) * (pA5 + D + 1) ^ 10 ≤ 2300 * 2300 * (2300 + 71300 + 1) ^ 10 :=
            Nat.mul_le_mul hqdiff_bound (Nat.pow_le_pow_left (by omega) 10)
          refine pairBound_mono hmulB (pairBound_congr hsw fun i _ => ?_)
          change - (((dq * (2 * q0 + dq) : Nat) : Int) * f2SpecOf (fun m v => (pA5 : Int) ^ v * (D : Int) ^ (m - v)) i) = - f2SpecOf termFn i
          rw [← f2SpecOf_smul, ← f2SpecOf_neg]; congr 1
          have hqd : ((dq * (2 * q0 + dq) : Nat) : Int) =
              (keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c)) : Int) ^ 2 -
                (keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c - 1)) : Int) ^ 2 := by
            have h1 : (q0 + dq : Int) = (keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c)) : Int) := by
              exact_mod_cast (by rw [← hq_next]; dsimp [dq]; rw [hdq])
            have h0 : (q0 : Int) = (keptList.countP (fun r => pE r && decide (digNat r 5 ≤ c - 1)) : Int) :=
              by exact_mod_cast hq0
            rw [← h1, ← h0]; push_cast; ring
          unfold f2SpecOf termFn
          by_cases h1 : i < 10
          · simp only [h1, ↓reduceIte, hqd]; dsimp [pA5]; rw [hpopA]; ring
          · by_cases h2 : i < 19
            · simp only [h1, h2, ↓reduceIte, hqd]; dsimp [pA5]; rw [hpopA]; ring
            · by_cases h3 : i < 27
              · simp only [h1, h2, h3, ↓reduceIte, hqd]; dsimp [pA5]; rw [hpopA]; ring
              · simp only [h1, h2, h3, ↓reduceIte, hqd]; dsimp [pA5]; rw [hpopA]; ring
        have hNextAcc := pairBound_add hacc hstepB
        simp only [pairAdd, add_zero] at hNextAcc
        have ih := f2LeafLoop_pairBound Am Em D pA pE hAm hEm hD n (c + 1)
          (q0 + dq) (acc + dq * (2 * q0 + dq) * packF2Vec pA5 D)
          (Bacc + 2300 * 2300 * (2300 + 71300 + 1) ^ 10)
          (fun i => sAcc i + - f2SpecOf termFn i) (by omega) (by omega) hq_next' hNextAcc
        refine pairBound_mono (by ring_nf; omega) (pairBound_congr ih fun i _ => ?_)
        rw [hsplitSpec i]; ring

private def F2_LEAF_B : Nat := 9 * (2300 * 2300 * (2300 + 71300 + 1) ^ 10)

private theorem f2Leaf_pairBound (Am Em D : Nat) (pA pE : Nat → Bool)
    (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE) (hD : D ≤ 71300) :
    PairBound 34 (f2Leaf Am Em D) F2_LEAF_B (f2SpecOf (stepF2Spec 5 pA pE D)) := by
  have hspec : ∀ i, f2SpecOf (stepF2Spec 5 pA pE D) i =
      f2SpecOf (leafC0Spec pA pE D) i - f2SpecOf (leafLoopSpec pA pE D 1 8) i := by
    intro i
    have hIcc : Finset.Icc 1 (bgsCap 5) = Finset.Ico 1 (1 + 8) := by decide
    have hpt : stepF2Spec 5 pA pE D = fun m v => leafC0Spec pA pE D m v - leafLoopSpec pA pE D 1 8 m v := by
      funext m v
      rw [stepF2Spec_lt6 (by omega), if_neg (by omega), add_zero, stepF2Spec_6, sub_eq_add_neg]
      unfold leafC0Spec leafLoopSpec
      rw [hIcc]; congr 1; rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro c _
      rw [stepF2Spec_6, stepF2Spec_6]; ring
    rw [hpt, f2SpecOf_sub]
  unfold f2Leaf
  by_cases hze : (Em == 0 || Am == 0) = true
  · rw [if_pos hze]
    have hz : keptList.countP pE = 0 ∨ keptList.countP pA = 0 := by
      rcases Bool.or_eq_true _ _ |>.mp hze with hE0 | hA0
      · left; exact countP_zero_of_bitsOf_eq_zero (hEm ▸ beq_iff_eq.mp hE0)
      · right; exact countP_zero_of_bitsOf_eq_zero (hAm ▸ beq_iff_eq.mp hA0)
    refine pairBound_congr (pairBound_mono (Nat.zero_le _) (pairBound_zero 34)) fun i _ => ?_
    rcases hz with hE0 | hA0
    · exact (f2SpecOf_zero_right (by omega) hE0 D i).symm
    · exact (f2SpecOf_zero_left (by omega) hA0 D i).symm
  · rw [if_neg hze]; dsimp only
    have hpopE : pop Em = keptList.countP pE := by
      rw [hEm, pop_bitsOf _ _ (by rw [keptList_length]; decide)]
    have hpopA : pop Am = keptList.countP pA := by
      rw [hAm, pop_bitsOf _ _ (by rw [keptList_length]; decide)]
    have hpE_le : pop Em ≤ 2300 := by rw [hpopE]; exact le_trans List.countP_le_length (by rw [keptList_length])
    have hpA_le : pop Am ≤ 2300 := by rw [hpopA]; exact le_trans List.countP_le_length (by rw [keptList_length])
    have hc0 : PairBound 34 (pop Em * pop Em * packF2Vec (pop Am) D, 0)
        (2300 * 2300 * (2300 + 71300 + 1) ^ 10) (f2SpecOf (leafC0Spec pA pE D)) := by
      have hm := pairBound_smul (c := pop Em * pop Em) (packF2Vec_pairBound (pop Am) D)
      have hb : pop Em * pop Em * (pop Am + D + 1) ^ 10 ≤ 2300 * 2300 * (2300 + 71300 + 1) ^ 10 :=
        Nat.mul_le_mul (Nat.mul_le_mul hpE_le hpE_le) (Nat.pow_le_pow_left (by omega) 10)
      refine pairBound_mono hb (pairBound_congr hm fun i _ => ?_)
      change ((pop Em * pop Em : Nat) : Int) * f2SpecOf (fun m v => (pop Am : Int) ^ v * (D : Int) ^ (m - v)) i = _
      rw [← f2SpecOf_smul]
      congr 1; funext m v; unfold leafC0Spec; simp only [hpopE, hpopA]; push_cast; ring
    have hq0 : pop (Em &&& pqLE pqLit tbLit.ones 5 0) =
        keptList.countP (fun r => pE r && decide (digNat r 5 ≤ 0)) := by
      rw [hEm]; exact pop_and_Qle (by omega) (by decide)
    have hloop := f2LeafLoop_pairBound Am Em D pA pE hAm hEm hD 8 1
      (pop (Em &&& pqLE pqLit tbLit.ones 5 0)) 0 0 (fun _ => 0)
      (by omega) (by omega) (by simpa only [Nat.sub_self] using hq0) (pairBound_zero 34)
    have hadd := pairBound_add hc0 hloop
    simp only [pairAdd, add_zero, zero_add] at hadd
    have hB : 2300 * 2300 * (2300 + 71300 + 1) ^ 10 +
        (0 + 8 * (2300 * 2300 * (2300 + 71300 + 1) ^ 10)) = F2_LEAF_B := by
      unfold F2_LEAF_B; ring
    refine pairBound_mono (Nat.le_of_eq hB) (pairBound_congr hadd fun i _ => ?_)
    rw [hspec i]; ring

def remWt (k : Nat) : Nat :=
  match k with | 0 => 31 | 1 => 15 | 2 => 7 | 3 => 3 | 4 => 1 | _ => 0

theorem remWt_step (k : Nat) (hk : k < 5) : wt5 k + remWt (k + 1) = remWt k := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem f2Branch_pairBound {k : Nat} (hk : k < 5)
    {next : Nat → Nat → Nat → Nat × Nat} {Bnext : Nat}
    (hnext : ∀ Am Em D pA pE, Am = bitsOf keptList pA → Em = bitsOf keptList pE →
      D ≤ (31 - remWt (k + 1)) * 2300 →
      PairBound 34 (next Am Em D) Bnext (f2SpecOf (stepF2Spec (k + 1) pA pE D)))
    (c u Am Em D : Nat) (hc : c ≤ bgsCap k) (hu : u ≤ 1) (hcu : c = 0 → u = 0)
    (pA pE : Nat → Bool) (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE)
    (hD : D ≤ (31 - remWt k) * 2300) :
    PairBound 34 (f2Branch k next c u Am Em D) Bnext
      (if c == 0 then
        f2SpecOf (stepF2Spec (k + 1) pA pE (D + wt5 k * keptList.countP pA))
      else if u == 0 then
        fun i => - f2SpecOf (stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
          (fun r => pE r && decide (digNat r k ≤ c)) D) i
      else
        f2SpecOf (stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
          (fun r => pE r && decide (digNat r k ≤ c - 1)) D)) := by
  have hk6 : k < 6 := by omega
  have hrw : remWt k ≤ 31 := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> simp only [remWt] <;> omega
  unfold f2Branch
  by_cases hc0 : c = 0
  · simp only [beq_iff_eq.mpr hc0, ↓reduceIte]
    have hpopA : pop Am = keptList.countP pA := by rw [hAm, pop_bitsOf _ _ (by rw [keptList_length]; decide)]
    have hpA_le : pop Am ≤ 2300 := by rw [hpopA]; exact le_trans List.countP_le_length (by rw [keptList_length])
    have hD' : D + wt5 k * pop Am ≤ (31 - remWt (k + 1)) * 2300 := by
      have hw := remWt_step k hk
      have h1 : wt5 k * pop Am ≤ wt5 k * 2300 := Nat.mul_le_mul_left _ hpA_le
      have hrw2 : remWt (k + 1) ≤ remWt k := by omega
      calc D + wt5 k * pop Am ≤ (31 - remWt k) * 2300 + wt5 k * 2300 := Nat.add_le_add hD h1
        _ = (31 - remWt k + wt5 k) * 2300 := by ring
        _ = (31 - remWt (k + 1)) * 2300 := by congr 1; omega
    rw [hpopA]
    exact hnext Am Em (D + wt5 k * keptList.countP pA) pA pE hAm hEm (by rw [← hpopA]; exact hD')
  · have hc0b : (c == 0) = false := nat_beq_false hc0
    have hcpos : 1 ≤ c := by omega
    simp only [hc0b, Bool.false_eq_true, ↓reduceIte]
    have hAm1 : Am &&& pqP pqLit k c = bitsOf keptList (fun r => pA r && decide (digNat r k < c)) := by
      rw [hAm, pqP_pqLit hk6 hcpos hc, bitsOf_land]
    have hcu_le : c - u ≤ bgsCap k := by omega
    have hEm1 : Em &&& pqLE pqLit tbLit.ones k (c - u) =
        bitsOf keptList (fun r => pE r && decide (digNat r k ≤ c - u)) := by
      rw [hEm, pqLE_pqLit hk6 hcu_le, bitsOf_land]
    have hD' : D ≤ (31 - remWt (k + 1)) * 2300 := by
      have := remWt_step k hk
      exact le_trans hD (Nat.mul_le_mul_right 2300 (by omega))
    by_cases hze : (Am &&& pqP pqLit k c == 0 || Em &&& pqLE pqLit tbLit.ones k (c - u) == 0) = true
    · rw [if_pos hze]
      have hz : keptList.countP (fun r => pA r && decide (digNat r k < c)) = 0 ∨
          keptList.countP (fun r => pE r && decide (digNat r k ≤ c - u)) = 0 := by
        rcases Bool.or_eq_true _ _ |>.mp hze with h1 | h2
        · left; exact countP_zero_of_bitsOf_eq_zero (hAm1 ▸ beq_iff_eq.mp h1)
        · right; exact countP_zero_of_bitsOf_eq_zero (hEm1 ▸ beq_iff_eq.mp h2)
      refine pairBound_mono (Nat.zero_le _) (pairBound_congr (pairBound_zero 34) fun i _ => ?_)
      by_cases hu0 : u = 0
      · simp only [beq_iff_eq.mpr hu0, ↓reduceIte]; subst hu0; simp only [Nat.sub_zero] at hz
        rcases hz with hA0 | hE0
        · rw [f2SpecOf_zero_left (by omega) hA0 D i, neg_zero]
        · rw [f2SpecOf_zero_right (by omega) hE0 D i, neg_zero]
      · have hu1 : u = 1 := by omega
        have hu0b : (u == 0) = false := nat_beq_false hu0
        simp only [hu0b, Bool.false_eq_true, ↓reduceIte]; subst hu1
        rcases hz with hA0 | hE0
        · rw [f2SpecOf_zero_left (by omega) hA0 D i]
        · rw [f2SpecOf_zero_right (by omega) hE0 D i]
    · rw [if_neg hze]
      by_cases hu0 : u = 0
      · simp only [beq_iff_eq.mpr hu0, ↓reduceIte]
        subst hu0; simp only [Nat.sub_zero] at hEm1 ⊢
        exact pairBound_swap (hnext _ _ D _ _ hAm1 hEm1 hD')
      · have hu1 : u = 1 := by omega
        have hu0b : (u == 0) = false := nat_beq_false hu0
        simp only [hu0b, Bool.false_eq_true, ↓reduceIte]
        subst hu1
        exact hnext _ _ D _ _ hAm1 hEm1 hD'

private theorem branchList_mem (n : Nat) : ∀ p ∈ branchList n, p.1 ≤ n ∧ p.2 ≤ 1 ∧ (p.1 = 0 → p.2 = 0) := by
  induction n with
  | zero => intro p hp; simp only [branchList, List.mem_singleton] at hp; rcases hp with rfl; omega
  | succ n ih =>
    intro p hp
    rw [branchList, List.mem_append] at hp
    rcases hp with hp | hp
    · have h := ih p hp; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> omega

private theorem foldl_branchList_pairBound {k : Nat} (hk : k < 5)
    {next : Nat → Nat → Nat → Nat × Nat} {Bnext : Nat}
    (hnext : ∀ Am Em D pA pE, Am = bitsOf keptList pA → Em = bitsOf keptList pE →
      D ≤ (31 - remWt (k + 1)) * 2300 →
      PairBound 34 (next Am Em D) Bnext (f2SpecOf (stepF2Spec (k + 1) pA pE D)))
    (Am Em D : Nat) (pA pE : Nat → Bool)
    (hAm : Am = bitsOf keptList pA) (hEm : Em = bitsOf keptList pE)
    (hD : D ≤ (31 - remWt k) * 2300) :
    PairBound 34
      ((branchList (bgsCap k)).foldl (fun acc cu => pairAdd acc (f2Branch k next cu.1 cu.2 Am Em D)) (0, 0))
      ((1 + 2 * bgsCap k) * Bnext)
      (f2SpecOf (stepF2Spec k pA pE D)) := by
  have hStep : ∀ cu ∈ branchList (bgsCap k),
      PairBound 34 (f2Branch k next cu.1 cu.2 Am Em D) Bnext _ := fun cu hcu =>
    f2Branch_pairBound hk hnext cu.1 cu.2 Am Em D
      (branchList_mem _ cu hcu).1 (branchList_mem _ cu hcu).2.1 (branchList_mem _ cu hcu).2.2
      pA pE hAm hEm hD
  have hfold := pairBound_foldl_range (branchList (bgsCap k)) (0, 0) 0 (fun _ => 0)
    (fun cu => f2Branch k next cu.1 cu.2 Am Em D) (fun _ => Bnext) _
    (pairBound_zero 34) hStep
  have hlen : ∀ n, (branchList n).length = 1 + 2 * n := by
    intro n; induction n with | zero => rfl | succ n ih => simp only [branchList, List.length_append, List.length_cons, List.length_nil, ih]; omega
  have hB : 0 + ((branchList (bgsCap k)).map fun _ => Bnext).sum = (1 + 2 * bgsCap k) * Bnext := by
    rw [zero_add, List.map_const', List.sum_replicate, smul_eq_mul, hlen]
  rw [hB] at hfold
  refine pairBound_congr hfold fun i _ => ?_
  have hsum : ∀ (cap : Nat) (f0 : Int) (fn : Nat → Nat → Int),
      ((branchList cap).map fun cu =>
        if cu.1 == 0 then f0 else if cu.2 == 0 then - fn cu.1 0 else fn cu.1 1).sum =
      f0 + ∑ c ∈ Finset.Icc 1 cap, (- fn c 0 + fn c 1) := by
    intro cap f0 fn
    induction cap with
    | zero => simp only [branchList, List.map_cons, List.map_nil, beq_self_eq_true, ↓reduceIte,
        List.sum_cons, List.sum_nil, add_zero, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty]
    | succ c ih =>
      rw [branchList, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        nat_beq_false (Nat.succ_ne_zero c), nat_beq_false (by decide : 1 ≠ 0),
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      have hico : Finset.Icc 1 (c + 1) = insert (c + 1) (Finset.Icc 1 c) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
  have hk6 : k < 6 := by omega
  have hmap : ((branchList (bgsCap k)).map fun cu =>
        (if cu.1 == 0 then f2SpecOf (stepF2Spec (k + 1) pA pE (D + wt5 k * keptList.countP pA))
         else if cu.2 == 0 then fun j => - f2SpecOf (stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < cu.1))
           (fun r => pE r && decide (digNat r k ≤ cu.1)) D) j
         else f2SpecOf (stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < cu.1))
           (fun r => pE r && decide (digNat r k ≤ cu.1 - 1)) D)) i).sum =
      f2SpecOf (fun m v => ((branchList (bgsCap k)).map fun cu =>
        if cu.1 == 0 then stepF2Spec (k + 1) pA pE (D + wt5 k * keptList.countP pA) m v
        else if cu.2 == 0 then - stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < cu.1))
          (fun r => pE r && decide (digNat r k ≤ cu.1)) D m v
        else stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < cu.1))
          (fun r => pE r && decide (digNat r k ≤ cu.1 - 1)) D m v).sum) i := by
    rw [f2SpecOf_list_sum]; congr 1
    apply List.map_congr_left; intro cu _
    by_cases h1 : (cu.1 == 0) = true
    · simp only [h1, ↓reduceIte]
    · by_cases h2 : (cu.2 == 0) = true
      · simp only [eq_false h1, h2, Bool.false_eq_true, ↓reduceIte, f2SpecOf_neg]
      · simp only [eq_false h1, eq_false h2, Bool.false_eq_true, ↓reduceIte]
  rw [zero_add, hmap]; congr 1; funext m v
  rw [stepF2Spec_lt6 hk6, if_pos hk]
  exact hsum (bgsCap k) _ (fun c u => stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
    (fun r => pE r && decide (digNat r k ≤ c - u)) D m v)

private theorem f2Step4_pairBound :
    ∀ Am Em D pA pE, Am = bitsOf keptList pA → Em = bitsOf keptList pE →
      D ≤ (31 - remWt 4) * 2300 →
      PairBound 34 (f2Step4 Am Em D) (11 * F2_LEAF_B) (f2SpecOf (stepF2Spec 4 pA pE D)) := by
  intro Am Em D pA pE hA hE hD
  change PairBound 34 ((branchList (bgsCap 4)).foldl _ _) ((1 + 2 * bgsCap 4) * F2_LEAF_B) _
  exact foldl_branchList_pairBound (k := 4) (by omega)
    (fun Am' Em' D' pA' pE' hA' hE' hD' => f2Leaf_pairBound Am' Em' D' pA' pE' hA' hE' hD')
    Am Em D pA pE hA hE hD

private theorem f2Step3_pairBound :
    ∀ Am Em D pA pE, Am = bitsOf keptList pA → Em = bitsOf keptList pE →
      D ≤ (31 - remWt 3) * 2300 →
      PairBound 34 (f2Step3 Am Em D) (13 * (11 * F2_LEAF_B)) (f2SpecOf (stepF2Spec 3 pA pE D)) := by
  intro Am Em D pA pE hA hE hD
  change PairBound 34 ((branchList (bgsCap 3)).foldl _ _) ((1 + 2 * bgsCap 3) * (11 * F2_LEAF_B)) _
  exact foldl_branchList_pairBound (k := 3) (by omega) f2Step4_pairBound Am Em D pA pE hA hE hD

private theorem f2Step2_pairBound :
    ∀ Am Em D pA pE, Am = bitsOf keptList pA → Em = bitsOf keptList pE →
      D ≤ (31 - remWt 2) * 2300 →
      PairBound 34 (f2Step2 Am Em D) (15 * (13 * (11 * F2_LEAF_B))) (f2SpecOf (stepF2Spec 2 pA pE D)) := by
  intro Am Em D pA pE hA hE hD
  change PairBound 34 ((branchList (bgsCap 2)).foldl _ _) ((1 + 2 * bgsCap 2) * (13 * (11 * F2_LEAF_B))) _
  exact foldl_branchList_pairBound (k := 2) (by omega) f2Step3_pairBound Am Em D pA pE hA hE hD

private theorem f2Step1_pairBound :
    ∀ Am Em D pA pE, Am = bitsOf keptList pA → Em = bitsOf keptList pE →
      D ≤ (31 - remWt 1) * 2300 →
      PairBound 34 (f2Step1 Am Em D) (13 * (15 * (13 * (11 * F2_LEAF_B)))) (f2SpecOf (stepF2Spec 1 pA pE D)) := by
  intro Am Em D pA pE hA hE hD
  change PairBound 34 ((branchList (bgsCap 1)).foldl _ _) ((1 + 2 * bgsCap 1) * (15 * (13 * (11 * F2_LEAF_B)))) _
  exact foldl_branchList_pairBound (k := 1) (by omega) f2Step2_pairBound Am Em D pA pE hA hE hD

def F2_LIMB_BOUND : Nat := 11 * (13 * (15 * (13 * (11 * F2_LEAF_B))))

theorem F2_LIMB_BOUND_lt_XB : F2_LIMB_BOUND < BASE320 := by
  have h1 : 2300 + 71300 + 1 ≤ 2 ^ 17 := by decide
  have h2 : (2300 + 71300 + 1) ^ 10 ≤ (2 ^ 17) ^ 10 := Nat.pow_le_pow_left h1 10
  have h3 : (2 ^ 17) ^ 10 = 2 ^ 170 := by rw [← Nat.pow_mul]
  have h4 : 11 * (13 * (15 * (13 * (11 * (9 * (2300 * 2300)))))) ≤ 2 ^ 47 := by decide
  have h5 : F2_LIMB_BOUND ≤ 2 ^ 47 * 2 ^ 170 := by
    unfold F2_LIMB_BOUND F2_LEAF_B
    calc 11 * (13 * (15 * (13 * (11 * (9 * (2300 * 2300 * (2300 + 71300 + 1) ^ 10))))))
        = 11 * (13 * (15 * (13 * (11 * (9 * (2300 * 2300)))))) * (2300 + 71300 + 1) ^ 10 := by ring
      _ ≤ 2 ^ 47 * 2 ^ 170 := Nat.mul_le_mul h4 (h3 ▸ h2)
  have h6 : (2 ^ 47 * 2 ^ 170 : Nat) < 2 ^ 320 := by
    rw [← Nat.pow_add]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  exact lt_of_le_of_lt h5 (by unfold BASE320; exact h6)

theorem f2Step0_pairBound :
    PairBound 34 (f2Step0 tbLit.ones tbLit.ones 0) F2_LIMB_BOUND
      (f2SpecOf (stepF2Spec 0 (fun _ => true) (fun _ => true) 0)) := by
  change PairBound 34 ((branchList (bgsCap 0)).foldl _ _) ((1 + 2 * bgsCap 0) * _) _
  exact foldl_branchList_pairBound (k := 0) (by omega) f2Step1_pairBound
    tbLit.ones tbLit.ones 0 (fun _ => true) (fun _ => true) tbLit_valid.1 tbLit_valid.1
    (by simp only [remWt, Nat.sub_self, Nat.zero_mul]; exact le_rfl)

/-! ### 6. Flattening `f2Step0` into `f2EvalList f2Lvl2All` -/

theorem foldl_pairAdd_init {α : Type} (l : List α) (f : α → Nat × Nat) (init : Nat × Nat) :
    l.foldl (fun acc x => pairAdd acc (f x)) init =
      pairAdd init (l.foldl (fun acc x => pairAdd acc (f x)) (0, 0)) := by
  induction l generalizing init with
  | nil => simp only [List.foldl_nil, pairAdd, Nat.add_zero]
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (pairAdd init (f a)), ih (pairAdd (0, 0) (f a))]
    rcases init with ⟨i1, i2⟩; rcases f a with ⟨a1, a2⟩
    rcases t.foldl (fun acc x => pairAdd acc (f x)) (0, 0) with ⟨r1, r2⟩
    simp only [pairAdd, Nat.zero_add]; congr 1 <;> omega

theorem foldl_pairAdd_append {α : Type} (l1 l2 : List α) (f : α → Nat × Nat) :
    (l1 ++ l2).foldl (fun acc x => pairAdd acc (f x)) (0, 0) =
      pairAdd (l1.foldl (fun acc x => pairAdd acc (f x)) (0, 0))
        (l2.foldl (fun acc x => pairAdd acc (f x)) (0, 0)) := by
  rw [List.foldl_append, foldl_pairAdd_init]

private theorem pairSwap_foldl_pairAdd_init {α : Type} (l : List α) (f : α → Nat × Nat) (init : Nat × Nat) :
    pairSwap (l.foldl (fun acc x => pairAdd acc (f x)) init) =
      l.foldl (fun acc x => pairAdd acc (pairSwap (f x))) (pairSwap init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih (pairAdd init (f a))]
    rfl

theorem pairSwap_foldl_pairAdd {α : Type} (l : List α) (f : α → Nat × Nat) :
    pairSwap (l.foldl (fun acc x => pairAdd acc (f x)) (0, 0)) =
      l.foldl (fun acc x => pairAdd acc (pairSwap (f x))) (0, 0) :=
  pairSwap_foldl_pairAdd_init l f (0, 0)

theorem foldl_pairAdd_zero {α : Type} (l : List α) :
    l.foldl (fun acc _ => pairAdd acc (0, 0)) (0, 0) = (0, 0) := by
  have hz : ∀ p : Nat × Nat, pairAdd p (0, 0) = p := fun ⟨a, b⟩ => rfl
  induction l with
  | nil => rfl
  | cons _ t ih => rw [List.foldl_cons, hz]; exact ih

private theorem f2Branch_foldl {α : Type} (l : List α) (k c u Am Em D : Nat)
    (fn : α → Nat → Nat → Nat → Nat × Nat) :
    f2Branch k (fun A E D' => l.foldl (fun acc x => pairAdd acc (fn x A E D')) (0, 0)) c u Am Em D =
      l.foldl (fun acc x => pairAdd acc (f2Branch k (fn x) c u Am Em D)) (0, 0) := by
  unfold f2Branch
  by_cases hc0 : (c == 0) = true
  · simp only [hc0, ↓reduceIte]
  · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
    by_cases hze : (Am &&& pqP pqLit k c == 0 || Em &&& pqLE pqLit tbLit.ones k (c - u) == 0) = true
    · simp only [hze, ↓reduceIte]; exact (foldl_pairAdd_zero l).symm
    · simp only [hze, Bool.false_eq_true, ↓reduceIte]
      by_cases hu0 : (u == 0) = true
      · simp only [hu0, ↓reduceIte]; exact pairSwap_foldl_pairAdd l (fun x => fn x _ _ D)
      · simp only [hu0, Bool.false_eq_true, ↓reduceIte]

theorem f2Step0_eq_f2EvalList :
    f2Step0 tbLit.ones tbLit.ones 0 = f2EvalList f2Lvl2All := by
  unfold f2Step0 f2EvalList f2Lvl2All
  have h0add : ∀ p : Nat × Nat, pairAdd (0, 0) p = p := fun ⟨a, b⟩ => by
    simp only [pairAdd, Nat.zero_add]
  have hf1 : ∀ (l0 : List (Nat × Nat)),
      l0.foldl (fun acc b0 => pairAdd acc (f2Branch 0 f2Step1 b0.1 b0.2 tbLit.ones tbLit.ones 0)) (0, 0) =
      (l0.flatMap fun b0 => (branchList 6).map fun b1 => (b0, b1)).foldl
        (fun acc item => pairAdd acc (f2EvalLvl2 item)) (0, 0) := by
    intro l0
    induction l0 with
    | nil => rfl
    | cons b0 t ih =>
      simp only [List.flatMap_cons, List.foldl_cons, foldl_pairAdd_append]
      rw [foldl_pairAdd_init t _ (pairAdd (0, 0) _), h0add, ih]
      congr 1
      have hs1 : f2Step1 = fun A E D => (branchList 6).foldl
          (fun acc cu => pairAdd acc (f2Branch 1 f2Step2 cu.1 cu.2 A E D)) (0, 0) := by
        funext A E D; unfold f2Step1; rfl
      rw [hs1, f2Branch_foldl (branchList 6) 0 b0.1 b0.2 tbLit.ones tbLit.ones 0
        (fun cu => f2Branch 1 f2Step2 cu.1 cu.2), List.foldl_map]
      rfl
  exact hf1 (branchList 5)

/-! ### 7. Proof (A): `stepF2Spec 0 ... = ieF2Sum m v` -/

def extendSum (k : Nat) (S : Finset (Fin 6)) (F : Finset (Fin 6) → Int) : Int :=
  if hk : k < 6 then
    extendSum (k + 1) S F + extendSum (k + 1) (insert ⟨k, hk⟩ S) F
  else F S
termination_by 6 - k

theorem extendSum_6 (S : Finset (Fin 6)) (F : Finset (Fin 6) → Int) :
    extendSum 6 S F = F S := by rw [extendSum, dif_neg (by omega)]

theorem extendSum_lt6 {k : Nat} (hk : k < 6) (S : Finset (Fin 6)) (F : Finset (Fin 6) → Int) :
    extendSum k S F = extendSum (k + 1) S F + extendSum (k + 1) (insert ⟨k, hk⟩ S) F := by
  rw [extendSum, dif_pos hk]

theorem extendSum_eq_finset {k : Nat} (hk : k ≤ 6) (S : Finset (Fin 6))
    (hS : ∀ i ∈ S, i.val < k) (F : Finset (Fin 6) → Int) :
    extendSum k S F =
      ∑ T ∈ (Finset.univ.filter fun T : Finset (Fin 6) => T.filter (·.val < k) = S), F T := by
  induction n : 6 - k generalizing k S with
  | zero =>
    have hk6 : k = 6 := by omega
    subst hk6
    rw [extendSum_6]
    have huni : (Finset.univ.filter fun T : Finset (Fin 6) => T.filter (·.val < 6) = S) = {S} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hfull : T.filter (·.val < 6) = T := by
        ext i; simp only [Finset.mem_filter]; exact ⟨And.left, fun hi => ⟨hi, i.isLt⟩⟩
      rw [hfull]
    rw [huni, Finset.sum_singleton]
  | succ d ih =>
    have hk6 : k < 6 := by omega
    rw [extendSum_lt6 hk6]
    let ik : Fin 6 := ⟨k, hk6⟩
    have ih1 := ih (k := k + 1) (by omega) S (fun i hi => by have := hS i hi; omega) (by omega)
    have ih2 := ih (k := k + 1) (by omega) (insert ik S) (fun i hi => by
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · change k < k + 1; omega
      · have := hS i hi'; omega) (by omega)
    rw [ih1, ih2]
    have hpart : (Finset.univ.filter fun T : Finset (Fin 6) => T.filter (·.val < k) = S) =
        (Finset.univ.filter fun T : Finset (Fin 6) => T.filter (·.val < k + 1) = S) ∪
          (Finset.univ.filter fun T : Finset (Fin 6) => T.filter (·.val < k + 1) = insert ik S) := by
      ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hT
        by_cases hik : ik ∈ T
        · right; ext i; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · intro ⟨hiT, _⟩
            by_cases hi_eq : i.val = k
            · left; exact Fin.ext hi_eq
            · right; rw [← hT]; exact Finset.mem_filter.mpr ⟨hiT, by omega⟩
          · rintro (rfl | hiS)
            · exact ⟨hik, by change k < k + 1; omega⟩
            · rw [← hT] at hiS; have := Finset.mem_filter.mp hiS; exact ⟨this.1, by omega⟩
        · left; ext i; simp only [Finset.mem_filter]
          constructor
          · intro ⟨hiT, _⟩
            have hne : i ≠ ik := fun h => hik (h ▸ hiT)
            have hiv : i.val ≠ k := fun h => hne (Fin.ext h)
            rw [← hT]; exact Finset.mem_filter.mpr ⟨hiT, by omega⟩
          · intro hiS; rw [← hT] at hiS; have := Finset.mem_filter.mp hiS; exact ⟨this.1, by omega⟩
      · rintro (hL | hR)
        · ext i; simp only [Finset.mem_filter]
          constructor
          · intro ⟨hiT, _⟩; rw [← hL]; exact Finset.mem_filter.mpr ⟨hiT, by omega⟩
          · intro hiS; have := hS i hiS; rw [← hL] at hiS; exact ⟨(Finset.mem_filter.mp hiS).1, this⟩
        · ext i; simp only [Finset.mem_filter]
          constructor
          · intro ⟨hiT, _⟩
            have hmem : i ∈ T.filter (·.val < k + 1) := Finset.mem_filter.mpr ⟨hiT, by omega⟩
            rw [hR] at hmem
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · exfalso; have := congrArg Fin.val h1; simp only [ik] at this; omega
            · exact h2
          · intro hiS; have := hS i hiS
            have hmem : i ∈ insert ik S := Finset.mem_insert_of_mem hiS
            rw [← hR] at hmem; exact ⟨(Finset.mem_filter.mp hmem).1, this⟩
    have hdisj : Disjoint
        (Finset.univ.filter fun T : Finset (Fin 6) => T.filter (·.val < k + 1) = S)
        (Finset.univ.filter fun T : Finset (Fin 6) => T.filter (·.val < k + 1) = insert ik S) := by
      rw [Finset.disjoint_left]; intro T h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hin : ik ∈ S := by rw [← h1, h2]; exact Finset.mem_insert_self _ _
      have := hS ik hin; simp only [ik] at this; omega
    rw [hpart, Finset.sum_union hdisj]

theorem extendSum_0 (F : Finset (Fin 6) → Int) :
    extendSum 0 ∅ F = ∑ T : Finset (Fin 6), F T := by
  rw [extendSum_eq_finset (by omega) ∅ (fun _ h => by simp only [Finset.notMem_empty] at h)]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; intro _; omega

def patch (k : Nat) (thresh e : Fin 6 → Nat) (i : Fin 6) : Nat :=
  if i.val < k then thresh i else e i

def A_kept (e : Fin 6 → Nat) (S : Finset (Fin 6)) : Nat :=
  keptList.countP (fun r => decide (∀ i ∈ S, digNat r i.val < e i))

theorem A_vec_eq_A_kept (e : Fin 6 → Nat) (S : Finset (Fin 6)) :
    A_vec e S = A_kept e S := by
  unfold A_vec A_kept
  rw [← card_keptRanks_filter]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  apply and_congr_right; intro _
  constructor
  · intro h i hi; rw [digNat_fin x i]; exact h i hi
  · intro h i hi; rw [← digNat_fin x i]; exact h i hi

theorem A_vec_patch_of_sub {k : Nat} {S T : Finset (Fin 6)} (hT : T.filter (·.val < k) = S)
    {thresh : Fin 6 → Nat} {pA : Nat → Bool}
    (hpA : ∀ r ∈ keptList, pA r = decide (∀ i ∈ S, digNat r i.val < thresh i))
    (hsub : ∀ i ∈ T, i.val < k) (e : Fin 6 → Nat) :
    A_vec (patch k thresh e) T = keptList.countP pA := by
  have hTS : T = S := by
    rw [← hT]; ext i; simp only [Finset.mem_filter]
    exact ⟨fun hi => ⟨hi, hsub i hi⟩, And.left⟩
  rw [A_vec_eq_A_kept, hTS]
  unfold A_kept
  apply List.countP_congr; intro r hr
  rw [hpA r hr]
  by_cases h1 : ∀ i ∈ S, digNat r i.val < thresh i
  · have h2 : ∀ i ∈ S, digNat r i.val < patch k thresh e i := fun i hi => by
      simpa only [patch, hsub i (hTS ▸ hi), ↓reduceIte] using h1 i hi
    rw [decide_eq_true h1, decide_eq_true h2]
  · have h2 : ¬ ∀ i ∈ S, digNat r i.val < patch k thresh e i := fun h => h1 fun i hi => by
      simpa only [patch, hsub i (hTS ▸ hi), ↓reduceIte] using h i hi
    rw [decide_eq_false h1, decide_eq_false h2]

private theorem max_eq_ite {a b c : Nat} (hc : 1 ≤ c) :
    (if max a b = c then (1 : Int) else 0) =
      (if a ≤ c ∧ b ≤ c then 1 else 0) - (if a ≤ c - 1 ∧ b ≤ c - 1 then 1 else 0) := by
  by_cases hab : a ≤ b <;> simp only [Nat.max_def, hab, ↓reduceIte] <;> split_ifs <;> omega

theorem sum_keptRanks_ite (q : Nat → Bool) :
    (∑ r ∈ keptRanks, if q r.val = true then (1 : Int) else 0) = (keptList.countP q : Int) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_keptRanks_filter q]

private theorem stepF2Spec_eq_tailSum {k : Nat} (hk : k ≤ 6)
    (S : Finset (Fin 6)) (hS : ∀ i ∈ S, i.val < k)
    (thresh : Fin 6 → Nat)
    (pA pE : Nat → Bool)
    (hpA : ∀ r ∈ keptList, pA r = decide (∀ i ∈ S, digNat r i.val < thresh i))
    (D m v : Nat) (hv : 1 ≤ v)
    (hD : D = ∑ j : Fin 5, if j.val < k ∧ ⟨j.val, by omega⟩ ∉ S then
      wt j * A_vec thresh (S.filter (·.val < j.val)) else 0) :
    (-1 : Int) ^ S.card * stepF2Spec k pA pE D m v =
      ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks,
        if pE r1.val && pE r2.val then
          extendSum k S (fun T =>
            (-1 : Int) ^ T.card * (A_vec (patch k thresh (maxD r1 r2)) T : Int) ^ v *
              (D_vec (patch k thresh (maxD r1 r2)) T : Int) ^ (m - v))
        else 0 := by
  induction n : 6 - k generalizing k S thresh pA pE D with
  | zero =>
    have hk6 : k = 6 := by omega
    subst hk6
    rw [stepF2Spec_6]
    have hA : keptList.countP pA = A_vec thresh S := by
      have := A_vec_patch_of_sub (k := 6) (S := S) (T := S)
        (by ext i; simp only [Finset.mem_filter]; exact ⟨And.left, fun hi => ⟨hi, i.isLt⟩⟩)
        hpA (fun i _ => i.isLt) thresh
      have hp6 : patch 6 thresh thresh = thresh := by funext i; simp only [patch, i.isLt, ↓reduceIte]
      rw [hp6] at this; exact this.symm
    have hD6 : D = D_vec thresh S := by
      rw [hD]; unfold D_vec; apply Finset.sum_congr rfl; intro j _
      by_cases hj : ⟨j.val, by omega⟩ ∈ S
      · simp only [show j.val < 6 by omega, hj, not_true_eq_false, and_false, ↓reduceIte]
      · simp only [show j.val < 6 by omega, hj, not_false_eq_true, and_true, ↓reduceIte]
    have hE : (∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks,
        if (pE r1.val && pE r2.val) = true then (1 : Int) else 0) =
        (keptList.countP pE : Int) ^ 2 := by
      trans ∑ r1 ∈ keptRanks, if pE r1.val = true then (keptList.countP pE : Int) else 0
      · apply Finset.sum_congr rfl; intro r1 _
        by_cases h1 : pE r1.val = true
        · simp only [h1, Bool.true_and]; exact sum_keptRanks_ite pE
        · have h1f : pE r1.val = false := Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_keptRanks_filter pE]; ring
    have hC : (-1 : Int) ^ S.card * ((keptList.countP pE : Int) ^ 2 * (keptList.countP pA : Int) ^ v * (D : Int) ^ (m - v)) =
        (∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, if (pE r1.val && pE r2.val) = true then (1 : Int) else 0) *
          ((-1 : Int) ^ S.card * (A_vec thresh S : Int) ^ v * (D_vec thresh S : Int) ^ (m - v)) := by
      rw [hE, hA, hD6]; ring
    rw [hC, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r1 _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r2 _
    by_cases h : (pE r1.val && pE r2.val) = true
    · rw [if_pos h, if_pos h, one_mul, extendSum_6]
      have hp : patch 6 thresh (maxD r1 r2) = thresh := by funext i; simp only [patch, i.isLt, ↓reduceIte]
      rw [hp]
    · rw [if_neg h, if_neg h, zero_mul]
  | succ d ih =>
    have hk6 : k < 6 := by omega
    rw [stepF2Spec_lt6 hk6]
    let ik : Fin 6 := ⟨k, hk6⟩
    have hik_not : ik ∉ S := fun hin => by have := hS ik hin; simp only [ik] at this; omega
    have hsplit_rhs :
        (∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, if (pE r1.val && pE r2.val) = true then
          extendSum k S (fun T => (-1 : Int) ^ T.card * (A_vec (patch k thresh (maxD r1 r2)) T : Int) ^ v *
            (D_vec (patch k thresh (maxD r1 r2)) T : Int) ^ (m - v)) else 0) =
        (∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, if (pE r1.val && pE r2.val) = true then
          extendSum (k + 1) S (fun T => (-1 : Int) ^ T.card * (A_vec (patch k thresh (maxD r1 r2)) T : Int) ^ v *
            (D_vec (patch k thresh (maxD r1 r2)) T : Int) ^ (m - v)) else 0) +
        (∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks, if (pE r1.val && pE r2.val) = true then
          extendSum (k + 1) (insert ik S) (fun T => (-1 : Int) ^ T.card * (A_vec (patch k thresh (maxD r1 r2)) T : Int) ^ v *
            (D_vec (patch k thresh (maxD r1 r2)) T : Int) ^ (m - v)) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r1 _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r2 _
      by_cases hE : (pE r1.val && pE r2.val) = true
      · rw [if_pos hE, if_pos hE, if_pos hE, extendSum_lt6 hk6]
      · rw [if_neg hE, if_neg hE, if_neg hE, zero_add]
    rw [hsplit_rhs, mul_add]
    congr 1
    · -- Branch 1: k ∉ T
      have hD' : (D + if k < 5 then wt5 k * keptList.countP pA else 0) =
          ∑ j : Fin 5, if j.val < k + 1 ∧ ⟨j.val, by omega⟩ ∉ S then
            wt j * A_vec thresh (S.filter (·.val < j.val)) else 0 := by
        rw [hD]
        by_cases hk5 : k < 5
        · rw [if_pos hk5]
          let jk : Fin 5 := ⟨k, hk5⟩
          have hA_eq : A_vec thresh S = keptList.countP pA := by
            have := A_vec_patch_of_sub (k := k) (S := S) (T := S)
              (by ext i; simp only [Finset.mem_filter]; exact ⟨And.left, fun hi => ⟨hi, hS i hi⟩⟩)
              hpA hS thresh
            have hpat : A_vec (patch k thresh thresh) S = A_vec thresh S := by
              unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              apply and_congr_right; intro _
              constructor <;> intro h i hi <;> have h1 := h i hi <;> simpa only [patch, hS i hi, ↓reduceIte] using h1
            rw [hpat] at this; exact this
          have hSfil : S.filter (·.val < k) = S := by
            ext i; simp only [Finset.mem_filter]; exact ⟨And.left, fun hi => ⟨hi, hS i hi⟩⟩
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jk),
              ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jk)]
          have hjkL : (if jk.val < k ∧ ⟨jk.val, by omega⟩ ∉ S then wt jk * A_vec thresh (S.filter (·.val < jk.val)) else 0) = 0 := by
            simp only [jk, Nat.lt_irrefl, false_and, ↓reduceIte]
          have hjk_not : (⟨jk.val, by omega⟩ : Fin 6) ∉ S := hik_not
          have hjkR : (if jk.val < k + 1 ∧ ⟨jk.val, by omega⟩ ∉ S then wt jk * A_vec thresh (S.filter (·.val < jk.val)) else 0) =
              wt5 k * keptList.countP pA := by
            simp only [jk, Nat.lt_succ_self, true_and, hjk_not, not_false_eq_true, ↓reduceIte, hSfil, hA_eq]
            congr 1; rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> rfl
          have hrest : ∑ j ∈ Finset.univ.erase jk,
              (if j.val < k ∧ ⟨j.val, by omega⟩ ∉ S then wt j * A_vec thresh (S.filter (·.val < j.val)) else 0) =
            ∑ j ∈ Finset.univ.erase jk,
              (if j.val < k + 1 ∧ ⟨j.val, by omega⟩ ∉ S then wt j * A_vec thresh (S.filter (·.val < j.val)) else 0) := by
            apply Finset.sum_congr rfl; intro j hj
            have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
            by_cases hjk : j.val < k
            · simp only [hjk, show j.val < k + 1 by omega]
            · simp only [hjk, show ¬ (j.val < k + 1) by omega, false_and, ↓reduceIte]
          rw [hjkL, hjkR, zero_add, hrest]; omega
        · rw [if_neg hk5, add_zero]; apply Finset.sum_congr rfl; intro j _
          by_cases hjk : j.val < k
          · simp only [hjk, show j.val < k + 1 by omega]
          · simp only [hjk, show ¬ (j.val < k + 1) by omega]
      have ih0 := ih (k := k + 1) (by omega) S (fun i hi => by have := hS i hi; omega)
        thresh pA pE hpA (D + if k < 5 then wt5 k * keptList.countP pA else 0) hD' (by omega)
      rw [ih0]
      apply Finset.sum_congr rfl; intro r1 _
      apply Finset.sum_congr rfl; intro r2 _
      by_cases hE : (pE r1.val && pE r2.val) = true
      · simp only [hE, ↓reduceIte]
        rw [extendSum_eq_finset (by omega) S (fun i hi => by have := hS i hi; omega),
            extendSum_eq_finset (by omega) S (fun i hi => by have := hS i hi; omega)]
        apply Finset.sum_congr rfl; intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        have hikT : ik ∉ T := fun hin => by
          have := hT ▸ Finset.mem_filter.mpr ⟨hin, show ik.val < k + 1 by simp only [ik]; omega⟩
          exact hik_not this
        have hpat : ∀ i ∈ T, patch (k + 1) thresh (maxD r1 r2) i = patch k thresh (maxD r1 r2) i := by
          intro i hiT; unfold patch
          have hne : i.val ≠ k := fun h => hikT ((Fin.ext h : i = ik) ▸ hiT)
          by_cases h1 : i.val < k <;> simp only [h1, show (i.val < k + 1) ↔ (i.val < k) by omega, ↓reduceIte]
        have hAeq : A_vec (patch (k + 1) thresh (maxD r1 r2)) T = A_vec (patch k thresh (maxD r1 r2)) T := by
          unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply and_congr_right; intro _
          constructor
          · intro h i hi; rw [← hpat i hi]; exact h i hi
          · intro h i hi; rw [hpat i hi]; exact h i hi
        have hDeq : D_vec (patch (k + 1) thresh (maxD r1 r2)) T = D_vec (patch k thresh (maxD r1 r2)) T := by
          unfold D_vec; apply Finset.sum_congr rfl; intro j _
          split_ifs with hjT
          · rfl
          · congr 1; unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            apply and_congr_right; intro _
            constructor
            · intro h i hi; rw [← hpat i hi.1]; exact h i hi
            · intro h i hi; rw [hpat i hi.1]; exact h i hi
        rw [hAeq, hDeq]
      · rw [if_neg hE, if_neg hE]
    · -- Branch 2: k ∈ T
      rw [Finset.mul_sum]
      have h_ih_sum :
          (∑ c ∈ Finset.Icc 1 (bgsCap k),
            (-1 : Int) ^ S.card *
              (- stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
                  (fun r => pE r && decide (digNat r k ≤ c)) D m v +
                stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
                  (fun r => pE r && decide (digNat r k ≤ c - 1)) D m v)) =
          ∑ c ∈ Finset.Icc 1 (bgsCap k),
            (((-1 : Int) ^ (insert ik S).card *
                stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
                  (fun r => pE r && decide (digNat r k ≤ c)) D m v) -
              ((-1 : Int) ^ (insert ik S).card *
                stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
                  (fun r => pE r && decide (digNat r k ≤ c - 1)) D m v)) := by
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.card_insert_of_notMem hik_not, pow_succ]; ring
      rw [h_ih_sum]
      have hc_eq : ∀ c ∈ Finset.Icc 1 (bgsCap k),
          (((-1 : Int) ^ (insert ik S).card *
              stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
                (fun r => pE r && decide (digNat r k ≤ c)) D m v) -
            ((-1 : Int) ^ (insert ik S).card *
              stepF2Spec (k + 1) (fun r => pA r && decide (digNat r k < c))
                (fun r => pE r && decide (digNat r k ≤ c - 1)) D m v)) =
          ∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks,
            if (pE r1.val && pE r2.val) = true then
              (if maxD r1 r2 ik = c then (1 : Int) else 0) *
                extendSum (k + 1) (insert ik S) (fun T =>
                  (-1 : Int) ^ T.card *
                    (A_vec (patch (k + 1) (Function.update thresh ik c) (maxD r1 r2)) T : Int) ^ v *
                    (D_vec (patch (k + 1) (Function.update thresh ik c) (maxD r1 r2)) T : Int) ^ (m - v))
            else 0 := by
        intro c hc
        have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hc).1
        let th' := Function.update thresh ik c
        have hpA' : ∀ r ∈ keptList, (pA r && decide (digNat r k < c)) =
            decide (∀ i ∈ insert ik S, digNat r i.val < th' i) := by
          intro r hr; rw [hpA r hr]
          by_cases h1 : ∀ i ∈ S, digNat r i.val < thresh i <;> by_cases h2 : digNat r k < c
          · rw [decide_eq_true h1, decide_eq_true h2, Bool.and_self]; symm; rw [decide_eq_true_eq]
            intro i hi; rcases Finset.mem_insert.mp hi with rfl | hiS
            · simpa only [th', Function.update_self, ik] using h2
            · have hne : i ≠ ik := fun h => hik_not (h ▸ hiS)
              simp only [th', Function.update_of_ne hne]; exact h1 i hiS
          · rw [decide_eq_true h1, decide_eq_false h2, Bool.and_false]; symm; rw [decide_eq_false_iff_not]
            intro hall; apply h2
            have := hall ik (Finset.mem_insert_self _ _)
            simpa only [th', Function.update_self, ik] using this
          · rw [decide_eq_false h1, decide_eq_true h2, Bool.false_and]; symm; rw [decide_eq_false_iff_not]
            intro hall; apply h1; intro i hiS
            have hne : i ≠ ik := fun h => hik_not (h ▸ hiS)
            have := hall i (Finset.mem_insert_of_mem hiS)
            simpa only [th', Function.update_of_ne hne] using this
          · rw [decide_eq_false h1, decide_eq_false h2, Bool.and_false]; symm; rw [decide_eq_false_iff_not]
            intro hall; apply h2
            have := hall ik (Finset.mem_insert_self _ _)
            simpa only [th', Function.update_self, ik] using this
        have hD' : D = ∑ j : Fin 5, if j.val < k + 1 ∧ ⟨j.val, by omega⟩ ∉ insert ik S then
            wt j * A_vec th' ((insert ik S).filter (·.val < j.val)) else 0 := by
          rw [hD]; apply Finset.sum_congr rfl; intro j _
          have hcond : (j.val < k + 1 ∧ ⟨j.val, by omega⟩ ∉ insert ik S) ↔ (j.val < k ∧ ⟨j.val, by omega⟩ ∉ S) := by
            simp only [Finset.mem_insert]; constructor
            · rintro ⟨hj1, hnj⟩
              have hjk : j.val ≠ k := fun h => hnj (Or.inl (Fin.ext h))
              exact ⟨by omega, fun h => hnj (Or.inr h)⟩
            · rintro ⟨hj0, hnj⟩; refine ⟨by omega, ?_⟩
              rintro (heq | hS')
              · have := congrArg Fin.val heq; simp only [ik] at this; omega
              · exact hnj hS'
          by_cases hcR : j.val < k ∧ ⟨j.val, by omega⟩ ∉ S
          · have hcL : j.val < k + 1 ∧ ⟨j.val, by omega⟩ ∉ insert ik S := hcond.mpr hcR
            rw [if_pos hcL, if_pos hcR]; congr 1
            have hfil : (insert ik S).filter (·.val < j.val) = S.filter (·.val < j.val) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
              · rintro ⟨rfl | hi, hij⟩
                · exfalso; simp only [ik] at hij; omega
                · exact ⟨hi, hij⟩
              · rintro ⟨hi, hij⟩; exact ⟨Or.inr hi, hij⟩
            rw [hfil]; unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            apply and_congr_right; intro _
            constructor <;> intro h i hi
            · by_cases hiS : i ∈ S.filter (·.val < j.val)
              · have hne : i ≠ ik := fun h' => hik_not (h' ▸ (Finset.mem_filter.mp hiS).1)
                have := h i hi; simpa only [th', Function.update_of_ne hne] using this
              · exact absurd (Finset.mem_filter.mpr hi) hiS
            · by_cases hiS : i ∈ S.filter (·.val < j.val)
              · have hne : i ≠ ik := fun h' => hik_not (h' ▸ (Finset.mem_filter.mp hiS).1)
                have := h i hi; simpa only [th', Function.update_of_ne hne] using this
              · exact absurd (Finset.mem_filter.mpr hi) hiS
          · rw [if_neg (fun h => hcR (hcond.mp h)), if_neg hcR]
        have hS' : ∀ i ∈ insert ik S, i.val < k + 1 := fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · simp only [ik]; omega
          · have := hS i hi'; omega
        have ihA := ih (k := k + 1) (by omega) (insert ik S) hS' th'
          (fun r => pA r && decide (digNat r k < c)) (fun r => pE r && decide (digNat r k ≤ c))
          hpA' D hD' (by omega)
        have ihB := ih (k := k + 1) (by omega) (insert ik S) hS' th'
          (fun r => pA r && decide (digNat r k < c)) (fun r => pE r && decide (digNat r k ≤ c - 1))
          hpA' D hD' (by omega)
        rw [ihA, ihB, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro r1 _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro r2 _
        have hd1 : digNat r1.val k = (bgsUnrank r1 ik).val := digNat_fin r1 ik
        have hd2 : digNat r2.val k = (bgsUnrank r2 ik).val := digNat_fin r2 ik
        have hm := max_eq_ite (a := (bgsUnrank r1 ik).val) (b := (bgsUnrank r2 ik).val) hc1
        rw [← hd1, ← hd2] at hm
        change (if max (digNat r1.val k) (digNat r2.val k) = c then (1 : Int) else 0) = _ at hm
        by_cases hE1 : pE r1.val = true
        · by_cases hE2 : pE r2.val = true
          · have hb : (pE r1.val && pE r2.val) = true := Bool.and_eq_true _ _ |>.mpr ⟨hE1, hE2⟩
            simp only [hE1, hE2, hb, Bool.true_and, ↓reduceIte, decide_eq_true_eq, ← hd1, ← hd2]
            by_cases ha1 : digNat r1.val k ≤ c <;> by_cases hb1 : digNat r2.val k ≤ c <;>
              by_cases ha0 : digNat r1.val k ≤ c - 1 <;> by_cases hb0 : digNat r2.val k ≤ c - 1 <;>
              simp only [ha1, hb1, ha0, hb0, decide_true, decide_false, Bool.true_and, Bool.false_and,
                Bool.and_true, Bool.and_false, Bool.false_eq_true, true_and, false_and,
                ↓reduceIte, sub_self, zero_sub, sub_zero] at hm ⊢ <;>
              unfold maxD <;> rw [← hd1, ← hd2, hm] <;> ring
          · have h2f : pE r2.val = false := Bool.eq_false_iff.mpr hE2
            simp only [hE1, h2f, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, sub_zero]
        · have h1f : pE r1.val = false := Bool.eq_false_iff.mpr hE1
          simp only [h1f, Bool.false_and, Bool.false_eq_true, ↓reduceIte, sub_zero]
      rw [Finset.sum_congr rfl hc_eq, Finset.sum_comm]
      trans (∑ r1 ∈ keptRanks, ∑ r2 ∈ keptRanks,
          ∑ c ∈ Finset.Icc 1 (bgsCap k),
            if (pE r1.val && pE r2.val) = true then
              (if maxD r1 r2 ik = c then (1 : Int) else 0) *
                extendSum (k + 1) (insert ik S) (fun T =>
                  (-1 : Int) ^ T.card *
                    (A_vec (patch (k + 1) (Function.update thresh ik c) (maxD r1 r2)) T : Int) ^ v *
                    (D_vec (patch (k + 1) (Function.update thresh ik c) (maxD r1 r2)) T : Int) ^ (m - v))
            else 0)
      · apply Finset.sum_congr rfl; intro r1 _; exact Finset.sum_comm
      apply Finset.sum_congr rfl; intro r1 _
      apply Finset.sum_congr rfl; intro r2 _
      by_cases hE : (pE r1.val && pE r2.val) = true
      · simp only [hE, ↓reduceIte]
        by_cases hmz : maxD r1 r2 ik = 0
        · rw [Finset.sum_eq_zero (fun c hc => by have hc1 := (Finset.mem_Icc.mp hc).1; rw [hmz, if_neg (by omega), zero_mul]),
            extendSum_eq_finset (by omega) (insert ik S) (fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · simp only [ik]; omega
            · have := hS i hi'; omega)]
          symm; apply Finset.sum_eq_zero; intro T hT
          have hikT : ik ∈ T :=
            (Finset.mem_filter.mp ((Finset.mem_filter.mp hT).2 ▸ Finset.mem_insert_self ik S)).1
          have hA0 : A_vec (patch k thresh (maxD r1 r2)) T = 0 := by
            unfold A_vec; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _ hbad
            have hlt := hbad ik hikT
            simp only [patch, show ¬ (ik.val < k) by simp only [ik]; omega, ↓reduceIte, hmz] at hlt
            omega
          rw [hA0, Nat.cast_zero, zero_pow (Nat.ne_of_gt hv), mul_zero, zero_mul]
        · have hm_mem : maxD r1 r2 ik ∈ Finset.Icc 1 (bgsCap k) := by
            rw [Finset.mem_Icc]
            have hb1 : (bgsUnrank r1 ik).val ≤ bgsCap k := bgsUnrank_cap r1 ik
            have hb2 : (bgsUnrank r2 ik).val ≤ bgsCap k := bgsUnrank_cap r2 ik
            dsimp only [maxD] at hmz ⊢
            rw [Nat.max_def] at hmz ⊢
            split_ifs at hmz ⊢ <;> omega
          have hS' : ∀ i ∈ insert ik S, i.val < k + 1 := fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · simp only [ik]; omega
            · have := hS i hi'; omega
          rw [Finset.sum_eq_single (maxD r1 r2 ik)]
          · simp only [↓reduceIte, one_mul]
            rw [extendSum_eq_finset (by omega) (insert ik S) hS',
              extendSum_eq_finset (by omega) (insert ik S) hS']
            apply Finset.sum_congr rfl; intro T _
            have hpat : ∀ i ∈ T, patch (k + 1) (Function.update thresh ik (maxD r1 r2 ik)) (maxD r1 r2) i =
                patch k thresh (maxD r1 r2) i := by
              intro i _; unfold patch
              by_cases h_eq : i = ik
              · subst h_eq; simp only [ik, ↓reduceIte, Nat.lt_succ_self, Nat.lt_irrefl, Function.update_self]
              · have hne : i.val ≠ k := fun h => h_eq (Fin.ext h)
                by_cases h1 : i.val < k
                · simp only [h1, show i.val < k + 1 by omega, ↓reduceIte, Function.update_of_ne h_eq]
                · simp only [h1, show ¬ (i.val < k + 1) by omega, ↓reduceIte]
            have hAeq : A_vec (patch (k + 1) (Function.update thresh ik (maxD r1 r2 ik)) (maxD r1 r2)) T =
                A_vec (patch k thresh (maxD r1 r2)) T := by
              unfold A_vec; congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              apply and_congr_right; intro _
              constructor
              · intro h i hi; rw [← hpat i hi]; exact h i hi
              · intro h i hi; rw [hpat i hi]; exact h i hi
            have hDeq : D_vec (patch (k + 1) (Function.update thresh ik (maxD r1 r2 ik)) (maxD r1 r2)) T =
                D_vec (patch k thresh (maxD r1 r2)) T := by
              unfold D_vec; apply Finset.sum_congr rfl; intro j _
              split_ifs with hjT
              · rfl
              · congr 1; unfold A_vec; congr 1; ext x
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                apply and_congr_right; intro _
                constructor
                · intro h i hi; rw [← hpat i hi.1]; exact h i hi
                · intro h i hi; rw [hpat i hi.1]; exact h i hi
            rw [hAeq, hDeq]
          · intro c _ hnc; rw [if_neg (Ne.symm hnc), zero_mul]
          · intro hnm; exact absurd hm_mem hnm
      · simp only [eq_false hE, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]

theorem stepF2Spec_eq_ieF2Sum {m v : Nat} (hv : 1 ≤ v) :
    stepF2Spec 0 (fun _ => true) (fun _ => true) 0 m v = ieF2Sum m v := by
  have h := stepF2Spec_eq_tailSum (k := 0) (by omega) ∅ (fun _ hi => by simp only [Finset.notMem_empty] at hi)
    (fun _ => 0) (fun _ => true) (fun _ => true)
    (fun _ _ => by simp only [Finset.notMem_empty, false_imp_iff, forall_const, decide_true])
    0 m v hv (by simp only [Nat.not_lt_zero, false_and, ↓reduceIte, Finset.sum_const_zero])
  simp only [Finset.card_empty, pow_zero, one_mul, Bool.and_self, ↓reduceIte, extendSum_0] at h
  rw [h]; unfold ieF2Sum; apply Finset.sum_congr rfl; intro r1 _; apply Finset.sum_congr rfl; intro r2 _
  apply Finset.sum_congr rfl; intro T _
  have hp : patch 0 (fun _ => 0) (maxD r1 r2) = maxD r1 r2 := by
    funext i; simp only [patch, Nat.not_lt_zero, ↓reduceIte]
  rw [hp]

theorem f2EvalList_pairBound :
    PairBound 34 (f2EvalList f2Lvl2All) F2_LIMB_BOUND (f2SpecOf ieF2Sum) := by
  rw [← f2Step0_eq_f2EvalList]
  refine pairBound_congr f2Step0_pairBound fun i _ => ?_
  unfold f2SpecOf
  by_cases h1 : i < 10
  · simp only [h1, ↓reduceIte]; exact stepF2Spec_eq_ieF2Sum (by omega)
  · by_cases h2 : i < 19
    · simp only [h1, h2, ↓reduceIte]; exact stepF2Spec_eq_ieF2Sum (by omega)
    · by_cases h3 : i < 27
      · simp only [h1, h2, h3, ↓reduceIte]; exact stepF2Spec_eq_ieF2Sum (by omega)
      · simp only [h1, h2, h3, ↓reduceIte]; exact stepF2Spec_eq_ieF2Sum (by omega)

end MaskAndSpec

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1
