import ShrincsGolfCandidate.Fable.T1.PairDP
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! Monotone extensions of the feasible continuation entries. -/

namespace ShrincsGolfCandidate.Fable.T1.PairDP.V5

def singleEnvelope (q : ℕ) (V : SingleValues) (a : ℕ) : ℕ :=
  (Finset.range (min q (min a 11) + 1)).sup (value1 V)

theorem singleEnvelope_mono (q : ℕ) (V : SingleValues) : Monotone (singleEnvelope q V) := by
  intro a b hab
  apply Finset.sup_mono
  exact Finset.range_mono (Nat.succ_le_succ (min_le_min_left _ (min_le_min_right _ hab)))

def feasibleSingleMonotone (q : ℕ) (V : SingleValues) : Prop :=
  ∀ a b, a ≤ b → b ≤ min q 11 → value1 V a ≤ value1 V b

theorem singleEnvelope_eq_of_feasible (q : ℕ) (V : SingleValues) (hMono : feasibleSingleMonotone q V)
    (a : ℕ) (ha : a ≤ q) : singleEnvelope q V a = value1 V a := by
  let k := min a 11
  have hq : k ≤ q := (Nat.min_le_left _ _).trans ha
  have he : value1 V k = value1 V a := by simp only [value1, k, Nat.min_assoc, Nat.min_self]
  change (Finset.range (min q k + 1)).sup (value1 V) = _
  rw [Nat.min_eq_right hq, ← he]
  refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f := value1 V) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  intro x hx
  exact hMono x k (Nat.le_of_lt_succ (Finset.mem_range.mp hx)) (le_min hq (Nat.min_le_right _ _))

def singleAdjacencyCheck (q : ℕ) (V : SingleValues) : Bool :=
  (List.range (min q 11)).all fun a => decide (value1 V a ≤ value1 V (a + 1))

theorem feasibleSingleMonotone_of_check (q : ℕ) (V : SingleValues) (h : singleAdjacencyCheck q V = true) :
    feasibleSingleMonotone q V := by
  intro a b hab hb
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    have hStep := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
    exact (ih (by omega)).trans (of_decide_eq_true hStep)

def feasiblePairEntries (q hot left right : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (min left 7 + 1)) ×ˢ (Finset.range (min right 7 + 1))).filter
    (fun p => p.1 + p.2 + hot ≤ q)

def pairEnvelope (q hot : ℕ) (V : PairValues) (left right : ℕ) : ℕ :=
  (feasiblePairEntries q hot left right).sup (fun x => value2 V x.1 x.2)

theorem pairEnvelope_mono_left (q hot : ℕ) (V : PairValues) (right : ℕ) :
    Monotone (fun left => pairEnvelope q hot V left right) := by
  intro a b hab
  unfold pairEnvelope
  apply Finset.sup_mono
  exact Finset.filter_subset_filter _ (Finset.product_subset_product
    (Finset.range_mono (Nat.succ_le_succ (min_le_min_right _ hab))) (fun _ h => h))

theorem pairEnvelope_mono_right (q hot : ℕ) (V : PairValues) (left : ℕ) :
    Monotone (pairEnvelope q hot V left) := by
  intro a b hab
  unfold pairEnvelope
  apply Finset.sup_mono
  exact Finset.filter_subset_filter _ (Finset.product_subset_product
    (fun _ h => h) (Finset.range_mono (Nat.succ_le_succ (min_le_min_right _ hab))))

def feasiblePairMonotone (q hot : ℕ) (V : PairValues) : Prop :=
  ∀ a b c d : ℕ, a ≤ c → b ≤ d → c ≤ 7 → d ≤ 7 → c + d + hot ≤ q → value2 V a b ≤ value2 V c d

/-- Continuations are used only on feasible counts. A monotone extension
    leaves their values unchanged and permits independent entry comparisons. -/
theorem pairEnvelope_eq_of_feasible (q hot : ℕ) (V : PairValues) (hMono : feasiblePairMonotone q hot V)
    (left right : ℕ) (h : left + right + hot ≤ q) :
    pairEnvelope q hot V left right = value2 V left right := by
  let l := min left 7
  let r := min right 7
  have hl : l ≤ 7 := Nat.min_le_right _ _
  have hr : r ≤ 7 := Nat.min_le_right _ _
  have hfeas : l + r + hot ≤ q :=
    (Nat.add_le_add_right (Nat.add_le_add (Nat.min_le_left _ _) (Nat.min_le_left _ _)) _).trans h
  have hv : value2 V l r = value2 V left right := by simp [value2, l, r]
  unfold pairEnvelope
  rw [← hv]
  refine le_antisymm (Finset.sup_le ?_) ?_
  · intro x hx
    have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    exact hMono x.1 x.2 l r (Nat.le_of_lt_succ (Finset.mem_range.mp hmem.1))
      (Nat.le_of_lt_succ (Finset.mem_range.mp hmem.2)) hl hr hfeas
  · have hm : (l, r) ∈ feasiblePairEntries q hot left right :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),
      Finset.mem_range.mpr (Nat.lt_succ_self _)⟩, hfeas⟩
    exact Finset.le_sup (f := fun x => value2 V x.1 x.2) hm

def pairAdjacencyCheck (q hot : ℕ) (V : PairValues) : Bool :=
  (List.range 8).all fun a => (List.range 8).all fun b =>
    (if a < 7 ∧ a + 1 + b + hot ≤ q then decide (value2 V a b ≤ value2 V (a + 1) b) else true) &&
    (if b < 7 ∧ a + (b + 1) + hot ≤ q then decide (value2 V a b ≤ value2 V a (b + 1)) else true)

theorem feasiblePairMonotone_of_check (q hot : ℕ) (V : PairValues) (h : pairAdjacencyCheck q hot V = true) :
    feasiblePairMonotone q hot V := by
  unfold pairAdjacencyCheck at h
  have hA (a b : ℕ) (ha : a < 7) (hb : b ≤ 7) (hq : a + 1 + b + hot ≤ q) :
      value2 V a b ≤ value2 V (a + 1) b := by
    have h' := List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_range.mpr (by omega)))
      b (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true] at h'
    have he := h'.1
    simpa only [ha, hq, and_self, ↓reduceIte, decide_eq_true_eq] using he
  have hB (a b : ℕ) (ha : a ≤ 7) (hb : b < 7) (hq : a + (b + 1) + hot ≤ q) :
      value2 V a b ≤ value2 V a (b + 1) := by
    have h' := List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_range.mpr (by omega)))
      b (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true] at h'
    have he := h'.2
    simpa only [hb, hq, and_self, ↓reduceIte, decide_eq_true_eq] using he
  intro a b c d hac hbd hc hd hcd
  have hleft : value2 V a b ≤ value2 V c b := by
    induction c, hac using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      exact (ih (by omega) (by omega)).trans (hA k b (by omega) (by omega) (by omega))
  have hright : value2 V c b ≤ value2 V c d := by
    induction d, hbd using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      exact (ih (by omega) (by omega)).trans (hB c k (by omega) (by omega) (by omega))
  exact hleft.trans hright

def branchMatrix (T : LocalTables) (q s : ℕ) (W : Windows) (aligned : Bool) (k : ℕ) : PairValues :=
  Array.ofFn fun a : Fin 8 => Array.ofFn fun b : Fin 8 =>
    let e := layerPairBranches T q s W (min k 10) a.val b.val
    if aligned then e.1 else e.2

theorem value2_branchMatrix (T : LocalTables) (q s : ℕ) (W : Windows) (aligned : Bool) (k a b : ℕ) :
    value2 (branchMatrix T q s W aligned k) a b =
      let e := layerPairBranches T q s W (min k 10) (min a 7) (min b 7)
      if aligned then e.1 else e.2 := by
  have ha : min a 7 < 8 := by omega
  have hb : min b 7 < 8 := by omega
  simp only [value2, branchMatrix, Array.getElem?_ofFn, ha, hb, ↓reduceDIte, Option.getD_some]

theorem value2_layer_branchMatrix (T : LocalTables) (q s : ℕ) (W : Windows) (k a b : ℕ) :
    value2 ((layerFromWindows T q s W).atHot k) a b = tagMixture s
      (value2 (branchMatrix T q s W true k) a b) (value2 (branchMatrix T q s W false k) a b) := by
  simp only [value2_branchMatrix, value2_layerFromWindows, Bool.true_eq, ↓reduceIte, Bool.false_eq_true]

def branchAdjacencyCheck (T : LocalTables) (q s : ℕ) (W : Windows) : Bool :=
  (List.range 11).all fun k => pairAdjacencyCheck q k (branchMatrix T q s W true k) &&
    pairAdjacencyCheck q k (branchMatrix T q s W false k)

theorem branchMonotone_of_check (T : LocalTables) (q s : ℕ) (W : Windows)
    (h : branchAdjacencyCheck T q s W = true) (aligned : Bool) (k : ℕ) (hk : k ≤ 10) :
    feasiblePairMonotone q k (branchMatrix T q s W aligned k) := by
  have he := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  apply feasiblePairMonotone_of_check
  rw [Bool.and_eq_true] at he
  cases aligned
  · exact he.2
  · exact he.1

end ShrincsGolfCandidate.Fable.T1.PairDP.V5
