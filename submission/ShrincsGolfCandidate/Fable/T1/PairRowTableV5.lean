import ShrincsGolfCandidate.Fable.T1.PairStencilDataV5
import ShrincsGolfCandidate.Fable.T1.PairMonotonicityV5
import ShrincsGolfCandidate.Fable.T1.PairTerminalV5

/-! Retain both source-tag branches so arithmetic and monotonicity checks
    share a single certified layer evaluation. -/

namespace ShrincsGolfCandidate.Fable.T1.PairDP.V5

open BgsRhoTables (v5LocalTables)

structure RowTable where
  single : SingleValues
  branches : Array (Array (Array (ℕ × ℕ)))
  deriving DecidableEq

def RowTable.get (T : RowTable) (k a b : ℕ) : ℕ × ℕ :=
  (((T.branches[min k 10]?.getD #[])[min a 7]?.getD #[])[min b 7]?).getD (0, 0)

def RowTable.values (T : RowTable) (s : ℕ) : Values :=
  ⟨T.single, Array.ofFn fun k : Fin 11 => Array.ofFn fun a : Fin 8 => Array.ofFn fun b : Fin 8 =>
    let e := T.get k.val a.val b.val
    tagMixture s e.1 e.2⟩

def RowTable.branch (T : RowTable) (t : Bool) (k : ℕ) : PairValues :=
  Array.ofFn fun a : Fin 8 => Array.ofFn fun b : Fin 8 =>
    let e := T.get k a.val b.val
    if t then e.1 else e.2

theorem RowTable.value_atHot (T : RowTable) (s k a b : ℕ) :
    value2 ((T.values s).atHot k) a b = tagMixture s (T.get k a b).1 (T.get k a b).2 := by
  have hk : min k 10 < 11 := by omega
  have ha : min a 7 < 8 := by omega
  have hb : min b 7 < 8 := by omega
  simp only [RowTable.values, value2, Values.atHot, Array.getElem?_ofFn, hk, ha, hb, ↓reduceDIte, Option.getD_some,
    RowTable.get, Nat.min_assoc, Nat.min_self]

theorem RowTable.value_branch (T : RowTable) (t : Bool) (k a b : ℕ) :
    value2 (T.branch t k) a b = if t then (T.get k a b).1 else (T.get k a b).2 := by
  have ha : min a 7 < 8 := by omega
  have hb : min b 7 < 8 := by omega
  simp only [RowTable.branch, value2, Array.getElem?_ofFn, ha, hb, ↓reduceDIte, Option.getD_some,
    RowTable.get, Nat.min_assoc, Nat.min_self]

theorem RowTable.branch_clamp (T : RowTable) (t : Bool) (k : ℕ) : T.branch t (min k 10) = T.branch t k := by
  simp only [RowTable.branch, RowTable.get, Nat.min_assoc, Nat.min_self]

def computeRowTable (q s : ℕ) (W : Windows) : RowTable :=
  ⟨Array.ofFn (fun a : Fin 12 => layerSharedEntry v5LocalTables q W a.val),
   Array.ofFn fun k : Fin 11 => Array.ofFn fun a : Fin 8 => Array.ofFn fun b : Fin 8 =>
     layerBranchesWithStencil v5Stencil q s W k.val a.val b.val⟩

theorem computeRowTable_get (q s : ℕ) (W : Windows) (k a b : ℕ) :
    (computeRowTable q s W).get k a b = layerPairBranches v5LocalTables q s W (min k 10) (min a 7) (min b 7) := by
  have hk : min k 10 < 11 := by omega
  have ha : min a 7 < 8 := by omega
  have hb : min b 7 < 8 := by omega
  simp only [RowTable.get, computeRowTable, Array.getElem?_ofFn, hk, ha, hb, ↓reduceDIte, Option.getD_some,
    layerBranchesWithStencil_eq v5Stencil v5Stencil_eq]

theorem computeRowTable_values (q s : ℕ) (W : Windows) :
    (computeRowTable q s W).values s = layerFromWindows v5LocalTables q s W := by
  have hk (k : Fin 11) : min k.val 10 = k.val := Nat.min_eq_left (Nat.le_of_lt_succ k.isLt)
  have ha (a : Fin 8) : min a.val 7 = a.val := Nat.min_eq_left (Nat.le_of_lt_succ a.isLt)
  simp only [RowTable.values, computeRowTable_get, layerFromWindows, hk, ha] <;> rfl

theorem computeRowTable_branch (q s : ℕ) (W : Windows) (t : Bool) (k : ℕ) :
    (computeRowTable q s W).branch t k = branchMatrix v5LocalTables q s W t k := by
  have ha (a : Fin 8) : min a.val 7 = a.val := Nat.min_eq_left (Nat.le_of_lt_succ a.isLt)
  simp only [RowTable.branch, computeRowTable_get, branchMatrix, ha]

def RowTable.adjacencyCheck (T : RowTable) (q : ℕ) : Bool :=
  singleAdjacencyCheck q T.single &&
    (List.range 11).all (fun k => pairAdjacencyCheck q k (T.branch true k) && pairAdjacencyCheck q k (T.branch false k))

theorem RowTable.singleMonotone_of_check (T : RowTable) (q : ℕ) (h : T.adjacencyCheck q = true) :
    feasibleSingleMonotone q T.single := by
  simp only [RowTable.adjacencyCheck, Bool.and_eq_true] at h
  exact feasibleSingleMonotone_of_check q T.single h.1

theorem RowTable.branchMonotone_of_check (T : RowTable) (q k : ℕ) (hk : k ≤ 10) (t : Bool)
    (h : T.adjacencyCheck q = true) : feasiblePairMonotone q k (T.branch t k) := by
  simp only [RowTable.adjacencyCheck, Bool.and_eq_true] at h
  have hK := List.all_eq_true.mp h.2 k (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true] at hK
  apply feasiblePairMonotone_of_check
  cases t
  · exact hK.2
  · exact hK.1

theorem computeRowTable_check (q s : ℕ) (W : Windows) : (computeRowTable q s W).adjacencyCheck q =
    (singleAdjacencyCheck q (layerFromWindows v5LocalTables q s W).single && branchAdjacencyCheck v5LocalTables q s W) := by
  simp only [RowTable.adjacencyCheck, branchAdjacencyCheck, computeRowTable_branch] <;> rfl

theorem computeRowTable_terminal (q s : ℕ) :
    computeRowTable q s (exactWindows q s initial) = computeRowTable q s terminalWindows := by
  unfold computeRowTable
  refine congrArg₂ RowTable.mk ?_ ?_
  · apply congrArg (Array.ofFn : (Fin 12 → ℕ) → Array ℕ)
    funext a
    exact terminal_shared_eq v5LocalTables q s a.val (Nat.le_of_lt_succ a.isLt)
  · apply congrArg (Array.ofFn : (Fin 11 → Array (Array (ℕ × ℕ))) → Array (Array (Array (ℕ × ℕ))))
    funext k
    apply congrArg (Array.ofFn : (Fin 8 → Array (ℕ × ℕ)) → Array (Array (ℕ × ℕ)))
    funext a
    apply congrArg (Array.ofFn : (Fin 8 → ℕ × ℕ) → Array (ℕ × ℕ))
    funext b
    simp only [layerBranchesWithStencil_eq v5Stencil v5Stencil_eq]
    exact terminal_branch_eq v5LocalTables q s k.val a.val b.val (Nat.le_of_lt_succ k.isLt)
      (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)

end ShrincsGolfCandidate.Fable.T1.PairDP.V5
