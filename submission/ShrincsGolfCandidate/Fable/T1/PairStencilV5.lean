import ShrincsGolfCandidate.Fable.T1.BgsRhoTables

/-! Sum the cross-hit coefficients that use the same continuation entry. -/

namespace ShrincsGolfCandidate.Fable.T1.PairDP.V5

open BgsRhoTables (v5LocalTables)

abbrev PairStencil := List ((ℕ × ℕ) × ℕ)

def stencilValue (S : PairStencil) (f : ℕ → ℕ → ℕ) : ℕ :=
  (S.map fun (p, c) => c * f p.1 p.2).sum

def mergeCoefficient (term : (ℕ × ℕ) × ℕ) : PairStencil → PairStencil
  | [] => [term]
  | entry :: rest =>
    if term.1 = entry.1 then (entry.1, term.2 + entry.2) :: rest else entry :: mergeCoefficient term rest

private theorem stencilValue_merge (term : (ℕ × ℕ) × ℕ) (S : PairStencil) (f : ℕ → ℕ → ℕ) :
    stencilValue (mergeCoefficient term S) f = term.2 * f term.1.1 term.1.2 + stencilValue S f := by
  induction S with
  | nil => simp [mergeCoefficient, stencilValue]
  | cons entry rest ih =>
    unfold mergeCoefficient
    split_ifs with h
    · simp [stencilValue, Nat.add_mul, h, Nat.add_assoc]
    · simp only [stencilValue, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ac_rfl

theorem stencilValue_fold (S : PairStencil) (f : ℕ → ℕ → ℕ) :
    stencilValue (S.foldr mergeCoefficient []) f = stencilValue S f := by
  induction S with
  | nil => rfl
  | cons term rest ih =>
    rw [List.foldr_cons, stencilValue_merge, ih]
    rfl

private def crossStencilRaw (n m : ℕ) : PairStencil :=
  (List.range' 1 n).flatMap fun v => (List.range' 1 m).flatMap fun w =>
    (List.range (n - v + 1)).flatMap fun x => (List.range (m - w + 1)).map fun y =>
      ((v + y, w + x), v5LocalTables.cross n v x * v5LocalTables.cross m w y)

def crossStencil (n m : ℕ) : PairStencil := (crossStencilRaw n m).foldr mergeCoefficient []

private theorem sumMap_flatMap {α β : Type} (xs : List α) (f : α → List β) (g : β → ℕ) :
    ((xs.flatMap f).map g).sum = (xs.map fun a => ((f a).map g).sum).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem crossStencil_spec (n m : ℕ) (F : ℕ → ℕ → ℕ → ℕ) :
    stencilValue (crossStencil n m) (fun a b => F (n + m - (a + b)) a b) =
      countSum n (fun v => countSum m (fun w => countSumZero (n - v) (fun x => countSumZero (m - w) (fun y =>
        v5LocalTables.cross n v x * v5LocalTables.cross m w y * F (n + m - v - w - x - y) (v + y) (w + x))))) := by
  rw [crossStencil, stencilValue_fold]
  simp only [crossStencilRaw, stencilValue, countSum, countSumZero,
    sumMap_flatMap, List.map_map, Function.comp_apply]
  apply congrArg List.sum
  apply congrArg (List.map · (List.range' 1 n))
  funext v
  apply congrArg List.sum
  apply congrArg (List.map · (List.range' 1 m))
  funext w
  apply congrArg List.sum
  apply congrArg (List.map · (List.range (n - v + 1)))
  funext x
  apply congrArg List.sum
  apply congrArg (List.map · (List.range (m - w + 1)))
  funext y
  have h : n + m - (v + y + (w + x)) = n + m - v - w - x - y := by omega
  exact congrArg (fun z => v5LocalTables.cross n v x * v5LocalTables.cross m w y * F z (v + y) (w + x)) h

def layerBranchesWithStencil (S : ℕ → ℕ → PairStencil) (q s : ℕ) (W : Windows) (hot n m : ℕ) : ℕ × ℕ :=
  if n = 0 ∨ m = 0 ∨ q < n + m ∨ 6 < n ∨ 6 < m then layerPairBranches v5LocalTables q s W hot n m else
    let d := n + m
    let h := if s = 0 then 0 else min hot (q - d)
    let G := W.extraSingle d h
    let F (k : ℕ) := W.extraPair k d h
    let diag := countSum n (fun v => countSum m (fun w => v5LocalTables.single n v * v5LocalTables.single m w * G (v + w)))
    let off := stencilValue (S n m) (fun a b => F (d - (a + b)) a b)
    let diff := countSum n (fun v => countSum m (fun w => v5LocalTables.single n v * v5LocalTables.single m w * F (d - v - w) v w))
    (ceilDiv (diag + 31 * off) (32 * v5LocalTables.scale ^ 2), ceilDiv diff (v5LocalTables.scale ^ 2))

theorem layerBranchesWithStencil_eq (S : ℕ → ℕ → PairStencil)
    (hS : ∀ n m, n ≤ 6 → m ≤ 6 → S n m = crossStencil n m)
    (q s : ℕ) (W : Windows) (hot n m : ℕ) :
    layerBranchesWithStencil S q s W hot n m = layerPairBranches v5LocalTables q s W hot n m := by
  by_cases h : n = 0 ∨ m = 0 ∨ q < n + m ∨ 6 < n ∨ 6 < m
  · rw [layerBranchesWithStencil, if_pos h]
  · rw [layerBranchesWithStencil, if_neg h, layerPairBranches,
      if_neg (by omega : ¬ (n = 0 ∨ m = 0 ∨ q < n + m)), if_neg (by omega : ¬ (n = 7 ∧ m = 7)),
      if_neg (by omega : ¬ (n = 7 ∨ m = 7))]
    simp only [hS n m (by omega) (by omega), crossStencil_spec n m (W.extraPair · (n + m) (if s = 0 then 0 else min hot (q - (n + m))))]

def layerWithStencil (S : ℕ → ℕ → PairStencil) (q s : ℕ) (W : Windows) : Values :=
  ⟨Array.ofFn (fun n : Fin 12 => layerSharedEntry v5LocalTables q W n.val),
    Array.ofFn (fun k : Fin 11 => Array.ofFn fun n : Fin 8 => Array.ofFn fun m : Fin 8 =>
      let e := layerBranchesWithStencil S q s W k.val n.val m.val
      tagMixture s e.1 e.2)⟩

theorem layerWithStencil_eq (S : ℕ → ℕ → PairStencil)
    (hS : ∀ n m, n ≤ 6 → m ≤ 6 → S n m = crossStencil n m)
    (q s : ℕ) (W : Windows) : layerWithStencil S q s W = layerFromWindows v5LocalTables q s W := by
  simp only [layerWithStencil, layerFromWindows, layerBranchesWithStencil_eq S hS]

end ShrincsGolfCandidate.Fable.T1.PairDP.V5
