import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Pack

/-!
# RHO-B1 · packed kernel evaluation of the `X` cells

Over `Nat`, a cell `bXcellL natOps K n1 n2` (64 filtered sums over ≈ 18k keyed products) is read off ONE packed
natural `packL l = Σ_e value_e · WX^(8 p_e + r_e)` (`WX = 2^320`) by base-`WX` digit extraction (`cell_unpack`),
provided the total `totL l < WX` (kernel-checked per cell).  `packX` / `totX` evaluate the same sums nested along
the `flatMap` structure, so the kernel's recursion depth stays ≤ 55.
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold

/-- Field base of the packed cells. -/
def WX : Nat := 2 ^ 320

def keyIdx (e : Nat × Nat × Nat) : Nat := 8 * e.1 + e.2.1

def packL (l : List (Nat × Nat × Nat)) : Nat := (l.map fun e => e.2.2 * WX ^ keyIdx e).sum

def totL (l : List (Nat × Nat × Nat)) : Nat := (l.map fun e => e.2.2).sum

def unpack (N : Nat) : List (List Nat) := (List.range 8).map fun p => (List.range 8).map fun r => N / WX ^ (8 * p + r) % WX

attribute [local irreducible] WX

theorem osum_nat (l : List Nat) : osum natOps l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [osum, List.foldr_cons, List.sum_cons] at ih ⊢; rw [← ih]; rfl

/-- Field `q` of the packed sum. -/
def fld (l : List (Nat × Nat × Nat)) (q : Nat) : Nat := (l.map fun e => if keyIdx e = q then e.2.2 else 0).sum

theorem packL_cons (e : Nat × Nat × Nat) (l : List (Nat × Nat × Nat)) :
    packL (e :: l) = e.2.2 * WX ^ keyIdx e + packL l := by
  simp only [packL, List.map_cons, List.sum_cons]

theorem fld_cons (e : Nat × Nat × Nat) (l : List (Nat × Nat × Nat)) (q : Nat) :
    fld (e :: l) q = (if keyIdx e = q then e.2.2 else 0) + fld l q := by
  simp only [fld, List.map_cons, List.sum_cons]

theorem packL_eq (l : List (Nat × Nat × Nat)) (hk : ∀ e ∈ l, keyIdx e < 64) :
    packL l = ∑ q ∈ Finset.range 64, fld l q * WX ^ q := by
  induction l with
  | nil => simp only [packL, fld, List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
  | cons e l ih =>
    have he := hk e (List.mem_cons_self ..)
    have ih' := ih fun x hx => hk x (List.mem_cons_of_mem _ hx)
    have key : ∑ q ∈ Finset.range 64, (if keyIdx e = q then e.2.2 else 0) * WX ^ q = e.2.2 * WX ^ keyIdx e := by
      rw [Finset.sum_eq_single (keyIdx e)]
      · rw [if_pos rfl]
      · intro q _ hq; rw [if_neg (Ne.symm hq), zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr he) h
    rw [packL_cons, ih']
    simp only [fld_cons, add_mul, Finset.sum_add_distrib, key]

theorem fld_le (l : List (Nat × Nat × Nat)) (q : Nat) : fld l q ≤ totL l := by
  induction l with
  | nil => simp [fld, totL]
  | cons e l ih =>
    simp only [fld, totL, List.map_cons, List.sum_cons] at ih ⊢
    have : (if keyIdx e = q then e.2.2 else 0) ≤ e.2.2 := by split_ifs <;> omega
    omega

theorem osum_selv (l : List (Nat × Nat × Nat)) (hk : ∀ e ∈ l, e.1 < 8 ∧ e.2.1 < 8) (p r : Nat) (hp : p < 8)
    (hr : r < 8) : osum natOps (l.map (selv natOps p r)) = fld l (8 * p + r) := by
  rw [osum_nat]
  induction l with
  | nil => rfl
  | cons e l ih =>
    have he := hk e (List.mem_cons_self ..)
    have ih' := ih fun x hx => hk x (List.mem_cons_of_mem _ hx)
    simp only [fld, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    congr 1
    unfold selv keyIdx
    by_cases h : e.1 = p ∧ e.2.1 = r
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]; rfl

/-- **Digit extraction**: the 64 filtered sums are the base-`WX` digits of `packL`. -/
theorem cell_unpack (l : List (Nat × Nat × Nat)) (hk : ∀ e ∈ l, e.1 < 8 ∧ e.2.1 < 8) (ht : totL l < WX) :
    ((List.range 8).map fun p => (List.range 8).map fun r => osum natOps (l.map (selv natOps p r))) =
      unpack (packL l) := by
  have hk64 : ∀ e ∈ l, keyIdx e < 64 := fun e he => by have := hk e he; unfold keyIdx; omega
  unfold unpack
  rw [packL_eq l hk64]
  refine List.map_congr_left fun p hp => List.map_congr_left fun r hr => ?_
  rw [List.mem_range] at hp hr
  rw [osum_selv l hk p r hp hr,
    digit_extract WX (fld l) 64 (fun q _ => lt_of_le_of_lt (fld_le l q) ht) (8 * p + r) (by omega)]

/-! ### Nested evaluation (bounded recursion depth) -/

theorem packL_append (a b : List (Nat × Nat × Nat)) : packL (a ++ b) = packL a + packL b := by
  simp [packL, List.map_append, List.sum_append]

theorem totL_append (a b : List (Nat × Nat × Nat)) : totL (a ++ b) = totL a + totL b := by
  simp [totL, List.map_append, List.sum_append]

theorem packL_flatMap {α : Type} (l : List α) (f : α → List (Nat × Nat × Nat)) :
    packL (l.flatMap f) = (l.map fun x => packL (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, packL_append, ih, List.map_cons, List.sum_cons]

theorem totL_flatMap {α : Type} (l : List α) (f : α → List (Nat × Nat × Nat)) :
    totL (l.flatMap f) = (l.map fun x => totL (f x)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, totL_append, ih, List.map_cons, List.sum_cons]

/-- `packL (xterms natOps K n1 n2)`, nested. -/
def packX (K : Nat → Nat → List (Nat × Nat × Nat)) (n1 n2 : Nat) : Nat :=
  ((List.range 5).map fun d => ((K d n1).map fun a => packL ((K d n2).map fun b =>
    (min (a.1 + b.2.1) 7, min (b.1 + a.2.1) 7, natOps.mul (natOps.mul (natOps.cst (2 ^ (4 - d))) a.2.2) b.2.2))).sum).sum

/-- `totL (xterms natOps K n1 n2)`, nested. -/
def totX (K : Nat → Nat → List (Nat × Nat × Nat)) (n1 n2 : Nat) : Nat :=
  ((List.range 5).map fun d => ((K d n1).map fun a => totL ((K d n2).map fun b =>
    (min (a.1 + b.2.1) 7, min (b.1 + a.2.1) 7, natOps.mul (natOps.mul (natOps.cst (2 ^ (4 - d))) a.2.2) b.2.2))).sum).sum

theorem packX_eq (K : Nat → Nat → List (Nat × Nat × Nat)) (n1 n2 : Nat) : packL (xterms natOps K n1 n2) = packX K n1 n2 := by
  unfold xterms packX xprod
  rw [packL_flatMap]
  congr 1; apply List.map_congr_left; intro d _
  rw [packL_flatMap]

theorem totX_eq (K : Nat → Nat → List (Nat × Nat × Nat)) (n1 n2 : Nat) : totL (xterms natOps K n1 n2) = totX K n1 n2 := by
  unfold xterms totX xprod
  rw [totL_flatMap]
  congr 1; apply List.map_congr_left; intro d _
  rw [totL_flatMap]

theorem xterms_keys (K : Nat → Nat → List (Nat × Nat × Nat)) (n1 n2 : Nat) :
    ∀ e ∈ xterms natOps K n1 n2, e.1 < 8 ∧ e.2.1 < 8 := by
  intro e he
  simp only [xterms, xprod, List.mem_flatMap, List.mem_map] at he
  obtain ⟨d, _, a, _, b, _, rfl⟩ := he
  dsimp only
  exact ⟨by omega, by omega⟩

/-- A row of `X` from packed cells. -/
theorem bXrowL_packed (K : Nat → Nat → List (Nat × Nat × Nat)) (n1 : Nat)
    (ht : (List.range' 1 10).all (fun n2 => decide (totX K n1 n2 < WX)) = true) :
    bXrowL natOps K n1 = [] :: (List.range' 1 10).map fun n2 => unpack (packX K n1 n2) := by
  unfold bXrowL
  refine congrArg (List.cons []) (List.map_congr_left fun n2 hn2 => ?_)
  have h2 := List.all_eq_true.mp ht n2 hn2
  rw [decide_eq_true_eq, ← totX_eq] at h2
  unfold bXcellL
  rw [cell_unpack _ (xterms_keys K n1 n2) h2, packX_eq]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold
