import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.Pack

/-!
# RHO-B1 · packed kernel evaluation of the `Xts` and `Xtd` cells (`9L5` Butterfly)

Every `lim × lim` matrix (`lim = min(n1 + n2 - 1, 8) ≤ 8`) is packed into ONE `Nat` at base `WX = 2^320 = XB`
via `packL l = ∑_e val_e · WX^(8 p_e + r_e)` (`8 p_e + r_e < 64`). Since `totL l < WX` for all 28 pairs
`(n1, n2)` (`1 ≤ n1 ≤ n2 ≤ 7`), `div_mod_pack 64` extracts all `lim × lim` cells cleanly via `decide +kernel`.
Kernel-checked, standard axioms only.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold

open ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1 (XB XB_eq BASE320 div_mod_pack pack)

def WX : Nat := 2 ^ 320

theorem WX_eq_XB : WX = XB := by
  unfold WX XB BASE320; rfl

def keyIdx (e : Nat × Nat × Nat) : Nat := 8 * e.1 + e.2.1
def packL (l : List (Nat × Nat × Nat)) : Nat := (l.map fun e => e.2.2 * WX ^ keyIdx e).sum
def totL (l : List (Nat × Nat × Nat)) : Nat := (l.map fun e => e.2.2).sum
def unpack (lim N : Nat) : List (List Nat) :=
  (List.range lim).map fun p => (List.range lim).map fun r => N / WX ^ (8 * p + r) % WX

attribute [local irreducible] WX

theorem osum_nat (l : List Nat) : osum natOps l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [osum, List.foldr_cons, List.sum_cons] at ih ⊢; rw [← ih]; rfl

def fld (l : List (Nat × Nat × Nat)) (q : Nat) : Nat :=
  (l.map fun e => if keyIdx e = q then e.2.2 else 0).sum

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

theorem osum_selv (l : List (Nat × Nat × Nat)) (hk : ∀ e ∈ l, e.1 < 8 ∧ e.2.1 < 8) (p r : Nat)
    (hp : p < 8) (hr : r < 8) : osum natOps (l.map (selv natOps p r)) = fld l (8 * p + r) := by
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

theorem cell_unpack_lim (lim : Nat) (hlim : lim ≤ 8) (l : List (Nat × Nat × Nat))
    (hk : ∀ e ∈ l, e.1 < 8 ∧ e.2.1 < 8) (ht : totL l < WX) :
    ((List.range lim).map fun p => (List.range lim).map fun r => osum natOps (l.map (selv natOps p r))) =
      unpack lim (packL l) := by
  have hk64 : ∀ e ∈ l, keyIdx e < 64 := fun e he => by have := hk e he; unfold keyIdx; omega
  have hlt : ∀ q < 64, fld l q < XB := fun q _ => by
    rw [← WX_eq_XB]; exact lt_of_le_of_lt (fld_le l q) ht
  have hpack : packL l = pack 64 (fld l) := by
    rw [packL_eq l hk64]
    unfold pack
    apply Finset.sum_congr rfl
    intro q _
    rw [WX_eq_XB]
  unfold unpack
  refine List.map_congr_left fun p hp => List.map_congr_left fun r hr => ?_
  rw [List.mem_range] at hp hr
  have hp8 : p < 8 := by omega
  have hr8 : r < 8 := by omega
  rw [osum_selv l hk p r hp8 hr8, hpack]
  have hd := div_mod_pack 64 (fld l) hlt (8 * p + r) (by omega)
  simpa only [WX_eq_XB] using hd.symm

theorem packL_append (a b : List (Nat × Nat × Nat)) : packL (a ++ b) = packL a + packL b := by
  simp [packL, List.map_append, List.sum_append]

theorem totL_append (a b : List (Nat × Nat × Nat)) : totL (a ++ b) = totL a + totL b := by
  simp [totL, List.map_append, List.sum_append]

theorem packL_flatMap {α : Type} (l : List α) (f : α → List (Nat × Nat × Nat)) :
    packL (l.flatMap f) = (l.map fun x => packL (f x)).sum := by
  induction l with
  | nil => simp [packL]
  | cons x l ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, packL_append, ih]

theorem totL_flatMap {α : Type} (l : List α) (f : α → List (Nat × Nat × Nat)) :
    totL (l.flatMap f) = (l.map fun x => totL (f x)).sum := by
  induction l with
  | nil => simp [totL]
  | cons x l ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, totL_append, ih]

def packX (ds : List Nat) (w : Nat → Nat) (K : Nat → Nat → List (Nat × Nat × Nat)) (n1 n2 : Nat) : Nat :=
  (ds.map fun d => ((K d n1).map fun a => packL ((K d n2).map fun b =>
    (min (a.1 + b.2.1) 8 - 1, min (b.1 + a.2.1) 8 - 1, natOps.mul (natOps.mul (natOps.cst (w d)) a.2.2) b.2.2))).sum).sum

def totX (ds : List Nat) (w : Nat → Nat) (K : Nat → Nat → List (Nat × Nat × Nat)) (n1 n2 : Nat) : Nat :=
  (ds.map fun d => ((K d n1).map fun a => totL ((K d n2).map fun b =>
    (min (a.1 + b.2.1) 8 - 1, min (b.1 + a.2.1) 8 - 1, natOps.mul (natOps.mul (natOps.cst (w d)) a.2.2) b.2.2))).sum).sum

theorem packX_eq (ds : List Nat) (w : Nat → Nat) (K : Nat → Nat → List (Nat × Nat × Nat)) (n1 n2 : Nat) :
    packL (xtermsGen natOps ds w K n1 n2) = packX ds w K n1 n2 := by
  unfold xtermsGen packX xprod
  rw [packL_flatMap]
  congr 1; apply List.map_congr_left; intro d _
  rw [packL_flatMap]

theorem totX_eq (ds : List Nat) (w : Nat → Nat) (K : Nat → Nat → List (Nat × Nat × Nat)) (n1 n2 : Nat) :
    totL (xtermsGen natOps ds w K n1 n2) = totX ds w K n1 n2 := by
  unfold xtermsGen totX xprod
  rw [totL_flatMap]
  congr 1; apply List.map_congr_left; intro d _
  rw [totL_flatMap]

theorem xtermsGen_keys (ds : List Nat) (w : Nat → Nat) (K : Nat → Nat → List (Nat × Nat × Nat)) (n1 n2 : Nat) :
    ∀ e ∈ xtermsGen natOps ds w K n1 n2, e.1 < 8 ∧ e.2.1 < 8 := by
  intro e he
  simp only [xtermsGen, xprod, List.mem_flatMap, List.mem_map] at he
  obtain ⟨d, _, a, _, b, _, rfl⟩ := he
  dsimp only
  exact ⟨by omega, by omega⟩

theorem bXrowGenL_packed (ds : List Nat) (w : Nat → Nat) (K : Nat → Nat → List (Nat × Nat × Nat)) (n1 : Nat)
    (ht : (List.range' n1 (8 - n1)).all (fun n2 => decide (totX ds w K n1 n2 < WX)) = true) :
    bXrowGenL natOps ds w K n1 =
      (List.range' n1 (8 - n1)).map fun n2 => unpack (min (n1 + n2 - 1) 8) (packX ds w K n1 n2) := by
  unfold bXrowGenL
  refine List.map_congr_left fun n2 hn2 => ?_
  have h2 := List.all_eq_true.mp ht n2 hn2
  rw [decide_eq_true_eq, ← totX_eq] at h2
  unfold bXcellGenL
  rw [cell_unpack_lim _ (Nat.min_le_right _ _) _ (xtermsGen_keys ds w K n1 n2) h2, packX_eq]

theorem bXtsRowL_packed (K : Nat → Nat → List (Nat × Nat × Nat)) (n1 : Nat)
    (ht : (List.range' n1 (8 - n1)).all (fun n2 => decide (totX (List.range 3) (fun d => 2 ^ (4 - d)) K n1 n2 < WX)) = true) :
    bXtsRowL natOps K n1 =
      (List.range' n1 (8 - n1)).map fun n2 => unpack (min (n1 + n2 - 1) 8) (packX (List.range 3) (fun d => 2 ^ (4 - d)) K n1 n2) :=
  bXrowGenL_packed (List.range 3) (fun d => 2 ^ (4 - d)) K n1 ht

theorem bXtdRowL_packed (K : Nat → Nat → List (Nat × Nat × Nat)) (n1 : Nat)
    (ht : (List.range' n1 (8 - n1)).all (fun n2 => decide (totX (List.range 5) (fun d => wTd d * 2 ^ (4 - d)) K n1 n2 < WX)) = true) :
    bXtdRowL natOps K n1 =
      (List.range' n1 (8 - n1)).map fun n2 => unpack (min (n1 + n2 - 1) 8) (packX (List.range 5) (fun d => wTd d * 2 ^ (4 - d)) K n1 n2) :=
  bXrowGenL_packed (List.range 5) (fun d => wTd d * 2 ^ (4 - d)) K n1 ht

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.RhoB1.KFold
