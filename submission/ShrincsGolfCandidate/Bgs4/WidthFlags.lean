import ShrincsGolfCandidate.Bgs4.WidthBits
import ShrincsGolfCandidate.Bgs4.WidthCounts
import ShrincsGolfCandidate.Bgs4.WidthBook
import Mathlib.Algebra.BigOperators.Fin
namespace ShrincsGolfCandidate.Bgs4.WidthFlags
open ShrincsGolf Codebook Security.Circuit
open WidthBits
open scoped BigOperators
local instance : NeZero D_LAYERS := ⟨by decide⟩

instance (d e : Nat) : Decidable (WidthEdges.savedShort d e) := by
  unfold WidthEdges.savedShort; split <;> infer_instance

def owner (cw : BgsDigits) : List Bool := List.ofFn fun i : Fin 7 =>
  decide (WidthEdges.savedShort i.val (cw i).val)

def auth (n : Nat) : List Bool := (List.range n).map fun h => h%2==0

def ownerAt (gd : GoodDigest) (i : Fin BGS_R) : List Bool :=
  owner (bgsUnrank (gd.ranks ⟨BGS_R-1-i.val,by have := i.isLt; unfold BGS_R at *; omega⟩))

def forest (gd : GoodDigest) : List Bool := ((List.finRange BGS_R).flatMap (ownerAt gd)) ++ auth BGS_U

def chains (l : Nat) (v : WotsDigits) : List Bool := List.ofFn fun i : Fin (htL l) =>
  decide (WidthBook.narrowCut (htW l) (wotsNat v i.val) = 1)

def ht (l : Nat) (v : WotsDigits) : List Bool := chains l v ++ auth (htHeight l)

def mask (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits) : List Bool :=
  forest gd ++ (List.finRange D_LAYERS).flatMap (fun l => ht l.val (cws l))

theorem lanes_append (xs ys : List Bool) : lanes (xs++ys) = lanes xs + lanes ys := by
  induction xs with
  | nil => simp [lanes]
  | cons x xs ih => cases x <;> simp [lanes,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem lanes_lt {xs : List Bool} (h : true ∈ xs) : lanes xs < xs.length := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases x
    · have hm : true ∈ xs := by simpa using h
      have := ih hm
      simp only [lanes,List.length_cons]; omega
    · simp only [lanes,List.length_cons]; exact Nat.lt_succ_of_le (lanes_le_length _)

theorem owner_lanes (cw : BgsDigits) (hv : bgsValid cw) : lanes (owner cw) ≤ 6 := by
  obtain ⟨k,hk⟩ := WidthEdges.bgs_one cw hv
  have h : true ∈ owner cw := List.mem_ofFn.mpr ⟨k,by simpa using hk⟩
  have z := lanes_lt h
  have hw : (owner cw).length = 7 := List.length_ofFn
  rw [hw] at z; omega

private theorem bounded_flat {α : Type} (f : α → List Bool) (cap : Nat)
    (h : ∀ a,lanes (f a)≤cap) (xs : List α) : lanes (xs.flatMap f) ≤ xs.length*cap := by
  induction xs with
  | nil => simp [lanes]
  | cons x xs ih =>
    rw [List.flatMap_cons,lanes_append,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (h x) ih).trans_eq (Nat.add_comm ..)

private theorem bounded_length {α β : Type} (f : α → List β) (n : Nat)
    (h : ∀ a,(f a).length=n) (xs : List α) : (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp [lanes]
  | cons x xs ih => simp [ih,h,Nat.succ_mul,Nat.add_comm]

theorem forest_len (gd : GoodDigest) : (forest gd).length = 62 := by
  unfold forest
  rw [List.length_append,bounded_length (ownerAt gd) 7 (by intro a; simp [ownerAt,owner])]
  decide

theorem forest_lanes (gd : GoodDigest) : lanes (forest gd) ≤ 51 := by
  rw [forest,lanes_append]
  have h := bounded_flat (ownerAt gd) 6 (fun i => owner_lanes _ (bgsUnrank_valid _)) (List.finRange BGS_R)
  change _ ≤ 48 at h
  change _ + 3 ≤ 51
  omega

private theorem lanes_sum (xs : List Bool) : lanes xs + (xs.map (fun b => if b then 1 else 0)).sum = xs.length := by
  induction xs with
  | nil => simp [lanes]
  | cons x xs ih => cases x <;> simp only [lanes,List.map_cons,List.sum_cons,List.length_cons,
      Bool.false_eq_true,Bool.true_eq,if_false,if_true,Nat.zero_add] <;> omega

theorem chains_lanes (l : Nat) (v : WotsDigits) :
    lanes (chains l v) + WidthBook.narrowCount l v = htL l := by
  have he : ∀ i : Fin (htL l), (if decide (WidthBook.narrowCut (htW l) (wotsNat v i.val)=1)
      then 1 else 0) = WidthBook.narrowCut (htW l) (wotsNat v i.val) := by
    intro i; unfold WidthBook.narrowCut; split <;> decide
  simpa only [chains,List.map_ofFn,Function.comp_def,List.sum_ofFn,he,WidthBook.narrowCount,
    List.length_ofFn] using lanes_sum (chains l v)

theorem ht_len (l : Nat) (v : WotsDigits) : (ht l v).length = htL l+htHeight l := by simp [ht,chains,auth]

theorem mask_len (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits) : (mask gd cws).length = 184 := by
  change (forest gd ++ ((ht 0 (cws 0) ++ (ht 1 (cws 1) ++ (ht 2 (cws 2) ++ (ht 3 (cws 3) ++ [])))))).length = 184
  simp only [List.length_append,forest_len,ht_len,List.length_nil]
  decide

theorem mask_lanes (gd : GoodDigest) (cws : Fin D_LAYERS → WotsDigits)
    (hw : ∀ i, WidthBook.valid i.val (cws i)) : lanes (mask gd cws) ≤ 119 := by
  have h0 := (hw 0).2; have h1 := (hw 1).2; have h2 := (hw 2).2; have h3 := (hw 3).2
  change 9 ≤ WidthBook.narrowCount 0 (cws 0) at h0
  change 9 ≤ WidthBook.narrowCount 1 (cws 1) at h1
  change 9 ≤ WidthBook.narrowCount 2 (cws 2) at h2
  change 8 ≤ WidthBook.narrowCount 3 (cws 3) at h3
  have e0 := chains_lanes 0 (cws 0); have e1 := chains_lanes 1 (cws 1)
  have e2 := chains_lanes 2 (cws 2); have e3 := chains_lanes 3 (cws 3)
  change _ + _ = 23 at e0 e1; change _ + _ = 20 at e2; change _ + _ = 19 at e3
  have f := forest_lanes gd
  change lanes (forest gd ++ ((ht 0 (cws 0) ++ (ht 1 (cws 1) ++ (ht 2 (cws 2) ++ (ht 3 (cws 3) ++ [])))))) ≤ 119
  simp only [lanes_append,ht,lanes]
  change _ + ((_ + 5) + ((_ + 5) + ((_ + 4) + ((_ + 4) + 0)))) ≤ 119
  omega

end ShrincsGolfCandidate.Bgs4.WidthFlags
