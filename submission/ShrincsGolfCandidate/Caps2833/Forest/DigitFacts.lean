import ShrincsGolfCandidate.Caps2833.Forest.Rows
import ShrincsGolfCandidate.Caps2833.Forest.Digit0R5B7
import ShrincsGolfCandidate.Caps2833.Forest.Digit0R11B5
import ShrincsGolfCandidate.Caps2833.Forest.Digit1R10
import ShrincsGolfCandidate.Caps2833.Forest.Digit1R5B1
import Std

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest

theorem digits_checked (r : Bool) (j : Fin 12) : cellsCheck r j.val = true := by
  cases r
  · exact Fin.cases checked0R0 (Fin.cases checked0R1 (Fin.cases checked0R2 (Fin.cases checked0R3 (Fin.cases checked0R4 (Fin.cases checked0R5 (Fin.cases checked0R6 (Fin.cases checked0R7 (Fin.cases checked0R8 (Fin.cases checked0R9 (Fin.cases checked0R10 (Fin.cases checked0R11 (fun z => Fin.elim0 z)))))))))))) j
  · exact Fin.cases checked1R0 (Fin.cases checked1R1 (Fin.cases checked1R2 (Fin.cases checked1R3 (Fin.cases checked1R4 (Fin.cases checked1R5 (Fin.cases checked1R6 (Fin.cases checked1R7 (Fin.cases checked1R8 (Fin.cases checked1R9 (Fin.cases checked1R10 (Fin.cases checked1R11 (fun z => Fin.elim0 z)))))))))))) j

#print axioms digits_checked
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option autoImplicit false

def tabulateTree {α β : Type} (f : Nat → α × β) (last : β) (n : Nat) : Array α × β :=
  (List.range n).foldlM (m:=Id) (fun s i => pure (s.1.push (f i).1,(f i).2)) (#[],last)

theorem tabulateTree_step {α β : Type} (f : Nat → α × β) (last : β) (n : Nat) :
    tabulateTree f last (n+1)=((tabulateTree f last n).1.push (f n).1,(f n).2) := by
  unfold tabulateTree
  rw [List.range_succ,List.foldlM_append]
  rfl

theorem tabulateTree_size {α β : Type} (f : Nat → α × β) (last : β) (n : Nat) :
    (tabulateTree f last n).1.size=n := by
  induction n with
  | zero=>rfl
  | succ n ih =>rw [tabulateTree_step,Array.size_push,ih]

theorem tabulateTree_read {α β : Type} (f : Nat → α × β) (last : β) (n i : Nat) (hi : i<n) :
    (tabulateTree f last n).1[i]?=some (f i).1 := by
  induction n with
  | zero=>omega
  | succ n ih =>
    rw [tabulateTree_step,Array.getElem?_push]
    by_cases h : i<n
    · simp only [tabulateTree_size,if_neg (Nat.ne_of_lt h),ih h]
    · have eq : i=n := by omega
      simp [tabulateTree_size,eq]

theorem tabulateTree_last {α β : Type} (f : Nat → α × β) (last : β) (n : Nat) :
    (tabulateTree f last (n+1)).2=(f n).2 := by rw [tabulateTree_step]

theorem sibling_parity (a : Nat) :
    (a ^^^ 1) = if a%2=0 then a+1 else a-1 := by
  have div : (a ^^^ 1) / 2 = a/2 := by rw [Nat.xor_div_two];simp
  have one : (a ^^^ 1) % 2 = 1 ↔ a%2≠1 := by rw [Nat.xor_mod_two_eq_one];simp
  split <;> omega
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option autoImplicit false

def slotCount (i : Nat) (saved : List (Nat×Nat)) : Nat :=
  (saved.filter (fun p=>decide (p.1=i))).length

@[simp] theorem slotCount_nil (i : Nat) : slotCount i []=0 := rfl
@[simp] theorem slotCount_append (i : Nat) (a b : List (Nat×Nat)) :
    slotCount i (a++b)=slotCount i a + slotCount i b := by simp [slotCount,List.filter_append]
@[simp] theorem slotCount_one (i slot opened : Nat) :
    slotCount i [(slot,opened)]=(if slot=i then 1 else 0) := by
  by_cases eq : slot=i <;> simp [slotCount,eq]

theorem both_children (parent digit value : Nat) :
    (if 2*parent=digit then value else 0)+(if 2*parent+1=digit then value else 0)=
    (if parent=digit/2 then value else 0) := by
  split <;> split <;> split <;> omega

theorem sibling_div (digit : Nat) : (digit^^^1)/2=digit/2 := by rw [Nat.xor_div_two];simp

def activeSlots (off dep : Nat) (g : Bool) (n i : Nat) : Nat :=
  if (g=true ∧ i=off) ∨ (off+g.toNat+(dep-n)≤ i ∧ i<off+g.toNat+dep) then 1 else 0

theorem activeSlots_zero (off dep : Nat) (g : Bool) (i : Nat) :
    activeSlots off dep g 0 i=(if g=true ∧ off=i then 1 else 0) := by
  have bad : ¬(off+g.toNat+dep≤ i ∧ i<off+g.toNat+dep) := by omega
  have ge : (i=off) ↔ off=i := eq_comm
  simp only [activeSlots,Nat.sub_zero,bad,or_false,ge]

theorem activeSlots_succ (off dep : Nat) (g : Bool) (n i : Nat) (hn : n<dep) :
    activeSlots off dep g (n+1) i=activeSlots off dep g n i+
       (if off+g.toNat+(dep-(n+1))=i then 1 else 0) := by
  cases g <;> simp only [activeSlots,Bool.false_eq_true,Bool.toNat_false,Bool.toNat_true,
    false_and,true_and,false_or,Nat.add_zero] <;> split <;> split <;> split <;> omega

theorem activeSlots_full (off dep : Nat) (g : Bool) (i : Nat) :
    activeSlots off dep g dep i=(if off≤ i ∧ i<off+g.toNat+dep then 1 else 0) := by
  cases g <;> simp only [activeSlots,Bool.false_eq_true,Bool.toNat_false,Bool.toNat_true,
    false_and,true_and,false_or,Nat.add_zero,Nat.sub_self] <;> split <;> split <;> omega

theorem slotCount_read (all : List (Nat×Nat)) (slot x : Nat) (present : (slot,x)∈all) (unique : slotCount slot all≤1) :
    ((all.find? (fun p=>decide (p.1=slot))).map Prod.snd).getD 0=x := by
  induction all with
  | nil=>simp at present
  | cons p tail ih =>
    by_cases eq : p.1=slot
    · simp [eq]
      rcases List.mem_cons.mp present with a|b
      · simpa only [←a]
      · have member : (slot,x)∈tail.filter (fun v=>decide (v.1=slot)) :=
          List.mem_filter.mpr ⟨b,by simp⟩
        have positive:=List.length_pos_of_mem member
        have cut : slotCount slot (p::tail)=1+slotCount slot tail := by simp [slotCount,eq,Nat.add_comm]
        rw [cut] at unique
        change 0<slotCount slot tail at positive
        omega
    · have hp : (slot,x)∈tail := by
        rcases List.mem_cons.mp present with a|b
        · exact False.elim (eq (by rw [←a]))
        · exact b
      have uni : slotCount slot tail≤1 := by simpa [slotCount,eq] using unique
      simpa [eq] using ih hp uni
end ShrincsGolfCandidate.Caps2833.Forest
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest
set_option autoImplicit false

def collectTrees (trees : Nat→Nat×List (Nat×Nat)) (z : List (Nat×Nat)) (n : Nat) :
    Array Nat × List (Nat×Nat) :=
  (List.range n).foldlM (m:=Id) (fun v i =>
    pure (v.1.push (trees i).1,(trees i).2++v.2)) (#[],z)

theorem collect_zero (f : Nat→Nat×List (Nat×Nat)) (z : List (Nat×Nat)) :
    collectTrees f z 0=(#[],z) := rfl

theorem collect_step (f : Nat→Nat×List (Nat×Nat)) (z : List (Nat×Nat)) (n : Nat) :
    collectTrees f z (n+1)=((collectTrees f z n).1.push (f n).1,(f n).2++(collectTrees f z n).2) := by
  unfold collectTrees;rw [List.range_succ,List.foldlM_append];rfl

theorem collect_size (f : Nat→Nat×List (Nat×Nat)) (z : List (Nat×Nat)) (n : Nat) :
    (collectTrees f z n).1.size=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [collect_step,Array.size_push,ih]

theorem collect_read (f : Nat→Nat×List (Nat×Nat)) (z : List (Nat×Nat)) (n i : Nat) (hi : i<n) :
    (collectTrees f z n).1[i]?=some (f i).1 := by
  induction n with
  | zero=>omega
  | succ n ih =>
    rw [collect_step,Array.getElem?_push,collect_size]
    by_cases h : i<n
    · simp only [if_neg (Nat.ne_of_lt h),ih h]
    · have eq : i=n := by omega
      simp [eq]

theorem collect_mem (f : Nat→Nat×List (Nat×Nat)) (z : List (Nat×Nat)) (n : Nat) (p : Nat×Nat) :
    p∈(collectTrees f z n).2 ↔ p∈z ∨ ∃ i<n,p∈(f i).2 := by
  induction n with
  | zero=>simp [collect_zero]
  | succ n ih=>
    rw [collect_step,List.mem_append,ih]
    constructor
    · rintro (last|old|⟨j,hj,hp⟩)
      · exact Or.inr ⟨n,by omega,last⟩
      · exact Or.inl old
      · exact Or.inr ⟨j,by omega,hp⟩
    · rintro (old|⟨j,hj,hp⟩)
      · exact Or.inr (Or.inl old)
      · by_cases eq : j=n
        · exact Or.inl (eq ▸ hp)
        · exact Or.inr (Or.inr ⟨j,by omega,hp⟩)

theorem collect_count (f : Nat→Nat×List (Nat×Nat)) (z : List (Nat×Nat)) (n slot own fee : Nat)
    (hf : ∀ i, slotCount slot (f i).2=(if i=own then fee else 0)) :
    slotCount slot (collectTrees f z n).2=slotCount slot z + (if own<n then fee else 0) := by
  induction n with
  | zero=>simp [collect_zero]
  | succ n ih=>
    rw [collect_step,slotCount_append,hf,ih]
    split <;> split <;> split <;> omega
end ShrincsGolfCandidate.Caps2833.Forest
end
