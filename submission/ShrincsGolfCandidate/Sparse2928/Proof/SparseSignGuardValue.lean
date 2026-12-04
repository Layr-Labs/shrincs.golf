import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardClimb
namespace ShrincsGolfCandidate.Sparse2928.SignGuardClimb
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests

/-- For a fixed oracle, the physical counter captures exactly the requested intermediate
label, including both endpoints. An unselected leaf leaves its signature slot alone. -/
theorem iterate_value (h:Hash) (atCall l i j mark:Nat) (addr:Word) (step:Nat) (x:Node129) (n:Nat) :
    iterate (fun _=>h) atCall l i j mark addr step x n =
    (Frames.walk h 3 l i j addr step x n,
     if step<mark ∧ mark≤step+n+1 then some (Frames.walk h 3 l i j addr step x (mark-(step+1))) else none) := by
  induction n generalizing atCall step x with
  | zero =>
    simp only [iterate,Frames.walk,selection,Nat.add_zero]
    by_cases eq:mark=step+1
    · subst mark;simp; rfl
    · have no:¬(step<mark ∧ mark≤step+1):=by omega
      simp [eq,no]
  | succ n ih =>
    let y:=loNode129 (h (Frames.stepRequest 3 l i j step addr x))
    simp only [iterate,ih]
    apply Prod.ext
    · rfl
    · change (if step+1<mark ∧ mark≤step+1+n+1 then some (Frames.walk h 3 l i j addr (step+1) y (mark-(step+1+1))) else none).orElse (fun _=>selection mark step x)=_
      by_cases now:mark=step+1
      · subst mark;simp [selection]; rfl
      · by_cases later:step+1<mark ∧ mark≤step+1+n+1
        · have here:step<mark ∧ mark≤step+(n+1)+1:=by omega
          simp only [if_pos later,Option.orElse_some,if_pos here]
          rw [show mark-(step+1)=(mark-(step+1+1))+1 by omega];rfl
        · have no:¬(step<mark ∧ mark≤step+(n+1)+1):=by omega
          simp [later,now,no,selection]

end ShrincsGolfCandidate.Sparse2928.SignGuardClimb
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardClimb.iterate_value
