import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignFixedCost
namespace ShrincsGolfCandidate.Sparse2928.SignCost
open ShrincsGolf OracleComp V3.Requests PublicVerify PublicSign QueryCost KeygenCost

/-- Every failing search exhausts its fuel. Every returned counter accounts for all
preceding rejected queries and the one query accepted at that counter. -/
theorem search_exact {α : Type} (b : Bool) (q : Nat→Query) (read : BitVec 256→Option α)
    (one : ∀ n,weight b (q n)=1) (fuel start : Nat) :
    All (weight b) (search q read fuel start) (fun out cost =>
      match out with
      | none => cost=fuel
      | some (ctr,_) => start≤ctr ∧ ctr<start+fuel ∧ cost=ctr-start+1) := by
  induction fuel generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [search,bind_iff]
    apply mono _ _ (packet (q start) 1 (one start))
    intro answer k hk;subst k
    cases g : read answer with
    | some z =>
      change start≤start ∧ start<start+(n+1) ∧ 1+0=start-start+1
      omega
    | none =>
      apply mono _ _ (ih (start+1))
      intro value count bool
      cases value with
      | none =>
        change count=n at bool
        change 1+count=n+1
        omega
      | some p =>
        rcases p with ⟨ctr,x⟩
        change start+1≤ctr ∧ ctr<start+1+n ∧ count=ctr-(start+1)+1 at bool
        change start≤ctr ∧ ctr<start+(n+1) ∧ 1+count=ctr-start+1
        omega

end ShrincsGolfCandidate.Sparse2928.SignCost
#print axioms ShrincsGolfCandidate.Sparse2928.SignCost.search_exact
