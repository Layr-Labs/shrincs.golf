import ShrincsGolfCandidate.F139_2846.Machine.WotsSignIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.SignTreeIdeal

open ShrincsGolf OracleComp
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Spec
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.WotsSignIdeal

abbrev leafBlocks (l : Fin 4) : Nat := (htL l + 1) / 2 + 1 + htL l * (htW l - 1) + 6

abbrev leafCalls (l : Fin 4) : Nat := (htL l + 1) / 2 + 1 + htL l * (htW l - 1) + 1

theorem leaf_bounded (seed : Node) (l : Fin 4) (lf : Nat) (tree : BitVec 64) :
    AllQueriesBounded (leaf seed l lf tree) := by
  refine allQueriesBounded_bind (WotsSeedIdeal.seeds_bounded seed l lf tree) fun seeds => ?_
  refine allQueriesBounded_bind (VerifyHtIdeal.endpoints_bounded l lf tree _ _ seeds) fun ends => ?_
  exact allQueriesBounded_bind ⟨show (5 : Nat) < 6 from by decide, fun _ => trivial⟩ fun _ => trivial

theorem subtree_bounded (seed : Node) (l : Fin 4) (tree : BitVec 64) (k p : Nat) :
    AllQueriesBounded (subtree seed l tree k p) := by
  induction k generalizing p with
  | zero => exact leaf_bounded seed l p tree
  | succ k ih =>
    refine allQueriesBounded_bind (ih _) fun a => allQueriesBounded_bind (ih _) fun b => ?_
    exact allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩ fun _ => trivial

theorem subtree_cost (h : Hash) (seed : Node) (l : Fin 4) (tree : BitVec 64) (k p : Nat) :
    qBlocks h (subtree seed l tree k p) + 1 = 2 ^ k * (leafBlocks l + 1) ∧
      Spec.hashCalls h (subtree seed l tree k p) + 1 = 2 ^ k * (leafCalls l + 1) := by
  induction k generalizing p with
  | zero => simp [subtree, leaf_cost]
  | succ k ih =>
    simp only [subtree, qBlocks_bind, Base.hashCalls_bind, qBlocks_qQuery, Base.hashCalls_qQuery,
      show ∀ a b, (reqXmssNode l.val (k + 1) p tree a b).blocks = 1 from fun _ _ => rfl,
      qBlocks_pure, Base.hashCalls_pure, Nat.add_zero, pow_succ, Nat.mul_two, Nat.add_mul]
    have hl := ih (2 * p)
    have hr := ih (2 * p + 1)
    exact ⟨by omega, by omega⟩

theorem topHalves_bounded (seed : Node) : AllQueriesBounded (topHalves seed) :=
  allQueriesBounded_bind (subtree_bounded seed 3 0#64 7 0) fun _ =>
    allQueriesBounded_bind (subtree_bounded seed 3 0#64 7 1) fun _ =>
      allQueriesBounded_bind ⟨show (0 : Nat) < 6 from by decide, fun _ => trivial⟩ fun _ => trivial

/-- The two half trees account for every upfront query except the root merge. -/
theorem top_half_trees_cost (h : Hash) (seed : Node) :
    qBlocks h (subtree seed 3 0#64 7 0) + qBlocks h (subtree seed 3 0#64 7 1) = 357_886 ∧
      Spec.hashCalls h (subtree seed 3 0#64 7 0) +
        Spec.hashCalls h (subtree seed 3 0#64 7 1) = 356_606 := by
  obtain ⟨hl, hcl⟩ := subtree_cost h seed 3 0#64 7 0
  obtain ⟨hr, hcr⟩ := subtree_cost h seed 3 0#64 7 1
  change _ + 1 = 178_944 at hl hr
  change _ + 1 = 178_304 at hcl hcr
  exact ⟨by omega, by omega⟩

/-- Signing's cached top tree has the same query bill as the keygen tree. -/
theorem topHalves_cost (h : Hash) (seed : Node) :
    qBlocks h (topHalves seed) = KEYGEN_COMPS ∧
      Spec.hashCalls h (topHalves seed) = KEYGEN_CALLS := by
  have ha := subtree_cost h seed 3 0#64 7 0
  have hb := subtree_cost h seed 3 0#64 7 1
  change _ + 1 = 178944 ∧ _ + 1 = 178304 at ha hb
  simp only [topHalves, qBlocks_bind, Base.hashCalls_bind, qBlocks_qQuery, Base.hashCalls_qQuery,
    show ∀ a b, (reqXmssNode 3 8 0 0#64 a b).blocks = 1 from fun _ _ => rfl,
    qBlocks_pure, Base.hashCalls_pure, Nat.add_zero, KEYGEN_COMPS, KEYGEN_CALLS]
  exact ⟨by omega, by omega⟩

end ShrincsGolfCandidate.F139_2846.Machine.SignTreeIdeal
