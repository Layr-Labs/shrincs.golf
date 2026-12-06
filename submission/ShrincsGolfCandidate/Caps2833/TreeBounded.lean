import ShrincsGolfCandidate.Caps2833.Signer.ForestCanonicalDomain
import ShrincsGolfCandidate.F5_2871.Spec

set_option Elab.async false
noncomputable section
namespace ShrincsGolfCandidate.Caps2833.TreeBounded
open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Spec
open Logical Signer
set_option autoImplicit false
set_option maxHeartbeats 260000

theorem batch_ok {α : Type} (f : Nat→OracleComp HashSpec α) (hf : ∀ i,AllQueriesBounded (f i)) (n i : Nat) :
    AllQueriesBounded (batch f n i) := by
  induction n generalizing i with
  | zero=>exact allQueriesBounded_pure _
  | succ n ih=>exact allQueriesBounded_bind (hf i) (fun a=>allQueriesBounded_bind (ih _) (fun _=>allQueriesBounded_pure _))

theorem chain (l tree lf c n j x : Nat) : AllQueriesBounded (chainProgram l tree lf c n j x) := by
  induction n generalizing j x with
  | zero=>exact allQueriesBounded_pure _
  | succ n ih=>
    exact allQueriesBounded_bind (show AllQueriesBounded (ask (chainQuery l lf tree c j x)) from ⟨by first | exact Nat.zero_lt_succ _ | exact Nat.lt_succ_self 5 | decide,fun _=>trivial⟩)
      fun _=>allQueriesBounded_bind (ih _ _) (fun _=>allQueriesBounded_pure _)

theorem leaf (seeds : StartFn) (r : Bool) (l tree lf : Nat) : AllQueriesBounded (leafProgram seeds r l tree lf) := by
  unfold leafProgram
  exact allQueriesBounded_bind (batch_ok _ (fun _=>chain ..) _ _) fun cs=>
    allQueriesBounded_bind (show AllQueriesBounded (ask (leafQuery l lf tree (cs.map ChainResult.last))) from ⟨by first | exact Nat.zero_lt_succ _ | exact Nat.lt_succ_self 5 | decide,fun _=>trivial⟩)
      (fun _=>allQueriesBounded_pure _)

theorem rows (r : Bool) (l tree : Nat) (leaves : List LeafResult) (n : Nat) :
    AllQueriesBounded (rowsProgram r l tree leaves n) := by
  induction n with
  | zero=>exact allQueriesBounded_pure _
  | succ n ih=>
    unfold rowsProgram
    apply allQueriesBounded_bind ih
    intro prev;apply allQueriesBounded_bind _ (fun _=>allQueriesBounded_pure _)
    apply batch_ok; intro i
    exact ⟨by first | exact Nat.zero_lt_succ _ | exact Nat.lt_succ_self 5 | decide,fun _=>trivial⟩

theorem tree (sk : SecretKey) (r : Bool) (l treeIdx : Nat) (selected : Option Nat) :
    AllQueriesBounded (treeProgram sk r l treeIdx selected) := by
  unfold treeProgram
  have private_ok (i : Nat) : AllQueriesBounded (ask (privateQuery sk 45 l treeIdx i)) := ⟨Nat.zero_lt_succ 5,fun _=>trivial⟩
  apply allQueriesBounded_bind (batch_ok _ private_ok _ _)
  intro tape;apply allQueriesBounded_bind (batch_ok _ (fun _=>leaf ..) _ _)
  intro leaves;apply allQueriesBounded_bind (rows ..)
  intro result;cases selected <;> exact allQueriesBounded_pure _
#print axioms tree
end ShrincsGolfCandidate.Caps2833.TreeBounded
