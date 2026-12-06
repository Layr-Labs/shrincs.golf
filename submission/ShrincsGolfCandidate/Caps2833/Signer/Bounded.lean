import ShrincsGolfCandidate.Caps2833.Signer.GrindCharge
import ShrincsGolfCandidate.F5_2871.Spec

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Signer.Bounds
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.F5_2871.Spec
set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem ask_ok (q : Query) (valid : q.1<6) : AllQueriesBounded (ask q) :=
  ⟨valid,fun _=>trivial⟩
private theorem fold_ok {α β : Type} (ls : List α) (f : β→α→OracleComp HashSpec β)
    (ok : ∀ a i,AllQueriesBounded (f a i)) (start : β) : AllQueriesBounded (ls.foldlM f start) := by
  induction ls generalizing start with
  | nil=>trivial
  | cons a xs ih=>rw [List.foldlM_cons];exact allQueriesBounded_bind (ok _ _) ih
private theorem batch_ok {α : Type} (f : Nat→OracleComp HashSpec α) (ok : ∀i,AllQueriesBounded (f i))
    (n i : Nat) : AllQueriesBounded (batch f n i) := by
  induction n generalizing i with
  | zero=>trivial
  | succ n ih=>rw [batch];exact allQueriesBounded_bind (ok i) (fun _=>allQueriesBounded_bind (ih _) (fun _=>trivial))

private theorem chain (l tree lf c n j x : Nat) : AllQueriesBounded (chainProgram l tree lf c n j x) := by
  induction n generalizing j x with
  | zero=>trivial
  | succ n ih=>
    rw [chainProgram]
    apply allQueriesBounded_bind (ask_ok (Logical.chainQuery _ _ _ _ _ _) (by decide : 0<6))
    intro ans
    exact allQueriesBounded_bind (ih _ _) (fun _=>trivial)
private theorem leaf (s : Logical.StartFn) (r : Bool) (l tree lf : Nat) : AllQueriesBounded (leafProgram s r l tree lf) := by
  unfold leafProgram
  exact allQueriesBounded_bind (batch_ok _ (fun _=>chain ..) _ _) (fun cs=>allQueriesBounded_bind (ask_ok _ (by decide : 5<6)) (fun _=>trivial))
private theorem rows (r : Bool) (l tree : Nat) (v : List LeafResult) (n : Nat) : AllQueriesBounded (rowsProgram r l tree v n) := by
  induction n with
  | zero=>trivial
  | succ n ih=>rw [rowsProgram];exact allQueriesBounded_bind ih (fun _=>allQueriesBounded_bind (batch_ok _ (fun _=>ask_ok _ (by decide : 0<6)) _ _) (fun _=>trivial))
theorem tree (sk : SecretKey) (r : Bool) (l site : Nat) (sel : Option Nat) : AllQueriesBounded (treeProgram sk r l site sel) := by
  unfold treeProgram
  apply allQueriesBounded_bind (batch_ok _ (fun _=>ask_ok _ (by decide : 0<6)) _ _)
  intro tape;apply allQueriesBounded_bind (batch_ok _ (fun _=>leaf ..) _ _)
  intro leaves;apply allQueriesBounded_bind (rows ..)
  intro _;cases sel <;> trivial
private theorem grind (p : Logical.Position) (l : Fin 4) (child : Logical.Dig) (a : Nat) (outer : List Nat)
    (paths : List (List Nat)) (n c : Nat) : AllQueriesBounded (grindProgram p l child a outer paths n c) := by
  induction n generalizing c with
  | zero=>trivial
  | succ n ih=>rw [grindProgram];apply allQueriesBounded_bind (ask_ok _ (by decide : 0<6));intro v;split <;> first | trivial | apply ih
private theorem layer (sk : SecretKey) (p : Logical.Position) (l : Fin 4) (d : Logical.Dig) : AllQueriesBounded (layerProgram sk p l d) := by
  unfold layerProgram;apply allQueriesBounded_bind (tree ..);intro t;split
  · trivial
  · exact allQueriesBounded_bind (grind ..) (fun _=>trivial)
theorem ht (sk : SecretKey) (p : Logical.Position) (d : Logical.Dig) : AllQueriesBounded (htProgram sk p d) := by
  unfold htProgram
  apply allQueriesBounded_bind (layer ..)
  rintro ⟨ra,oa⟩
  dsimp only
  cases ha : Logical.capOpening p 0 0 oa with
  | none=>trivial
  | some a=>
    apply allQueriesBounded_bind (layer ..)
    rintro ⟨rb,ob⟩
    dsimp only
    cases hb : Logical.capOpening p 1 (Logical.coarse p 0 a) ob with
    | none=>trivial
    | some b=>
      apply allQueriesBounded_bind (layer ..)
      rintro ⟨rc,oc⟩
      dsimp only
      cases hc : Logical.capOpening p 2 (Logical.coarse p 0 a+Logical.coarse p 1 b) oc with
      | none=>trivial
      | some c=>
        apply allQueriesBounded_bind (layer ..)
        rintro ⟨rd,od⟩
        dsimp only
        cases e : Logical.capOpening p 3 (Logical.coarse p 0 a+Logical.coarse p 1 b+Logical.coarse p 2 c) od <;> trivial


#print axioms ht
end ShrincsGolfCandidate.Caps2833.Signer.Bounds
