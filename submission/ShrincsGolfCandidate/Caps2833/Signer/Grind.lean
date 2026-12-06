import ShrincsGolfCandidate.Caps2833.Signer.ForestCanonicalDomain
import ShrincsGolfCandidate.Caps2833.Logical.Digits
import ShrincsGolfCandidate.Caps2833.Signer.ActiveSites

set_option Elab.async false

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf OracleComp OracleSpec Logical
set_option autoImplicit false
set_option maxHeartbeats 1300000

def selectedNodes (s : Layer) (paths : List (List Nat)) (rank : Nat) :=
  List.ofFn (fun c : Fin s.len =>
    ((paths[c.val]?).bind (fun row => row[digits s rank c.val]?)).getD 0)

def attempt (s : Layer) (paths : List (List Nat)) (a : Nat) (outer : List Nat) (c : Nat)
    (raw : Dig) : Option Opening := do
  let (carry,rank) ← readRank s (project 112 raw)
  if carry ≠ a%s.divisor then return ← none
  return ⟨c,a/s.divisor,selectedNodes s paths rank,outer⟩

def grindProgram (p : Position) (l : Fin 4) (child : Dig) (a : Nat) (outer : List Nat)
    (paths : List (List Nat)) : Nat → Nat → OracleComp HashSpec (Option Opening)
  | 0, _ => pure none
  | fuel+1, c => do
    let raw ← ask (digestQuery l (leafId p l) (treeId p l) c child)
    match attempt (params (route p) l) paths a outer c raw with
    | some v => pure (some v)
    | none => grindProgram p l child a outer paths fuel (c+1)

theorem eval_grind (h : Hash) (p : Position) (l : Fin 4) (child : Dig) (a : Nat)
    (outer : List Nat) (paths : List (List Nat)) (fuel c : Nat) :
    evalWithAnswerFn h (grindProgram p l child a outer paths fuel c) =
      firstSome (fun k => attempt (params (route p) l) paths a outer k
        (h (digestQuery l (leafId p l) (treeId p l) k child))) fuel c := by
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih =>
    simp only [grindProgram,evalWithAnswerFn_bind,eval_ask,firstSome]
    cases eq : attempt (params (route p) l) paths a outer c (h (digestQuery l (leafId p l) (treeId p l) c child)) <;> simp [eq,ih]

def layerProgram (sk : SecretKey) (p : Position) (l : Fin 4) (child : Dig) :
    OracleComp HashSpec (Dig × Option Opening) := do
  let t ← treeProgram sk (route p) l (treeId p l) (some (leafId p l))
  match t.auth with
  | [] => pure (t.root,none)
  | a::outer =>
    let o ← grindProgram p l child a outer t.paths ((params (route p) l).block*183) 0
    pure (t.root,o)

def htProgram (sk : SecretKey) (p : Position) (forest : Dig) : OracleComp HashSpec (Option HT) := do
  let (ra,oa) ← layerProgram sk p 0 forest
  let some a := capOpening p 0 0 oa | return none
  let x:=coarse p 0 a
  let (rb,ob) ← layerProgram sk p 1 ra
  let some b := capOpening p 1 x ob | return none
  let y:=x+coarse p 1 b
  let (rc,oc) ← layerProgram sk p 2 rb
  let some c := capOpening p 2 y oc | return none
  let z:=y+coarse p 2 c
  let (_,od) ← layerProgram sk p 3 rc
  let some d := capOpening p 3 z od | return none
  return some ⟨a,b,c,d⟩

#print axioms eval_grind
end ShrincsGolfCandidate.Caps2833.Signer
end
end

section

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer
open ShrincsGolf OracleComp OracleSpec Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def signedTree (h : Hash) (sk : SecretKey) (p : Position) (l : Fin 4) :=
  evalWithAnswerFn h (treeProgram sk (route p) l (treeId p l) (some (leafId p l)))

theorem selected_nodes (h : Hash) (sk : SecretKey) (p : Position) (l : Fin 4) (rank : Nat) :
    selectedNodes (params (route p) l) (signedTree h sk p l).paths rank =
      endpoints h (start h sk) (route p) l (treeId p l) (leafId p l) (digits (params (route p) l) rank) := by
  unfold selectedNodes endpoints
  apply congrArg List.ofFn
  funext c
  rw [show (((signedTree h sk p l).paths[c.val]?).bind (fun a=>a[digits (params (route p) l) rank c]?)) = _ from
        captured_eval h sk p l c _ (digits_le _ _ _ c)]
  rfl

theorem attempt_eq (h : Hash) (sk : SecretKey) (p : Position) (l : Fin 4) (child : Dig) (a c : Nat)
    (outer : List Nat) :
    attempt (params (route p) l) (signedTree h sk p l).paths a outer c
      (h (digestQuery l (leafId p l) (treeId p l) c child)) =
      atCounter h (start h sk) p l child a outer c := by
  unfold attempt atCounter answerAt
  cases readRank (params (route p) l) (project 112 (h (digestQuery l (leafId p l) (treeId p l) c child))) with
  | none => rfl
  | some z =>
    rcases z with ⟨carry,rank⟩
    change (if carry ≠ a % (params (route p) l).divisor then none else some ⟨c,_,selectedNodes _ _ rank,outer⟩ : Option Opening) =
      (if carry ≠ a % (params (route p) l).divisor then none else some ⟨c,_,_,outer⟩)
    rw [selected_nodes]

theorem layer_eval (h : Hash) (sk : SecretKey) (p : Position) (l : Fin 4) (child : Dig) :
    evalWithAnswerFn h (layerProgram sk p l child) =
      (rootAt h (start h sk) p l,signOpening h (start h sk) p l child) := by
  simp only [layerProgram,evalWithAnswerFn_bind]
  change evalWithAnswerFn h (match (signedTree h sk p l).auth with
    | [] => pure ((signedTree h sk p l).root,none)
    | a::outer => do
      let o ← grindProgram p l child a outer (signedTree h sk p l).paths ((params (route p) l).block*183) 0
      pure ((signedTree h sk p l).root,o)) = _
  have hr : (signedTree h sk p l).root=rootAt h (start h sk) p l := root_eval .. 
  have ha : (signedTree h sk p l).auth=authWith h (start h sk) p l := auth_eval ..
  rw [hr,ha]
  unfold signOpening
  cases he : authWith h (start h sk) p l with
  | nil => rfl
  | cons a outer =>
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,eval_grind,attempt_eq]

theorem ht_eval (h : Hash) (sk : SecretKey) (p : Position) (forest : Dig) :
    evalWithAnswerFn h (htProgram sk p forest) = htSign h sk p forest := by
  let s:=start h sk
  cases a : capOpening p 0 0 (signOpening h s p 0 forest) with
  | none => simp [htProgram,htSign,htSignWith,evalWithAnswerFn_bind,layer_eval,show start h sk=s from rfl,a]
  | some x =>
    cases b : capOpening p 1 (coarse p 0 x) (signOpening h s p 1 (rootAt h s p 0)) with
    | none => simp [htProgram,htSign,htSignWith,evalWithAnswerFn_bind,layer_eval,show start h sk=s from rfl,a,b]
    | some y =>
      cases c : capOpening p 2 (coarse p 0 x+coarse p 1 y) (signOpening h s p 2 (rootAt h s p 1)) with
      | none => simp [htProgram,htSign,htSignWith,evalWithAnswerFn_bind,layer_eval,show start h sk=s from rfl,a,b,c]
      | some z =>
        cases d : capOpening p 3 (coarse p 0 x+coarse p 1 y+coarse p 2 z) (signOpening h s p 3 (rootAt h s p 2)) <;>
          simp [htProgram,htSign,htSignWith,evalWithAnswerFn_bind,layer_eval,show start h sk=s from rfl,a,b,c,d]

#print axioms layer_eval
#print axioms ht_eval
end ShrincsGolfCandidate.Caps2833.Signer
end
end
