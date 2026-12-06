import ShrincsGolfCandidate.Caps2833.Security.LabelTree
import ShrincsGolfCandidate.Caps2833.Signer.Grind
import ShrincsGolfCandidate.Caps2833.Security.LabelTreeRead

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.Labelled
open ShrincsGolf OracleComp OracleSpec Signer Logical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def layer (seeds : StartFn) (p : Position) (l : Fin 4) (child : Dig) :
    OracleComp HashSpec (Dig × Option Opening) := do
  let t ← Labelled.tree seeds (route p) l (treeId p l) (some (leafId p l))
  match t.auth with
  | [] => pure (t.root,none)
  | a::outer =>
    let o ← grindProgram p l child a outer t.paths ((params (route p) l).block*183) 0
    pure (t.root,o)

def ht (seeds : StartFn) (p : Position) (forest : Dig) : OracleComp HashSpec (Option HT) := do
  let (ra,oa) ← layer seeds p 0 forest
  let some a := capOpening p 0 0 oa | return none
  let x:=coarse p 0 a
  let (rb,ob) ← layer seeds p 1 ra
  let some b := capOpening p 1 x ob | return none
  let y:=x+coarse p 1 b
  let (rc,oc) ← layer seeds p 2 rb
  let some c := capOpening p 2 y oc | return none
  let z:=y+coarse p 2 c
  let (_,od) ← layer seeds p 3 rc
  let some d := capOpening p 3 z od | return none
  return some ⟨a,b,c,d⟩


def StartsAgree (h:Hash) (sk:SecretKey) (seeds:StartFn) (p:Position) : Prop :=
  ∀ (l:Fin 4) lf,lf < leafCount (route p) l→∀c,c < (params (leafRoute (route p) l lf) l).len→
  seeds (leafRoute (route p) l lf) l (treeId p l) lf c=start h sk (leafRoute (route p) l lf) l (treeId p l) lf c

theorem layer_eq (h:Hash) (sk:SecretKey) (seeds:StartFn) (p:Position) (l:Fin 4) (child:Dig)
    (same:StartsAgree h sk seeds p) :
    evalWithAnswerFn h (layer seeds p l child)=
       (rootAt h (start h sk) p l,signOpening h (start h sk) p l child) := by
   rw [←layer_eval]
   simp only [layer,layerProgram,evalWithAnswerFn_bind,tree_eq h sk seeds (route p) l (treeId p l) _ (same l)]
   rfl

theorem ht_eq (h:Hash) (sk:SecretKey) (seeds:StartFn) (p:Position) (forest:Dig)
    (same:StartsAgree h sk seeds p) :
    evalWithAnswerFn h (ht seeds p forest)=htSign h sk p forest := by
  let s:=start h sk
  cases a : capOpening p 0 0 (signOpening h s p 0 forest) with
  | none => simp [ht,htSign,htSignWith,evalWithAnswerFn_bind,layer_eq h sk seeds p _ _ same,show start h sk=s from rfl,a]
  | some x =>
    cases b : capOpening p 1 (coarse p 0 x) (signOpening h s p 1 (rootAt h s p 0)) with
    | none => simp [ht,htSign,htSignWith,evalWithAnswerFn_bind,layer_eq h sk seeds p _ _ same,show start h sk=s from rfl,a,b]
    | some y =>
      cases c : capOpening p 2 (coarse p 0 x+coarse p 1 y) (signOpening h s p 2 (rootAt h s p 1)) with
      | none => simp [ht,htSign,htSignWith,evalWithAnswerFn_bind,layer_eq h sk seeds p _ _ same,show start h sk=s from rfl,a,b,c]
      | some z =>
        cases d : capOpening p 3 (coarse p 0 x+coarse p 1 y+coarse p 2 z) (signOpening h s p 3 (rootAt h s p 2)) <;>
          simp [ht,htSign,htSignWith,evalWithAnswerFn_bind,layer_eq h sk seeds p _ _ same,show start h sk=s from rfl,a,b,c,d]

#print axioms ht_eq
end
end ShrincsGolfCandidate.Caps2833.Security.Labelled
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Labelled
open ShrincsGolf OracleComp OracleSpec Signer Logical
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
def labelledTree (h : Hash) (seeds : StartFn) (p : Position) (l : Fin 4) :=
  evalWithAnswerFn h (Labelled.tree seeds (route p) l (treeId p l) (some (leafId p l)))

theorem labelledNodes (h : Hash) (seeds : StartFn) (p : Position) (l : Fin 4) (rank : Nat) :
    selectedNodes (params (route p) l) (labelledTree h seeds p l).paths rank =
      endpoints h (seeds) (route p) l (treeId p l) (leafId p l) (digits (params (route p) l) rank) := by
  unfold selectedNodes endpoints
  apply congrArg List.ofFn
  funext c
  rw [show (((labelledTree h seeds p l).paths[c.val]?).bind (fun a=>a[digits (params (route p) l) rank c]?)) = _ from
        readCut h seeds p l c _ (digits_le _ _ _ c)]
  rfl

theorem attempt_read (h : Hash) (seeds : StartFn) (p : Position) (l : Fin 4) (child : Dig) (a c : Nat)
    (outer : List Nat) :
    attempt (params (route p) l) (labelledTree h seeds p l).paths a outer c
      (h (digestQuery l (leafId p l) (treeId p l) c child)) =
      atCounter h (seeds) p l child a outer c := by
  unfold attempt atCounter answerAt
  cases readRank (params (route p) l) (project 112 (h (digestQuery l (leafId p l) (treeId p l) c child))) with
  | none => rfl
  | some z =>
    rcases z with ⟨carry,rank⟩
    change (if carry ≠ a % (params (route p) l).divisor then none else some ⟨c,_,selectedNodes _ _ rank,outer⟩ : Option Opening) =
      (if carry ≠ a % (params (route p) l).divisor then none else some ⟨c,_,_,outer⟩)
    rw [labelledNodes]

theorem layer_read (h : Hash) (seeds : StartFn) (p : Position) (l : Fin 4) (child : Dig) :
    evalWithAnswerFn h (Labelled.layer seeds p l child) =
      (rootAt h (seeds) p l,signOpening h (seeds) p l child) := by
  simp only [Labelled.layer,evalWithAnswerFn_bind]
  change evalWithAnswerFn h (match (labelledTree h seeds p l).auth with
    | [] => pure ((labelledTree h seeds p l).root,none)
    | a::outer => do
      let o ← grindProgram p l child a outer (labelledTree h seeds p l).paths ((params (route p) l).block*183) 0
      pure ((labelledTree h seeds p l).root,o)) = _
  have hr : (labelledTree h seeds p l).root=rootAt h (seeds) p l := readRoot .. 
  have ha : (labelledTree h seeds p l).auth=authWith h (seeds) p l := readAuth ..
  rw [hr,ha]
  unfold signOpening
  cases he : authWith h (seeds) p l with
  | nil => rfl
  | cons a outer =>
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,eval_grind,attempt_read]

theorem ht_read (h : Hash) (seeds : StartFn) (p : Position) (forest : Dig) :
    evalWithAnswerFn h (Labelled.ht seeds p forest) = htSignWith h seeds p forest := by
  let s:=seeds
  cases a : capOpening p 0 0 (signOpening h s p 0 forest) with
  | none => simp [Labelled.ht,htSignWith,evalWithAnswerFn_bind,layer_read,show seeds=s from rfl,a]
  | some x =>
    cases b : capOpening p 1 (coarse p 0 x) (signOpening h s p 1 (rootAt h s p 0)) with
    | none => simp [Labelled.ht,htSignWith,evalWithAnswerFn_bind,layer_read,show seeds=s from rfl,a,b]
    | some y =>
      cases c : capOpening p 2 (coarse p 0 x+coarse p 1 y) (signOpening h s p 2 (rootAt h s p 1)) with
      | none => simp [Labelled.ht,htSignWith,evalWithAnswerFn_bind,layer_read,show seeds=s from rfl,a,b,c]
      | some z =>
        cases d : capOpening p 3 (coarse p 0 x+coarse p 1 y+coarse p 2 z) (signOpening h s p 3 (rootAt h s p 2)) <;>
          simp [Labelled.ht,htSignWith,evalWithAnswerFn_bind,layer_read,show seeds=s from rfl,a,b,c,d]

#print axioms layer_read
#print axioms ht_read
end
end ShrincsGolfCandidate.Caps2833.Security.Labelled
end
