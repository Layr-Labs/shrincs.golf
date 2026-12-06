import ShrincsGolfCandidate.Caps2833.Forest.PublicReadTerm
import ShrincsGolfCandidate.Caps2833.Security.ForestShape

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest F5Caps2833.Address Blind
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

def onlyTop (xs:Items):Prop:=∀p∈xs,topVertex p.1=true
def topArg (a:Arg):Prop:=∀v xs,a.claim v=some xs → onlyTop xs

theorem top_arg (out:Location) (x:Input) (visible:x.topSite=true) : topArg (forestArg out x) :=by
  cases x with
  | zero|guard=>contradiction
  | oracle m a=>
    change topSite a=true at visible
    intro v xs claim
    change (if rank a<rank out then (if m then Arg.tree a else Arg.step a) else .zero).claim v=some xs at claim
    split at claim
    · cases m <;>simp only [Bool.false_eq_true,if_false,if_true,Arg.claim,Option.some.injEq] at claim <;>subst xs
      all_goals intro p hp;rw[List.mem_singleton] at hp;subst p;exact visible
    · simp only [Arg.claim] at claim
      split at claim
      · cases claim;intro p hp;contradiction
      · contradiction

theorem joined_claims (args:List Arg) (sane:∀a∈args,topArg a) (vals:List Nat) (xs:Items) (good:claims args vals=some xs) : onlyTop xs :=by
  induction args generalizing vals xs with
  | nil=>cases vals <;>simp [claims] at good;subst xs;intro p hp;contradiction
  | cons a as ih=>
    cases vals with
    | nil=>contradiction
    | cons v vs=>
      cases lhs:a.claim v with
      | none=>simp [claims,lhs] at good
      | some left=>
        cases rhs:claims as vs with
        | none=>simp [claims,lhs,rhs] at good
        | some right=>
          simp [claims,lhs,rhs] at good
          subst xs
          intro p hp
          rcases List.mem_append.mp hp with lb|rb
          · exact sane a List.mem_cons_self _ _ lhs _ lb
          · exact ih (fun b hb=>sane b (List.mem_cons_of_mem _ hb)) _ _ rhs _ rb

theorem selected_outer {a:Address} {n:Node} (kind:a.1.toNat%256=20) (valid:checkedNode rank a=some n) :
    n.x.topSite=true ∧ n.y.topSite=true :=by
  cases c:candidate a with
  | none=>simp [checkedNode,c,filterNode] at valid
  | some v=>
    simp only [checkedNode,c,filterNode] at valid
    split at valid
    · cases valid
      cases h:positionOf a.2.toNat with
      | none=>simp [candidate,h] at c
      | some p=>
        by_cases ok:a.1.toNat/256%16<3+(canonical p).route.toNat ∧ a.1.toNat/4096<2^(a.1.toNat/256%16)
        · simp [candidate,h,kind,guard,ok] at c
          rw [←c]
          exact (outer_visible p _ _ ok.1 ok.2).2
        · simp [candidate,h,kind,guard,ok] at c
    · contradiction

theorem decoded_outer_inputs (q:Query) (f:Frame Vertex) (kind:(address q).1.toNat%256=20)
    (found:decodePublic q=some f) : ∀p∈f.inputs,topVertex p.1=true :=by
  have isForest:forestKind ((address q).1.toNat%256)=true:=kind ▸ (by decide : forestKind 20=true)
  simp only [decodePublic,isForest,if_true,forestDecode] at found
  cases n:checkedNode rank (address q) with
  | none=>simp [n] at found
  | some node=>
    simp only [n,Bind.bind,Option.bind] at found
    have both:=selected_outer kind n
    unfold forestRead read at found
    cases ex:unpack (forestWire node) q with
    | none=>simp [ex] at found
    | some x=>
      cases eq:claims [forestArg (address q) node.x,forestArg (address q) node.y] (forestWords node.top x) with
      | none=>simp [ex,eq] at found
      | some ps=>
        simp [ex,eq] at found
        subst f
        exact joined_claims _ (by
          intro a ha
          rcases List.mem_cons.mp ha with h|h
          · subst a;exact top_arg _ _ both.1
          · rw [List.mem_singleton] at h;subst a;exact top_arg _ _ both.2) _ _ eq
#print axioms decoded_outer_inputs
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
