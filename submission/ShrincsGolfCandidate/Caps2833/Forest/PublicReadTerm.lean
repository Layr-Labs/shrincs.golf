import ShrincsGolfCandidate.Caps2833.Forest.PublicLabelled
import ShrincsGolfCandidate.Caps2833.Security.ReadStep

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open ShrincsGolf Forest Blind PacketWords F5Caps2833.Address
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
noncomputable section

def term : Input→Arg
  | .zero=>.zero
  | .guard p r i=>((guardArgs (canonical p) r)[i]?).getD .zero
  | .oracle m a=>if m then .tree a else .step a

def openingTerm (d:Decoded) (i:Nat) : Arg:=term (openingInput d i)

theorem term_read (t:Table Vertex) (x:Input) : (term x).read t=x.read (guards (familyAt t)) (publicAt t) :=by
  cases x with
  | zero=>rfl
  | guard p r i=>
    rw [Input.read,←guard_args]
    simp only [term,Array.getElem?_map]
    cases (guardArgs (canonical p) r)[i]? <;>rfl
  | oracle m a=>cases m <;>rfl

theorem openingTerm_read (t:Table Vertex) (d:Decoded) (i:Nat) :
    (openingTerm d i).read t=openingLabel (guards (familyAt t)) (publicAt t) d i :=
  (term_read t _).trans (input_read ..)
#print axioms openingTerm_read
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
open Forest F5Caps2833.Address Blind
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
noncomputable section

/-- Pre-disclosed vertices for just the public tag-20 branch and its direct row-zero inputs. -/
def topVertex : Vertex→Bool
  | .inl _=>false
  | .inr a=>topSite a

def termVisible : Arg→Bool
  | .zero|.seed _=>false
  | .step a|.tree a=>topSite a

private theorem keepFold {A I:Type} (P:A→Prop) (step:A→I→A) (keep:∀a i,P a→P (step a i))
    (xs:List I) (a:A) (ok:P a) : P (xs.foldl step a) :=by
  induction xs generalizing a with
  | nil=>exact ok
  | cons i is ih=>exact ih _ (keep a i ok)

theorem private_guards (d:Decoded) (r:Fin 12) (i:Nat) : termVisible (((guardArgs d r)[i]?).getD .zero)=false :=by
  let P:=fun (a:Array Arg)=>∀ z∈a,termVisible z=false
  have empty:P #[]:=by simp[P]
  have ok (g j:Nat):termVisible (guardWord d r g j)=false:=by unfold guardWord;dsimp only;split <;>rfl
  have each (g:Nat) (a:Array Arg) (ha:P a) :
      P ((List.range 512).foldl (fun acc j=>acc.push (guardWord d r g j)) a):=by
    apply keepFold P _ _ _ a ha
    intro b j before z hz
    rcases Array.mem_push.mp hz with old|here
    · exact before z old
    · subst z;exact ok g j
  have sound:P (guardArgs d r):=by
    unfold guardArgs
    split
    · exact empty
    · apply keepFold P _ _ _ _ empty
      intro a g before;exact each g a before
  by_cases inside:i<(guardArgs d r).size
  · rw[Array.getElem?_eq_getElem inside]
    exact sound _ (Array.getElem_mem _)
  · rw[Array.getElem?_eq_none (by omega)];rfl

theorem term_top (x:Input) : termVisible (term x)=x.topSite:=by
  cases x with
  | zero=>rfl
  | guard p r i=>exact private_guards _ r i
  | oracle m a=>cases m <;>rfl

theorem hidden_opening (d:Decoded) (x:BitVec 256) (hit:decode x=some d) (i:Fin 49) :
    termVisible (openingTerm d i)=false:=(term_top _).trans (cuts_hidden d x hit i)

theorem hidden_claim (d:Decoded) (x:BitVec 256) (hit:decode x=some d) (i:Fin 49) (v:Nat) (xs:Items)
    (claim:(openingTerm d i).claim v=some xs) : ∀p∈xs,topVertex p.1=false :=by
  have h:=hidden_opening d x hit i
  cases a:openingTerm d i with
  | zero=>
    rw [a,Arg.claim] at claim
    split at claim <;>simp_all
  | seed k=>
    rw [a,Arg.claim] at claim
    split at claim
    · simp only [Option.some.injEq] at claim
      subst xs
      intro p hp
      rw [List.mem_singleton] at hp
      subst p;rfl
    · contradiction
  | step a'=>
    rw[a] at h claim
    simp only [Arg.claim,Option.some.injEq] at claim
    subst xs
    intro p hp
    rw[List.mem_singleton] at hp
    subst p
    exact h
  | tree a'=>
    rw[a] at h claim
    simp only [Arg.claim,Option.some.injEq] at claim
    subst xs
    intro p hp
    rw[List.mem_singleton] at hp
    subst p
    exact h
#print axioms hidden_claim
end
end ShrincsGolfCandidate.Caps2833.Security.PublicPlant.ForestRecipe
end
