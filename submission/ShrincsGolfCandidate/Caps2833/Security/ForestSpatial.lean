import ShrincsGolfCandidate.Caps2833.Forest.PublicCheckedEdge
import ShrincsGolfCandidate.Caps2833.Forest.PublicReadTerm
import ShrincsGolfCandidate.Caps2833.Security.ForestReceipt

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
open ShrincsGolf Forest PublicPlant Blind PacketWords PublicPlant.ForestRecipe F5Caps2833.Occupancy
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section
open scoped Classical

def vertex : Arg→Option Vertex
 | .zero=>none
 | .seed k=>some (.inl k)
 | .step a|.tree a=>some (.inr a)

/-- The only private starts outside the forest are physical tag-45 hypertree starts. -/
def Outside : Vertex→Prop
 | .inl i=>∃l tree lf c,startArg l tree lf c=.seed i
 | .inr a=>forestKind (a.1.toNat%256)=false ∨ topVertex (.inr a)=true

def Permit (hist:List Receipt)(v:Vertex):Prop:=
 Outside v ∨ ∃(d:Decoded)(raw:BitVec 256)(i:Fin (52+d.route.toNat)),
 decode raw=some d ∧ ForestReceipt.receipt d∈hist ∧ vertex (openingTerm d i.val)=some v

/-- Least provenance closure of the actual public frame decoder. Every physical public
   transition requires that all of its declared input vertices have already been exposed. -/
inductive Derives (hist:List Receipt):Vertex→Prop
 | issued {v}:Permit hist v→Derives hist v
 | query {q:Query}{f:Frame Vertex}:decodePublic q=some f→(∀p∈f.inputs,Derives hist p.1)→Derives hist f.site

def Ledger (_t:Table Vertex)(hist:List Receipt)(s:Record Vertex):Prop:=
 ∀v,s v≠none→Derives hist v

theorem initial [DecidableEq Vertex] (t:Table Vertex)(hist:List Receipt):Ledger t hist (Fence.installed t):=by
 intro v present
 by_cases yes:v∈Fence.addresses
 · have choice: Fence.chosen v:=(Fence.mem_addresses v).mp yes
   apply Derives.issued;left
   cases v with
   |inl i=>rcases choice with h|h <;> contradiction
   |inr a=>
     rcases choice with ht|top
     · left
       change Hydrate.publicSite a at ht
       unfold Hydrate.publicSite at ht
       dsimp only at ht
       rcases ht with e|e|⟨e,_⟩ <;> rw [e] <;> decide
     · exact Or.inr top
 · simp [Fence.installed,Hydrate.install,yes] at present

private theorem update [DecidableEq Vertex] {t:Table Vertex}{hist:List Receipt}{s:Record Vertex}
 (L:Ledger t hist s){v:Vertex}(h:Derives hist v):Ledger t hist (Function.update s v (some (t v))):=by
 intro p hp
 by_cases eq:p=v
 · exact eq ▸ h
 · exact L _ (by simpa only [Function.update_of_ne eq] using hp)

theorem reveal [DecidableEq Vertex] {t:Table Vertex}{hist:List Receipt}{s:Record Vertex}
 (L:Ledger t hist s)(v:Vertex)(h:Permit hist v): Ledger t hist (Function.update s v (some (t v))) :=
 update L (.issued h)

theorem record [DecidableEq Vertex] {t:Table Vertex}{hist:List Receipt}{s:Record Vertex}
 (L:Ledger t hist s)(sound:Sound t s)(q:Query)(paired:Query→Bool:=fun _=>false):Ledger t hist ((action paired decodePublic q s).record t s):=by
 cases fd:decodePublic q with
 |none=>simpa only [action,fd,Action.record] using L
 |some f=>
  cases i:inspect s f.inputs with
  |different=>simpa only [action,fd,i,Action.record] using L
  |guess a v=>simpa only [action,fd,i,Action.record] using L
  |known=>
    simp only [action,fd,i,Action.record]
    apply update L (.query fd _)
    intro p hp
    obtain ⟨y,mem,_⟩:= (inspect_known sound i p hp).1
    apply L p.1
    rw [mem];exact Option.some_ne_none _

#print axioms record
#print axioms initial
end
end ShrincsGolfCandidate.Caps2833.Security.ForestSpatial
