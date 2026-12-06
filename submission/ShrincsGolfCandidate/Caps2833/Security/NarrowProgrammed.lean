import ShrincsGolfCandidate.Caps2833.Security.WotsInvoice
import ShrincsGolfCandidate.Caps2833.Security.SaltSigner

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Hydrate
open ShrincsGolf Logical Blind PublicPlant PacketWords F5_2871.SecPlanting F5_2871.SecTransfer Verify F5Caps2833 Issued OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical

private theorem cell_rank (h:Hash) (p:Position) (l:Fin 4) (child:Dig) (target:Nat) (xs:List Nat) (i:Nat) (plan:Plan)
    (got:Issued.cell (params (route p) l.val) (h (layerWire p l child i)) target xs i=some plan):
    ∃carry,answerAt h p l child plan.counter=some (carry,plan.rank):=by
 cases val:answerAt h p l child i with
 | none=>change readRank _ (project 112 (h (layerWire p l child i)))=none at val
         simp only [Issued.cell,val,Option.bind_none] at got;contradiction
 | some cr=>
   obtain ⟨carry,rank⟩:=cr
   have read:readRank (params (route p) l.val) (project 112 (h (layerWire p l child i)))=some (carry,rank):=val
   by_cases ok:carry=target%(params (route p) l.val).divisor
   · simp only [Issued.cell,read,Bind.bind,Option.bind,ok,ne_eq,not_true_eq_false,if_false,Option.some.injEq] at got
     subst plan;exact ⟨carry,val⟩
   · simp only [Issued.cell,read,Bind.bind,Option.bind,ok,ne_eq,not_false_eq_true,if_true] at got
     contradiction

private theorem grind_rank (t:Table Vertex) (h:Hash) (p:Position) (l:Fin 4) (child:Dig) (target:Nat) (xs:List Nat)
    (n i:Nat) (plan:Plan) (got:run t h (grind p l child target xs n i)=some plan):
    ∃carry,answerAt h p l child plan.counter=some (carry,plan.rank):=by
 induction n generalizing i with
 | zero=>simp only [grind,pure_run] at got;contradiction
 | succ n ih=>
   rw [grind,bind_run,sha_run] at got
   cases cell:Issued.cell (params (route p) l.val) (h (digestQuery l.val (leafId p l) (treeId p l) i child)) target xs i with
   | none=>rw [cell] at got;exact ih _ got
   | some a=>rw [cell,pure_run] at got;cases Option.some.inj got;exact cell_rank _ _ _ _ _ _ _ _ cell

theorem issued_choose (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E) (p:Position) (l:Fin 4) (child:Dig) (plan:Plan)
    (got:run t (fullHash E t b) (choose p l child)=some plan):
    IssuedCell (fullHash E t b) (fullStarts t) p l child (expand (fullHash E t b) (fullStarts t) p l plan) plan.rank:=by
 have hit:=choose_run E all t b p l child
 rw [got,Option.map_some] at hit
 refine ⟨hit.symm,?_⟩
 simp only [choose,bind_run] at got
 cases o:run t (fullHash E t b) (Issued.path p l (params (route p) l.val).height (firstLevel p l) (pathIndex p l)) with
 | nil=>rw [o,pure_run] at got;contradiction
 | cons a xs=>rw [o] at got;exact grind_rank t _ p l child a xs _ _ plan got

private theorem guard_input (p:Position) (l:Fin 4) (used:Nat) (source:Option Plan) (v:Plan)
    (hit:guarded p l used source=some v):source=some v:=by
 cases source with
 | none=>contradiction
 | some x=>
   change (if 182<used+coarsePlan p l x then none else some x)=some v at hit
   split at hit
   · contradiction
   · exact hit

def planAt (v:Plans) (l:Fin 4):Plan:=match l.val with | 0=>v.1 | 1=>v.2.1 | 2=>v.2.2.1 | _=>v.2.2.2

def registrations (p:Position) (v:Plans):List Served:=List.ofFn (fun l:Fin 4=>(⟨p,l,(planAt v l).rank⟩:Served))

open private cont_run cellAt from ShrincsGolfCandidate.Caps2833.Security.OpeningFour in
theorem issued_four (E:Finset Query) (all:structuredQueries⊆E) (t:Table Vertex) (b:Words E) (p:Position) (v:Plans)
    (got:run t (fullHash E t b) (four p (forestRoot t p))=some v):
    IssuedHistory (fullHash E t b) (fullStarts t) (forestRoot t) (registrations p v):=by
 let h:=fullHash E t b
 let start:=fullStarts t
 have same:run t h (four p (forestRoot t p))=some v:=got
 have par (l : Fin 4) : run t h (parent p l) = rootAt h start p l := parent_run E all t b p l
 simp only [four,cont_run,bind_run,par,pure_run] at same
 cases a:cellAt t h p 0 0 (forestRoot t p) with
 | none=>rw [a] at same;contradiction
 | some v0=>
  rw [a,Option.bind_some] at same
  cases b1:cellAt t h p 1 (coarsePlan p 0 v0) (rootAt h start p 0) with
  | none=>rw [b1] at same;contradiction
  | some v1=>
   rw [b1,Option.bind_some] at same
   cases c:cellAt t h p 2 (coarsePlan p 0 v0+coarsePlan p 1 v1) (rootAt h start p 1) with
   | none=>rw [c] at same;contradiction
   | some v2=>
    rw [c,Option.bind_some] at same
    cases d:cellAt t h p 3 (coarsePlan p 0 v0+coarsePlan p 1 v1+coarsePlan p 2 v2) (rootAt h start p 2) with
    | none=>rw [d] at same;contradiction
    | some v3=>
      rw [d,Option.bind_some] at same;cases Option.some.inj same
      intro entry mem
      obtain ⟨l,rfl⟩:=List.mem_ofFn.mp mem
      fin_cases l
      · exact ⟨_,issued_choose E all t b p 0 _ _ (guard_input _ _ _ _ _ a)⟩
      · exact ⟨_,issued_choose E all t b p 1 _ _ (guard_input _ _ _ _ _ b1)⟩
      · exact ⟨_,issued_choose E all t b p 2 _ _ (guard_input _ _ _ _ _ c)⟩
      · exact ⟨_,issued_choose E all t b p 3 _ _ (guard_input _ _ _ _ _ d)⟩

theorem IssuedHistory.append {h:Hash} {start:StartFn} {forest:Position→Dig} {xs ys:List Served}
    (a:IssuedHistory h start forest xs) (b:IssuedHistory h start forest ys):IssuedHistory h start forest (xs++ys):=
 fun x m=>(List.mem_append.mp m).elim (a x) (b x)

#print axioms issued_choose
#print axioms issued_four
end
end ShrincsGolfCandidate.Caps2833.Security.Hydrate
