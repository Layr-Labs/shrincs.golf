import ShrincsGolfCandidate.Caps2833.Security.Journal

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Journal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued Fence
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def extra (qs:List Query):Nat:=(qs.filter extraTag).length

private theorem plus (q:Query) (qs:List Query):extra (q::qs)=extra qs+(extraTag q).toNat:=by
 cases e:extraTag q <;>simp [extra,e]

private theorem tracked [DecidableEq Vertex] {A:Type} (t:Table Vertex) (E:Finset Query) (p:OracleComp Effects A)
 (Q:Nat) (qs:List Query) (s:Cache Vertex) (ready:Ready s.seen) (v:((Option A×List Query)×Cache Vertex)×Nat)
 (out:v∈support (billed t (Issued.tracked single kind (record E (limited p Q) qs) s))):
 v.2+maxWeight*extra v.1.1.2≤maxWeight*(Q+extra qs):=by
 induction p using OracleComp.inductionOn generalizing Q qs s v with
 | pure x=>simp only [limited,construct_pure,record,construct_pure,Issued.tracked,construct_pure,billed_pure,mem_support_pure_iff] at out
           obtain rfl:=out;simp;exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
 | query_bind q tail ih=>
   cases q with
   | inl r=>
     cases Q with
     | zero=>simp only [limited,construct_query_bind,record,construct_pure,Issued.tracked,construct_pure,billed_pure,mem_support_pure_iff] at out
             obtain rfl:=out;simp
     | succ k=>
       by_cases inside:r∈E
       · simp only [limited,construct_query_bind,sha,record,inside,if_true,Issued.tracked,billed_bind,mem_support_bind_iff,support_map] at out
         obtain ⟨⟨⟨y,s'⟩,spent⟩,first,⟨⟨rest,used⟩,later,rfl⟩⟩:=out
         obtain ⟨fresh,upper⟩:=cached_paid t r s ready ((y,s'),spent) first
         have tailCharge:=ih y k (r::qs) s' fresh (rest,used) later
         rw [plus] at tailCharge
         cases ee:extraTag r with
         | false=>simp only [ee,Bool.toNat_false,Nat.add_zero] at tailCharge
                  have both:=Nat.add_le_add tailCharge upper
                  simpa only [Nat.succ_add,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using both
         | true=>have free:=extra_free t r ee s ((y,s'),spent) first
                 change spent=0 at free;subst spent
                 simpa only [ee,Bool.toNat_true,Nat.add_zero,Nat.succ_add,Nat.add_assoc,Nat.add_one,Nat.add_succ] using tailCharge
       · simp only [limited,construct_query_bind,sha,record,inside,if_false] at out
         exact (ih (0:BitVec 256) k qs s ready v out).trans (Nat.mul_le_mul_left _ (by omega))
   | inr d=>
     have bill:billed t (reveal d)=pure (t d,0):=rfl
     simp only [limited,construct_query_bind,label,record,Issued.tracked,billed_bind,bill,pure_bind,support_map] at out
     obtain ⟨⟨rest,used⟩,got,rfl⟩:=out
     exact ih (t d) Q qs _ (grow _ ready _ (t d)) (rest,used) got

/-- On each realization of the same capped and memoized program, the assessed
hidden-label charge and the external query categories share its original Q. -/
theorem total [DecidableEq Vertex] {A:Type} (E:Finset Query) (t:Table Vertex) (p:OracleComp Effects A) (Q:Nat)
 (v:((Option A×List Query)×Cache Vertex)×Nat) (yes:v∈support (billed t (Journal.program E p Q))):
 v.2+maxWeight*extra v.1.1.2≤maxWeight*Q:=by
 simp only [Journal.program,billed_bind,funded,pure_bind,support_map] at yes
 obtain ⟨⟨out,n⟩,got,rfl⟩:=yes
 exact tracked t E p Q [] _ (Fence.fresh t) (out,n) got

#print axioms total
end
end ShrincsGolfCandidate.Caps2833.Security.Journal
