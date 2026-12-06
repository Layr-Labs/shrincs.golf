import ShrincsGolfCandidate.Caps2833.Security.NarrowSites
import ShrincsGolfCandidate.Caps2833.Security.GameCap

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Fence
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section
open scoped Classical ENNReal

abbrev maxWeight:=merkleWeight+pairWeight
abbrev single:Query→Bool:=fun _=>false

private theorem commit_grows [DecidableEq Vertex] (a:Action Vertex) (q:Query) (s:Record Vertex) (yes:Ready s)
 (v:BitVec 256×Record Vertex) (out:v∈support (a.commit q (kind q) s)):Ready v.2:=by
 cases a with
 | take d=>
   simp only [Action.commit,mem_support_bind_iff,mem_support_pure_iff] at out
   obtain ⟨x,_,rfl⟩:=out;exact grow _ yes _ x
 | free|mismatch _|check _ _=>
   simp only [Action.commit,mem_support_bind_iff,mem_support_pure_iff] at out
   obtain ⟨x,_,rfl⟩:=out;exact yes

private theorem cached_grows [DecidableEq Vertex] (q:Query) (s:Cache Vertex) (yes:Ready s.seen)
 (v:BitVec 256×Cache Vertex) (out:v∈support (cached single decodePublic kind q s)):Ready v.2.seen:=by
 cases haveOld:s.memo q with
 | some prev=>simp [cached,haveOld] at out;subst v;exact yes
 | none=>
   simp only [cached,haveOld,mem_support_bind_iff,mem_support_pure_iff] at out
   obtain ⟨⟨y,new⟩,got,rfl⟩:=out
   exact commit_grows _ _ s.seen yes (y,new) got

theorem cached_paid [DecidableEq Vertex] (t:Table Vertex) (q:Query) (s:Cache Vertex) (yes:Ready s.seen)
 (v:(BitVec 256×Cache Vertex)×Nat) (out:v∈support (billed t (cached single decodePublic kind q s))):
 Ready v.1.2.seen ∧ v.2≤maxWeight :=by
  constructor
  · have proj:v.1∈support (Prod.fst <$> billed t (cached single decodePublic kind q s)):=by
      rw [support_map];exact ⟨v,out,rfl⟩
    rw [billed_projection] at proj
    exact cached_grows _ _ yes _ (answer_support _ _ proj)
  · rw [billed_cached t _ _ _ q s v out]
    split
    · exact Nat.zero_le _
    · exact one _ yes q

theorem capped_charge [DecidableEq Vertex] {A:Type} (t:Table Vertex) (p:OracleComp Effects A) (Q:Nat)
 (s:Cache Vertex) (yes:Ready s.seen) (v:(Option A×Cache Vertex)×Nat)
 (out:v∈support (billed t (tracked single kind (limited p Q) s))):
 v.2≤maxWeight*Q:=by
 induction p using OracleComp.inductionOn generalizing Q s v with
 | pure x=>simp only [limited,construct_pure,tracked,construct_pure,billed_pure,mem_support_pure_iff] at out
           subst v;exact Nat.zero_le _
 | query_bind q tail ih=>
   cases q with
   | inl r=>
     cases Q with
     | zero=>simp only [limited,construct_query_bind,tracked,construct_pure,billed_pure,mem_support_pure_iff] at out;subst v;rfl
     | succ k=>
       simp only [limited,construct_query_bind,sha,tracked,construct_query_bind,billed_bind,mem_support_bind_iff,support_map] at out
       obtain ⟨⟨⟨y,s'⟩,cost⟩,head,⟨⟨z,used⟩,rest,rfl⟩⟩:=out
       obtain ⟨ready,fee⟩:=cached_paid t r s yes ((y,s'),cost) head
       have later:=ih y k s' ready (z,used) rest
       exact (Nat.add_le_add later fee).trans_eq (Nat.mul_succ ..).symm
   | inr d=>
     have bill:billed t (reveal d)=pure (t d,0):=rfl
     simp only [limited,construct_query_bind,label,tracked,construct_query_bind,billed_bind,bill,pure_bind,support_map] at out
     obtain ⟨⟨z,used⟩,rest,rfl⟩:=out
     exact ih (t d) Q _ (grow _ yes _ (t d)) (z,used) rest

def program [DecidableEq Vertex] (z:JointCells.Seeds) (plan:SharedCoins.Plan) (Q:Nat):OracleComp (Blind Vertex) (Option Bool×Cache Vertex):=do
 let seen←initialReads
 tracked single kind (limited (completeGame z plan) Q) ⟨seen,fun _=>none⟩

theorem billed_program [DecidableEq Vertex] (t:Table Vertex) (z:JointCells.Seeds) (plan:SharedCoins.Plan) (Q:Nat)
 (v:(Option Bool×Cache Vertex)×Nat) (out:v∈support (billed t (program z plan Q))):
 v.2≤maxWeight*Q:=by
  simp only [program,billed_bind,funded,pure_bind,support_map] at out
  obtain ⟨⟨a,n⟩,hit,rfl⟩:=out
  exact capped_charge t (completeGame z plan) Q _ (fresh t) (a,n) hit

#print axioms billed_program
end
end ShrincsGolfCandidate.Caps2833.Security.Fence
