import ShrincsGolfCandidate.Caps2833.Security.ProbeOrder
import ShrincsGolfCandidate.Caps2833.Security.LazySeed

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Journal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued
open F5_2871.SecPlanting F5_2871.SecTransfer ProbeOrder ResidualCoins
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

/-- Maintain the actual ordered SHA addresses in reverse so a capped losing
trace also retains its entire probe history. The signer labels remain private. -/
def record {A:Type} (E:Finset Query) (p:OracleComp Effects A):List Query→OracleComp Effects (A×List Query):=
 OracleComp.construct (fun x qs=>pure (x,qs)) (fun q _ next qs=>match q with
 | .inl r=>if r∈E then do let v←sha r;next v (r::qs) else next (0:BitVec 256) qs
 | .inr d=>do let v←label d;next v qs) p

theorem bounded {A:Type} (E:Finset Query) (p:OracleComp Effects A) (qs:List Query):Within E (record E p qs):=by
 induction p using OracleComp.inductionOn generalizing qs with
 | pure x=>trivial
 | query_bind q tail ih=>
   cases q with
   | inl r=>by_cases hr:r∈E
            · simp only [record,construct_query_bind,hr,if_true];exact ⟨hr,fun v=>ih v _⟩
            · simp only [record,construct_query_bind,hr,if_false];exact ih (0:BitVec 256) _
   | inr d=>exact fun v=>ih v _

theorem recorded {A:Type} (E:Finset Query) (t:Table Vertex) (b:Words E) (p:OracleComp Effects A) (qs:List Query):
 run t (fullHash E t b) (record E p qs)=(run t (fullHash E t b) p,((trace t (fullHash E t b) p).filter (·∈E)).reverse++qs):=by
 induction p using OracleComp.inductionOn generalizing qs with
 | pure x=>rfl
 | query_bind q tail ih=>
   cases q with
   | inl r=>
     let h:=fullHash E t b
     change run t h (if r∈E then sha r >>=fun v=>record E (tail v) (r::qs) else record E (tail (0:BitVec 256)) qs)=
       (run t h (tail (h r)),((r::trace t h (tail (h r))).filter (·∈E)).reverse++qs)
     by_cases hr:r∈E
     · rw [if_pos hr,bind_run,sha_run,ih];simp [hr];exact ⟨rfl,rfl⟩
     · rw [if_neg hr,ih,show h r=0 from true_outside E t b _ hr];simp [hr];exact ⟨rfl,rfl⟩
   | inr d=>exact ih _ _

def program [DecidableEq Vertex] {A:Type} (E:Finset Query) (p:OracleComp Effects A) (Q:Nat):OracleComp (Blind Vertex) ((Option A×List Query)×Cache Vertex):=do
 let s←Fence.initialReads
 tracked Fence.single Fence.kind (record E (limited p Q) []) ⟨s,fun _=>none⟩

open private begin_read from ShrincsGolfCandidate.Caps2833.Security.ResidualFence in
theorem law [DecidableEq Vertex] {A:Type} (E:Finset Query) (t:Table Vertex) (p:OracleComp Effects A) (Q:Nat):
 𝒮[($ᵗ Raw E) >>=fun x=>(simulateQ (fixedMonitor t (asHash E x)) (program E p Q)).run (fun _=>none,false)] =
 𝒮[(simulateQ (monitor t) (program E p Q)).run (fun _=>none,false)] :=by
 let s:Cache Vertex:=⟨Fence.installed t,fun _=>none⟩
 let c:Seen E:=fun _=>none
 have e:=eager_law E t Fence.single Fence.kind _ (bounded E (limited p Q) []) s false c (fun _ _=>rfl)
 have start:(simulateQ (monitor t) Fence.initialReads).run (fun _=>none,false)=pure (Fence.installed t,Fence.installed t,false):=begin_read ..
 have empty (x:Raw E):table c x=x:=rfl
 simpa only [eager,Step,s,program,simulateQ_bind,StateT.run_bind,start,Fence.fixed,pure_bind,empty] using e

#print axioms law
#print axioms recorded
end
end ShrincsGolfCandidate.Caps2833.Security.Journal
