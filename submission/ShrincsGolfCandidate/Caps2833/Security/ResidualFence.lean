import ShrincsGolfCandidate.Caps2833.Security.ResidualCoins
import ShrincsGolfCandidate.Caps2833.Security.FencePrice

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.ResidualCoins
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued Fence
open F5_2871.SecPlanting F5_2871.SecTransfer
open scoped Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

private theorem keep_scope {A:Type} (E:Finset Query) (p:OracleComp Effects A) (yes:Within E p) (Q:Nat):Within E (limited p Q):=by
 induction p using OracleComp.inductionOn generalizing Q with
 | pure x=>trivial
 | query_bind q tail ih=>
   cases q with
   | inl r=>cases Q with
            | zero=>trivial
            | succ k=>exact ⟨yes.1,fun v=>ih v (yes.2 v) k⟩
   | inr d=>exact fun v=>ih v (yes v) Q

private theorem price_le {A:Type} (E:Finset Query) (t:Table Vertex) (b:Words E) (p:OracleComp Effects A):
 price t (fullHash E t b) (inside E p)≤price t (fullHash E t b) p:=by
 induction p using OracleComp.inductionOn with
 | pure x=>rfl
 | query_bind q tail ih=>
   cases q with
   | inl r=>by_cases hr:r∈E
            · simp only [inside,construct_query_bind,hr,if_true,price_bind,price_sha,sha_run]
              exact Nat.add_le_add_left (ih _) 1
            · simp only [inside,construct_query_bind,hr,if_false,price,construct_query_bind,true_outside E t b r hr]
              exact (ih (0:BitVec 256)).trans (Nat.le_add_left _ _)
   | inr d=>exact ih _

private theorem begin_read [DecidableEq Vertex] (t:Table Vertex) (xs:List Vertex) (s:Record Vertex) (b:Bool):
 (simulateQ (monitor t) (Hydrate.observeAll xs s)).run (s,b)=pure (Hydrate.install t xs s,Hydrate.install t xs s,b):=by
 induction xs generalizing s with
 | nil=>simp [Hydrate.observeAll,simulateQ_pure,StateT.run_pure,Hydrate.install_nil]
 | cons a xs ih=>
   have head:(simulateQ (monitor t) (reveal a)).run (s,b)=pure (t a,Function.update s a (some (t a)),b):=rfl
   rw [Hydrate.observeAll,simulateQ_bind,StateT.run_bind,head,pure_bind,ih,Hydrate.install_cons]

/-- The actual public strategy, signer and verifier under hard query cutoff.
The zero extension outside the finite eager domain is shared by the two views. -/
def scopedGame [DecidableEq Vertex] (E:Finset Query) (z:JointCells.Seeds) (plan:SharedCoins.Plan) (Q:Nat):OracleComp (Blind Vertex) (Option Bool×Cache Vertex):=do
 let s←initialReads
 tracked single kind (limited (inside E (completeGame z plan)) Q) ⟨s,fun _=>none⟩

theorem scoped_law [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (z:JointCells.Seeds) (plan:SharedCoins.Plan) (Q:Nat):
 𝒮[($ᵗ Raw E) >>=fun x=>(simulateQ (fixedMonitor t (asHash E x)) (scopedGame E z plan Q)).run (fun _=>none,false)] =
 𝒮[(simulateQ (monitor t) (scopedGame E z plan Q)).run (fun _=>none,false)] :=by
 let s:Cache Vertex:=⟨installed t,fun _=>none⟩
 let c:Seen E:=fun _=>none
 have e:=eager_law E t single kind _ (keep_scope E _ (inside_all E (completeGame z plan)) Q) s false c (fun _ _=>rfl)
 have start:(simulateQ (monitor t) initialReads).run (fun _=>none,false)=pure (installed t,installed t,false):=begin_read ..
 have empty (x:Raw E):table c x=x:=rfl
 simpa only [eager,Step,s,scopedGame,simulateQ_bind,StateT.run_bind,start,Fence.fixed,pure_bind,empty] using e

theorem scoped_price [DecidableEq Vertex] (E:Finset Query) (t:Table Vertex) (z:JointCells.Seeds) (plan:SharedCoins.Plan) (Q:Nat)
 (v:(Option Bool×Cache Vertex)×Nat) (yes:v∈support (billed t (scopedGame E z plan Q))):v.2≤maxWeight*Q:=by
 simp only [scopedGame,billed_bind,funded,pure_bind,support_map] at yes
 obtain ⟨⟨out,n⟩,got,rfl⟩:=yes
 exact capped_charge _ _ _ _ (Fence.fresh t) (out,n) got

theorem first_hash (E:Finset Query) (g:Raw E): (fun q=>(asHash E g q).1) =F5_2871.SecTransfer.extend E ∅ (fun i=>(g i).1):=by
 funext q;by_cases yes:q∈E <;>simp [asHash,F5_2871.SecTransfer.extend,yes]

#print axioms scoped_law
#print axioms scoped_price
end
end ShrincsGolfCandidate.Caps2833.Security.ResidualCoins
