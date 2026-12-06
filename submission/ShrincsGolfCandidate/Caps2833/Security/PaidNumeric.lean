import ShrincsGolfCandidate.Caps2833.Security.PaidCoverage
import ShrincsGolfCandidate.Caps2833.Occupancy.CertifiedInputs
import ShrincsGolfCandidate.Caps2833.Security.CoinTable
import ShrincsGolfCandidate.Caps2833.Security.SaltKey

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.CacheWalk
open F5Caps2833.Occupancy F5_2871.OccFirewall
open F5Caps2833.Occupancy.Tape (Hit Free pool selected selectedCharge fullCharge)
open F5_2871.OccNumeric (life)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

/-- Pricing fresh paid reads against one independent pool of accepted signing
receipts uses all actual row frequencies, including repeated physical words. -/
theorem paid_numeric (Q:Nat) (win : (Fin life→Hit)→(Fin Q→BitVec 256)→Prop)
 (draws:∀ h w,win h w→∃ i:Fin Q,∃ tried:List (Attempt life),selected (bgsCoveredList (receipts h tried)) (w i))
 (rows:∀r,Replay.Quotients r)
 (matrix:∀r q,Tape.anchorMember r q→1<q→Replay.invoice3 r q=Tape.tableTriple r q) :
 umean (Fin life→Hit) (fun h=>umean (Fin Q→BitVec 256) (fun w=>if win h w then (1:ℚ) else 0)) ≤
 (Q:ℚ)*(F5Caps2833.Fees.parentFee*F5Caps2833.Fees.occupancy/1390) := by
  apply (paid_coverage life Q win draws).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  let pick :=fun (h:Fin life→Hit) (_:BitVec 256)=>pool life h
  have p:=Tape.selected_price_of_numeric pick (fun _ _=>List.Subset.refl _) rows matrix
  rw [←umean_equiv (Tape.histories (Fin life)) (selectedCharge pick)] at p
  refine le_trans (le_of_eq (umean_congr (fun h=>?_))) p
  change fullCharge life h = selectedCharge pick (Tape.histories (Fin life) h)
  unfold fullCharge selectedCharge pick
  rw [Tape.raw_pool,Tape.raw_cover_card]

#print axioms paid_numeric
end
end ShrincsGolfCandidate.Caps2833.Security.CacheWalk
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.TwoTapes
open OracleComp OracleSpec OracleComp.EvalDist PacketHybrid CoinFamily
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

abbrev S (X Y:Type):=(Unit →ₒ X)+(Unit →ₒ Y)
def pop {X:Type} (n:Nat) : (Fin (n+1)→X) ≃ X×(Fin n→X) where
 toFun t:=(t 0,fun j=>t j.succ)
 invFun v:=Fin.cons v.1 v.2
 left_inv t:=by funext j;cases j using Fin.cases <;>rfl
 right_inv v:=by rcases v with ⟨x,tail⟩;rfl

theorem head_mean {X:Type} [Fintype X] (n:Nat) (k:X→(Fin n→X)→ℚ):
 mean (fun t:Fin (n+1)→X=>k (t 0) (fun i=>t i.succ))=mean (fun x=>mean (k x)) :=
  (mean_equiv (pop n) (fun v=>k v.1 v.2)).trans (mean_prod k)

def replay {X Y A:Type} (p:OracleComp (S X Y) A) :
 (n m:Nat)→(Fin n→X)→(Fin m→Y)→Option A :=
 OracleComp.construct (fun x _ _ _ _=>some x) (fun q _ next n m xs ys=>match q with
 | .inl ()=>match n,xs with | 0,_=>none | n+1,xs=>next (xs 0) n m (fun i=>xs i.succ) ys
 | .inr ()=>match m,ys with | 0,_=>none | m+1,ys=>next (ys 0) n m xs (fun i=>ys i.succ)) p

def risk {X Y A:Type} [Fintype X] [Fintype Y] (pay:Option A→ℚ) (p:OracleComp (S X Y) A) :
 Nat→Nat→ℚ :=
 OracleComp.construct (fun x _ _=>pay (some x)) (fun q _ next n m=>match q with
 | .inl ()=>match n with | 0=>pay none | n+1=>mean (fun x=>next x n m)
 | .inr ()=>match m with | 0=>pay none | m+1=>mean (fun y=>next y n m)) p

/-- Two independently sampled tapes suffice for an arbitrary online strategy
which chooses which tape to read next based on every previous answer. This
retains dependencies on both complete tapes rather than replacing an adaptive
history by unconditional marginals. -/
theorem law {X Y A:Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
 (p:OracleComp (S X Y) A) (pay:Option A→ℚ) (n m:Nat):
 mean (fun xs:Fin n→X=>mean (fun ys:Fin m→Y=>pay (replay p n m xs ys)))=risk pay p n m := by
   induction p using OracleComp.inductionOn generalizing n m with
   | pure x=>simp only [replay,risk,construct_pure,mean_const]
   | query_bind q t ih=>
     rcases q with (⟨⟩|⟨⟩)
     · cases n with
       | zero=>simp only [replay,risk,construct_query_bind,mean_const]
       | succ n=>
         simp only [risk,construct_query_bind]
         change mean (fun xs:Fin (n+1)→X=>mean (fun ys:Fin m→Y=>pay (replay (t (xs 0)) n m (fun i=>xs i.succ) ys)))=_
         exact (head_mean n (fun (x:X) (xs:Fin n→X)=>mean (fun ys:Fin m→Y=>pay (replay (t x) n m xs ys)))).trans (congrArg mean (funext fun x=>ih x n m))
     · cases m with
       | zero=>simp only [replay,risk,construct_query_bind,mean_const]
       | succ m=>
         simp only [risk,construct_query_bind]
         let k:=fun (xs:Fin n→X) (y:Y) (ys:Fin m→Y)=>pay (replay (t y) n m xs ys)
         change mean (fun xs=>mean (fun ys:Fin (m+1)→Y=>k xs (ys 0) (fun i=>ys i.succ)))=_
         refine (congrArg mean (funext fun xs=>head_mean m (k xs))).trans ?_
         exact (commute (fun (xs:Fin n→X) (y:Y)=>mean (k xs y))).trans (congrArg mean (funext fun y=>ih y n m))

#print axioms law
end
end ShrincsGolfCandidate.Caps2833.Security.TwoTapes
end
