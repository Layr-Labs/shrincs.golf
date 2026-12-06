import ShrincsGolfCandidate.Caps2833.Security.HmsgHistoryStep
import ShrincsGolfCandidate.Caps2833.Security.HmsgHistoryStep
import ShrincsGolfCandidate.Caps2833.Security.HmsgPool
import ShrincsGolfCandidate.Caps2833.Security.HmsgReplay
import ShrincsGolfCandidate.Caps2833.Security.HmsgReplay
import ShrincsGolfCandidate.Caps2833.Security.HmsgHistoryStep
import ShrincsGolfCandidate.Caps2833.Security.JournalSaltRowFacts

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.HmsgTape
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Forest Logical PublicPlant Blind Issued ResidualCoins
open CacheWalk AdaptiveBalance JournalSalt CoinFamily F5Caps2833.Occupancy
open F5_2871.OccNumeric (life)
open F5_2871.OccFirewall (umean)
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def PoolPrice:Prop:=umean (Fin life→Tape.Hit) (Tape.selectedCharge HmsgPool.pick)≤
 F5Caps2833.Fees.parentFee*F5Caps2833.Fees.occupancy/1390

private theorem sameMean {X Y:Type}(ix jx:Fintype X)(iy jy:Fintype Y)(f:X→Y→Prop)
 (h k:∀x y,Decidable (f x y)):
 @PacketHybrid.mean X ix (fun x=>@PacketHybrid.mean Y iy (fun y=>@ite ℚ (f x y) (h x y) 1 0))=
 @PacketHybrid.mean X jx (fun x=>@PacketHybrid.mean Y jy (fun y=>@ite ℚ (f x y) (k x y) 1 0)):=by
 cases Subsingleton.elim ix jx;cases Subsingleton.elim iy jy;cases Subsingleton.elim h k;rfl

theorem finite [DecidableEq Vertex](E:Finset Query)(t:Table Vertex)(aux:Aux E)(plan:SharedCoins.Plan)(Q:Nat)
 (price:PoolPrice):Pr[wins | AdaptiveBalance.play (SaltAccount.step E) (active E t aux plan Q) SaltAccount.start]≤(Q:ENNReal)*Journal.occupancyFee:=by
 let program:=HmsgTape.play E (active E t aux plan Q) SaltAccount.start
 let event:=fun (rs:Fin life→Roll)(ys:Fin Q→BitVec 256)=>∃o,TwoTapes.replay program life Q rs ys=some o ∧ wins o
 have cap:HmsgRisk.Within program wins life Q:=fun _ _ _ p w=>HmsgCounts.active_counts E t aux plan Q p w
 have measure:=HmsgRisk.law program wins life Q cap
 have estimate:=HmsgPool.paid_pool_of_price Q event (by
   intro rs ys hit
   obtain ⟨o,seen,win⟩:=hit
   obtain ⟨l,r,walk,left,right⟩:=HmsgPath.path_of_replay program rs ys seen
   have allowed:Allowed (fun y=>∃i, (rs i).2.2.val=y) (fun y=>∃j,ys j=y) l r:=by
     refine ⟨?_,right⟩
     intro d hd;obtain ⟨i,rfl⟩:=left d hd;exact ⟨i,rfl⟩
   exact selected_of_history rs ys (history_active E t aux plan Q walk allowed win) win.2.2) price
 change Pr[wins | drawBoth program]=liftRate (PacketHybrid.mean (fun rs=>PacketHybrid.mean (fun ys=>if event rs ys then (1:ℚ) else 0))) at measure
 have priced:=CoinFamily.lift_mono estimate
 have law:=HmsgTape.play_law E (active E t aux plan Q) SaltAccount.start
 calc
  _ = Pr[wins | drawBoth program] :=by rw [probEvent_def,←law];rfl
  _ ≤ liftRate ((Q:ℚ)*(F5Caps2833.Fees.parentFee*F5Caps2833.Fees.occupancy/1390)):=by
    rw [measure]
    apply le_trans _ priced
    apply le_of_eq
    apply congrArg liftRate
    apply sameMean
  _ = _ := by unfold Journal.occupancyFee liftRate;rw [Rat.cast_mul,Rat.cast_natCast,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

attribute [local instance] Journal.vert_dec

theorem receipt_bound (price:PoolPrice)(E:Finset Query)(plan:SharedCoins.Plan)(Q:Nat):
 JournalSalt.ReceiptBound E plan Q JournalSalt.forgeryReceipt:=by
 intro t u
 refine (probEvent_mono (q:=wins) (fun o _ h=>⟨h.1.1,h.2,h.1.2⟩)).trans ?_
 exact finite E t u plan Q price

#print axioms receipt_bound
end
end ShrincsGolfCandidate.Caps2833.Security.HmsgTape
