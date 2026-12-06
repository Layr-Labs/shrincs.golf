import ShrincsGolfCandidate.Caps2833.Security.JournalWin
import ShrincsGolfCandidate.Caps2833.Security.JournalBound

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Journal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued
open CoinFamily PacketHybrid JointCells Fence
open scoped Classical ENNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def keys (qs:List Query):Nat:=(qs.filter fun q=>[2,45,46].contains (Fence.tag q)).length
def hmsg (qs:List Query):Nat:=(qs.filter fun q=>Fence.tag q==3).length
def wots (qs:List Query):Nat:=(qs.filter fun q=>Fence.tag q==36).length

private theorem bump (p:Query→Bool) (q:Query) (xs:List Query):
 ((q::xs).filter p).length=(xs.filter p).length+(p q).toNat:=by
 cases h:p q <;>simp [h]

private theorem split_one (q:Query):(extraTag q).toNat=
 ([2,45,46].contains (Fence.tag q)).toNat+(Fence.tag q==3).toNat+(Fence.tag q==36).toNat:=by
 by_cases a:Fence.tag q=2 <;>by_cases b:Fence.tag q=3 <;>by_cases c:Fence.tag q=36 <;>by_cases d:Fence.tag q=45 <;>by_cases e:Fence.tag q=46 <;>simp_all [extraTag]
 all_goals rw [show (Fence.tag q==3)=false from beq_eq_false_iff_ne.mpr b,show (Fence.tag q==36)=false from beq_eq_false_iff_ne.mpr c];rfl

theorem split_tags (qs:List Query):extra qs=keys qs+hmsg qs+wots qs:=by
 induction qs with
 | nil=>rfl
 | cons q qs ih=>
   simp only [extra,keys,hmsg,wots,bump] at ih ⊢
   have h:=split_one q
   omega

private theorem tag_eq (q:Query):Fence.tag q=Salt.queryTag q:=by
 unfold Fence.tag address site LeafWords.limb Salt.queryTag LeafWords.R
 simp only [BitVec.toNat_ofNat];omega

private theorem key_count (qs:List Query):(SecretRead.probes qs).length+(Salt.probes qs).length≤keys qs:=by
 induction qs with
 | nil=>rfl
 | cons q qs ih=>
   have rule : (∃(k:F5Caps2833.OracleSites.Key) (x:F5Caps2833.OracleSites.Point),F5Caps2833.OracleSites.query k x=q)→
     Salt.queryTag q=45∨Salt.queryTag q=46:=by rintro ⟨k,x,rfl⟩;exact Salt.packet_tag k x
   let guessed:=fun q:Query=>decide (∃(k:F5Caps2833.OracleSites.Key) (x:F5Caps2833.OracleSites.Point),F5Caps2833.OracleSites.query k x=q)
   let ktag:=fun q:Query=>[2,45,46].contains (Fence.tag q)
   let stag:=fun q:Query=>decide (Salt.queryTag q=2)
   have step:(guessed q).toNat+(stag q).toNat≤(ktag q).toNat:=by
     unfold guessed stag ktag;rw [tag_eq]
     by_cases guess:∃(k:F5Caps2833.OracleSites.Key) (x:F5Caps2833.OracleSites.Point),F5Caps2833.OracleSites.query k x=q
     · rw [decide_eq_true guess]
       rcases rule guess with h|h <;>simp [h]
     · rw [decide_eq_false guess]
       by_cases s:Salt.queryTag q=2 <;>simp [s]
   change (qs.filter guessed).length+(qs.filter stag).length≤(qs.filter ktag).length at ih
   change ((q::qs).filter guessed).length+((q::qs).filter stag).length≤((q::qs).filter ktag).length
   simp only [bump];omega

private def avgProbe (qs:List Query):ℚ:=mean (fun k:Keys=>indicator (decide (Salt.EitherHit k qs)))

theorem one_key (qs:List Query):Pr[fun k=>Salt.EitherHit k qs | $ᵗ Keys]≤liftRate ((keys qs:ℚ)/2^128):=by
 have bridge:Pr[fun k=>Salt.EitherHit k qs | $ᵗ Keys]=liftRate (avgProbe qs):=by
   unfold avgProbe
   rw [←CoinFamily.uniform _ (fun k=>show (0:ℚ) ≤ indicator (decide (Salt.EitherHit k qs)) by unfold indicator;split <;>decide)]
   simp only [probEvent_eq_tsum_ite,expectedValue,indicator,liftRate,decide_eq_true_eq]
   apply tsum_congr;intro k;by_cases e:Salt.EitherHit k qs <;>simp [e]
 rw [bridge];apply CoinFamily.lift_mono
 apply (Salt.one_trace qs).trans
 apply div_le_div_of_nonneg_right _ (by positivity)
 exact_mod_cast key_count qs

#print axioms split_tags
#print axioms one_key
end
end ShrincsGolfCandidate.Caps2833.Security.Journal
