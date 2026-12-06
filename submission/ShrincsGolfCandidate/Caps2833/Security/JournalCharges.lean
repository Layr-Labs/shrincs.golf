import ShrincsGolfCandidate.Caps2833.Security.SaltLedger
import ShrincsGolfCandidate.Caps2833.Security.JournalDigestCharge
import ShrincsGolfCandidate.Caps2833.Security.SmallBudget

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Journal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued
open CoinFamily PacketHybrid JointCells Fence
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
noncomputable section

def saltFee (qs:List Query):ENNReal:=(hmsg qs:ENNReal)*Advance.charge
def occupancyFee:ENNReal:=liftRate (F5Caps2833.Fees.parentFee*F5Caps2833.Fees.occupancy/1390)
def publicFee:ENNReal:=liftRate (F5Caps2833.Fees.merkle+F5Caps2833.Fees.merkle^2)

theorem private_le (qs:List Query):keyFee qs≤(keys qs:ENNReal)*Advance.charge:=by
 have leaf:(1:ℚ)/2^128≤F5Caps2833.Fees.merkle:=by decide +kernel
 have positive:(0:ℝ)≤keys qs:=by positivity
 unfold keyFee CoinFamily.liftRate Advance.charge
 rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul positive]
 apply ENNReal.ofReal_le_ofReal
 exact_mod_cast (show (keys qs:ℚ)/2^128≤(keys qs:ℚ)*F5Caps2833.Fees.merkle by
   rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left (by simpa using leaf) (by positivity))

theorem shared_bound [DecidableEq Vertex] {A:Type} (E:Finset Query) (t:Table Vertex) (p:OracleComp Effects A) (Q:Nat)
 (v:((Option A×List Query)×Cache Vertex)×Nat) (yes:v∈support (billed t (program E p Q))):
 Blind.invoice v+keyFee v.1.1.2+Hazard.charged v.1.1.2+saltFee v.1.1.2 ≤ (Q:ENNReal)*publicFee:=by
 let xs:=v.1.1.2
 have fit:=total E t p Q v yes
 change v.2+maxWeight*extra xs≤maxWeight*Q at fit
 have mulBound:(v.2:ENNReal)*baseUnit+((extra xs:ENNReal)*(maxWeight:ENNReal))*baseUnit≤
   ((Q:ENNReal)*(maxWeight:ENNReal))*baseUnit:=by
   rw [←add_mul]
   apply mul_le_mul' _ le_rfl
   exact_mod_cast (by simpa only [Nat.mul_comm] using fit : v.2+extra xs*maxWeight≤Q*maxWeight)
 have max_le:(maxWeight:ENNReal)*baseUnit≤publicFee:=within_price _ le_rfl
 have unit_le:Advance.charge≤(maxWeight:ENNReal)*baseUnit:=by
   unfold Advance.charge
   rw [←merkle_rate];apply mul_le_mul' _ le_rfl
   exact_mod_cast (Nat.le_add_right merkleWeight pairWeight)
 change (v.2:ENNReal)*baseUnit+keyFee xs+(wots xs:ENNReal)*Advance.charge+(hmsg xs:ENNReal)*Advance.charge≤_
 calc _ ≤ (v.2:ENNReal)*baseUnit+(extra xs:ENNReal)*Advance.charge :=by
           rw [split_tags,Nat.cast_add,Nat.cast_add,add_mul,add_mul]
           calc _ ≤ (v.2:ENNReal)*baseUnit+(keys xs:ENNReal)*Advance.charge+(wots xs:ENNReal)*Advance.charge+(hmsg xs:ENNReal)*Advance.charge :=
                       add_le_add (add_le_add (add_le_add le_rfl (private_le xs)) le_rfl) le_rfl
                _=_:=by ac_rfl
      _ ≤ (v.2:ENNReal)*baseUnit+((extra xs:ENNReal)*(maxWeight:ENNReal))*baseUnit :=by
           rw [mul_assoc];exact add_le_add le_rfl (mul_le_mul' le_rfl unit_le)
      _ ≤ ((Q:ENNReal)*(maxWeight:ENNReal))*baseUnit :=mulBound
      _ ≤ _ :=by rw [mul_assoc];exact mul_le_mul' le_rfl max_le

#print axioms shared_bound
end
end ShrincsGolfCandidate.Caps2833.Security.Journal
