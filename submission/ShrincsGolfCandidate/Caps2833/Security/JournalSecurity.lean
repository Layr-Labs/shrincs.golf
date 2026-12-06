import ShrincsGolfCandidate.Caps2833.Security.JournalRemainder

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Journal
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Logical PublicPlant Blind Issued GameLog
open CoinFamily PacketHybrid JointCells F5Caps2833.Fees
open scoped ENNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 20000
set_option maxRecDepth 8192
noncomputable section

private theorem scale (n:Nat) (p:ℚ):liftRate ((n:ℚ)*p)=(n:ENNReal)*liftRate p:=by
 unfold liftRate;rw [Rat.cast_mul,Rat.cast_natCast,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

private theorem add_rate {a b:ℚ} (ha:0≤a) (hb:0≤b):liftRate (a+b)=liftRate a+liftRate b:=by
 unfold liftRate;rw [Rat.cast_add,ENNReal.ofReal_add (by exact_mod_cast ha) (by exact_mod_cast hb)]

private theorem div_pow (n k:Nat):liftRate ((n:ℚ)/2^k)=(n:ENNReal)/2^k:=by
 unfold liftRate
 rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
     ENNReal.ofReal_pow (by positivity)]
 norm_num

theorem final_arithmetic (Q:Nat) (big:393497≤Q):
 (Q:ENNReal)*publicFee+(Q:ENNReal)*occupancyFee+liftRate F5Caps2833.PublicOracle.invoice+FAILURE≤(Q:ENNReal)/2^SECURITY_BITS:=by
 let m:=merkle+merkle^2
 let o:=parentFee*occupancy/1390
 have hm:(0:ℚ)≤m:=by decide +kernel
 have ho:(0:ℚ)≤o:=by decide +kernel
 have hg:(0:ℚ)≤allGroups:=by decide +kernel
 have groups:F5Caps2833.PublicOracle.invoice=allGroups:=by decide +kernel
 have failure:FAILURE=liftRate ((1:ℚ)/2^128):=by simpa only [FAILURE,Nat.cast_one] using (div_pow 1 128).symm
 have bound:=lift_mono (global_allowance Q big)
 change liftRate ((Q:ℚ)*(m+o)+allGroups+1/2^128)≤liftRate ((Q:ℚ)/2^127) at bound
 have pos:0≤(Q:ℚ)*(m+o):=mul_nonneg (by positivity) (add_nonneg hm ho)
 rw [add_rate (add_nonneg pos hg) (by positivity),add_rate pos hg,scale,add_rate hm ho,mul_add,div_pow] at bound
 rw [failure,groups]
 exact bound

/-- Only the surviving clean, non-WOTS forest/HMSG event remains. The other
compared experiments and every fee in the physical contract are explicit. -/
theorem security_of_remaining (runs:LabelSession.Runs)
 (real:∀(a:Adversary sizes) (plan:SharedCoins.Plan) (Q:Nat),393497≤Q→
    remaining (LabelSession.domain a) (NoFailedSessions.cleanPlan plan) Q):
 submission.Security:=by
 intro a Q _
 by_cases big:393497≤Q
 · apply (original runs a Q).trans
   apply le_trans _ (final_arithmetic Q big)
   apply add_le_add (add_le_add _ le_rfl) le_rfl
   refine (expectedValue_mono _ (fun plan=>rate_of_remaining _ _ _ (real a plan Q big))).trans_eq ?_
   exact F5_2871.SecCoverage.mean_const _ _
 · rw [LabelSession.below_keygen runs a Q (by omega)];exact zero_le

#print axioms security_of_remaining
end
end ShrincsGolfCandidate.Caps2833.Security.Journal
