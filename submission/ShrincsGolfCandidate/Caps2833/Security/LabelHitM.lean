import ShrincsGolfCandidate.Caps2833.Security.LabelWeights

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

private theorem real_price (v : Nat) :
    Pr[fun a : BitVec 256=>Logical.project 112 a=v | ($ᵗ BitVec 256)] ≤ ENNReal.ofReal ((F5Caps2833.Fees.merkle : ℚ):ℝ) :=
    Projection.logical_price false v

private theorem shadow (v:Nat) :
  Pr[(Label.merkle v).Hit | ($ᵗ Sample)] = Pr[fun t:BitVec 256=>Logical.project 112 t=v | ($ᵗ BitVec 256)] :=
  fst_law (fun t=>Logical.project 112 t=v)

private theorem weightEq (v:Nat) : (Label.merkle v).weight=merkleWeight := rfl

private theorem weightToRisk (l:Label) (w:Nat) (eq:l.weight=w) : l.hitRisk=(w:ENNReal)*baseUnit :=
  congrArg (fun n:Nat=>(n:ENNReal)*baseUnit) eq

private theorem rate (v:Nat) : ENNReal.ofReal (F5Caps2833.Fees.merkle:ℝ) = (Label.merkle v).hitRisk :=
  merkle_rate.symm.trans ((weightToRisk (.merkle v) merkleWeight (weightEq v)).symm)

private theorem link (a b c d:ENNReal) (ab:a=b) (bc:b≤c) (cd:c=d) : a≤d := by
  subst b;subst d;exact bc

theorem mHit (v:Nat) : Pr[(Label.merkle v).Hit | ($ᵗ Sample)] ≤ (Label.merkle v).hitRisk :=
  link (Pr[(Label.merkle v).Hit | ($ᵗ Sample)]) (Pr[fun t:BitVec 256=>Logical.project 112 t=v | ($ᵗ BitVec 256)])
   (ENNReal.ofReal (F5Caps2833.Fees.merkle:ℝ)) (Label.merkle v).hitRisk (shadow v) (real_price v) (rate v)

#print axioms mHit
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false
noncomputable section

private theorem raw_single {d : Nat} (v : BitVec d) :
    Pr[fun t : BitVec d=>t=v | ($ᵗ BitVec d)] = 1/((2^d:Nat):ℝ≥0∞) := by
  rw [probEvent_uniformSample]
  simp only [Finset.filter_eq',Finset.mem_univ,if_true,Finset.card_singleton,Nat.cast_one,Fintype.card_bitVec]

private theorem from_weight (l:Label) (w:Nat) (eq:l.weight=w) : l.hitRisk=(w:ENNReal)*baseUnit :=
  congrArg (fun n:Nat=>(n:ENNReal)*baseUnit) eq

theorem rHit (v:BitVec 256) : Pr[(Label.raw v).Hit | ($ᵗ Sample)]≤(Label.raw v).hitRisk := by
  have p := (fst_law (fun a=>a=v)).trans (raw_single v)
  have weight := from_weight (.raw v) rawWeight rfl
  have frac : (1:ℝ≥0∞)/((2^256:Nat):ℝ≥0∞)=ENNReal.ofReal (((1:ℚ)/2^256:ℚ):ℝ) := by
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_one,ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat,Nat.cast_pow,Nat.cast_ofNat]
  exact (p.trans (frac.trans (raw_rate.symm.trans weight.symm))).le

#print axioms rHit
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

theorem sHit (v : Fin Logical.ChainSize) :
    Pr[(Label.seed v).Hit | ($ᵗ Sample)]≤(Label.seed v).hitRisk := by
   simp only [Label.Hit,Label.Matches,Label.hitRisk,Label.weight,Label.pick]
   have numeral : F5Caps2833.Fees.seed=(1:ℚ)/Logical.ChainSize := by decide +kernel
   have rhs : (seedWeight:ℝ≥0∞)*baseUnit = 1/(Logical.ChainSize:ℝ≥0∞) := by
      rw [seed_rate,numeral,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,ENNReal.ofReal_natCast]
   exact ((snd_law (fun a=>a=v)).trans ((prob_singleton v).trans rhs.symm)).le

#print axioms sHit
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

private theorem all_cases (p : Label→Prop) (m : ∀v,p (.merkle v)) (c : ∀v,p (.chain v))
    (s : ∀v,p (.seed v)) (r : ∀v,p (.raw v)) : ∀l,p l
 | .merkle v=>m v
 | .chain v=>c v
 | .seed v=>s v
 | .raw v=>r v

theorem uniform_hit_le : ∀ x : Label, Pr[x.Hit | ($ᵗ Sample)] ≤ x.hitRisk :=
  all_cases _ mHit cHit sHit rHit

#print axioms uniform_hit_le
#print axioms pair_risk_le
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
end
