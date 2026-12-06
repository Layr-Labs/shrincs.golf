import ShrincsGolfCandidate.Caps2833.Security.LabelRates

set_option Elab.async false

section

namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

private theorem picked (m c s r : Nat) (hc : c≤m) (hs : s≤m) (hr : r≤m) : ∀ l : Label,l.pick m c s r≤m
 | .merkle _=>le_rfl
 | .chain _=>hc
 | .seed _=>hs
 | .raw _=>hr

private theorem numericR : rawWeight≤merkleWeight := by rw [rawWeight_eq,merkleWeight_eq];decide +kernel
private theorem numericC : chainWeight≤merkleWeight := by rw [chainWeight_eq,merkleWeight_eq];decide +kernel
private theorem numericS : seedWeight≤merkleWeight := by rw [seedWeight_eq,merkleWeight_eq];decide +kernel

theorem Label.weight_le_merkle (x : Label) : x.weight≤merkleWeight :=
  picked _ _ _ _ numericC numericS numericR x

theorem Label.risk_le_merkle (x : Label) : x.hitRisk≤ENNReal.ofReal (F5Caps2833.Fees.merkle:ℝ) :=
  (mul_le_mul' (by exact_mod_cast x.weight_le_merkle : (x.weight : ℝ≥0∞)≤(merkleWeight:ℝ≥0∞)) le_rfl).trans_eq merkle_rate

theorem pair_risk_le (x y : Label) : x.hitRisk*y.hitRisk ≤ (pairWeight:ℝ≥0∞)*baseUnit := by
  apply (mul_le_mul' x.risk_le_merkle y.risk_le_merkle).trans_eq
  have pos : 0≤(F5Caps2833.Fees.merkle:ℝ) := by
     exact_mod_cast (show (0:ℚ)≤F5Caps2833.Fees.merkle by decide +kernel)
  rw [pair_rate,←ENNReal.ofReal_mul pos,Rat.cast_pow,pow_two]

#print axioms pair_risk_le
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf OracleComp F5Caps2833
set_option autoImplicit false
noncomputable section

/-- Integer weights share one denominator across secret-seed guesses, public
chain, Merkle projections, the full SHA output and independent two-site guesses. -/
theorem two_steps : chainWeight+chainWeight=merkleWeight := by
  rw [chainWeight_eq,merkleWeight_eq];decide +kernel

theorem seed_step : seedWeight+chainWeight≤merkleWeight := by
  rw [seedWeight_eq,chainWeight_eq,merkleWeight_eq];decide +kernel

theorem full_output (d:Label) : d.weight+rawWeight≤merkleWeight+pairWeight :=
  Nat.add_le_add d.weight_le_merkle raw_le_pair

theorem narrow_output : pairWeight+merkleWeight=merkleWeight+pairWeight := Nat.add_comm ..

theorem within_price (w:Nat) (steps:w≤merkleWeight+pairWeight) :
  (w:ENNReal)*baseUnit≤ENNReal.ofReal ((Fees.merkle+Fees.merkle^2:ℚ):ℝ) := by
  apply (mul_le_mul' (by exact_mod_cast steps : (w:ENNReal)≤((merkleWeight+pairWeight:Nat):ENNReal)) le_rfl).trans_eq
  have p : 0≤(Fees.merkle:ℝ) := by exact_mod_cast (show (0:ℚ)≤Fees.merkle by decide +kernel)
  rw [Nat.cast_add,add_mul,merkle_rate,pair_rate,Rat.cast_add,ENNReal.ofReal_add p]
  positivity

#print axioms within_price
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

theorem fst_law (p : BitVec 256→Prop) :
    Pr[fun v:Sample=>p v.1 | ($ᵗ Sample)] = Pr[p | ($ᵗ BitVec 256)] := by
  change Pr[p ∘ Prod.fst | ($ᵗ Sample)] = _
  rw [←probEvent_map,probEvent_def,evalSPMF_map_fst_uniformSample_prod,←probEvent_def]

theorem snd_law (p : Fin Logical.ChainSize→Prop) :
    Pr[fun v:Sample=>p v.2 | ($ᵗ Sample)] = Pr[p | ($ᵗ Fin Logical.ChainSize)] := by
  let e := Equiv.prodComm (BitVec 256) (Fin Logical.ChainSize)
  have ex := evalSPMF_map_bijective_uniform_cross _ e e.bijective
  have proj := congrArg (fun dist=>Prod.fst <$> dist) ex
  have law : 𝒮[Prod.snd <$> ($ᵗ Sample)] = 𝒮[$ᵗ Fin Logical.ChainSize] := by
    calc
      _ = 𝒮[Prod.fst <$> (e <$> ($ᵗ Sample))] := by simp only [Functor.map_map];rfl
      _ = 𝒮[Prod.fst <$> ($ᵗ (Fin Logical.ChainSize × BitVec 256))] := by simpa only [evalSPMF_map] using proj
      _ = _ := evalSPMF_map_fst_uniformSample_prod
  change Pr[p ∘ Prod.snd | ($ᵗ Sample)] = _
  rw [←probEvent_map,probEvent_def,law,←probEvent_def]

theorem prob_singleton {N : Nat} [NeZero N] (v : Fin N) :
    Pr[fun t : Fin N=>t=v | ($ᵗ Fin N)] = 1/(N:ℝ≥0∞) := by
  rw [probEvent_uniformSample]
  simp only [Finset.filter_eq',Finset.mem_univ,if_true,Finset.card_singleton,Nat.cast_one,Fintype.card_fin]

#print axioms snd_law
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

private theorem real_price (v : Nat) :
    Pr[fun a : BitVec 256=>Logical.project 113 a=v | ($ᵗ BitVec 256)] ≤ ENNReal.ofReal ((F5Caps2833.Fees.merkle/2 : ℚ):ℝ) :=
    Projection.logical_price true v

private theorem shadow (v:Nat) :
  Pr[(Label.chain v).Hit | ($ᵗ Sample)] = Pr[fun t:BitVec 256=>Logical.project 113 t=v | ($ᵗ BitVec 256)] :=
  fst_law (fun t=>Logical.project 113 t=v)

private theorem weightEq (v:Nat) : (Label.chain v).weight=chainWeight := rfl

private theorem weightToRisk (l:Label) (w:Nat) (eq:l.weight=w) : l.hitRisk=(w:ENNReal)*baseUnit :=
  congrArg (fun n:Nat=>(n:ENNReal)*baseUnit) eq

private theorem rate (v:Nat) : ENNReal.ofReal ((F5Caps2833.Fees.merkle/2:ℚ):ℝ) = (Label.chain v).hitRisk :=
  chain_rate.symm.trans ((weightToRisk (.chain v) chainWeight (weightEq v)).symm)

private theorem link (a b c d:ENNReal) (ab:a=b) (bc:b≤c) (cd:c=d) : a≤d := by
  subst b;subst d;exact bc

theorem cHit (v:Nat) : Pr[(Label.chain v).Hit | ($ᵗ Sample)] ≤ (Label.chain v).hitRisk :=
  link (Pr[(Label.chain v).Hit | ($ᵗ Sample)]) (Pr[fun t:BitVec 256=>Logical.project 113 t=v | ($ᵗ BitVec 256)])
   (ENNReal.ofReal ((F5Caps2833.Fees.merkle/2:ℚ):ℝ)) (Label.chain v).hitRisk (shadow v) (real_price v) (rate v)

#print axioms cHit
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
end
