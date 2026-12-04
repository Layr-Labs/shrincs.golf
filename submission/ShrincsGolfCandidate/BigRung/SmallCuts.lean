import ShrincsGolfCandidate.BigRung.Num.CompletenessNumeric

namespace ShrincsGolfCandidate.BigRung.SmallCuts
open ShrincsGolf ENNReal ShrincsGolfCandidate.BigRung.Skeleton Num

def radices : Fin 5 → Nat := ![164,41,39,36,55]
def capacity (i : Fin 5) := 106 * 1024 * radices i
def cutoff : SearchId → Nat
  | .inl _ => capacity 0
  | .inr ⟨i,_⟩ => capacity i.succ

theorem geometry : 164*41*39*36*55 = 519227280 ∧ 519227280 < 2^29 ∧
    205*128 + 5*10 + 29 + 137 = 8*3307 ∧
    5024 * (2180+5*106) ≤ 4121*3307 := by decide +kernel

/-- Factor a full cutoff into 128-try Bernoulli blocks and a 108,544-try upper-counter unit. -/
private theorem rational_term (N K upper card radix e : Nat)
    (hchunk : 10000 * 2^(K*848) ≤ upper * (2^K+128*N)^848)
    (hend : card * upper^radix * 2^e ≤ 10000^radix) :
    (card:ℝ) * (1/(1+128*((N:ℝ)/2^K)))^(848*radix) ≤ 1/2^e := by
  have e1 : (1:ℝ)/(1+128*((N:ℝ)/2^K)) = 2^K/(2^K+128*N) := by
    field_simp
  have sub : (1/(1+128*((N:ℝ)/2^K)))^848 ≤ (upper:ℝ)/10000 := by
    rw [e1,div_pow,div_le_div_iff₀ (by positivity) (by positivity),←pow_mul,mul_comm]
    exact_mod_cast hchunk
  rw [pow_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sub radix) (by positivity)).trans ?_
  rw [div_pow,mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hend

private theorem digest_term : (2^256:ℕ)*digestRejectBound^(capacity 0) ≤ ENNReal.ofReal (1/2^131) := by
  rw [digestRejectBound_eq,show capacity 0=128*(848*164) by decide]
  apply term_le pD_nonneg pD_le_one
  rw [pD_eq]
  exact rational_term _ _ 1942 _ _ _ (by decide +kernel) (by decide +kernel)

private def exponent : Fin 4 → Nat := ![131,133,130,132]

private theorem layer_term (i : Fin LAYERS) :
    (2^keyBits i:Nat) * layerRejectBound i ^ (capacity i.succ) ≤ ENNReal.ofReal (1/2^(exponent i)) := by
  rw [layerRejectBound_eq,show capacity i.succ=128*(848*radices i.succ) by unfold capacity; ring]
  apply term_le (pL_nonneg i) (pL_le_one i)
  unfold pL
  fin_cases i
  · exact rational_term _ _ 558 _ _ _ (by decide +kernel) (by decide +kernel)
  · exact rational_term _ _ 558 _ _ _ (by decide +kernel) (by decide +kernel)
  · exact rational_term _ _ 558 _ _ _ (by decide +kernel) (by decide +kernel)
  · exact rational_term _ _ 1672 _ _ _ (by decide +kernel) (by decide +kernel)

/-- The official all-message union bound, evaluated at the shorter mixed-radix capacities. -/
theorem completeness_numeric : ∑ s : SearchId, rejectBound s ^ cutoff s ≤ FAILURE := by
  rw [Fintype.sum_sum_type]
  have d : ∑ msg : Message, rejectBound (.inl msg) ^ cutoff (.inl msg) =
      ((2^256:Nat):ℝ≥0∞)*digestRejectBound^capacity 0 := by
    show ∑ _msg : Message, digestRejectBound ^ capacity 0 = _
    rw [Finset.sum_const,Finset.card_univ,card_bitVec,nsmul_eq_mul]
  have l : ∑ key : LayerKey, rejectBound (.inr key)^cutoff (.inr key) =
      ∑ i : Fin LAYERS, ((2^keyBits i:Nat):ℝ≥0∞)*layerRejectBound i ^ capacity i.succ := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ => ?_
    show ∑ _y : Fin (2^keyBits i), layerRejectBound i ^ capacity i.succ = _
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [d,l,Fin.sum_univ_four]
  refine (add_le_add digest_term (add_le_add (add_le_add (add_le_add (layer_term 0) (layer_term 1))
    (layer_term 2)) (layer_term 3))).trans ?_
  change ENNReal.ofReal (1/2^131) + (ENNReal.ofReal (1/2^131)+ENNReal.ofReal (1/2^133)+
    ENNReal.ofReal (1/2^130)+ENNReal.ofReal (1/2^132)) ≤ FAILURE
  rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply le_trans (ENNReal.ofReal_le_ofReal (show (1/2^131:ℝ)+(1/2^131+1/2^133+1/2^130+1/2^132)≤1/2^128 by norm_num))
  rw [FAILURE,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]

end ShrincsGolfCandidate.BigRung.SmallCuts
#print axioms ShrincsGolfCandidate.BigRung.SmallCuts.completeness_numeric
