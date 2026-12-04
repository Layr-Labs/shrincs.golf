import ShrincsGolfCandidate.Wct5.Security.GroupedSecurity

namespace GroupedTransfer.H43Arithmetic
open ShrincsGolf OracleComp OracleSpec
open scoped ENNReal
set_option maxRecDepth 24000
set_option maxHeartbeats 500000

theorem base_add (c : Nat) :
    (3:ENNReal)*(2^129:ENNReal)⁻¹ + (c:ENNReal)/2^142 =
      (((24576+c:Nat):ENNReal)/2^142) := by
  rw [Nat.cast_add,ENNReal.add_div]
  congr 1
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div,ENNReal.toReal_inv,ENNReal.toReal_mul]

def occupancyUnits (q : Nat) := if q≤2^39 then 4096 else 8190
noncomputable def rate (q : Nat) : ENNReal :=
  (q:ENNReal)*(((24576+occupancyUnits q:Nat):ENNReal)/2^142)

theorem overhead {Q : Nat} (floor : 20000 ≤ Q) :
    rate (Q+2808) ≤ (Q:ENNReal)/2^SECURITY_BITS := by
  unfold rate occupancyUnits
  have rel : (Q+2808)*(24576+(if Q+2808≤2^39 then 4096 else 8190)) ≤ Q*32768 := by
    split_ifs <;> norm_num <;> omega
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast,ENNReal.toReal_pow,ENNReal.toReal_ofNat,SECURITY_BITS]
  have hr : (((Q+2808)*(24576+(if Q+2808≤2^39 then 4096 else 8190)):Nat):ℝ) ≤ ((Q*32768:Nat):ℝ) := by exact_mod_cast rel
  push_cast at hr ⊢
  split_ifs at hr ⊢ <;> norm_num at hr ⊢ <;> linarith

end GroupedTransfer.H43Arithmetic
