import ShrincsGolfCandidate.Caps2833.Security.Intervals
import ShrincsGolfCandidate.Caps2833.Logical.Count
import ShrincsGolfCandidate.Caps2833.Arithmetic.Fees

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Security.Projection
open ShrincsGolf
set_option autoImplicit false
set_option maxHeartbeats 0

abbrev B : Nat := 2^64

/-- Two REMU operations, multiplication by 22193, addition and the final REMU. -/
def residueWord (lo hi : BitVec 64) : BitVec 64 :=
  ((lo % 36079#64) + (hi % 36079#64) * 22193#64) % 36079#64

theorem residueWord_eq (lo hi : BitVec 64) :
    (residueWord lo hi).toNat = (lo.toNat+B*hi.toNat)%36079 := by
  have ha := Nat.mod_lt lo.toNat (by decide : 0<36079)
  have hb := Nat.mod_lt hi.toNat (by decide : 0<36079)
  have mulBound : hi.toNat%36079*22193 < 2^64 := by omega
  have addBound : lo.toNat%36079+hi.toNat%36079*22193 < 2^64 := by omega
  simp only [residueWord, BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  norm_num only [Nat.reducePow,Nat.reduceMod] at *
  rw [Nat.mod_eq_of_lt mulBound,Nat.mod_eq_of_lt addBound]
  rw [Nat.add_mod lo.toNat (18446744073709551616*hi.toNat) 36079,Nat.mul_mod 18446744073709551616 hi.toNat 36079]
  change _ = (lo.toNat%36079 + (22193*(hi.toNat%36079))%36079)%36079
  rw [Nat.add_mod_mod,Nat.mul_comm 22193]

abbrev limb (v : BitVec 256) (offset : Nat) := v.extractLsb' offset 64
abbrev highWidth (chain : Bool) : Nat := if chain then 49 else 48

/-- The three returned physical words, linearized in the wire's x, y, q order. -/
def sourceOrdinal (chain : Bool) (v : BitVec 256) : Nat :=
  (limb v 0).toNat + 2^64*((limb v 64).toNat &&& (2^highWidth chain-1)) +
    lowRadix chain*(residueWord (limb v 128) (limb v 192)).toNat

theorem sourceOrdinal_eq (chain : Bool) (v : BitVec 256) : sourceOrdinal chain v=project chain v := by
  have hv:=v.isLt
  rw [sourceOrdinal,residueWord_eq,
    Nat.and_two_pow_sub_one_eq_mod]
  have hi : (limb v 128).toNat + B*(limb v 192).toNat=v.toNat/2^128 := by
    have top : v.toNat/2^192<2^64 := by omega
    have d : v.toNat/2^128/2^64=v.toNat/2^192 := by rw [Nat.div_div_eq_div_mul];rfl
    simp only [limb,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt top]
    rw [←d];exact Nat.mod_add_div _ _
  rw [hi]
  unfold project
  congr 1
  cases chain <;> simp only [limb,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow,lowRadix,highWidth,
      Bool.false_eq_true,if_false,if_true,pow_zero,Nat.div_one] <;> 
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by decide))] <;> exact Nat.mod_mul.symm

#print axioms sourceOrdinal_eq
end ShrincsGolfCandidate.Caps2833.Security.Projection
end

section
namespace ShrincsGolfCandidate.Caps2833.Security.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false

theorem source_probability (chain : Bool) (a n : Nat) (inside : a+n≤cap chain) :
    Pr[fun v : BitVec 256 => a≤sourceOrdinal chain v ∧ sourceOrdinal chain v<a+n | ($ᵗ BitVec 256)] =
      (count chain a n : ℝ≥0∞)/(2:ℝ≥0∞)^256 := by
  simpa only [sourceOrdinal_eq] using probability chain a n inside

theorem probability_bounds (chain : Bool) (a n : Nat) (inside : a+n≤cap chain) :
    ((freeLows chain*n*quotient : Nat) : ℝ≥0∞)/(2:ℝ≥0∞)^256 ≤
      Pr[fun v : BitVec 256 => a≤sourceOrdinal chain v ∧ sourceOrdinal chain v<a+n | ($ᵗ BitVec 256)] ∧
    Pr[fun v : BitVec 256 => a≤sourceOrdinal chain v ∧ sourceOrdinal chain v<a+n | ($ᵗ BitVec 256)] ≤
      ((freeLows chain*n*(quotient+1) : Nat) : ℝ≥0∞)/(2:ℝ≥0∞)^256 := by
  obtain ⟨hl,hu⟩:=interval_bounds chain a n inside
  rw [interval_card chain a n inside] at hl hu
  rw [source_probability chain a n inside]
  exact ⟨ENNReal.div_le_div_right (by exact_mod_cast hl) _, ENNReal.div_le_div_right (by exact_mod_cast hu) _⟩

theorem point_probability (chain : Bool) (x : Nat) (inside : x<cap chain) :
    Pr[fun v : BitVec 256 => sourceOrdinal chain v=x | ($ᵗ BitVec 256)] =
        (pointMass chain x : ℝ≥0∞)/(2:ℝ≥0∞)^256 := by
  simp only [sourceOrdinal_eq];rw [probEvent_uniformSample]
  change ((point chain x).card : ℝ≥0∞)/_=_
  rw [point_card _ _ inside]
  have hw : Fintype.card (BitVec 256)=2^256 := by simp
  rw [hw,Nat.cast_pow,Nat.cast_ofNat]

#print axioms probability_bounds
#print axioms point_probability
end ShrincsGolfCandidate.Caps2833.Security.Projection
end

section

namespace ShrincsGolfCandidate.Caps2833.Security.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false

def width (chain : Bool) : Nat := if chain then 113 else 112

theorem logical_source (chain : Bool) (v : BitVec 256) :
    Logical.project (width chain) v = sourceOrdinal chain v := by
  rw [sourceOrdinal_eq]
  cases chain <;> rfl

theorem logical_point (chain : Bool) (x : Nat) :
    Pr[fun v : BitVec 256 => Logical.project (width chain) v=x | ($ᵗ BitVec 256)] =
      (if x < cap chain then (pointMass chain x : ℝ≥0∞)/(2:ℝ≥0∞)^256 else 0) := by
  simp only [logical_source]
  split_ifs with h
  · exact point_probability _ _ h
  · have no : (fun v : BitVec 256 => sourceOrdinal chain v=x) = fun _ => False := by
      funext v; apply propext;constructor
      · intro hv;apply h;rw [←hv,sourceOrdinal_eq];exact project_lt chain v
      · exact False.elim
    rw [no]; simp

/-- Each cell has at most ceil(2^128/36079) preimages in the upper half.
The physical low limbs leave 15 free bits for a chain and 16 for a Merkle node. -/
theorem logical_price (chain : Bool) (x : Nat) :
    Pr[fun v : BitVec 256 => Logical.project (width chain) v=x | ($ᵗ BitVec 256)] ≤
        ENNReal.ofReal ((if chain then F5Caps2833.Fees.merkle/2 else F5Caps2833.Fees.merkle : ℚ) : ℝ) := by
  rw [logical_point]
  by_cases inside : x<cap chain
  · rw [if_pos inside]
    have eq (n : Nat) : (n : ℝ≥0∞)/(2:ℝ≥0∞)^256 = ENNReal.ofReal ((n:ℝ)/2^256) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat]
    rw [eq]
    apply ENNReal.ofReal_le_ofReal
    cases chain <;> simp only [pointMass,freeLows,quotient,F5Caps2833.Fees.merkle,
      F5Caps2833.Fees.radix,Bool.false_eq_true,if_false,if_true] <;> split <;> norm_num
  · rw [if_neg inside];exact bot_le

#print axioms logical_point
#print axioms logical_price
end ShrincsGolfCandidate.Caps2833.Security.Projection
end
