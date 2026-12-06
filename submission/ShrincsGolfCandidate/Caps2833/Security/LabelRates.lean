import ShrincsGolfCandidate.Caps2833.Security.Source

set_option Elab.async false

namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

/-- One independent 256-bit public answer and an independent uniform 129-bit-range
private packet label. Unused components can be ignored without any bias. -/
abbrev Sample := BitVec 256 × Fin Logical.ChainSize
abbrev Table (D : Type) := D → Sample
abbrev Record (D : Type) := D → Option Sample
abbrev mcount : Nat := 65536*((2^128+36078)/36079)
abbrev ccount : Nat := 32768*((2^128+36078)/36079)

/-- The probability carrier can stop at an opaque natural weight.  Its exact
arithmetic value is retained in the corresponding equation for the fee proofs. -/
private structure Number (n : Nat) where
  value : Nat
  equation : value=n

private opaque number (n : Nat) : Number n := ⟨n,rfl⟩

def denominator : Nat := (number (2^512*Logical.ChainSize)).value
theorem denominator_eq : denominator = 2^512*Logical.ChainSize := (number _).equation
def merkleWeight : Nat := (number (mcount*2^256*Logical.ChainSize)).value
theorem merkleWeight_eq : merkleWeight = mcount*2^256*Logical.ChainSize := (number _).equation
def chainWeight : Nat := (number (ccount*2^256*Logical.ChainSize)).value
theorem chainWeight_eq : chainWeight = ccount*2^256*Logical.ChainSize := (number _).equation
def rawWeight : Nat := (number (2^256*Logical.ChainSize)).value
theorem rawWeight_eq : rawWeight = 2^256*Logical.ChainSize := (number _).equation
def seedWeight : Nat := (number (2^512)).value
theorem seedWeight_eq : seedWeight = 2^512 := (number _).equation
def pairWeight : Nat := (number (mcount^2*Logical.ChainSize)).value
theorem pairWeight_eq : pairWeight = mcount^2*Logical.ChainSize := (number _).equation

noncomputable abbrev baseUnit : ENNReal := (denominator:ENNReal)⁻¹

inductive Label
 | raw (v : BitVec 256)
 | merkle (v : Nat)
 | chain (v : Nat)
 | seed (v : Fin Logical.ChainSize)
 deriving DecidableEq

def Label.Matches : Label → Sample → Prop
 | .raw x,v => v.1=x
 | .merkle x,v => Logical.project 112 v.1=x
 | .chain x,v => Logical.project 113 v.1=x
 | .seed x,v => v.2=x
abbrev Label.Hit (x : Label) (v : Sample) := x.Matches v
instance (x : Label) (v : Sample) : Decidable (x.Matches v) := by cases x <;> unfold Label.Matches <;> infer_instance
def Label.pick {A : Type} (m c s r : A) : Label→A
 | .raw _=>r
 | .merkle _=>m
 | .chain _=>c
 | .seed _=>s

def Label.weight := Label.pick merkleWeight chainWeight seedWeight rawWeight
def Label.hitRisk (x : Label) := (x.weight : ENNReal)*baseUnit

inductive Form | merkle | chain | seed | raw deriving DecidableEq
def Form.label : Form → Sample → Label
 | .raw,v=>.raw v.1
 | .merkle,v=>.merkle (Logical.project 112 v.1)
 | .chain,v=>.chain (Logical.project 113 v.1)
 | .seed,v=>.seed v.2
def Form.weight : Form → Nat
 | .merkle=>merkleWeight | .chain=>chainWeight | .seed=>seedWeight | .raw=>rawWeight
theorem Form.label_weight (f : Form) (v : Sample) : (f.label v).weight=f.weight := by cases f <;> rfl

theorem weighted (n : Nat) : (n:ENNReal)*baseUnit = ENNReal.ofReal ((n:ℝ)/(denominator:ℝ)) := by
   rw [ENNReal.ofReal_div_of_pos (by rw [denominator_eq];positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,div_eq_mul_inv]

private theorem weighted_rate (n : Nat) (q : ℚ) (eq : (n:ℚ)/denominator=q) :
    (n:ENNReal)*baseUnit = ENNReal.ofReal (q:ℝ) := by
   rw [weighted]
   apply congrArg ENNReal.ofReal
   simpa only [Rat.cast_div,Rat.cast_natCast] using congrArg (fun x:ℚ=>(x:ℝ)) eq

theorem raw_rate : (rawWeight:ENNReal)*baseUnit=ENNReal.ofReal (((1:ℚ)/2^256:ℚ):ℝ) :=
  weighted_rate rawWeight (1/(2:ℚ)^256) (by rw [rawWeight_eq,denominator_eq];decide +kernel)

theorem raw_le_pair : rawWeight ≤ pairWeight := by rw [rawWeight_eq,pairWeight_eq];decide +kernel

theorem merkle_rate : (merkleWeight:ENNReal)*baseUnit=ENNReal.ofReal (F5Caps2833.Fees.merkle:ℝ) :=
  weighted_rate merkleWeight F5Caps2833.Fees.merkle (by rw [merkleWeight_eq,denominator_eq];decide +kernel)
theorem chain_rate : (chainWeight:ENNReal)*baseUnit=ENNReal.ofReal ((F5Caps2833.Fees.merkle/2:ℚ):ℝ) :=
  weighted_rate chainWeight (F5Caps2833.Fees.merkle/2) (by rw [chainWeight_eq,denominator_eq];decide +kernel)
theorem seed_rate : (seedWeight:ENNReal)*baseUnit=ENNReal.ofReal (F5Caps2833.Fees.seed:ℝ) :=
  weighted_rate seedWeight F5Caps2833.Fees.seed (by rw [seedWeight_eq,denominator_eq];decide +kernel)
theorem pair_rate : (pairWeight:ENNReal)*baseUnit=ENNReal.ofReal ((F5Caps2833.Fees.merkle^2:ℚ):ℝ) :=
  weighted_rate pairWeight (F5Caps2833.Fees.merkle^2) (by rw [pairWeight_eq,denominator_eq];decide +kernel)

#print axioms merkle_rate
#print axioms pair_rate
end
end ShrincsGolfCandidate.Caps2833.Security.Blind
