import ShrincsGolfCandidate.Caps2833.Security.Projection

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def interval (chain : Bool) (start width : Nat) := Finset.univ.filter (fun v : BitVec 256 =>
  start ≤ project chain v ∧ project chain v < start+width)

def count (chain : Bool) (start width : Nat) : Nat :=
  freeLows chain * (width*quotient + (min (start+width) (14820*lowRadix chain) - min start (14820*lowRadix chain)))

private theorem card_add_one (chain : Bool) (a n : Nat) :
    (interval chain a (n+1)).card=(interval chain a n).card+(point chain (a+n)).card := by
  have eq : interval chain a (n+1) = interval chain a n ∪ point chain (a+n) := by
    ext v; simp [interval,point];omega
  rw [eq,Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro v hv hw
  simp [interval] at hv; simp [point] at hw;omega

theorem interval_card (chain : Bool) (a n : Nat) (inside : a+n≤cap chain) :
    (interval chain a n).card=count chain a n := by
  induction n with
  | zero =>
    have he : interval chain a 0=∅ := by ext v;simp [interval]
    rw [he];simp [count]
  | succ n ih =>
    rw [card_add_one,ih (by omega),point_card _ _ (by omega)]
    cases chain <;> simp only [pointMass,count,freeLows,lowRadix,quotient,Bool.false_eq_true,if_false,if_true] <;> project_arith

theorem interval_bounds (chain : Bool) (a n : Nat) (inside : a+n≤cap chain) :
    freeLows chain*n*quotient ≤ (interval chain a n).card ∧
    (interval chain a n).card ≤ freeLows chain*n*(quotient+1) := by
  rw [interval_card _ _ _ inside]
  cases chain <;> simp only [count,freeLows,lowRadix,quotient,Bool.false_eq_true,if_false,if_true] <;> project_arith

theorem clipped_card (chain : Bool) (a n : Nat) :
    (interval chain a n).card=count chain (min a (cap chain)) (min (a+n) (cap chain)-min a (cap chain)) := by
  let bound:=cap chain
  have same : interval chain a n = interval chain (min a bound) (min (a+n) bound-min a bound) := by
    ext v;have hv : project chain v<bound:=project_lt _ _;simp [interval];omega
  rw [same,interval_card _ _ _ (by dsimp [bound]; omega)]

theorem probability (chain : Bool) (a n : Nat) (inside : a+n≤cap chain) :
    Pr[fun v : BitVec 256 => a ≤ project chain v ∧ project chain v < a+n | ($ᵗ BitVec 256)] =
      (count chain a n : ℝ≥0∞) / (2:ℝ≥0∞)^256 := by
  rw [probEvent_uniformSample]
  change ((interval chain a n).card : ℝ≥0∞)/_ = _
  rw [interval_card _ _ _ inside]
  have words : Fintype.card (BitVec 256)=2^256 := by simp
  rw [words,Nat.cast_pow,Nat.cast_ofNat]

#print axioms clipped_card
#print axioms probability
end ShrincsGolfCandidate.Caps2833.Security.Projection

