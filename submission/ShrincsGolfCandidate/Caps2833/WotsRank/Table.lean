import ShrincsGolfCandidate.Caps2833.WotsRank.Reflection

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank
set_option autoImplicit false
set_option maxRecDepth 8192

structure HalfTable where
  mass : Nat
  total : Nat
  half : Array Nat

def HalfTable.raw (t : HalfTable) (i : Nat) := ((t.half.getD (i/16) 0) >>> (128*(i%16))) % (2^128)
def HalfTable.first (t : HalfTable) : Nat → Nat
  | 0 => 0
  | n+1 => t.raw n

def HalfTable.before (t : HalfTable) : Nat → Nat
  | 0 => 0
  | n+1 => readHalf t.raw t.mass t.total n

structure HalfTable.Spec (t : HalfTable) (caps : List Nat) : Prop where
  massEq : t.mass = caps.sum
  beforeEq : ∀ i, t.before i = weightBefore (ways caps) i

def StepCheck (t child : HalfTable) (cap i : Nat) : Prop :=
  t.raw i = t.first i + (child.before (i+1)-child.before (i-cap))
instance (t child : HalfTable) (c i : Nat) : Decidable (StepCheck t child c i) :=
  inferInstanceAs (Decidable (_ = _))

abbrev CheckSpan (t child : HalfTable) (cap start len : Nat) : Prop :=
  ∀ i : Fin len, StepCheck t child cap (start+i.val)

theorem span_join {t child : HalfTable} {cap start a b : Nat}
    (l : CheckSpan t child cap start a) (r : CheckSpan t child cap (start+a) b) :
    CheckSpan t child cap start (a+b) := by
  intro i
  by_cases h : i.val < a
  · exact l ⟨i.val,h⟩
  · have v := i.isLt
    have rr := r ⟨i.val-a,by omega⟩
    change StepCheck t child cap (start+a+(i.val-a)) at rr
    rwa [show start+a+(i.val-a)=start+i.val by omega] at rr

theorem span_zero {t child : HalfTable} {cap n : Nat} (h : CheckSpan t child cap 0 n) :
    ∀ i : Fin n, StepCheck t child cap i.val := by
  intro i
  simpa only [Nat.zero_add] using h i

theorem certify_row (t child : HalfTable) (cap : Nat) (tail : List Nat)
    (previous : child.Spec tail) (shape : t.mass = cap+child.mass)
    (cells : ∀ i : Fin (t.mass/2+1), StepCheck t child cap i.val)
    (total : t.total = t.first (t.mass/2+1) + t.first (t.mass+1-(t.mass/2+1))) :
    t.Spec (cap::tail) := by
  let w := ways (cap::tail)
  have size : t.mass=(cap::tail).sum := by simpa [previous.massEq] using shape
  have half : ∀ k, k ≤ t.mass/2+1 → t.first k = weightBefore w k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ i ih =>
      have q := cells ⟨i, by omega⟩
      change t.raw i = t.first i + (child.before (i+1)-child.before (i-cap)) at q
      rw [ih (by omega),previous.beforeEq,previous.beforeEq] at q
      have c := layer_step tail cap i
      change w i + weightBefore (ways tail) (i-cap) = _ at c
      change t.raw i = weightBefore w i + w i
      omega
  have outside : ∀ i, t.mass < i → w i=0 := by rw [size]; exact (ways_symmetry _).1
  have sym : ∀ i ≤ t.mass, w (t.mass-i)=w i := by rw [size]; exact (ways_symmetry _).2
  have tot := opposite_cdf w t.mass (t.mass/2+1) (t.mass+1-(t.mass/2+1)) outside sym (by omega)
  rw [←half _ (by omega),←half _ (by omega),←total] at tot
  refine ⟨size,?_⟩
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    change readHalf t.raw t.mass t.total i = _
    rw [tot]
    exact readHalf_exact w t.raw t.mass i (fun j bound => half (j+1) (by omega)) sym outside

def emptyTable : HalfTable := ⟨0,1,#[1]⟩

theorem emptySpec : emptyTable.Spec [] := by
  refine ⟨rfl,?_⟩
  intro i
  cases i with
  | zero => rfl
  | succ k =>
    have e := truncated (ways []) 0 (ways_symmetry []).1 k (Nat.zero_le _)
    change 1 = weightBefore (ways []) (k+1)
    rw [e]
    rfl

theorem count_from_first (t : HalfTable) (cap mass : Nat) (tail : List Nat)
    (good : t.Spec tail) :
    ways (cap::tail) mass = t.before (mass+1) - t.before (mass-cap) := by
  rw [good.beforeEq,good.beforeEq]
  have := layer_step tail cap mass
  omega

#print axioms certify_row
#print axioms count_from_first
end ShrincsGolfCandidate.Caps2833.WotsRank
