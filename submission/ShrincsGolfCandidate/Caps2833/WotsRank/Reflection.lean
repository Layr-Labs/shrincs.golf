import ShrincsGolfCandidate.Caps2833.WotsRank.Unrank

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank
set_option autoImplicit false

theorem reversed_segment (w : Nat → Nat) (m d : Nat) (hd : d ≤ m+1) :
    weightBefore (fun i => w (m-i)) d + weightBefore w (m+1-d) =
      weightBefore w (m+1) := by
  induction d with
  | zero => simp [weightBefore]
  | succ k ih =>
    have prev := ih (by omega)
    rw [show m+1-k=(m-k)+1 by omega, weightBefore] at prev
    rw [weightBefore, show m+1-(k+1)=m-k by omega]
    omega

theorem reversed_left (w : Nat → Nat) (m d : Nat) (hd : d ≤ m+1) :
    weightBefore w (m+1) - weightBefore w (m+1-d) =
      weightBefore (fun i => w (m-i)) d := by
  have := reversed_segment w m d hd
  omega

theorem symmetric_sum (w : Nat → Nat) (m : Nat) (h : ∀ i ≤ m, w (m-i)=w i)
    (n : Nat) (hn : n ≤ m+1) :
    weightBefore (fun i => w (m-i)) n = weightBefore w n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [weightBefore, ih (by omega), h k (by omega)]

theorem reflected_cdf (w : Nat → Nat) (m t : Nat) (h : ∀ i ≤ m, w (m-i)=w i)
    (ht : t < m) :
    weightBefore w (t+1) = weightBefore w (m+1)-weightBefore w (m-t) := by
  have s := reversed_segment w m (t+1) (by omega)
  rw [symmetric_sum w m h _ (by omega), show m+1-(t+1)=m-t by omega] at s
  omega

theorem truncated (w : Nat → Nat) (m : Nat) (outside : ∀ i, m<i → w i=0)
    (n : Nat) (hn : m≤n) : weightBefore w (n+1)=weightBefore w (m+1) := by
  obtain ⟨dist, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction dist with
  | zero => rfl
  | succ k ih =>
    have zero := outside (m+k+1) (by omega)
    simp only [Nat.add_succ] at *
    rw [weightBefore, zero, Nat.add_zero]
    exact ih (by omega)

/-- Concrete decoder cases after the negative-mass guard. A table stores values only
    through its midpoint and has explicit row mass and total. -/
def readHalf (row : Nat → Nat) (m total t : Nat) : Nat :=
  if m≤t then total else if m/2<t then total-row (m-1-t) else row t

theorem readHalf_exact (w row : Nat → Nat) (m t : Nat)
    (half : ∀ i ≤ m/2, row i=weightBefore w (i+1))
    (sym : ∀ i ≤ m, w (m-i)=w i) (outside : ∀ i, m<i → w i=0) :
    readHalf row m (weightBefore w (m+1)) t = weightBefore w (t+1) := by
  unfold readHalf
  split
  next h => exact (truncated w m outside t h).symm
  next h =>
    split
    next hi =>
      rw [half _ (by omega), show m-1-t+1=m-t by omega]
      exact (reflected_cdf w m t sym (by omega)).symm
    next hi => exact half _ (by omega)

theorem read_digit_left (w row : Nat → Nat) (m mass digit : Nat)
    (half : ∀ i ≤ m/2, row i=weightBefore w (i+1))
    (sym : ∀ i ≤ m, w (m-i)=w i) (outside : ∀ i, m<i → w i=0)
    (limit : digit≤mass) :
    readHalf row m (weightBefore w (m+1)) mass -
      readHalf row m (weightBefore w (m+1)) (mass-digit) =
      weightBefore (fun i => w (mass-i)) digit := by
  rw [readHalf_exact w row m mass half sym outside, readHalf_exact w row m (mass-digit) half sym outside]
  rw [←reversed_left w mass digit (by omega), show mass+1-digit=mass-digit+1 by omega]

#print axioms readHalf_exact
#print axioms read_digit_left
end ShrincsGolfCandidate.Caps2833.WotsRank
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank
set_option autoImplicit false

theorem layer_step (caps : List Nat) (cap mass : Nat) :
    ways (cap::caps) mass + weightBefore (ways caps) (mass-cap) =
      weightBefore (ways caps) (mass+1) := by
  have seg := reversed_segment (ways caps) mass (min cap mass+1) (by omega)
  rw [show mass+1-(min cap mass+1)=mass-cap by omega] at seg
  exact seg

theorem cumulative_clip (f : Nat → Nat) (m : Nat) (outside : ∀ i, m<i → f i=0)
    (n : Nat) : weightBefore f n=weightBefore f (min n (m+1)) := by
  by_cases le : n≤m+1
  · rw [Nat.min_eq_left le]
  · rw [Nat.min_eq_right (by omega)]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
    exact truncated f m outside k (by omega)

theorem opposite_cdf (w : Nat → Nat) (m a b : Nat)
    (outside : ∀ i, m<i → w i=0) (sym : ∀ i ≤ m, w (m-i)=w i)
    (opposite : min a (m+1) + min b (m+1) = m+1) :
    weightBefore w a + weightBefore w b = weightBefore w (m+1) := by
  rw [cumulative_clip w m outside a, cumulative_clip w m outside b]
  have ah : min a (m+1) ≤ m+1 := Nat.min_le_right .. 
  have s := reversed_segment w m (min a (m+1)) ah
  rw [symmetric_sum w m sym _ ah, show m+1-min a (m+1)=min b (m+1) by omega] at s
  exact s

theorem ways_symmetry (caps : List Nat) :
    (∀ i, caps.sum<i → ways caps i=0) ∧
    (∀ i ≤ caps.sum, ways caps (caps.sum-i) = ways caps i) := by
  induction caps with
  | nil => simp [ways]; omega
  | cons c tail ih =>
    let m:=tail.sum
    let w:=ways tail
    change (∀ i, c+m<i → ways (c::tail) i=0) ∧
      (∀ i ≤ c+m, ways (c::tail) (c+m-i) = ways (c::tail) i)
    obtain ⟨outside,sym⟩ := ih
    constructor
    · intro i hi
      have h := layer_step tail c i
      have L := cumulative_clip w m outside (i-c)
      have R := cumulative_clip w m outside (i+1)
      rw [Nat.min_eq_right (by omega)] at L R
      change ways (c::tail) i + weightBefore w (i-c) = weightBefore w (i+1) at h
      omega
    · intro i hi
      let j:=c+m-i
      have p := opposite_cdf w m (j+1) (i-c) outside sym (by dsimp [j]; omega)
      have q := opposite_cdf w m (j-c) (i+1) outside sym (by dsimp [j]; omega)
      have e := layer_step tail c i
      have f := layer_step tail c j
      change ways (c::tail) i + weightBefore w (i-c) = weightBefore w (i+1) at e
      change ways (c::tail) j + weightBefore w (j-c) = weightBefore w (j+1) at f
      change ways (c::tail) j = _
      omega

#print axioms layer_step
#print axioms ways_symmetry
end ShrincsGolfCandidate.Caps2833.WotsRank
end
