import Init

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.WotsRank
set_option autoImplicit false
set_option maxRecDepth 8192

/-- Left endpoint of a half-open bucket interval, including zero-sized buckets. -/
def weightBefore (weight : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => weightBefore weight k + weight k

theorem monotone_prefix (w : Nat → Nat) {a b : Nat} (h : a ≤ b) :
    weightBefore w a ≤ weightBefore w b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => simp only [weightBefore]; omega

/-- One step uses the upper midpoint, exactly as the linked unrank routine does. -/
def search (p : Nat → Nat) (r : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi+1)/2
      if p mid ≤ r then search p r fuel mid hi
      else search p r fuel lo (mid-1)
    else lo

theorem search_interval (p : Nat → Nat) (r : Nat) (fuel lo hi : Nat)
    (ord : lo ≤ hi) (width : hi-lo < 2^fuel)
    (lower : p lo ≤ r) (upper : r < p (hi+1)) :
    let i := search p r fuel lo hi
    lo ≤ i ∧ i ≤ hi ∧ p i ≤ r ∧ r < p (i+1) := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [Nat.pow_zero] at width
    have e : hi = lo := by omega
    subst hi
    exact ⟨Nat.le_refl _,Nat.le_refl _,lower,upper⟩
  | succ k ih =>
    simp only [Nat.pow_succ] at width
    simp only [search]
    split
    next less =>
      let m := (lo+hi+1)/2
      have bounds : lo < m ∧ m ≤ hi := by dsimp [m]; omega
      change let i := if p m ≤ r then search p r k m hi else search p r k lo (m-1); lo ≤ i ∧ i ≤ hi ∧ p i ≤ r ∧ r < p (i+1)
      split
      next h =>
        have small : hi-m < 2^k := by dsimp [m]; omega
        obtain ⟨a,b,c,d⟩ := ih m hi bounds.2 small h upper
        exact ⟨by omega,b,c,d⟩
      next h =>
        have small : m-1-lo < 2^k := by dsimp [m]; omega
        have hh : r < p (m-1+1) := by rw [show m-1+1=m by omega]; omega
        obtain ⟨a,b,c,d⟩ := ih lo (m-1) (by omega) small lower hh
        exact ⟨a,by omega,c,d⟩
    next closed =>
      have e : hi=lo := by omega
      subst hi
      exact ⟨Nat.le_refl _,Nat.le_refl _,lower,upper⟩

theorem bucket_unique (w : Nat → Nat) {a b r : Nat}
    (al : weightBefore w a ≤ r) (ar : r < weightBefore w (a+1))
    (bl : weightBefore w b ≤ r) (br : r < weightBefore w (b+1)) : a=b := by
  by_cases h : a<b
  · have := monotone_prefix w (show a+1≤b by omega)
    omega
  by_cases h' : b<a
  · have := monotone_prefix w (show b+1≤a by omega)
    omega
  omega

def ways : List Nat → Nat → Nat
  | [], mass => if mass = 0 then 1 else 0
  | cap::tail, mass => weightBefore (fun d => ways tail (mass-d)) (min cap mass+1)

def unrank (fuel : Nat) : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | cap::tail, mass, rank =>
    let p := weightBefore (fun d => ways tail (mass-d))
    let digit := search p rank fuel 0 (min cap mass)
    digit :: unrank fuel tail (mass-digit) (rank-p digit)

def valid : List Nat → List Nat → Prop
  | [], [] => True
  | cap::caps, digit::digits => digit ≤ cap ∧ valid caps digits
  | _, _ => False

theorem unrank_valid (fuel : Nat) (caps : List Nat) (mass rank : Nat)
    (capBound : ∀ c ∈ caps, c < 2^fuel) (inside : rank < ways caps mass) :
    let ds := unrank fuel caps mass rank
    valid caps ds ∧ ds.length = caps.length ∧ ds.sum = mass := by
  induction caps generalizing mass rank with
  | nil =>
    simp only [ways] at inside
    split at inside <;> simp_all [valid,unrank]
  | cons cap tail ih =>
    let w := fun d => ways tail (mass-d)
    let p := weightBefore w
    let d := search p rank fuel 0 (min cap mass)
    have less : min cap mass < 2^fuel :=
      Nat.lt_of_le_of_lt (Nat.min_le_left ..) (capBound cap (by simp))
    have top : rank < p (min cap mass+1) := inside
    obtain ⟨_,bound,left,right⟩ := search_interval p rank fuel 0 (min cap mass)
      (Nat.zero_le _) (by simpa using less) (Nat.zero_le _) top
    change d ≤ min cap mass at bound
    change p d ≤ rank at left
    change rank < p d + ways tail (mass-d) at right
    have tailResult := ih (mass-d) (rank-p d) (fun c h => capBound c (by simp [h])) (by omega)
    let rest := unrank fuel tail (mass-d) (rank-p d)
    change valid tail rest ∧ rest.length = tail.length ∧ rest.sum = mass-d at tailResult
    obtain ⟨vr,lr,sr⟩ := tailResult
    change (d ≤ cap ∧ valid tail rest) ∧ rest.length+1 = tail.length+1 ∧ d+rest.sum = mass
    have c := Nat.le_trans bound (Nat.min_le_left cap mass)
    have m := Nat.le_trans bound (Nat.min_le_right cap mass)
    exact ⟨⟨c,vr⟩,by omega,by omega⟩

#print axioms search_interval
#print axioms bucket_unique
#print axioms unrank_valid
end ShrincsGolfCandidate.Caps2833.WotsRank
