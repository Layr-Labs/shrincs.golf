import ShrincsGolfCandidate.Bgs4.WidthCounter

namespace ShrincsGolfCandidate.Bgs4.WidthBits

/-- A set flag means that this physical slot omits its zero 129th bit. -/
def lanes : List Bool → Nat
  | [] => 0
  | true :: bs => lanes bs
  | false :: bs => lanes bs + 1

/-- Compress a low-first little-endian mask of slot high bits. -/
def gather : List Bool → Nat → Nat
  | [], _ => 0
  | true :: bs, v => gather bs (v/2)
  | false :: bs, v => v%2 + 2*gather bs (v/2)

def scatter : List Bool → Nat → Nat
  | [], _ => 0
  | true :: bs, v => 2*scatter bs v
  | false :: bs, v => v%2 + 2*scatter bs (v/2)

def clean : List Bool → Nat → Prop
  | [], v => v=0
  | true :: bs, v => v%2=0 ∧ clean bs (v/2)
  | false :: bs, v => clean bs (v/2)

instance decClean (mask : List Bool) (v : Nat) : Decidable (clean mask v) := by
  induction mask generalizing v with
  | nil => exact inferInstanceAs (Decidable (v=0))
  | cons b bs ih =>
    cases b
    · exact ih _
    · letI := ih (v/2)
      exact inferInstanceAs (Decidable (v%2=0 ∧ clean bs (v/2)))

theorem lanes_le_length (bs : List Bool) : lanes bs ≤ bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp only [lanes,List.length_cons] <;> omega

theorem gather_lt (bs : List Bool) (n : Nat) : gather bs n < 2^lanes bs := by
  induction bs generalizing n with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih =>
    specialize ih (n/2)
    cases b <;> simp only [gather,lanes,pow_succ] <;> omega

theorem scatter_lt (bs : List Bool) (n : Nat) : scatter bs n < 2^bs.length := by
  induction bs generalizing n with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih =>
    have h1 := ih n; have h2 := ih (n/2)
    cases b <;> simp only [scatter,List.length_cons,pow_succ] <;> omega

theorem clean_scatter (bs : List Bool) (n : Nat) : clean bs (scatter bs n) := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · change clean bs ((n%2+2*scatter bs (n/2))/2)
      rw [show (n%2+2*scatter bs (n/2))/2 = scatter bs (n/2) by omega]
      exact ih _
    · change (2*scatter bs n)%2=0 ∧ clean bs ((2*scatter bs n)/2)
      simp [ih]

theorem scatter_gather (bs : List Bool) (n : Nat) (hc : clean bs n) : scatter bs (gather bs n) = n := by
  induction bs generalizing n with
  | nil => exact hc.symm
  | cons b bs ih =>
    cases b
    · change (n%2+2*gather bs (n/2))%2 + 2*scatter bs ((n%2+2*gather bs (n/2))/2)=n
      rw [show (n%2+2*gather bs (n/2))%2=n%2 by omega,
          show (n%2+2*gather bs (n/2))/2=gather bs (n/2) by omega,ih (n/2) hc]
      omega
    · change 2*scatter bs (gather bs (n/2))=n
      obtain ⟨hh,ht⟩ := hc
      rw [ih _ ht]; omega

theorem gather_scatter (bs : List Bool) (n : Nat) (hn : n < 2^lanes bs) : gather bs (scatter bs n) = n := by
  induction bs generalizing n with
  | nil => change n < 1 at hn; change 0=n; omega
  | cons b bs ih =>
    cases b
    · change n < 2^(lanes bs+1) at hn
      rw [pow_succ] at hn
      change (n%2+2*scatter bs (n/2))%2 + 2*gather bs ((n%2+2*scatter bs (n/2))/2)=n
      rw [show (n%2+2*scatter bs (n/2))%2=n%2 by omega,
          show (n%2+2*scatter bs (n/2))/2=scatter bs (n/2) by omega,ih _ (by omega)]
      omega
    · change gather bs ((2*scatter bs n)/2) = n
      rw [Nat.mul_div_cancel_left _ (by decide)]
      exact ih _ hn

end ShrincsGolfCandidate.Bgs4.WidthBits
