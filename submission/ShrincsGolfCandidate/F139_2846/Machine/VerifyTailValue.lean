import ShrincsGolfCandidate.F139_2846.Machine.TailLimbs

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyTailValue

open ShrincsGolfCandidate.F139_2846.Machine.TailLimbs

/-- An empty limb list is allowed at zero. At other lengths a normalized
    list has a nonzero leading limb unless it consists of one word. -/
def Normalized : List (BitVec 32) → Prop
  | [] | [_] => True
  | a :: _ :: _ => a ≠ 0#32

theorem trim_normalized (digits : List (BitVec 32)) : Normalized (trim digits) := by
  induction digits with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b rest =>
      by_cases h : a = 0#32
      · simpa only [trim, if_pos h] using ih
      · simpa only [trim, if_neg h, Normalized] using h

theorem trim_length_le (digits : List (BitVec 32)) : (trim digits).length ≤ digits.length := by
  induction digits with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => exact Nat.le_refl _
    | cons b rest =>
      by_cases h : a = 0#32
      · rw [trim, if_pos h]
        exact ih.trans (Nat.le_succ _)
      · rw [trim, if_neg h]

theorem trim_nonempty {digits : List (BitVec 32)} (h : digits ≠ []) : trim digits ≠ [] := by
  induction digits with
  | nil => exact False.elim (h rfl)
  | cons a rest ih =>
    cases rest with
    | nil => simp [trim]
    | cons b rest =>
      by_cases ha : a = 0#32
      · simpa only [trim, if_pos ha] using ih (by simp)
      · simp [trim, ha]

/-- A normalized value below (2^{32k}) needs at most (k) limbs when
    (k) is positive. -/
theorem length_le_of_lt (digits : List (BitVec 32)) (k : Nat) (hk : 0 < k)
    (hn : Normalized digits) (hv : limbValue digits < (2 ^ 32) ^ k) : digits.length ≤ k := by
  cases digits with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simpa
    | cons b rest =>
      by_contra! h
      have ha : a ≠ 0#32 := hn
      have hN : 1 ≤ a.toNat := by
        by_contra! hz
        apply ha
        apply BitVec.eq_of_toNat_eq
        change a.toNat = 0
        omega
      have hp : (2 ^ 32 : Nat) ^ k ≤ (2 ^ 32) ^ (b :: rest).length :=
        Nat.pow_le_pow_right (by decide) (by simp only [List.length_cons] at h ⊢; omega)
      have hm := Nat.mul_le_mul_right ((2 ^ 32 : Nat) ^ (b :: rest).length) hN
      rw [Nat.one_mul] at hm
      change a.toNat * (2 ^ 32) ^ (b :: rest).length + limbValue (b :: rest) < _ at hv
      omega

/-- Break a natural into the high-to-low words consumed by the divider. -/
def ofNat (x : Nat) : Nat → List (BitVec 32)
  | 0 => []
  | k + 1 => BitVec.ofNat 32 (x / (2 ^ 32) ^ k) :: ofNat x k

theorem ofNat_length (x k : Nat) : (ofNat x k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [ofNat, List.length_cons, ih]

theorem ofNat_value (x k : Nat) : limbValue (ofNat x k) = x % (2 ^ 32) ^ k := by
  induction k with
  | zero => simp only [limbValue, ofNat, pow_zero, Nat.mod_one]
  | succ k ih =>
    simp only [ofNat, limbValue, ofNat_length, ih, BitVec.toNat_ofNat]
    let base := (2 : Nat) ^ 32
    let scale := base ^ k
    change x / scale % base * scale + x % scale = x % (base ^ (k + 1))
    have hscale : 0 < scale := Nat.pow_pos (by decide)
    have hdecomp : x = (x / scale % base * scale + x % scale) + (base * scale) * (x / scale / base) := by
      calc
        x = x % scale + scale * (x / scale) := (Nat.mod_add_div x scale).symm
        _ = x % scale + scale * (x / scale % base + base * (x / scale / base)) :=
          congrArg (fun y => x % scale + scale * y) (Nat.mod_add_div (x / scale) base).symm
        _ = _ := by ring
    have hbound : x / scale % base * scale + x % scale < base * scale := by
      have h := Nat.mod_lt x hscale
      have h' := Nat.mod_lt (x / scale) (by decide : 0 < base)
      calc
        x / scale % base * scale + x % scale < (x / scale % base + 1) * scale := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_lt_add_left h _
        _ ≤ base * scale := Nat.mul_le_mul_right _ (by omega)
    conv_rhs => rw [pow_succ', hdecomp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbound]

theorem ofNat_get (x k i : Nat) (hi : i < k) :
    (ofNat x k)[i]'(by rw [ofNat_length]; exact hi) = BitVec.ofNat 32 (x / (2 ^ 32) ^ (k - (i + 1))) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      simp only [ofNat, List.getElem_cons_zero, Nat.zero_add, Nat.add_sub_cancel]
    | succ i =>
      have he : k + 1 - (i + 1 + 1) = k - (i + 1) := by omega
      simp only [ofNat, List.getElem_cons_succ, he]
      exact ih i (by omega)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyTailValue
