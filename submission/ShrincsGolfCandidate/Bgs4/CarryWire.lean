import ShrincsGolfCandidate.Bgs4.Params

/-! Canonical PR334 wire with the high two bytes of the final lo121 field carried
by H_MSG. There are no padding bits or unused SMALL limbs in this chassis. -/
namespace ShrincsGolfCandidate.Bgs4.CarryWire

open ShrincsGolf ShrincsGolfCandidate.Bgs4

abbrev Compact := Bytes 2890
abbrev Full := Bytes S_BYTES

def widen (c : BitVec 16) (w : Compact) : Full := (c ++ w).cast (by decide)
def compact (s : Full) : Compact := s.extractLsb' 0 23120
def Normalized (_s : Full) : Prop := True
def carry (s : Full) : BitVec 16 := s.extractLsb' 23120 16

theorem widen_bit (c : BitVec 16) (w : Compact) (i : Nat) :
    (widen c w).getLsbD i = if i < 23120 then w.getLsbD i else c.getLsbD (i - 23120) := by
  simp only [widen, BitVec.getLsbD_cast, BitVec.getLsbD_append]

theorem compact_bit (s : Full) (i : Nat) :
    (compact s).getLsbD i = if i < 23120 then s.getLsbD i else false := by
  simp only [compact, BitVec.getLsbD_extractLsb', Nat.zero_add]
  split <;> simp_all

@[simp] theorem compact_widen (c : BitVec 16) (w : Compact) : compact (widen c w) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [compact_bit, if_pos hi, widen_bit, if_pos hi]

@[simp] theorem carry_widen (c : BitVec 16) (w : Compact) : carry (widen c w) = c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [carry, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  rw [widen_bit, if_neg (by omega)]
  simp

theorem normalized_widen (c : BitVec 16) (w : Compact) : Normalized (widen c w) := trivial

theorem widen_compact (s : Full) (_hs : Normalized s) : widen (carry s) (compact s) = s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi' : i < 23136 := hi
  rw [widen_bit]
  by_cases h : i < 23120
  · rw [if_pos h, compact_bit, if_pos h]
  · rw [if_neg h]
    simp only [carry, BitVec.getLsbD_extractLsb', show i - 23120 < 16 by omega,
      decide_true, Bool.true_and, show 23120 + (i - 23120) = i by omega]

theorem widen_injective (c : BitVec 16) : Function.Injective (widen c) := by
  intro a b h
  have := congrArg compact h
  simpa only [compact_widen] using this

theorem widen_eq_iff (c : BitVec 16) (w : Compact) (s : Full) :
    widen c w = s ↔ Normalized s ∧ carry s = c ∧ compact s = w := by
  constructor
  · rintro rfl
    exact ⟨normalized_widen c w, carry_widen c w, compact_widen c w⟩
  · rintro ⟨hn, hc, hw⟩
    rw [← hc, ← hw]
    exact widen_compact s hn

def skeleton (s : Full) : Full := widen 0 (compact s)
def restore (c : BitVec 16) (s : Full) : Full := widen c (compact s)

@[simp] theorem compact_skeleton (s : Full) : compact (skeleton s) = compact s := by
  simp [skeleton]
@[simp] theorem carry_skeleton (s : Full) : carry (skeleton s) = 0 := by simp [skeleton]
theorem normalized_skeleton (s : Full) : Normalized (skeleton s) := trivial
@[simp] theorem skeleton_skeleton (s : Full) : skeleton (skeleton s) = skeleton s := by
  simp only [skeleton, compact_widen]
theorem skeleton_eq_self_iff (s : Full) : skeleton s = s ↔ Normalized s ∧ carry s = 0 := by
  rw [skeleton, widen_eq_iff]; simp
theorem restore_skeleton (s : Full) (hn : Normalized s) : restore (carry s) (skeleton s) = s := by
  unfold restore
  rw [compact_skeleton]
  exact widen_compact s hn
@[simp] theorem skeleton_restore (c : BitVec 16) (s : Full) : skeleton (restore c s) = skeleton s := by
  simp only [skeleton, restore, compact_widen]

end ShrincsGolfCandidate.Bgs4.CarryWire
