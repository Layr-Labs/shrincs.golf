import ShrincsGolfCandidate.F5_2871.JointCode
import ShrincsGolfCandidate.F5_2871.JointCover

/-!
# S 2843 `pack_sig`: the joint index as the sign program computes it ([joint])

`ps43_tail` reads the JS word `w = jsWords[k0 <<< 10 ||| k1 <<< 5 ||| k2]` (`k_l = c_l >>> 18`), fails when
`k3 ≥ w >>> 16`, and otherwise sends `j = (w mod 2^16) + k3`. Under the per-layer caps (`c0, c1, c2 < 2^23`,
`c3 < 2^22`):
- `js_hi`, `js_lo`: `w / 2^16 = col k0 k1 k2` and `w mod 2^16 = pre colI idx` (the column start);
- `specJointOK_iff_col`: `Spec.JointOK c = true ↔ k3 < col k0 k1 k2` (the machine's branch);
- `jointRank_eq_js`: if `Spec.JointOK c`, `JointCode.jointRank (jointK c) = (w mod 2^16) + k3` (the encoder's `j`).
-/

namespace ShrincsGolfCandidate.F5_2871.PackSigJoint

open ShrincsGolfCandidate.F5_2871.JointNumerics
open ShrincsGolfCandidate.F5_2871.JointCover

/-- The JS word of the prefix `(a, b, c)` (as the image stores it; `0` out of range). -/
def jsWord (a b c : Nat) : Nat := jsWords.getD (jsIndex a b c) 0

theorem jsWord_eq (a b c : Nat) (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    jsWord a b c = pre colI (jsIndex a b c) + col a b c * 65536 := by
  unfold jsWord
  rw [List.getD_eq_getElem?_getD, jsWords_get a b c ha hb hc, Option.getD_some]

theorem js_hi (a b c : Nat) (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    jsWord a b c / 65536 = col a b c := by
  rw [jsWord_eq a b c ha hb hc, Nat.add_mul_div_right _ _ (by decide : 0 < 65536),
    Nat.div_eq_of_lt (js_start_lt a b c ha hb hc), Nat.zero_add]

theorem js_lo (a b c : Nat) (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    jsWord a b c % 65536 = pre colI (jsIndex a b c) := by
  rw [jsWord_eq a b c ha hb hc, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (js_start_lt a b c ha hb hc)]

theorem jsWord_lt (a b c : Nat) (ha : a < 32) (hb : b < 32) (hc : c < 32) : jsWord a b c < 2 ^ 32 := by
  have h1 := js_start_lt a b c ha hb hc
  have h2 := col_le a b c
  rw [jsWord_eq a b c ha hb hc]
  omega

/-- The high parts of capped counters are in the JS box. -/
theorem k_lt (c : Nat) (h : c < 2 ^ 23) : c / 2 ^ 18 < 32 := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc c < 2 ^ 23 := h
    _ = 32 * 2 ^ 18 := by norm_num

theorem k3_lt (c : Nat) (h : c < 2 ^ 22) : c / 2 ^ 18 < 16 := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  calc c < 2 ^ 22 := h
    _ = 16 * 2 ^ 18 := by norm_num

/-- `Spec.JointOK` of capped counters is `JointCover.JointOK` of their high parts. -/
theorem specJointOK_iff_cover (c0 c1 c2 c3 : Nat) (h0 : c0 < 2 ^ 23) (h1 : c1 < 2 ^ 23) (h2 : c2 < 2 ^ 23)
    (h3 : c3 < 2 ^ 22) :
    Spec.JointOK c0 c1 c2 c3 = true ↔
      JointCover.JointOK (c0 / 2 ^ 18, c1 / 2 ^ 18, c2 / 2 ^ 18, c3 / 2 ^ 18) := by
  have ha := k_lt c0 h0
  have hb := k_lt c1 h1
  have hc := k_lt c2 h2
  have hd := k3_lt c3 h3
  unfold Spec.JointOK JointCover.JointOK W0 W1 W2 W3 THETA
  simp only [Spec.JOINT_LOW_BITS, Spec.JOINT_THETA, decide_eq_true_eq]
  constructor
  · intro hw; exact ⟨ha, hb, hc, hd, hw⟩
  · rintro ⟨-, -, -, -, hw⟩; exact hw

/-- The machine's branch: `Spec.JointOK` of capped counters iff `k3 < col k0 k1 k2` (`= jsWord / 2^16`). -/
theorem specJointOK_iff_col (c0 c1 c2 c3 : Nat) (h0 : c0 < 2 ^ 23) (h1 : c1 < 2 ^ 23) (h2 : c2 < 2 ^ 23)
    (h3 : c3 < 2 ^ 22) :
    Spec.JointOK c0 c1 c2 c3 = true ↔ c3 / 2 ^ 18 < col (c0 / 2 ^ 18) (c1 / 2 ^ 18) (c2 / 2 ^ 18) := by
  rw [specJointOK_iff_cover c0 c1 c2 c3 h0 h1 h2 h3, jointOK_iff]
  have ha := k_lt c0 h0
  have hb := k_lt c1 h1
  have hc := k_lt c2 h2
  constructor
  · rintro ⟨-, -, -, h⟩; exact h
  · intro h; exact ⟨ha, hb, hc, h⟩

/-- The two joint lists (JointCode's, by `jointCol`; JointNumerics', by `col`) are the same list. -/
theorem jointCol_eq_col (a b c : Nat) (ha : a < 32) (hb : b < 32) (hc : c < 32) :
    JointCode.jointCol a b c = col a b c := by
  unfold JointCode.jointCol col W0 W1 W2 W3 THETA
  simp only [ha, hb, hc, if_true, Spec.JOINT_THETA]

theorem jointList_same : JointCode.jointList = JointNumerics.jointList := by
  unfold JointCode.jointList JointNumerics.jointList
  refine List.flatMap_congr fun a ha => List.flatMap_congr fun b hb => List.flatMap_congr fun c hc => ?_
  rw [List.mem_range] at ha hb hc
  rw [jointCol_eq_col a b c ha hb hc]

/-- The encoder's joint index is the machine's `(jsWord mod 2^16) + k3`. -/
theorem jointRank_eq_js (c0 c1 c2 c3 : Nat) (h0 : c0 < 2 ^ 23) (h1 : c1 < 2 ^ 23) (h2 : c2 < 2 ^ 23)
    (h3 : c3 < 2 ^ 22) (hok : Spec.JointOK c0 c1 c2 c3 = true) :
    JointCode.jointRank (JointCode.jointK c0 c1 c2 c3) =
      jsWord (c0 / 2 ^ 18) (c1 / 2 ^ 18) (c2 / 2 ^ 18) % 65536 + c3 / 2 ^ 18 := by
  have hk := (specJointOK_iff_cover c0 c1 c2 c3 h0 h1 h2 h3).1 hok
  have hget := getElem?_rank _ hk
  have hr : rank (c0 / 2 ^ 18, c1 / 2 ^ 18, c2 / 2 ^ 18, c3 / 2 ^ 18) =
      jsWord (c0 / 2 ^ 18) (c1 / 2 ^ 18) (c2 / 2 ^ 18) % 65536 + c3 / 2 ^ 18 := rfl
  rw [← hr]
  have hK : JointCode.jointK c0 c1 c2 c3 = (c0 / 2 ^ 18, c1 / 2 ^ 18, c2 / 2 ^ 18, c3 / 2 ^ 18) := rfl
  rw [hK]
  unfold JointCode.jointRank
  rw [jointList_same]
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 hget
  have hnd : JointNumerics.jointList.Nodup := jointList_same ▸ JointCode.jointList_nodup
  have hidx := hnd.idxOf_getElem _ hl
  rw [he] at hidx
  exact hidx

end ShrincsGolfCandidate.F5_2871.PackSigJoint
