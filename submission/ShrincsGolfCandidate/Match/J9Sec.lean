-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CodeWJ9Prices

/-! Match both first-column tables with the checked change of basis.
The second column uses 22 ordered triples for each of the product
and support prices. The comparison for one triple packs every
retained pair of visitor counts at 256-bit spacing. -/
namespace ShrincsGolfCandidate.J9.Adjust.Bands.Tab
open Pair54.Row.Live.Pairs.Early.Collect
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

theorem agree2 : First.agrees 2 (left 2) = true := by decide +kernel
theorem agree0 : First.agrees 0 (left 0) = true := by decide +kernel
theorem mirror2 : First.mirror (right 2) = true := by decide +kernel
theorem mirror0 : First.mirror (right 0) = true := by decide +kernel

theorem signed_of_triangles (lo : First.Triangle 2 (right 2))
    (hi : First.Triangle 0 (right 0)) : Stride91.SignedCoverage :=
  signed_of_ranks
    (First.tables (.inr rfl) (positiveLeft 2) (fun a _ _ => positiveRight 2 a) agree2 mirror2 lo)
    (First.tables (.inl rfl) (positiveLeft 0) (fun a _ _ => positiveRight 0 a) agree0 mirror0 hi)

end ShrincsGolfCandidate.J9.Adjust.Bands.Tab

namespace ShrincsGolfCandidate.J9
open ShrincsGolf S2769.Red S2795.Transfer Adjust.Bands

theorem ideal_secure_j9_of_triangles (lo : First.Triangle 2 (Tab.right 2))
    (hi : First.Triangle 0 (Tab.right 0)) :
    IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_signed (Tab.signed_of_triangles lo hi)

end ShrincsGolfCandidate.J9

namespace ShrincsGolfCandidate.J9.Adjust.Bands.Mask
open Pair54.Row.Live.Pairs.Early Pair54.Row.Live.Pairs.Early.Collect
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem small_right (k : ℕ) : Small (Tab.right k) := by
  intro p q r a d
  unfold Tab.right
  dsimp only
  rw [Int.abs_natCast]
  exact_mod_cast (Nat.mod_lt _ (by decide : 0 < 2^104)).le.trans (by decide : 2^104 ≤ 2^220)

private theorem check0_110 : test (Tab.right 0) 0 1 1 0 = true := by decide +kernel
private theorem check0_111 : test (Tab.right 0) 0 1 1 1 = true := by decide +kernel
private theorem check0_112 : test (Tab.right 0) 0 1 1 2 = true := by decide +kernel
private theorem check0_113 : test (Tab.right 0) 0 1 1 3 = true := by decide +kernel
private theorem check0_114 : test (Tab.right 0) 0 1 1 4 = true := by decide +kernel
private theorem check0_120 : test (Tab.right 0) 0 1 2 0 = true := by decide +kernel
private theorem check0_121 : test (Tab.right 0) 0 1 2 1 = true := by decide +kernel
private theorem check0_122 : test (Tab.right 0) 0 1 2 2 = true := by decide +kernel
private theorem check0_123 : test (Tab.right 0) 0 1 2 3 = true := by decide +kernel
private theorem check0_130 : test (Tab.right 0) 0 1 3 0 = true := by decide +kernel
private theorem check0_131 : test (Tab.right 0) 0 1 3 1 = true := by decide +kernel
private theorem check0_132 : test (Tab.right 0) 0 1 3 2 = true := by decide +kernel
private theorem check0_140 : test (Tab.right 0) 0 1 4 0 = true := by decide +kernel
private theorem check0_141 : test (Tab.right 0) 0 1 4 1 = true := by decide +kernel
private theorem check0_150 : test (Tab.right 0) 0 1 5 0 = true := by decide +kernel
private theorem check0_220 : test (Tab.right 0) 0 2 2 0 = true := by decide +kernel
private theorem check0_221 : test (Tab.right 0) 0 2 2 1 = true := by decide +kernel
private theorem check0_222 : test (Tab.right 0) 0 2 2 2 = true := by decide +kernel
private theorem check0_230 : test (Tab.right 0) 0 2 3 0 = true := by decide +kernel
private theorem check0_231 : test (Tab.right 0) 0 2 3 1 = true := by decide +kernel
private theorem check0_240 : test (Tab.right 0) 0 2 4 0 = true := by decide +kernel
private theorem check0_330 : test (Tab.right 0) 0 3 3 0 = true := by decide +kernel

theorem checked0 : Checks 0 (Tab.right 0) := by
  intro p q z hp hpq hu
  have up : p ≤ 3 := by omega
  have uq : q ≤ 6-p := by omega
  have uz : z ≤ 6-p-q := by omega
  interval_cases p <;> interval_cases q <;> interval_cases z
  · exact check0_110
  · exact check0_111
  · exact check0_112
  · exact check0_113
  · exact check0_114
  · exact check0_120
  · exact check0_121
  · exact check0_122
  · exact check0_123
  · exact check0_130
  · exact check0_131
  · exact check0_132
  · exact check0_140
  · exact check0_141
  · exact check0_150
  · exact check0_220
  · exact check0_221
  · exact check0_222
  · exact check0_230
  · exact check0_231
  · exact check0_240
  · exact check0_330
private theorem check2_110 : test (Tab.right 2) 2 1 1 0 = true := by decide +kernel
private theorem check2_111 : test (Tab.right 2) 2 1 1 1 = true := by decide +kernel
private theorem check2_112 : test (Tab.right 2) 2 1 1 2 = true := by decide +kernel
private theorem check2_113 : test (Tab.right 2) 2 1 1 3 = true := by decide +kernel
private theorem check2_114 : test (Tab.right 2) 2 1 1 4 = true := by decide +kernel
private theorem check2_120 : test (Tab.right 2) 2 1 2 0 = true := by decide +kernel
private theorem check2_121 : test (Tab.right 2) 2 1 2 1 = true := by decide +kernel
private theorem check2_122 : test (Tab.right 2) 2 1 2 2 = true := by decide +kernel
private theorem check2_123 : test (Tab.right 2) 2 1 2 3 = true := by decide +kernel
private theorem check2_130 : test (Tab.right 2) 2 1 3 0 = true := by decide +kernel
private theorem check2_131 : test (Tab.right 2) 2 1 3 1 = true := by decide +kernel
private theorem check2_132 : test (Tab.right 2) 2 1 3 2 = true := by decide +kernel
private theorem check2_140 : test (Tab.right 2) 2 1 4 0 = true := by decide +kernel
private theorem check2_141 : test (Tab.right 2) 2 1 4 1 = true := by decide +kernel
private theorem check2_150 : test (Tab.right 2) 2 1 5 0 = true := by decide +kernel
private theorem check2_220 : test (Tab.right 2) 2 2 2 0 = true := by decide +kernel
private theorem check2_221 : test (Tab.right 2) 2 2 2 1 = true := by decide +kernel
private theorem check2_222 : test (Tab.right 2) 2 2 2 2 = true := by decide +kernel
private theorem check2_230 : test (Tab.right 2) 2 2 3 0 = true := by decide +kernel
private theorem check2_231 : test (Tab.right 2) 2 2 3 1 = true := by decide +kernel
private theorem check2_240 : test (Tab.right 2) 2 2 4 0 = true := by decide +kernel
private theorem check2_330 : test (Tab.right 2) 2 3 3 0 = true := by decide +kernel

theorem checked2 : Checks 2 (Tab.right 2) := by
  intro p q z hp hpq hu
  have up : p ≤ 3 := by omega
  have uq : q ≤ 6-p := by omega
  have uz : z ≤ 6-p-q := by omega
  interval_cases p <;> interval_cases q <;> interval_cases z
  · exact check2_110
  · exact check2_111
  · exact check2_112
  · exact check2_113
  · exact check2_114
  · exact check2_120
  · exact check2_121
  · exact check2_122
  · exact check2_123
  · exact check2_130
  · exact check2_131
  · exact check2_132
  · exact check2_140
  · exact check2_141
  · exact check2_150
  · exact check2_220
  · exact check2_221
  · exact check2_222
  · exact check2_230
  · exact check2_231
  · exact check2_240
  · exact check2_330

theorem ranks2 (v : Valid 2 (rate 2)) : First.Triangle 2 (Tab.right 2) :=
  verified (small_right 2) checked2 v

theorem ranks0 (v : Valid 0 (rate 0)) : First.Triangle 0 (Tab.right 0) :=
  verified (small_right 0) checked0 v

end ShrincsGolfCandidate.J9.Adjust.Bands.Mask

namespace ShrincsGolfCandidate.J9
open ShrincsGolf S2769.Red S2795.Transfer Adjust.Bands

theorem ideal_secure_j9_of_prices (lo : Mask.Valid 2 (Mask.rate 2))
    (hi : Mask.Valid 0 (Mask.rate 0)) :
    IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_triangles (Mask.ranks2 lo) (Mask.ranks0 hi)

end ShrincsGolfCandidate.J9

namespace ShrincsGolfCandidate.J9
open S2769.Red S2795.Transfer Adjust.Bands

theorem Stride91.winBillJ9Signed : Stride91.SignedCoverage :=
  Tab.signed_of_triangles (Mask.ranks2 Mask.valid2) (Mask.ranks0 Mask.valid0)

/-- Security of the 91-bit stride programs for the full adaptive game. -/
theorem ideal_secure_j9 : IdealSecure (sizes := Sizes69) idealProgram :=
  ideal_secure_j9_of_signed Stride91.winBillJ9Signed

end ShrincsGolfCandidate.J9
