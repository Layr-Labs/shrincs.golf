import ShrincsGolfCandidate.Match.SignerCaps

/-!
# A few-time top that offers its pairs (`Unsent0Num.lean`)

Trial numbers for leaving out the counter of layer 0: the few-time top below a leaf of layer 0 offers up to `M0` top pairs to the message hash of that leaf.
`M0` is the counter cap `CR 0` of the 2,758 sheet (`Next60Num`) plus 100; with the matched bits, list caps and nonce range of `SkelParams` (`M0_eq`), so `top0` is the signer's `ftsShape` (`top0_eq`).
-/

set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Signer.U0

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.Match (Shp errF errG)
open ShrincsGolfCandidate.Match.Caps

/-- Offers; nonce range. -/
def M0 : Nat := 605421
def R0 : Nat := 114

/-- Matched bits and list caps at depth 1, 2, ... -/
def bits0 : List Nat := [6, 9, 9, 4, 4]
def caps0 : List Nat := [6308, 1891, 1077, 156, 75]
/-- The numbers of the few-time top in `SkelParams` (kind 4). -/
theorem M0_eq : M0 = mTop 4 ∧ R0 = mNonce 4 ∧ bits0 = mBits 4 ∧ caps0 = mCaps 4 := by decide

/-- Shape with `m` levels below a node of depth `d`; as `shape 4`. -/
def shape0 : Nat → Nat → Tr
  | 0, _ => .tip R0
  | m + 1, d => .join (if m = 0 then 3 else bits0.getD d 0) (if d = 0 then M0 else caps0.getD (d - 1) 1) (shape0 m (d + 1)) (shape0 m (d + 1))
/-- The top with `2 ^ u` owners. -/
def top0 (u : Nat) : Tr := shape0 u 0
/-- It is the signer's few-time top `ftsShape` (`SkelScheme`). -/
theorem top0_eq : ∀ u < 7, 4 ≤ u → top0 u = ftsShape u := by decide +kernel

theorem ok0 : ∀ u < 7, 4 ≤ u → okb 0 0 (top0 u) u = true := by decide +kernel
/-- The whole search fits in a stream of `2 ^ 21` answers. -/
theorem times0 : ∀ u < 7, 4 ≤ u → M0 + (top0 u).hard ≤ 2 ^ 21 := by decide +kernel

theorem c0 : jt (1 / 2 ^ 126) 6 6308 605421 ≤ 1 / 2 ^ 36 := s4_0
theorem c1 : jt (1 / 2 ^ 126) 9 1891 6308 ≤ 1 / 2 ^ 36 := s4_1
theorem c2 : jt (1 / 2 ^ 126) 9 1077 1891 ≤ 1 / 2 ^ 36 := s4_2
theorem c3 : jt (1 / 2 ^ 126) 4 156 1077 ≤ 1 / 2 ^ 36 := s4_3
theorem c4 : jt (1 / 2 ^ 126) 4 75 156 ≤ 1 / 2 ^ 36 := s4_4
theorem t75 : jt (1 / 2 ^ 126) 3 114 75 ≤ 1 / 2 ^ 80 := s4_t75
theorem t156 : jt (1 / 2 ^ 126) 3 114 156 ≤ 1 / 2 ^ 80 := s4_t156
theorem t1077 : jt (1 / 2 ^ 126) 3 114 1077 ≤ 1 / 2 ^ 36 := s4_t1077

/-- **Short lists and twins**: at most `2 ^ -31`, for 16, 32 and 64 owners. -/
theorem err0 {u : Nat} (h4 : 4 ≤ u) (h7 : u < 7) : errF (1 / 2 ^ 126) (shp (top0 u)) ≤ 1 / 2 ^ 31 := by
  have key : ∀ x ∈ [(6, 6308, 605421, 2 ^ 164), (9, 1891, 6308, 2 ^ 164), (9, 1077, 1891, 2 ^ 164), (4, 156, 1077, 2 ^ 164), (4, 75, 156, 2 ^ 164), (3, 114, 75, 2 ^ 120), (3, 114, 156, 2 ^ 120), (3, 114, 1077, 2 ^ 164)],
      jt (1 / 2 ^ 126) x.1 x.2.1 x.2.2.1 ≤ ((x.2.2.2 : Nat) : ℝ) / 2 ^ 200 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨c0.trans (by norm_num), c1.trans (by norm_num), c2.trans (by norm_num), c3.trans (by norm_num), c4.trans (by norm_num), t75.trans (by norm_num), t156.trans (by norm_num), t1077.trans (by norm_num)⟩
  interval_cases u
  · exact (errF_le (1 / 2 ^ 126) _ key _ (15 * 2 ^ 164) (by decide +kernel)).trans (by norm_num)
  · exact (errF_le (1 / 2 ^ 126) _ key _ (15 * 2 ^ 164 + 16 * 2 ^ 120) (by decide +kernel)).trans (by norm_num)
  · exact (errF_le (1 / 2 ^ 126) _ key _ (31 * 2 ^ 164 + 32 * 2 ^ 120) (by decide +kernel)).trans (by norm_num)

end ShrincsGolfCandidate.S2769.Signer.U0
