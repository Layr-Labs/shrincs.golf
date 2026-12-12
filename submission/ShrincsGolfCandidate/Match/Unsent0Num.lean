import ShrincsGolfCandidate.Match.SignerCaps

/-!
# A few-time top that offers its pairs (`Unsent0Num.lean`)

The few-time top below a leaf of layer 0 offers up to `M0` top pairs to the message hash of that leaf.
`M0`, `R0`, `bits0`, `caps0` match `SkelParams` (kind 4), so `top0` is the signer's `ftsShape` (`top0_eq`).
-/

set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Signer.U0

open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer
open ShrincsGolfCandidate.Match (Shp errF errG)
open ShrincsGolfCandidate.Match.Caps

/-- Offers; nonce range. -/
def M0 : Nat := 955869
def R0 : Nat := 122

/-- Matched bits and list caps at depth 1, 2, ... -/
def bits0 : List Nat := [6, 9, 9, 3, 3]
def caps0 : List Nat := [8076, 2151, 1155, 122, 60]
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

/-- **Short lists and twins**: at most `2 ^ -42`, for 16, 32 and 64 owners (from `SignerCaps`). -/
theorem err0 {u : Nat} (h4 : 4 ≤ u) (h7 : u < 7) : errF (1 / 2 ^ 126) (shp (top0 u)) ≤ 1 / 2 ^ 42 := by
  rw [top0_eq u h7 h4]
  interval_cases u
  exacts [err_fts4, err_fts5, err_fts6]

end ShrincsGolfCandidate.S2769.Signer.U0
