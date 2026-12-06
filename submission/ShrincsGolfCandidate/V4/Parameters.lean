import ShrincsGolf

/-!
# V4 parameter proposal (Model 8, relay of 2026-12-04)

This module records the *proposed* V4 constants identified by the Model 8 analysis
(see `/opt/data/work/shrincspl-tools/MODEL8_ANALYSIS.md` and the Model 8 section of
`NOTES_FOR_NEXT_MODEL.md`). It is a skeleton: it intentionally does NOT yet define
images or proofs, and `Solution.lean` still selects the accepted V3 baseline
(S = 2944). Flip `Solution.lean` to V4 only once the V4 modules compile and the
regression checks pass.

V4 keeps the V3 architecture (4-layer WOTS+C hypertree over an 8-round chained BGS-CC
few-time layer, 129-bit chain nodes, identical request framing) and changes only:

1. `BGS_DELTA'`: raise the H_MSG acceptance threshold from 152000 toward 2^31.
   The 32 low bits of H_MSG word0 are used by no decoded field; every bit of threshold
   converts wasted rejection probability into signer grind savings (FTS expected tries
   ~2^16.3 → ~2^2) and frees ~0.6 bits of signing-moment budget, and allows `ctrFts`
   to shrink from 25 bits toward ~12 bits (−1.6 signature bytes).
   Coupling to re-derive: `BgsOccupancy`'s normalization `HMSG_MULT = DELTA · 2^33`;
   the coverage claim becomes `#covered tuples ≤ 2^128 / (DELTA · 2^33)`.
2. Optional BGS edge-cap/sum retune (round verify cost = Σ_{d<L} c_d + Σe + L + 1;
   e.g. caps [3,4,4,5,6,6|9] with codeword sum 14 gives 49 instead of 60), keeping the
   factorized codeword spaces packable (per-52-bit-field product ≤ 2^13).
3. Optional drop of BGS round 7 (−97 signature bytes, −66 verify compressions).

Constraints that any V4 parameter set must re-satisfy (all validated in the analysis):

* License: `5024 * N_verify ≤ 4121 * S` for every verification run.
* Moment: `E[2^(16 * N_P / BUDGET_P)] ≤ 2^16`; every geometric grind source with
  acceptance probability `p` needs `p > 1 - 2^(-16 / BUDGET_SIGN) ≈ 2^-18.32`
  (below that the mgf is infinite and the statement fails).
* Completeness fuel: `2^ctrBits * p ≥ 266` (so 2^256 messages fail with prob ≤ 2^-128).
* Keygen: bottom-tree cost `N_3 * (l_3 * w_3 + cb_3) + (N_3 - 1) ≤ BUDGET_KEYGEN`.
-/

namespace ShrincsGolfCandidate.V4.Parameters

open ShrincsGolf

/-! ### Unchanged V3 structural constants -/

/-- Hypertree leaf count (BGS instance count). -/
def HT_TREES : Nat := 384 * 2 ^ 28

/-- Hypertree bit-shifts per layer. -/
def layerShift : Fin 4 → Nat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 9
  | ⟨2, _⟩ => 19
  | ⟨3, _⟩ => 28

/-- Leaves per hypertree tree (bottom layer is left-balanced: 384 ≤ 2^9). -/
def htN : Fin 4 → Nat
  | ⟨0, _⟩ => 512
  | ⟨1, _⟩ => 1024
  | ⟨2, _⟩ => 512
  | ⟨3, _⟩ => 384

/-- V3 WOTS+C layer parameters, kept unchanged in V4 (retuning is exhausted:
the Model 8 exact DP finds no combination below S = 2944 with these fixed). -/
def htW : Fin 4 → Nat
  | ⟨0, _⟩ => 54
  | ⟨1, _⟩ => 44
  | ⟨2, _⟩ => 66
  | ⟨3, _⟩ => 46

def htLLo : Fin 4 → Nat
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 11
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 11

def htLHi : Fin 4 → Nat
  | ⟨0, _⟩ => 11
  | ⟨1, _⟩ => 11
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 11

def htTargetSum : Fin 4 → Nat
  | ⟨0, _⟩ => 639
  | ⟨1, _⟩ => 534
  | ⟨2, _⟩ => 746
  | ⟨3, _⟩ => 580

def htCtrBits : Fin 4 → Nat
  | ⟨0, _⟩ => 23
  | ⟨1, _⟩ => 23
  | ⟨2, _⟩ => 23
  | ⟨3, _⟩ => 22

/-! ### V4 changes (proposed) -/

/-- Raised H_MSG acceptance threshold (V3: 152000). The exact value must be chosen
together with the re-derived `BgsOccupancy` bound; the analysis suggests anything up to
about `2^31` is worth evaluating, with `ctrFts` fuel `≥ 266 / p_fts`. -/
def BGS_DELTA' : Nat := 2000000000

/-- Factorized BGS codeword spaces (V3 values; shrink only together with the DP). -/
def BGS_NA6 : Nat := 20
def BGS_NB6 : Nat := 382
def BGS_N6 : Nat := BGS_NA6 * BGS_NB6   -- 7640
def BGS_NA5 : Nat := 35
def BGS_NB5 : Nat := 90
def BGS_N5 : Nat := BGS_NA5 * BGS_NB5   -- 3150

/-- Digest bit-budget identities the H_MSG decode must preserve (V3 values):
`N6^4 < 2^52` and `N6^3 * N5 < 2^51`, with 33 free bits total across w1/w2/w3. -/
theorem N6_pow4_bound : BGS_N6 ^ 4 < 2 ^ 52 := by decide
theorem N6_3_N5_bound : BGS_N6 ^ 3 * BGS_N5 < 2 ^ 51 := by decide

/-! ### Validated V3 operating point (for regression comparison) -/

/-- Verify compressions of V3 (proof constant: `VerifyRun.compressions_le`). -/
def V3_VERIFY_COMPS : Nat := 2406
/-- Sign deterministic compressions of V3 (`Spec.SIGN_DET_COMPS`). -/
def V3_SIGN_DET : Nat := 3412860
/-- Keygen compressions of V3 (`Spec.KEYGEN_COMPS`). -/
def V3_KEYGEN_COMPS : Nat := 391295
/-- Keygen raw hash calls of V3 (`Spec.KEYGEN_CALLS`). -/
def V3_KEYGEN_CALLS : Nat := 389375

/-- The verify allowance at V3's S: floor(4121 * 2944 / 5024) = 2415. -/
theorem v3_allowance : 5024 * V3_VERIFY_COMPS ≤ 4121 * 2944 := by decide

end ShrincsGolfCandidate.V4.Parameters
