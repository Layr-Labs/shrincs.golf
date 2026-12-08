import ShrincsGolfCandidate.M167_2832.Params

/-!
# PIS-2 chain-start derivation (Scheme level)

A non-pad WOTS+C leaf makes 2 PRF calls (pair indices `0` and `1` of `wirePrfHt`, wire format
unchanged). The four 128-bit halves `a0 = lo(prf0)`, `a1 = hi(prf0)`, `a2 = lo(prf1)`,
`a3 = hi(prf1)` (`lo = extractLsb' 0 128`, `hi = extractLsb' 128 128`) are the coefficients of a
cubic over `GF(2^128)`; chain `c` starts at its value at the point `x_c` with bit pattern `c`:

  `start_c = a0 + a1 x_c + a2 x_c^2 + a3 x_c^3`  (Horner).

Representation: polynomial basis, bit `i` of a `BitVec 128` is the coefficient of `x^i`, reduction
polynomial `x^128 + x^7 + x^2 + x + 1`. Field addition is `^^^`.

`gfMulX`, `gfMulSmall` and `pisStart` are verbatim from MAIN WP7 note
`20261207T003508-main-vast3-m1max-PIS2-WP7-SKIP-SEMANTICS-termination.md`: the machine images
evaluate exactly these, and VAST3 WP1 bridges `gfMulSmall 5 v c` to the field product with `x_c`.
Pad leaves (`lf ≥ htN l`) are unchanged (1 PRF call, chains 0 and 1 are the two halves).
-/

namespace ShrincsGolfCandidate.M167_2832

/-- Multiplication by `x` in `GF(2^128)` (`x^128 = x^7 + x^2 + x + 1`). -/
def gfMulX (v : BitVec 128) : BitVec 128 := (v <<< 1) ^^^ (if v.getLsbD 127 then 0x87#128 else 0#128)

/-- `gfMulSmall k v c = v * (the polynomial whose coefficients are the low `k` bits of `c`)`. -/
def gfMulSmall : Nat → BitVec 128 → Nat → BitVec 128
  | 0, _, _ => 0#128
  | k+1, v, c => (if c % 2 = 1 then v else 0#128) ^^^ gfMulSmall k (gfMulX v) (c / 2)

/-- PIS-2 chain start of chain `c < 32`: the cubic `a0 + a1 x_c + a2 x_c^2 + a3 x_c^3` (Horner). -/
def pisStart (a0 a1 a2 a3 : BitVec 128) (c : Nat) : BitVec 128 :=
  gfMulSmall 5 (gfMulSmall 5 (gfMulSmall 5 a3 c ^^^ a2) c ^^^ a1) c ^^^ a0

/-- PIS-2 chain start of chain `c` from the two PRF answers `prf0`, `prf1` of the leaf. -/
def pisStartOf (prf0 prf1 : BitVec 256) (c : Nat) : BitVec 128 :=
  pisStart (prf0.extractLsb' 0 128) (prf0.extractLsb' 128 128)
    (prf1.extractLsb' 0 128) (prf1.extractLsb' 128 128) c

/-- Number of PRF calls of a non-pad WOTS+C leaf under PIS-2. -/
abbrev PIS_PRF_CALLS : Nat := 2

theorem gfMulSmall_zero_right (k : Nat) (v : BitVec 128) : gfMulSmall k v 0 = 0#128 := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [gfMulSmall, ih]

/-- Chain 0 starts at the constant coefficient (`x_0 = 0`). -/
theorem pisStart_zero (a0 a1 a2 a3 : BitVec 128) : pisStart a0 a1 a2 a3 0 = a0 := by
  simp [pisStart, gfMulSmall_zero_right]

theorem pisStartOf_eq (prf0 prf1 : BitVec 256) (c : Nat) :
    pisStartOf prf0 prf1 c = pisStart (prf0.extractLsb' 0 128) (prf0.extractLsb' 128 128)
      (prf1.extractLsb' 0 128) (prf1.extractLsb' 128 128) c := rfl

/-! ### Fixed test vectors (cross-check for the machine images) -/

/-- `x * x^127 = x^128 = x^7 + x^2 + x + 1`. -/
theorem gfMulX_top : gfMulX (BitVec.ofNat 128 (2 ^ 127)) = 0x87#128 := by decide

/-- `x_1 = 1`: the start of chain 1 is `a0 + a1 + a2 + a3`. -/
theorem pisStart_one (a0 a1 a2 a3 : BitVec 128) :
    pisStart a0 a1 a2 a3 1 = a3 ^^^ a2 ^^^ a1 ^^^ a0 := by
  simp [pisStart, gfMulSmall]

end ShrincsGolfCandidate.M167_2832
