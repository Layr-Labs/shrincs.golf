import ShrincsGolfCandidate.Bgs4.SchemeCodec
import ShrincsGolfCandidate.Bgs4.PubParams

/-!
# Transmitted signature format (`2,895 B`, digest carry)

The programs work on the wire format of `SchemeCodec` (`Bytes S_BYTES`, `2,899 B`). With the digest carry the
signer stores the level-0 authentication node of hypertree layer `l` with its eight carried bits
`[carryOff l, carryOff l + 8)` cleared. On the wire those bits are the whole bytes `2340`, `2476`, `2612`, `2763`
(`Codebook.carryOff_wire`; Merkle slot `k` bit `j < 121` is wire bit `18351 + 121 k + j`). The transmitted
signature deletes these four bytes; every other byte keeps its order.

* `compact s`: the transmitted form of a wire (transmitted byte `j` is wire byte `j + pubShift j`).
* `widen w`: the wire a transmitted signature stands for (the four bytes are re-inserted as zero bytes; kept
  wire byte `k` is transmitted byte `k - wireShift k`).
* `Normalized s`: the four bytes of `s` are zero; then `widen (compact s) = s`.
-/

namespace ShrincsGolfCandidate.Bgs4.PublicWire

open ShrincsGolf
open ShrincsGolfCandidate.Bgs4

/-- The four carried wire bytes. -/
def isHole (k : Nat) : Prop := k = 2340 ∨ k = 2476 ∨ k = 2612 ∨ k = 2763

instance (k : Nat) : Decidable (isHole k) := by unfold isHole; infer_instance

/-- Holes strictly below wire byte `k` (for a kept byte: how far it moves down). -/
def wireShift (k : Nat) : Nat :=
  if k ≤ 2340 then 0 else if k ≤ 2476 then 1 else if k ≤ 2612 then 2 else if k ≤ 2763 then 3 else 4

/-- Transmitted byte `j` is wire byte `j + pubShift j`. -/
def pubShift (j : Nat) : Nat :=
  if j < 2340 then 0 else if j < 2475 then 1 else if j < 2610 then 2 else if j < 2760 then 3 else 4

/-- Bit `i` of the wire of a transmitted signature. -/
def widenBit (w : Bytes PUB_BYTES) (i : Nat) : Bool :=
  if isHole (i / 8) then false else w.getLsbD (i - 8 * wireShift (i / 8))

/-- Bit `i` of the transmitted form of a wire. -/
def compactBit (s : Bytes S_BYTES) (i : Nat) : Bool :=
  s.getLsbD (i + 8 * pubShift (i / 8))

/-- The wire of a transmitted signature: zero bytes at `2340`, `2476`, `2612`, `2763`. -/
def widen (w : Bytes PUB_BYTES) : Bytes S_BYTES := Codebook.bitVecOfFn (8 * S_BYTES) (widenBit w)

/-- The transmitted form of a wire: bytes `2340`, `2476`, `2612`, `2763` deleted. -/
def compact (s : Bytes S_BYTES) : Bytes PUB_BYTES := Codebook.bitVecOfFn (8 * PUB_BYTES) (compactBit s)

/-- A wire whose four carried bytes are zero. -/
def Normalized (s : Bytes S_BYTES) : Prop := ∀ i < 8 * S_BYTES, isHole (i / 8) → s.getLsbD i = false

/-! ### Index arithmetic -/

theorem pubShift_le (j : Nat) : pubShift j ≤ 4 := by unfold pubShift; split_ifs <;> omega

theorem wireShift_le_self (k : Nat) : wireShift k ≤ k := by unfold wireShift; split_ifs <;> omega

/-- A transmitted byte lands on a kept wire byte. -/
theorem not_isHole_pub (j : Nat) : ¬ isHole (j + pubShift j) := by
  unfold isHole pubShift; split_ifs <;> omega

theorem wireShift_pub (j : Nat) : wireShift (j + pubShift j) = pubShift j := by
  unfold wireShift pubShift; split_ifs <;> omega

theorem pubShift_wire (k : Nat) (hk : ¬ isHole k) : pubShift (k - wireShift k) = wireShift k := by
  unfold isHole at hk; unfold pubShift wireShift; split_ifs <;> omega

theorem wire_lt_pub (k : Nat) (hk : k < S_BYTES) (hh : ¬ isHole k) : k - wireShift k < PUB_BYTES := by
  unfold S_BYTES at hk; unfold isHole at hh; unfold PUB_BYTES wireShift; split_ifs <;> omega

/-! ### Bit and byte views -/

theorem widen_getLsbD (w : Bytes PUB_BYTES) (i : Nat) (hi : i < 8 * S_BYTES) :
    (widen w).getLsbD i = widenBit w i :=
  Codebook.getLsbD_bitVecOfFn _ _ _ hi

theorem compact_getLsbD (s : Bytes S_BYTES) (i : Nat) (hi : i < 8 * PUB_BYTES) :
    (compact s).getLsbD i = compactBit s i :=
  Codebook.getLsbD_bitVecOfFn _ _ _ hi

/-- Byte `k` of a widened signature: zero at a hole, else transmitted byte `k - wireShift k`. -/
theorem widen_byte (w : Bytes PUB_BYTES) (k : Nat) (hk : k < S_BYTES) :
    (widen w).extractLsb' (8 * k) 8 =
      if isHole k then 0#8 else w.extractLsb' (8 * (k - wireShift k)) 8 := by
  have hk' : k < 2899 := hk
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  have hle := wireShift_le_self k
  rw [BitVec.getLsbD_extractLsb', widen_getLsbD _ _ (by unfold S_BYTES; omega), widenBit]
  simp only [hr, decide_true, Bool.true_and]
  rw [show (8 * k + r) / 8 = k by omega]
  by_cases hh : isHole k
  · simp only [hh, if_true, BitVec.getLsbD_zero]
  · simp only [hh, if_false, BitVec.getLsbD_extractLsb', hr, decide_true, Bool.true_and]
    congr 1; omega

/-- Byte `j` of a compacted wire is wire byte `j + pubShift j`. -/
theorem compact_byte (s : Bytes S_BYTES) (j : Nat) (hj : j < PUB_BYTES) :
    (compact s).extractLsb' (8 * j) 8 = s.extractLsb' (8 * (j + pubShift j)) 8 := by
  have hj' : j < 2895 := hj
  apply BitVec.eq_of_getLsbD_eq
  intro r hr
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', compact_getLsbD _ _ (by unfold PUB_BYTES; omega),
    compactBit]
  simp only [hr, decide_true, Bool.true_and]
  rw [show (8 * j + r) / 8 = j by omega]
  congr 1; omega

/-! ### The transform -/

theorem compact_widen (w : Bytes PUB_BYTES) : compact (widen w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 23160 := by simpa [PUB_BYTES] using hi
  have h4 := pubShift_le (i / 8)
  rw [compact_getLsbD _ _ hi, compactBit, widen_getLsbD _ _ (by unfold S_BYTES; omega), widenBit,
    show (i + 8 * pubShift (i / 8)) / 8 = i / 8 + pubShift (i / 8) by omega,
    if_neg (not_isHole_pub _), wireShift_pub, Nat.add_sub_cancel]

theorem widen_normalized (w : Bytes PUB_BYTES) : Normalized (widen w) := by
  intro i hi hh
  rw [widen_getLsbD _ _ hi, widenBit, if_pos hh]

theorem widen_compact (s : Bytes S_BYTES) (hs : Normalized s) : widen (compact s) = s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i < 23192 := by simpa [S_BYTES] using hi
  rw [widen_getLsbD _ _ hi, widenBit]
  by_cases hh : isHole (i / 8)
  · rw [if_pos hh, hs i hi hh]
  · rw [if_neg hh]
    have hle := wireShift_le_self (i / 8)
    have hlt := wire_lt_pub (i / 8) (by unfold S_BYTES; omega) hh
    have hps := pubShift_wire (i / 8) hh
    unfold PUB_BYTES at hlt
    rw [compact_getLsbD _ _ (by unfold PUB_BYTES; omega), compactBit,
      show (i - 8 * wireShift (i / 8)) / 8 = i / 8 - wireShift (i / 8) by omega, hps,
      show i - 8 * wireShift (i / 8) + 8 * wireShift (i / 8) = i by omega]

theorem widen_injective : Function.Injective widen := by
  intro a b h
  have := congrArg compact h
  rwa [compact_widen, compact_widen] at this

end ShrincsGolfCandidate.Bgs4.PublicWire
