import ShrincsGolfCandidate.V3.RvCommon

/-!
# R2a node maps and the 7-block hash length

These lemmas do not mention a program counter. They are the interpreter-side
reading of the frozen-v3 helpers (`HC_*`, `HM_*`, `H_ITEM7`, `H_CMASK`, `H_CLEN`):

* the radix-5 digit is bits 128–191 of the answer (`0x10(gp)`), modulo 5;
* a chain node is `(a0, (a1 mod 2^62) + 2^62 (d5 mod 4), d5 / 4)`;
* a Merkle node is `(a0, (a1 mod 2^61) + 2^61 d5)`;
* `H_ITEM7` turns that chain word back into the Merkle word;
* a layer-3 compress is 448 bytes (7 blocks, mask word 48) and every other
  compress is 384 bytes (6 blocks, mask word 46).

`R2aRates.digit5` reads bits 192–255 instead. A uniform 64-bit slice has the
same point mass either way, but the image loads `0x10(gp)`, so the encoding
proofs use bits 128–191. That matches the sec-lane formula in
`r2a-spec/V3/Requests.lean`.

`Trace.hash` / `Trace.oneHash` still require `(hashInput s).1 < 6`, and
`VerifyRefinement.requirement` only allows `x11 ∈ {64, 384}` at the compress
ecall (`0x1e3c`, `0x1e40`). `hashInput_index_448` shows a 448-byte call has
index 6, so that certificate has to grow before the layer-3 compress can be a
`Trace`.
-/

namespace ShrincsGolfCandidate.V3.R2aMaps

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Rv RvCommon

set_option maxHeartbeats 200000

/-- Bits 128–191 of an answer, modulo 5. This is `ld t2, 0x10(gp); remu t2, t2, 5`. -/
def digit5 (ans : BitVec 256) : Nat := (ans.extractLsb' 128 64).toNat % 5

theorem digit5_lt (ans : BitVec 256) : digit5 ans < 5 :=
  Nat.mod_lt _ (by decide)

theorem digitWord_toNat (ans : BitVec 256) :
    (BitVec.ofNat 64 (digit5 ans)).toNat = digit5 ans := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_trans (digit5_lt ans) (by decide))

theorem digit5_remu (ans : BitVec 256) :
    (rv64_remu (ans.extractLsb' 128 64) 5).toNat = digit5 ans :=
  wordRem_toNat _ 5 (by decide) (by decide)

/-! ### Bit slicing used by the helpers -/

theorem shiftClear_toNat (w : Word) (k : Nat) (hk : k ≤ 64) :
    ((w <<< k) >>> k).toNat = w.toNat % 2 ^ (64 - k) := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    show 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  simp

theorem ushift_div (w : Word) (k : Nat) (_hk : k ≤ 64) :
    (w >>> k).toNat = w.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem shiftLeft_toNat (w : Word) (k : Nat) (hk : w.toNat * 2 ^ k < 2 ^ 64) :
    (w <<< k).toNat = w.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hk]

theorem toNat_and_mask (w : Word) (n : Nat) (hn : n ≤ 64) :
    (w &&& BitVec.ofNat 64 (2 ^ n - 1)).toNat = w.toNat % 2 ^ n := by
  have mask : 2 ^ n - 1 < 2 ^ 64 := by
    have : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn
    omega
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt mask, Nat.and_two_pow_sub_one_eq_mod]

theorem shiftClear_word (w : Word) (k : Nat) (hk : k ≤ 64) :
    (w <<< k) >>> k = BitVec.ofNat 64 (w.toNat % 2 ^ (64 - k)) := by
  apply BitVec.eq_of_toNat_eq
  rw [shiftClear_toNat w k hk, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))).symm

theorem extract_low_of_wide (ans : BitVec 256) (start wide narrow : Nat)
    (_hwide : wide ≤ 256) (hn : narrow ≤ wide)
    (_hfit : start + wide ≤ 256) :
    (ans.extractLsb' start wide).toNat % 2 ^ narrow = (ans.extractLsb' start narrow).toNat := by
  rw [BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hn)

/-! ### Chain form: `slli 2; srli 2; andi 3; slli 62; or`, then `srli 2` -/

/-- High word of a chain node. `d` is the digit word (`remu` by 5), not the raw answer word. -/
def chainHi (hi d : Word) : Word :=
  ((hi <<< 2) >>> 2) ||| ((d &&& 3) <<< 62)

private theorem and3_toNat (d : Word) : (d &&& 3).toNat = d.toNat % 4 := by
  rw [BitVec.toNat_and, show (3 : Word).toNat = 3 from rfl]
  have h := Nat.and_two_pow_sub_one_eq_mod d.toNat 2
  rw [show (2 : Nat) ^ 2 - 1 = 3 by decide, show (2 : Nat) ^ 2 = 4 by decide] at h
  exact h

/-- Top bit of a chain node: `d5 / 4`, left in `t2` by `srli t2, t2, 2`. -/
def chainTop (d : Word) : Word := d >>> 2

theorem chainHi_spec (hi d : Word) :
    chainHi hi d =
      BitVec.ofNat 64 (hi.toNat % 2 ^ 62 + (d.toNat % 4) * 2 ^ 62) := by
  have hlo : (hi <<< 2) >>> 2 = BitVec.ofNat 64 (hi.toNat % 2 ^ 62) :=
    shiftClear_word hi 2 (by decide)
  have hd : d &&& 3 = BitVec.ofNat 64 (d.toNat % 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [and3_toNat, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide : 4 < 2 ^ 64))).symm
  unfold chainHi
  rw [hlo, hd]
  refine word_or_shift _ _ 62 ?_ ?_
  · exact Nat.mod_lt _ (by decide)
  · have h1 : hi.toNat % 2 ^ 62 < 2 ^ 62 := Nat.mod_lt _ (by decide)
    have h2 : d.toNat % 4 ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    omega

theorem chainTop_toNat (d : Word) : (chainTop d).toNat = d.toNat / 4 := by
  rw [chainTop, ushift_div d 2 (by decide)]
  rfl

theorem chainHi_of_answer (ans : BitVec 256) :
    chainHi (ans.extractLsb' 64 64) (rv64_remu (ans.extractLsb' 128 64) 5) =
      BitVec.ofNat 64 ((ans.extractLsb' 64 62).toNat + (digit5 ans % 4) * 2 ^ 62) := by
  have hrem : (rv64_remu (ans.extractLsb' 128 64) 5).toNat = digit5 ans := digit5_remu ans
  rw [chainHi_spec, hrem, extract_low_of_wide ans 64 64 62 (by decide) (by decide) (by decide)]

theorem chainTop_of_answer (ans : BitVec 256) :
    chainTop (rv64_remu (ans.extractLsb' 128 64) 5) = BitVec.ofNat 64 (digit5 ans / 4) := by
  apply BitVec.eq_of_toNat_eq
  rw [chainTop_toNat, digit5_remu, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (by have h := digit5_lt ans; omega : digit5 ans / 4 < 2 ^ 64)).symm

theorem topBit_digit (ans : BitVec 256) :
    Requests.topBit64 (BitVec.ofNat 1 (digit5 ans / 4)) = BitVec.ofNat 64 (digit5 ans / 4) := by
  have h : digit5 ans / 4 < 2 := by have := digit5_lt ans; omega
  unfold Requests.topBit64
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-! ### Merkle form: `slli 3; srli 3; slli 61; or` -/

/-- High word of a Merkle node. `d` is the digit word. -/
def merkleHi (hi d : Word) : Word :=
  ((hi <<< 3) >>> 3) ||| (d <<< 61)

theorem merkleHi_spec (hi d : Word) (hd : d.toNat < 8) :
    merkleHi hi d =
      BitVec.ofNat 64 (hi.toNat % 2 ^ 61 + d.toNat * 2 ^ 61) := by
  have hlo : (hi <<< 3) >>> 3 = BitVec.ofNat 64 (hi.toNat % 2 ^ 61) :=
    shiftClear_word hi 3 (by decide)
  have hdWord : d = BitVec.ofNat 64 d.toNat := (BitVec.ofNat_toNat 64 d).symm
  unfold merkleHi
  rw [hlo]
  conv_lhs => rw [hdWord]
  exact word_or_shift (hi.toNat % 2 ^ 61) d.toNat 61 (Nat.mod_lt _ (by decide)) (by
    have h1 : hi.toNat % 2 ^ 61 < 2 ^ 61 := Nat.mod_lt _ (by decide)
    omega)

theorem merkleHi_of_answer (ans : BitVec 256) :
    merkleHi (ans.extractLsb' 64 64) (rv64_remu (ans.extractLsb' 128 64) 5) =
      BitVec.ofNat 64 ((ans.extractLsb' 64 61).toNat + digit5 ans * 2 ^ 61) := by
  have hrem : (rv64_remu (ans.extractLsb' 128 64) 5).toNat = digit5 ans := digit5_remu ans
  have hd : (rv64_remu (ans.extractLsb' 128 64) 5).toNat < 8 := by
    rw [hrem]; exact lt_trans (digit5_lt ans) (by decide)
  rw [merkleHi_spec _ _ hd, hrem,
    extract_low_of_wide ans 64 64 61 (by decide) (by decide) (by decide)]

/-! ### Round-zero owner root: chain word back to a Merkle word (`H_ITEM7`) -/

/-- `d5 = (hi >> 62) | (top << 2)`, then the Merkle insertion of that digit. -/
def chainToMerkleHi (hi top : Word) : Word :=
  merkleHi hi ((hi >>> 62) ||| (top <<< 2))

theorem chainToMerkle_spec (a1 d : Nat) (_ha : a1 < 2 ^ 64) (hd : d < 5) :
    chainToMerkleHi (BitVec.ofNat 64 (a1 % 2 ^ 62 + (d % 4) * 2 ^ 62)) (BitVec.ofNat 64 (d / 4)) =
      BitVec.ofNat 64 (a1 % 2 ^ 61 + d * 2 ^ 61) := by
  have hiN_lt : a1 % 2 ^ 62 + (d % 4) * 2 ^ 62 < 2 ^ 64 := by
    have h1 : a1 % 2 ^ 62 < 2 ^ 62 := Nat.mod_lt _ (by decide)
    have h2 : d % 4 ≤ 3 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    omega
  let hi : Word := BitVec.ofNat 64 (a1 % 2 ^ 62 + (d % 4) * 2 ^ 62)
  let top : Word := BitVec.ofNat 64 (d / 4)
  have hi_toNat : hi.toNat = a1 % 2 ^ 62 + (d % 4) * 2 ^ 62 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiN_lt]
  have shr : (hi >>> 62).toNat = d % 4 := by
    rw [ushift_div hi 62 (by decide), hi_toNat]
    have ha62 : a1 % 2 ^ 62 < 2 ^ 62 := Nat.mod_lt _ (by decide)
    rw [Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 62), Nat.div_eq_of_lt ha62, Nat.zero_add]
  have dWord : (hi >>> 62) ||| (top <<< 2) = BitVec.ofNat 64 d := by
    have hlo : hi >>> 62 = BitVec.ofNat 64 (d % 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [shr, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide : 4 < 2 ^ 64))).symm
    have fit : d % 4 + (d / 4) * 2 ^ 2 < 2 ^ 64 := by
      have hpow : (2 : Nat) ^ 2 = 4 := by decide
      rw [hpow]
      omega
    rw [hlo, show top = BitVec.ofNat 64 (d / 4) from rfl,
      word_or_shift (d % 4) (d / 4) 2 (Nat.mod_lt _ (by decide)) fit]
    apply congrArg (BitVec.ofNat 64)
    have hpow : (2 : Nat) ^ 2 = 4 := by decide
    rw [hpow]
    simpa [Nat.mul_comm] using Nat.mod_add_div d 4
  have hd8 : ((hi >>> 62) ||| (top <<< 2)).toNat < 8 := by
    rw [dWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
    omega
  have low61 : (a1 % 2 ^ 62 + (d % 4) * 2 ^ 62) % 2 ^ 61 = a1 % 2 ^ 61 := by
    have hmul : ((d % 4) * 2 ^ 62) % 2 ^ 61 = 0 := by
      have hd4 : d % 4 < 2 ^ 61 := lt_trans (Nat.mod_lt d (by decide)) (by decide : 4 < 2 ^ 61)
      rw [Nat.mul_mod, Nat.mod_eq_of_lt hd4,
        show (2 : Nat) ^ 62 % 2 ^ 61 = 0 by decide]
      simp
    rw [Nat.add_mod, hmul, Nat.add_zero, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 61 ∣ 2 ^ 62),
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2 ^ 61))]
  have dNat : (BitVec.ofNat 64 d).toNat = d := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64)]
  rw [chainToMerkleHi, merkleHi_spec hi _ hd8, dWord, dNat, hi_toNat, low61]

theorem chainToMerkle_of_answer (ans : BitVec 256) :
    chainToMerkleHi
        (chainHi (ans.extractLsb' 64 64) (rv64_remu (ans.extractLsb' 128 64) 5))
        (chainTop (rv64_remu (ans.extractLsb' 128 64) 5)) =
      merkleHi (ans.extractLsb' 64 64) (rv64_remu (ans.extractLsb' 128 64) 5) := by
  rw [chainHi_of_answer, chainTop_of_answer, merkleHi_of_answer]
  have h62 := extract_low_of_wide ans 64 64 62 (by decide) (by decide) (by decide)
  have h61 := extract_low_of_wide ans 64 64 61 (by decide) (by decide) (by decide)
  have spec := chainToMerkle_spec (ans.extractLsb' 64 64).toNat (digit5 ans)
    (ans.extractLsb' 64 64).isLt (digit5_lt ans)
  -- `a1 % 2^62` is the 62-bit extract, and `a1 % 2^61` is the 61-bit extract.
  simpa [h62, h61, Nat.mod_eq_of_lt (ans.extractLsb' 64 64).isLt] using spec

/-! ### Raw 256-bit root: four answer words, not a radix-5 node -/

/-- `x ++ y` puts `x` in the high bits. `1 ++ 0` is `2^8`. -/
private theorem append_left_is_high : ((1 : BitVec 8) ++ (0 : BitVec 8)).toNat = 256 := by
  decide

theorem rawRoot (ans : BitVec 256) :
    ans.extractLsb' 192 64 ++ (ans.extractLsb' 128 64 ++
      (ans.extractLsb' 64 64 ++ ans.extractLsb' 0 64)) = ans := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  rcases Nat.lt_or_ge i 64 with h0 | h0
  · simp only [show i < 192 by omega, show i < 128 by omega, h0, ↓reduceIte, decide_true,
      Bool.true_and, Nat.zero_add]
  · rcases Nat.lt_or_ge i 128 with h1 | h1
    · simp only [show i < 192 by omega, h1, show ¬ (i < 64) by omega, ↓reduceIte,
        show decide (i - 64 < 64) = true from decide_eq_true (by omega), Bool.true_and,
        show 64 + (i - 64) = i by omega]
    · rcases Nat.lt_or_ge i 192 with h2 | h2
      · simp only [h2, show ¬ (i < 128) by omega, ↓reduceIte,
          show decide (i - 128 < 64) = true from decide_eq_true (by omega), Bool.true_and,
          show 128 + (i - 128) = i by omega]
      · simp only [show ¬ (i < 192) by omega, ↓reduceIte,
          show decide (i - 192 < 64) = true from decide_eq_true (by omega), Bool.true_and,
          show 192 + (i - 192) = i by omega]

/-! ### 448-byte / 7-block compress, and 384-byte / 6-block compress -/

theorem hashArguments_384 (s : MachineState)
    (h₀ : s.getReg .x10 = 0x2000) (h₁ : s.getReg .x11 = 384)
    (h₂ : s.getReg .x12 = 0x2200) : hashArgumentsValid s = true := by
  unfold hashArgumentsValid
  rw [h₀, h₁, h₂]
  decide

theorem hashArguments_448 (s : MachineState)
    (h₀ : s.getReg .x10 = 0x2000) (h₁ : s.getReg .x11 = 448)
    (h₂ : s.getReg .x12 = 0x2200) : hashArgumentsValid s = true := by
  unfold hashArgumentsValid
  rw [h₀, h₁, h₂]
  decide

theorem hashInput_index_384 (s : MachineState) (h : s.getReg .x11 = 384) :
    (hashInput s).1 = 5 ∧ (hashInput s).blocks = 6 := by
  unfold hashInput Query.blocks
  rw [h]
  constructor
  · change (384 : Word).toNat / 64 - 1 = 5
    decide
  · change (384 : Word).toNat / 64 - 1 + 1 = 6
    decide

theorem hashInput_index_448 (s : MachineState) (h : s.getReg .x11 = 448) :
    (hashInput s).1 = 6 ∧ (hashInput s).blocks = 7 := by
  unfold hashInput Query.blocks
  rw [h]
  constructor
  · change (448 : Word).toNat / 64 - 1 = 6
    decide
  · change (448 : Word).toNat / 64 - 1 + 1 = 7
    decide

/-- `Trace.hash` asks for index `< 6`. A 448-byte call has index 6, so it does not fit. -/
theorem hashIndex_448_not_lt (s : MachineState) (h : s.getReg .x11 = 448) :
    ¬ (hashInput s).1 < 6 := by
  have h6 := (hashInput_index_448 s h).1
  omega

def compressLen (layerLen : Nat) : Nat := if layerLen = 23 then 448 else 384

theorem compressLen_blocks (layerLen : Nat) :
    compressLen layerLen / 64 = if layerLen = 23 then 7 else 6 := by
  unfold compressLen
  by_cases h : layerLen = 23 <;> simp [h]

/-- Byte offset of the mask word inside the compress buffer: `0x170` or `0x180`. -/
def maskOff (layerLen : Nat) : Nat := if layerLen = 23 then 0x180 else 0x170

theorem maskOff_index (layerLen : Nat) :
    maskOff layerLen / 8 = if layerLen = 23 then 48 else 46 := by
  unfold maskOff
  by_cases h : layerLen = 23 <;> simp [h]

/-- Word 46 sits inside a 23-node record (`2 + 2 * 23 = 48`), so the mask has to move. -/
theorem mask46_inside_layer23 : 46 < 2 + 2 * 23 := by decide

theorem mask48_after_layer23 : 2 + 2 * 23 = 48 := by decide

theorem mask46_after_layer22 (l : Nat) (hl : l ≤ 22) : 2 + 2 * l ≤ 46 := by omega

end ShrincsGolfCandidate.V3.R2aMaps
