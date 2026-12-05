import ShrincsGolfCandidate.Bgs4.Machine.SigMem
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
import ShrincsGolfCandidate.Bgs4.Machine.CarryVerify

/-!
# `S = 2,889 B` codec bridges (`SigCodec.lean`)

Machine-independent glue between the RV64IM codec kernels (`SigMem.lean`) and `Scheme.decodeSig` /
`Scheme.encodeSig` (`SchemeCodec.lean`, `CONTRACT_2899.md` §7–§8):
1. `SigBytesAt` / `SigBitsAt`: the signature at `SIG = 80` (byte view, as the loader writes it, and the
   dword-bit view `get_bits` reads); `getBits_sigWin` turns a `get_bits` window into `sigWin sig pos n`.
2. Wire nodes in register form: `node121_regs` (slot / Merkle, `lo` = 121 bits, `nb = 57`), `node122_regs`
   (chain, `lo` = 122 bits, `nb = 58`), `rNode_regs` (`R`, raw 97 bits), and `hiDigit_regs` (`pack_sig`).
3. `SMALL` radices: `smallRadices = htMaxCtr 0..3 ++ 12 × [141] ++ 163 × [67] ++ [82, 82, 83, 83, 62]`
   (`SchemeCodec.smallRadixAt`), the digit formula `decode_getD`, prefix products (`smallRadices_take_lo` /
   `smallRadices_take_hi`: `CTRP · hiProd j`) and the chunked-division digits (`chunkDigit`): `4` counters,
   `3` chunks of `141⁴`, `40` chunks of `67⁴`, one `67³`, and the carried product `carryProd 5`.
4. Limb vectors (`limbsOfNat`, `ofLimbs_getD`, `smallLimb_lo` / `smallLimb_37`: `SMALL` = `38` limbs,
   limb `37` = bits `[1184, 1187)`).
5. Horner suffixes (`encode_drop_succ`, `encode_drop_lt`) for `pack_sig`'s `muladd_limbs` chain.
6. Wire positions (`wirePos`, `wireW`, `hcount`) and `sigBit_wire`: bit `wirePos i + j` of `encodeSig p` is
   bit `j` of `wireNodeOf p i` (`NARR[i]` before `swap_carried_narr`).
7. Single-instruction / `jal` / frame helpers shared by `SigUnpack` and `SigPack`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SigCodec

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CarryVerify
open ShrincsGolfCandidate.Bgs4.Security.WaveD

set_option linter.unusedSimpArgs false

/-! ### 1. The signature in memory -/

/-- Dword `k` of `SIG = 80`. -/
def sigDw (k : Nat) : Word := BitVec.ofNat 64 (80 + 8 * k)

/-- The signature bytes at `SIG = 80` (the loader's `writeBytesAsWords` view). -/
def SigBytesAt (s : MachineState) (sig : Bytes S_BYTES) : Prop :=
  ∀ j < S_BYTES, s.getByte (BitVec.ofNat 64 (80 + j)) = sig.extractLsb' (8 * j) 8

/-- The signature bits at `SIG = 80` in dword view (bit `i` = bit `i mod 64` of dword `⌊i/64⌋`). -/
def SigBitsAt (s : MachineState) (sig : Bytes S_BYTES) : Prop :=
  ∀ i < 8 * S_BYTES, (s.getMem (sigDw (i / 64))).getLsbD (i % 64) = sig.getLsbD i

/-- Bit window `[pos, pos + n)` of the signature. -/
def sigWin (sig : Bytes S_BYTES) (pos n : Nat) : Nat := (sig.toNat / 2 ^ pos) % 2 ^ n

theorem sigWin_lt (sig : Bytes S_BYTES) (pos n : Nat) : sigWin sig pos n < 2 ^ n :=
  Nat.mod_lt _ (by positivity)

theorem SigBitsAt.of_bytes {s : MachineState} {sig : Bytes S_BYTES} (h : SigBytesAt s sig) :
    SigBitsAt s sig := by
  intro i hi
  unfold S_BYTES at hi
  have hb := congrArg (fun b : BitVec 8 => b.getLsbD (i % 8)) (h (i / 8) (by unfold S_BYTES; omega))
  simp only [MachineState.getByte, extractByte_getLsbD, BitVec.getLsbD_extractLsb'] at hb
  have hlt : (BitVec.ofNat 64 (80 + i / 8)).toNat = 80 + i / 8 := bv_ofNat_toNat_of_lt (by omega)
  have hal : alignToDword (BitVec.ofNat 64 (80 + i / 8)) = sigDw (i / 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, hlt]; unfold sigDw; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hbo : byteOffset (BitVec.ofNat 64 (80 + i / 8)) = (i / 8) % 8 := by rw [byteOffset_eq, hlt]; omega
  rw [hal, hbo] at hb
  simp only [show i % 8 < 8 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and] at hb
  rw [show (i / 8) % 8 * 8 + i % 8 = i % 64 by omega, show 8 * (i / 8) + i % 8 = i by omega] at hb
  exact hb

/-- `SigBitsAt` survives any memory frame that keeps the dwords `[80, 2984)` (`363` dwords). -/
theorem SigBitsAt.of_getMem {s t : MachineState} {sig : Bytes S_BYTES} (h : SigBitsAt s sig)
    (hm : ∀ a : Word, 80 ≤ a.toNat → a.toNat < 2984 → t.getMem a = s.getMem a) : SigBitsAt t sig := by
  intro i hi
  unfold S_BYTES at hi
  rw [hm _ (by unfold sigDw; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    (by unfold sigDw; rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
  exact h i (by unfold S_BYTES; omega)

/-- A 32-bit `lwu` from `SIG + 4i` reads signature bits `[32i, 32i + 32)`. -/
theorem sig_word32 {s : MachineState} {sig : Bytes S_BYTES} (h : SigBitsAt s sig) {i : Nat} (hi : i ≤ 36) :
    (s.getWord32 (BitVec.ofNat 64 (80 + 4 * i))).toNat = (sig.toNat / 2 ^ (32 * i)) % 2 ^ 32 := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [BitVec.testBit_toNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp only [MachineState.getWord32, extractWord32_getLsbD]
  have hlt : (BitVec.ofNat 64 (80 + 4 * i)).toNat = 80 + 4 * i := bv_ofNat_toNat_of_lt (by omega)
  have hal : alignToDword (BitVec.ofNat 64 (80 + 4 * i)) = sigDw (i / 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, hlt]; unfold sigDw; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  have hbo : byteOffset (BitVec.ofNat 64 (80 + 4 * i)) / 4 = i % 2 := by rw [byteOffset_eq, hlt]; omega
  rw [hal, hbo]
  by_cases hj : j < 32
  · simp only [hj, decide_true, Bool.true_and]
    have := h (32 * i + j) (by unfold S_BYTES; omega)
    rw [show (32 * i + j) / 64 = i / 2 by omega, show (32 * i + j) % 64 = i % 2 * 32 + j by omega] at this
    rw [this, ← BitVec.testBit_toNat, show j + 32 * i = 32 * i + j by omega]
  · simp [hj]

/-- A `get_bits` window over a `SigBitsAt` signature is the signature bit window. -/
theorem getBits_sigWin {s : MachineState} {sig : Bytes S_BYTES} (h : SigBitsAt s sig) {pos n : Nat}
    (hn : n ≤ 64) (hpn : pos + n ≤ 8 * S_BYTES) :
    ((sigDwA s pos + 2 ^ 64 * sigDwB s pos) / 2 ^ (pos % 64)) % 2 ^ n = sigWin sig pos n := by
  unfold S_BYTES at hpn
  apply Nat.eq_of_testBit_eq; intro j
  unfold sigWin
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < n
  · simp only [hj, decide_true, Bool.true_and]
    rw [Nat.add_comm (sigDwA s pos),
      Nat.testBit_two_pow_mul_add (sigDwB s pos) (b := sigDwA s pos) (i := 64) (by unfold sigDwA; exact BitVec.isLt _)]
    unfold sigDwA sigDwB
    split_ifs with hlt
    · rw [BitVec.testBit_toNat]
      have := h (pos + j) (by unfold S_BYTES; omega)
      rw [show (pos + j) / 64 = pos / 64 by omega, show (pos + j) % 64 = j + pos % 64 by omega] at this
      unfold sigDw at this
      rw [this, ← BitVec.testBit_toNat, Nat.add_comm j pos]
    · rw [BitVec.testBit_toNat]
      have := h (pos + j) (by unfold S_BYTES; omega)
      rw [show (pos + j) / 64 = pos / 64 + 1 by omega, show (pos + j) % 64 = j + pos % 64 - 64 by omega] at this
      unfold sigDw at this
      rw [show 80 + 8 * (pos / 64 + 1) = 88 + 8 * (pos / 64) by omega] at this
      rw [this, ← BitVec.testBit_toNat, Nat.add_comm j pos]
  · simp [hj]

theorem extractLsb'_toNat_sigWin (sig : Bytes S_BYTES) (pos n : Nat) :
    (sig.extractLsb' pos n).toNat = sigWin sig pos n := by
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; rfl

theorem sigWin_split (sig : Bytes S_BYTES) (pos a b : Nat) :
    sigWin sig pos (a + b) % 2 ^ a = sigWin sig pos a ∧
      sigWin sig pos (a + b) / 2 ^ a = sigWin sig (pos + a) b := by
  unfold sigWin
  constructor
  · exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  · rw [pow_add, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add]

/-! ### 2. Wire nodes in register form -/

/-- A slot / Merkle wire node `lo + d · 2^121` (`lo` = 121 signature bits at `pos`) in register form
    (`nb = 57`; any `d < 256`). -/
theorem node121_regs (sig : Bytes S_BYTES) (pos d : Nat) (hd : d < 256) :
    nodeLo0 (ofParts (sig.extractLsb' pos 121) d) = BitVec.ofNat 64 (sigWin sig pos 64) ∧
    nodeLo1 (ofParts (sig.extractLsb' pos 121) d) =
      BitVec.ofNat 64 (sigWin sig (pos + 64) 57) ||| (BitVec.ofNat 64 d <<< 57) ∧
    BitVec.ofNat 64 (nodeHiBit (ofParts (sig.extractLsb' pos 121) d)) = BitVec.ofNat 64 d >>> 7 := by
  have hN := ofParts_toNat (H := 256) (by norm_num) (sig.extractLsb' pos 121) hd
  rw [extractLsb'_toNat_sigWin] at hN
  have s1 : sigWin sig pos 121 % 2 ^ 64 = sigWin sig pos 64 := (sigWin_split sig pos 64 57).1
  have s2 : sigWin sig pos 121 / 2 ^ 64 = sigWin sig (pos + 64) 57 := (sigWin_split sig pos 64 57).2
  have hw := sigWin_lt sig pos 121
  have hw57 := sigWin_lt sig (pos + 64) 57
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, hN, bv_ofNat_toNat_of_lt (sigWin_lt _ _ _), ← s1]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, hN, bv_or_shl_toNat _ _ 57 (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hw57),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), ← s2]
    omega
  · rw [bv_ofNat_shr (by omega), nodeHiBit_eq_div, hN]
    congr 1
    omega

/-- A chain wire node `lo + d · 2^122` (`lo` = 122 signature bits at `pos`) in register form
    (`nb = 58`; any `d < 128`). -/
theorem node122_regs (sig : Bytes S_BYTES) (pos d : Nat) (hd : d < 128) :
    nodeLo0 (ofParts (sig.extractLsb' pos 122) d) = BitVec.ofNat 64 (sigWin sig pos 64) ∧
    nodeLo1 (ofParts (sig.extractLsb' pos 122) d) =
      BitVec.ofNat 64 (sigWin sig (pos + 64) 58) ||| (BitVec.ofNat 64 d <<< 58) ∧
    BitVec.ofNat 64 (nodeHiBit (ofParts (sig.extractLsb' pos 122) d)) = BitVec.ofNat 64 d >>> 6 := by
  have hN := ofParts_toNat (H := 128) (by norm_num) (sig.extractLsb' pos 122) hd
  rw [extractLsb'_toNat_sigWin] at hN
  have s1 : sigWin sig pos 122 % 2 ^ 64 = sigWin sig pos 64 := (sigWin_split sig pos 64 58).1
  have s2 : sigWin sig pos 122 / 2 ^ 64 = sigWin sig (pos + 64) 58 := (sigWin_split sig pos 64 58).2
  have hw := sigWin_lt sig pos 122
  have hw58 := sigWin_lt sig (pos + 64) 58
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, hN, bv_ofNat_toNat_of_lt (sigWin_lt _ _ _), ← s1]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, hN, bv_or_shl_toNat _ _ 58 (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hw58),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), ← s2]
    omega
  · rw [bv_ofNat_shr (by omega), nodeHiBit_eq_div, hN]
    congr 1
    omega

/-- A carried Merkle wire node `lo + d · 2^105` (`lo` = 105 signature bits at `pos`) in register form
    (`nb = 41`; any `d < 256`). -/
theorem node105_regs (sig : Bytes S_BYTES) (pos d : Nat) (hd : d < 256) :
    nodeLo0 (ofParts (sig.extractLsb' pos 105) d) = BitVec.ofNat 64 (sigWin sig pos 64) ∧
    nodeLo1 (ofParts (sig.extractLsb' pos 105) d) =
      BitVec.ofNat 64 (sigWin sig (pos + 64) 41) ||| (BitVec.ofNat 64 d <<< 41) ∧
    BitVec.ofNat 64 (nodeHiBit (ofParts (sig.extractLsb' pos 105) d)) = BitVec.ofNat 64 d >>> 23 := by
  have hN := ofParts_toNat (H := 256) (by norm_num) (sig.extractLsb' pos 105) hd
  rw [extractLsb'_toNat_sigWin] at hN
  have s1 : sigWin sig pos 105 % 2 ^ 64 = sigWin sig pos 64 := (sigWin_split sig pos 64 41).1
  have s2 : sigWin sig pos 105 / 2 ^ 64 = sigWin sig (pos + 64) 41 := (sigWin_split sig pos 64 41).2
  have hw := sigWin_lt sig pos 105
  have hw41 := sigWin_lt sig (pos + 64) 41
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, hN, bv_ofNat_toNat_of_lt (sigWin_lt _ _ _), ← s1]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, hN, bv_or_shl_toNat _ _ 41 (by decide) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hw41),
      bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega), ← s2]
    omega
  · rw [bv_ofNat_shr (by omega), nodeHiBit_eq_div, hN]
    congr 1
    omega

/-- The raw `97`-bit `R` wire node (`NARR[12] = R.setWidth 129`) in register form. -/
theorem rNode_regs (sig : Bytes S_BYTES) (pos : Nat) :
    nodeLo0 ((sig.extractLsb' pos 97).setWidth 129) = BitVec.ofNat 64 (sigWin sig pos 64) ∧
    nodeLo1 ((sig.extractLsb' pos 97).setWidth 129) = BitVec.ofNat 64 (sigWin sig (pos + 64) 33) ∧
    BitVec.ofNat 64 (nodeHiBit ((sig.extractLsb' pos 97).setWidth 129)) = 0#64 := by
  have hN : ((sig.extractLsb' pos 97).setWidth 129).toNat = sigWin sig pos 97 := by
    rw [BitVec.toNat_setWidth, extractLsb'_toNat_sigWin,
      Nat.mod_eq_of_lt (lt_trans (sigWin_lt _ _ _) (by norm_num))]
  have s1 : sigWin sig pos 97 % 2 ^ 64 = sigWin sig pos 64 := (sigWin_split sig pos 64 33).1
  have s2 : sigWin sig pos 97 / 2 ^ 64 = sigWin sig (pos + 64) 33 := (sigWin_split sig pos 64 33).2
  have hw := sigWin_lt sig pos 97
  have hw33 := sigWin_lt sig (pos + 64) 33
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, hN, bv_ofNat_toNat_of_lt (sigWin_lt _ _ _), s1]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, hN, bv_ofNat_toNat_of_lt (by omega), s2]
    omega
  · rw [nodeHiBit_eq_div, hN, Nat.div_eq_of_lt (lt_trans hw (by norm_num))]

/-- `pack_sig`'s hi digit `(lo1 >> nb) | (hi << (64 - nb))` is `node / 2^(64 + nb)` (`nb ∈ {57, 58, 41}`). -/
theorem hiDigit_regs (N : Node) (nb : Nat) (hnb : nb = 57 ∨ nb = 58 ∨ nb = 41) :
    (nodeLo1 N >>> nb) ||| (BitVec.ofNat 64 (nodeHiBit N) <<< (64 - nb)) =
      BitVec.ofNat 64 (N.toNat / 2 ^ (64 + nb)) := by
  have hN := N.isLt
  have hhi : nodeHiBit N < 2 := by rw [nodeHiBit_eq_div]; omega
  apply BitVec.eq_of_toNat_eq
  have hlo : (nodeLo1 N >>> nb).toNat < 2 ^ (64 - nb) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, nodeLo1_toNat]
    rcases hnb with rfl | rfl | rfl <;> omega
  rw [bv_or_shl_toNat _ _ (64 - nb) (by omega) hlo, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    nodeLo1_toNat, bv_ofNat_toNat_of_lt (by omega), nodeHiBit_eq_div]
  rw [bv_ofNat_toNat_of_lt (by rcases hnb with rfl | rfl | rfl <;> omega)]
  rcases hnb with rfl | rfl | rfl <;> omega

/-! ### 3. `SMALL` radices and chunked-division digits -/

/-- Product of the first `l` counter radices. -/
def ctrProd : Nat → Nat
  | 0 => 1
  | l + 1 => ctrProd l * htMaxCtr l

/-- Product of all four counter radices. -/
def CTRP : Nat := ctrProd 4

theorem ctrProd_pos (l : Nat) : 0 < ctrProd l := by
  induction l with
  | zero => decide
  | succ l ih => exact Nat.mul_pos ih (htMaxCtr_pos l)

/-- Radix of hi digit `j` (`SMALL` digit `4 + j`): `141` for the `12` slot digits, `67` for the `163` chain /
    plain Merkle digits, then the `5` carried radices `carryRHi 0..4 = 82, 82, 83, 83, 62`. -/
def hiRad (j : Nat) : Nat := if j < 12 then 141 else if j < 175 then 67 else carryRHi (j - 175)

/-- Product of the first `k` carried radices. -/
def carryProd : Nat → Nat
  | 0 => 1
  | k + 1 => carryProd k * carryRHi k

theorem carryProd_pos (k : Nat) : 0 < carryProd k := by
  induction k with
  | zero => decide
  | succ k ih => exact Nat.mul_pos ih (carryRHi_pos k)

theorem carryProd_5 : carryProd 5 = 2871941432 := by decide

theorem carryRHi_le (j : Nat) : carryRHi j ≤ 83 := by
  match j with | 0 | 1 | 2 | 3 => decide | _ + 4 => simp [carryRHi]

/-- Product of the first `j` hi radices. -/
def hiProd (j : Nat) : Nat :=
  if j ≤ 12 then 141 ^ j
  else if j ≤ 175 then 141 ^ 12 * 67 ^ (j - 12)
  else 141 ^ 12 * 67 ^ 163 * carryProd (j - 175)

theorem hiRad_pos (j : Nat) : 0 < hiRad j := by
  unfold hiRad; split_ifs
  · norm_num
  · norm_num
  · exact carryRHi_pos _

theorem hiProd_pos (j : Nat) : 0 < hiProd j := by
  unfold hiProd; split_ifs
  · positivity
  · positivity
  · exact Nat.mul_pos (by positivity) (carryProd_pos _)

theorem hiProd_succ (j : Nat) : hiProd (j + 1) = hiProd j * hiRad j := by
  rcases (show j < 12 ∨ j = 12 ∨ (12 < j ∧ j < 175) ∨ j = 175 ∨ 175 < j by omega) with h | rfl | h | rfl | h
  · unfold hiProd hiRad
    simp only [show j + 1 ≤ 12 by omega, show j ≤ 12 by omega, h, if_true]; rw [pow_succ]
  · decide
  · unfold hiProd hiRad
    simp only [show ¬ j + 1 ≤ 12 by omega, show j + 1 ≤ 175 by omega, show ¬ j ≤ 12 by omega,
      show j ≤ 175 by omega, show ¬ j < 12 by omega, h.2, if_true, if_false]
    rw [show j + 1 - 12 = j - 12 + 1 by omega]; ring
  · decide
  · unfold hiProd hiRad
    simp only [show ¬ j + 1 ≤ 12 by omega, show ¬ j + 1 ≤ 175 by omega, show ¬ j ≤ 12 by omega,
      show ¬ j ≤ 175 by omega, show ¬ j < 12 by omega, show ¬ j < 175 by omega, if_false]
    rw [show j + 1 - 175 = j - 175 + 1 by omega, carryProd]; ring

theorem smallRadices_length : smallRadices.length = 184 := by simp only [smallRadices, List.length_ofFn]

theorem smallRadices_getD {i : Nat} (hi : i < 184) : smallRadices.getD i 0 = smallRadixAt i := by
  rw [smallRadices, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi]; rfl

theorem smallRadices_getD_lo {l : Nat} (hl : l < 4) : smallRadices.getD l 0 = htMaxCtr l := by
  rw [smallRadices_getD (by omega)]; unfold smallRadixAt; rw [if_pos (by unfold D_LAYERS; omega)]

theorem smallRadices_getD_hi {j : Nat} (hj : j < 180) : smallRadices.getD (4 + j) 0 = hiRad j := by
  rw [smallRadices_getD (by omega)]
  unfold smallRadixAt hiRad
  have h4 : ¬ 4 + j < D_LAYERS := by unfold D_LAYERS; omega
  rcases (show j < 12 ∨ (12 ≤ j ∧ j < 175) ∨ 175 ≤ j by omega) with h | h | h
  · simp only [h4, show 4 + j < 16 by omega, h, if_true, if_false]; rfl
  · simp only [h4, show ¬ 4 + j < 16 by omega, show 4 + j < 179 by omega, show ¬ j < 12 by omega, h.2,
      if_true, if_false]; rfl
  · simp only [h4, show ¬ 4 + j < 16 by omega, show ¬ 4 + j < 179 by omega, show ¬ j < 12 by omega,
      show ¬ j < 175 by omega, if_false]
    rw [show 4 + j - 179 = j - 175 by omega]

/-- `(l.take (n + 1)).prod = (l.take n).prod * l[n]`. -/
theorem prod_take_succ_getD : ∀ (l : List Nat) (n : Nat), n < l.length →
    (l.take (n + 1)).prod = (l.take n).prod * l.getD n 0
  | [], n, h => by simp at h
  | a :: l, 0, _ => by simp
  | a :: l, n + 1, h => by
    simp only [List.take_succ_cons, List.prod_cons, List.getD_cons_succ]
    rw [prod_take_succ_getD l n (by simpa using h), Nat.mul_assoc]

theorem smallRadices_take_lo {l : Nat} (hl : l ≤ 4) : (smallRadices.take l).prod = ctrProd l := by
  induction l with
  | zero => simp [ctrProd]
  | succ l ih =>
    rw [prod_take_succ_getD _ _ (by rw [smallRadices_length]; omega), ih (by omega),
      smallRadices_getD_lo (by omega)]; rfl

theorem smallRadices_take_hi {j : Nat} (hj : j ≤ 180) : (smallRadices.take (4 + j)).prod = CTRP * hiProd j := by
  induction j with
  | zero => rw [smallRadices_take_lo le_rfl]; simp [CTRP, hiProd]
  | succ j ih =>
    rw [show 4 + (j + 1) = (4 + j) + 1 by omega, prod_take_succ_getD _ _ (by rw [smallRadices_length]; omega),
      ih (by omega), smallRadices_getD_hi (by omega), hiProd_succ, Nat.mul_assoc]

theorem smallRadices_prod : smallRadices.prod = CTRP * hiProd 180 := by
  rw [← smallRadices_take_hi (le_refl 180), List.take_of_length_le (by rw [smallRadices_length])]

/-- `unpack_sig`'s divisor chain for the hi digits: `3` chunks of `141⁴`, `40` chunks of `67⁴`, one `67³`,
    then the carried product `82·82·83·83·62`; every divisor fits a `32`-bit `divu`. -/
theorem smallRadices_chunks :
    hiProd 180 = 141 ^ (4 * 3) * (67 ^ (4 * 40) * (67 ^ 3 * carryProd 5)) ∧
    (141 : Nat) ^ 4 = 395254161 ∧ (67 : Nat) ^ 4 = 20151121 ∧ (67 : Nat) ^ 3 = 300763 ∧
    carryProd 5 = 2871941432 ∧ (141 : Nat) ^ 4 < 2 ^ 32 ∧ (67 : Nat) ^ 4 < 2 ^ 32 ∧ carryProd 5 < 2 ^ 32 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, carryProd_5, by norm_num, by norm_num,
    by rw [carryProd_5]; norm_num⟩
  unfold hiProd; rw [if_neg (by norm_num), if_neg (by norm_num)]; ring

/-- Digit `i` of a mixed-radix decode. -/
theorem decode_getD : ∀ (rs : List Nat) (v i : Nat), i < rs.length →
    (FracCodec.decode rs v).getD i 0 = (v / (rs.take i).prod) % rs.getD i 0
  | [], _, _, h => by simp at h
  | r :: rs, v, 0, _ => by simp
  | r :: rs, v, i + 1, h => by
    simp only [FracCodec.decode_cons, List.getD_cons_succ, List.take_succ_cons, List.prod_cons]
    rw [decode_getD rs (v / r) i (by simpa using h), Nat.div_div_eq_div_mul]

/-- Counter digit `l` of `decode smallRadices V`. -/
theorem decode_small_lo (V : Nat) {l : Nat} (hl : l < 4) :
    (FracCodec.decode smallRadices V).getD l 0 = (V / ctrProd l) % htMaxCtr l := by
  rw [decode_getD _ _ _ (by rw [smallRadices_length]; omega), smallRadices_take_lo (by omega),
    smallRadices_getD_lo hl]

/-- Decoded hi digit `j` (`SMALL` digit `4 + j`) of `V`. -/
def hdig (V j : Nat) : Nat := (V / (CTRP * hiProd j)) % hiRad j

theorem hdig_lt (V j : Nat) : hdig V j < hiRad j := Nat.mod_lt _ (hiRad_pos j)

theorem hdig_lt141 (V j : Nat) : hdig V j < 141 :=
  lt_of_lt_of_le (hdig_lt V j) (by
    unfold hiRad; split_ifs
    · norm_num
    · norm_num
    · have := carryRHi_le (j - 175); omega)

/-- Hi digit `j` (`SMALL` digit `4 + j`) of `decode smallRadices V`. -/
theorem decode_small_hi (V : Nat) {j : Nat} (hj : j < 180) :
    (FracCodec.decode smallRadices V).getD (4 + j) 0 = hdig V j := by
  rw [decode_getD _ _ _ (by rw [smallRadices_length]; omega), smallRadices_take_hi (by omega),
    smallRadices_getD_hi hj]; rfl

/-- Slot hi digits (`j < 12`, base `141`). -/
theorem hdig_g0 (V : Nat) {j : Nat} (hj : j < 12) : hdig V j = (V / (CTRP * 141 ^ j)) % 141 := by
  unfold hdig hiProd hiRad; rw [if_pos (by omega), if_pos hj]

/-- Chain / plain Merkle hi digits (`12 ≤ j < 175`, base `67`). -/
theorem hdig_g1 (V : Nat) {j : Nat} (hj : 12 ≤ j) (hj2 : j < 175) :
    hdig V j = (V / (CTRP * 141 ^ 12 * 67 ^ (j - 12))) % 67 := by
  unfold hdig hiProd hiRad
  by_cases h : j = 12
  · subst h; simp
  · simp only [show ¬ j ≤ 12 by omega, show j ≤ 175 by omega, show ¬ j < 12 by omega, hj2, if_true,
      if_false, Nat.mul_assoc]

/-- Carried Merkle hi digits (`175 ≤ j < 180`, base `carryRHi (j - 175)`). -/
theorem hdig_g2 (V : Nat) {j : Nat} (hj : 175 ≤ j) :
    hdig V j = (V / (CTRP * 141 ^ 12 * 67 ^ 163 * carryProd (j - 175))) % carryRHi (j - 175) := by
  unfold hdig hiProd hiRad
  by_cases h : j = 175
  · subst h; simp [carryProd, Nat.mul_assoc]
  · simp only [show ¬ j ≤ 12 by omega, show ¬ j ≤ 175 by omega, show ¬ j < 12 by omega,
      show ¬ j < 175 by omega, if_false, Nat.mul_assoc]

/-- Digit `m < 4` of a base-`B` chunk `Q mod B⁴`. -/
theorem chunkDigit (B Q m : Nat) (hm : m < 4) : ((Q % B ^ 4) / B ^ m) % B = (Q / B ^ m) % B := by
  rw [show B ^ 4 = B ^ m * B ^ (4 - m) by rw [← pow_add]; congr 1; omega, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self B (by omega))

/-! ### 4. Limb vectors -/

/-- The `n` little-endian `UInt32` limbs of `V`. -/
def limbsOfNat : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, V => V % 2 ^ 32 :: limbsOfNat n (V / 2 ^ 32)

theorem limbsOfNat_length : ∀ n V, (limbsOfNat n V).length = n
  | 0, _ => rfl
  | n + 1, V => by simp [limbsOfNat, limbsOfNat_length n]

theorem limbsOfNat_ok : ∀ n V, FracCodec.LimbsOK (limbsOfNat n V)
  | 0, _ => fun _ h => by simp [limbsOfNat] at h
  | n + 1, V => by
    intro x hx
    simp only [limbsOfNat, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ (by positivity)
    · exact limbsOfNat_ok n _ x hx

theorem limbsOfNat_ofLimbs : ∀ n V, FracCodec.ofLimbs (limbsOfNat n V) = V % 2 ^ (32 * n)
  | 0, V => by simp [limbsOfNat, Nat.mod_one]
  | n + 1, V => by
    rw [limbsOfNat, FracCodec.ofLimbs_cons, limbsOfNat_ofLimbs n, show 32 * (n + 1) = 32 + 32 * n by ring,
      pow_add, Nat.mod_mul]

theorem limbsOfNat_getD : ∀ n V i, i < n → (limbsOfNat n V).getD i 0 = (V / 2 ^ (32 * i)) % 2 ^ 32
  | 0, _, _, h => by omega
  | n + 1, V, 0, _ => by simp [limbsOfNat]
  | n + 1, V, i + 1, h => by
    simp only [limbsOfNat, List.getD_cons_succ]
    rw [limbsOfNat_getD n _ i (by omega), Nat.div_div_eq_div_mul, ← pow_add]
    congr 3; omega

/-- Limb `i` of a limb vector is the `i`-th `32`-bit field of its value. -/
theorem ofLimbs_getD : ∀ (ls : List Nat), FracCodec.LimbsOK ls → ∀ i,
    ls.getD i 0 = (FracCodec.ofLimbs ls / 2 ^ (32 * i)) % 2 ^ 32
  | [], _, i => by simp
  | l :: ls, h, 0 => by
    have hl : l < 2 ^ 32 := h l (by simp)
    simp only [List.getD_cons_zero, FracCodec.ofLimbs_cons, Nat.mul_zero, pow_zero, Nat.div_one]
    omega
  | l :: ls, h, i + 1 => by
    have hl : l < 2 ^ 32 := h l (by simp)
    simp only [List.getD_cons_succ, FracCodec.ofLimbs_cons]
    rw [ofLimbs_getD ls (fun x hx => h x (by simp [hx])) i, show 32 * (i + 1) = 32 + 32 * i by ring,
      pow_add, ← Nat.div_div_eq_div_mul]
    congr 2
    omega

theorem ofLimbs_eq_zero_iff : ∀ (ls : List Nat),
    FracCodec.ofLimbs ls = 0 ↔ ∀ i < ls.length, ls.getD i 0 = 0
  | [] => by simp
  | l :: ls => by
    rw [FracCodec.ofLimbs_cons]
    constructor
    · intro h i hi
      cases i with
      | zero => simp; omega
      | succ i =>
        simp only [List.getD_cons_succ]
        have h2 : FracCodec.ofLimbs ls = 0 := by omega
        exact (ofLimbs_eq_zero_iff ls).mp h2 i (by simpa using hi)
    · intro h
      have h0 := h 0 (by simp)
      simp only [List.getD_cons_zero] at h0
      have hr : ∀ i < ls.length, ls.getD i 0 = 0 := fun i hi => by
        simpa using h (i + 1) (by simpa using hi)
      rw [h0, (ofLimbs_eq_zero_iff ls).mpr hr]; simp

/-- The initial `SMALL` limbs: `V = SIG bits [0, 1187)`; limbs `0..36` are `SIG` words, limb `37` is the
    `3`-bit field `[1184, 1187)`. -/
theorem smallLimb_lo (x : Nat) {i : Nat} (hi : i ≤ 36) :
    ((x % 2 ^ 1187) / 2 ^ (32 * i)) % 2 ^ 32 = (x / 2 ^ (32 * i)) % 2 ^ 32 := by
  rw [show (2 : Nat) ^ 1187 = 2 ^ (32 * i) * 2 ^ (1187 - 32 * i) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

theorem smallLimb_37 (x : Nat) :
    ((x % 2 ^ 1187) / 2 ^ (32 * 37)) % 2 ^ 32 = (x / 2 ^ 1184) % 2 ^ 3 := by
  rw [show (2 : Nat) ^ 1187 = 2 ^ (32 * 37) * 2 ^ 3 by rw [← pow_add], Nat.mod_mul_right_div_self,
    show 32 * 37 = 1184 by norm_num]
  exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by norm_num)) (by norm_num))

/-! ### 5. Horner suffixes -/

theorem valid_drop : ∀ (rs xs : List Nat), FracCodec.valid rs xs = true → ∀ i,
    FracCodec.valid (rs.drop i) (xs.drop i) = true
  | [], [], _, i => by simp [FracCodec.valid]
  | [], _ :: _, h, _ => by simp [FracCodec.valid] at h
  | _ :: _, [], h, _ => by simp [FracCodec.valid] at h
  | r :: rs, x :: xs, h, 0 => h
  | r :: rs, x :: xs, h, i + 1 => by
    simp only [List.drop_succ_cons]
    exact valid_drop rs xs (FracCodec.valid_cons.mp h).2 i

theorem encode_drop_succ {rs xs : List Nat} {i : Nat} (hr : i < rs.length) (hx : i < xs.length) :
    FracCodec.encode (rs.drop i) (xs.drop i) =
      xs.getD i 0 + rs.getD i 0 * FracCodec.encode (rs.drop (i + 1)) (xs.drop (i + 1)) := by
  rw [getD_drop_cons hr, getD_drop_cons hx, FracCodec.encode_cons]

theorem encode_drop_lt {rs xs : List Nat} (hv : FracCodec.valid rs xs = true) (hpos : ∀ r ∈ rs, 0 < r) (i : Nat) :
    FracCodec.encode (rs.drop i) (xs.drop i) < rs.prod := by
  have h1 := FracCodec.encode_lt (valid_drop rs xs hv i)
  have h2 : (rs.drop i).prod ≤ rs.prod := by
    rw [← List.prod_take_mul_prod_drop rs i]
    exact Nat.le_mul_of_pos_left _ (FracCodec.prod_pos (fun r hr => hpos r (List.mem_of_mem_take hr)))
  omega

theorem smallDigits_length (p : ParsedSig) : (smallDigits p).length = 184 := by
  rw [smallDigits, List.length_ofFn]

theorem smallDigits_getD (p : ParsedSig) {i : Nat} (hi : i < 184) : (smallDigits p).getD i 0 = smallDigitAt p i := by
  rw [smallDigits, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hi]; rfl

theorem smallDigits_getD_lo (p : ParsedSig) {l : Nat} (hl : l < 4) :
    (smallDigits p).getD l 0 = p.ctrsHt ⟨l, by unfold D_LAYERS; omega⟩ := by
  rw [smallDigits_getD p (by omega)]
  unfold smallDigitAt
  rw [dif_pos (show l < D_LAYERS by unfold D_LAYERS; omega)]

/-! ### 6. Wire positions and `sigBit` -/

/-- First bit of wire node `i` (`NARR` wire order, before `swap_carried_narr`) in the raw stream: `12 × 121`
    slot `lo`, `R` (`97`), `128 × 122` chain `lo`, `35 × 121` plain Merkle `lo`, `5 × 105` carried Merkle `lo`. -/
def wirePos (i : Nat) : Nat :=
  if i ≤ 12 then 1187 + 121 * i else if i < 141 then 2736 + 122 * (i - 13)
  else if i ≤ 176 then 18352 + 121 * (i - 141) else 22587 + 105 * (i - 176)

/-- `lo` width beyond the first dword of a FRAC wire node: `57` slot / plain Merkle, `58` chain,
    `41` carried Merkle. -/
def wireNb (i : Nat) : Nat := if i < 13 then 57 else if i < 141 then 58 else if i < 176 then 57 else 41

/-- Raw-stream width of wire node `i`: `97` for `R`, `64 + wireNb i` otherwise. -/
def wireW (i : Nat) : Nat := if i = 12 then 97 else 64 + wireNb i

/-- Number of hi digits among wire nodes `0..n-1` (`R` = node `12` has none). -/
def hcount (n : Nat) : Nat := if n ≤ 12 then n else n - 1

theorem wireNb_cases (i : Nat) : wireNb i = 57 ∨ wireNb i = 58 ∨ wireNb i = 41 := by
  unfold wireNb; split_ifs <;> simp

theorem wirePos_succ {i : Nat} (hi : i < 181) : wirePos (i + 1) = wirePos i + wireW i := by
  unfold wirePos wireW wireNb; split_ifs <;> omega

theorem wireW_ge (i : Nat) : 97 ≤ wireW i := by unfold wireW wireNb; split_ifs <;> omega

theorem hcount_succ {i : Nat} (hR : i ≠ 12) : hcount (i + 1) = hcount i + 1 := by
  unfold hcount; split_ifs <;> omega

theorem wirePos_le {i : Nat} (hi : i ≤ 181) : wirePos i ≤ 23112 := by
  unfold wirePos; split_ifs <;> omega

theorem wirePos_181 : wirePos 181 = 23112 := by decide

theorem wirePos_ge {i : Nat} : 1187 ≤ wirePos i := by
  unfold wirePos; split_ifs <;> omega

theorem wirePos_0 : wirePos 0 = 1187 := rfl

theorem sigBit_small (p : ParsedSig) {b : Nat} (hb : b < 1187) : sigBit p b = (smallOf p).testBit b := by
  simp [sigBit, hb]

theorem sigBit_pad (p : ParsedSig) {b : Nat} (hb : 23112 ≤ b) : sigBit p b = false := by
  simp only [sigBit, show ¬ b < 1187 by omega, show ¬ b < 2639 by omega, show ¬ b < 2736 by omega,
    show ¬ b < 18352 by omega, show ¬ b < 22587 by omega, show ¬ b < 23112 by omega, if_false]

theorem carryNarrSwap_lo {i : Nat} (hi : i < 141) : carryNarrSwap i = i := by
  simp [carryNarrSwap, swapPair, show i ≠ 144 by omega, show i ≠ 176 by omega, show i ≠ 153 by omega,
    show i ≠ 177 by omega, show i ≠ 162 by omega, show i ≠ 178 by omega, show i ≠ 172 by omega,
    show i ≠ 179 by omega, show i ≠ 173 by omega, show i ≠ 180 by omega]

theorem carryNarrSwap_merkle {i : Nat} (h1 : 141 ≤ i) (h2 : i < 181) :
    carryNarrSwap i = 141 + carrySwapIdx (i - 141) ∧ 141 ≤ carryNarrSwap i ∧ carryNarrSwap i < 181 := by
  interval_cases i <;> decide

theorem carryNarrSwap_invol {i : Nat} (hi : i < 181) : carryNarrSwap (carryNarrSwap i) = i := by
  interval_cases i <;> decide

theorem carryNarrSwap_lt {i : Nat} (hi : i < 181) : carryNarrSwap i < 181 := by
  interval_cases i <;> decide

/-- The node `unpack_sig`'s walk writes to `NARR[i]` (wire order: Merkle slots in `carrySwapIdx` order);
    `swap_carried_narr` then moves it to `NARR[carryNarrSwap i]`. -/
def wireNodeOf (p : ParsedSig) (i : Nat) : Node := narrNodeOf p (carryNarrSwap i)

theorem narrNodeOf_merkle (p : ParsedSig) {n : Nat} (h1 : 141 ≤ n) (h2 : n < 181) :
    narrNodeOf p n = p.merkle ⟨n - 141, by unfold MERKLE_SLOTS; omega⟩ := by
  unfold narrNodeOf; rw [dif_neg (by omega), if_neg (by omega), dif_neg (by omega), dif_pos h2]

theorem wireNodeOf_lo (p : ParsedSig) {i : Nat} (hi : i < 141) : wireNodeOf p i = narrNodeOf p i := by
  unfold wireNodeOf; rw [carryNarrSwap_lo hi]

theorem wireNodeOf_merkle (p : ParsedSig) {i : Nat} (h1 : 141 ≤ i) (h2 : i < 181) :
    wireNodeOf p i = p.merkle (carrySwapFin ⟨i - 141, by unfold MERKLE_SLOTS; omega⟩) := by
  obtain ⟨e, l1, l2⟩ := carryNarrSwap_merkle h1 h2
  unfold wireNodeOf; rw [narrNodeOf_merkle p l1 l2]
  exact congrArg p.merkle (Fin.ext (by simp only [carrySwapFin]; omega))

/-- Bit `j` of wire node `i` (`j < wireW i`) is `sigBit p (wirePos i + j)`. -/
theorem sigBit_wire (p : ParsedSig) {i j : Nat} (hi : i < 181) (hj : j < wireW i) :
    sigBit p (wirePos i + j) = (wireNodeOf p i).getLsbD j := by
  unfold wireW wireNb at hj
  by_cases h12 : i < 12
  · have hw : wirePos i = 1187 + 121 * i := by unfold wirePos; rw [if_pos (by omega)]
    have e : wireNodeOf p i = p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by
      rw [wireNodeOf_lo p (by omega)]; unfold narrNodeOf; rw [dif_pos h12]
    rw [if_neg (by omega), if_pos (by omega)] at hj
    rw [hw, e]
    have hk : (1187 + 121 * i + j - 1187) / 121 = i := by omega
    have hm : (1187 + 121 * i + j - 1187) % 121 = j := by omega
    simp only [sigBit, show ¬ (1187 + 121 * i + j < 1187) by omega, show 1187 + 121 * i + j < 2639 by omega,
      ↓reduceIte, hk, hm, show i < STEP1_SLOTS by unfold STEP1_SLOTS; omega, ↓reduceDIte]
  · by_cases hR : i = 12
    · subst hR
      rw [if_pos rfl] at hj
      rw [wireNodeOf_lo p (by omega), show narrNodeOf p 12 = p.r.setWidth 129 from narrNodeOf_R p,
        BitVec.getLsbD_setWidth, show wirePos 12 = 2639 from rfl]
      simp only [sigBit, show ¬ (2639 + j < 1187) by omega, show ¬ (2639 + j < 2639) by omega,
        show 2639 + j < 2736 by omega, ↓reduceIte, Nat.add_sub_cancel_left, show j < 129 by omega,
        decide_true, Bool.true_and]
    · by_cases h141 : i < 141
      · have hw : wirePos i = 2736 + 122 * (i - 13) := by unfold wirePos; rw [if_neg (by omega), if_pos h141]
        have e : wireNodeOf p i = p.chains ⟨i - 13, by unfold CHAIN_SLOTS; omega⟩ := by
          rw [wireNodeOf_lo p h141]; unfold narrNodeOf; rw [dif_neg h12, if_neg hR, dif_pos h141]
        rw [if_neg hR, if_neg (by omega), if_pos h141] at hj
        rw [hw, e]
        have hk : (2736 + 122 * (i - 13) + j - 2736) / 122 = i - 13 := by omega
        have hm : (2736 + 122 * (i - 13) + j - 2736) % 122 = j := by omega
        simp only [sigBit, show ¬ (2736 + 122 * (i - 13) + j < 1187) by omega,
          show ¬ (2736 + 122 * (i - 13) + j < 2639) by omega, show ¬ (2736 + 122 * (i - 13) + j < 2736) by omega,
          show 2736 + 122 * (i - 13) + j < 18352 by omega, ↓reduceIte, hk, hm,
          show i - 13 < CHAIN_SLOTS by unfold CHAIN_SLOTS; omega, ↓reduceDIte]
      · rw [wireNodeOf_merkle p (by omega) hi]
        by_cases h176 : i < 176
        · have hw : wirePos i = 18352 + 121 * (i - 141) := by
            unfold wirePos; rw [if_neg (by omega), if_neg h141, if_pos (by omega)]
          rw [if_neg hR, if_neg (by omega), if_neg h141, if_pos h176] at hj
          rw [hw]
          have hk : (18352 + 121 * (i - 141) + j - 18352) / 121 = i - 141 := by omega
          have hm : (18352 + 121 * (i - 141) + j - 18352) % 121 = j := by omega
          simp only [sigBit, show ¬ (18352 + 121 * (i - 141) + j < 1187) by omega,
            show ¬ (18352 + 121 * (i - 141) + j < 2639) by omega,
            show ¬ (18352 + 121 * (i - 141) + j < 2736) by omega,
            show ¬ (18352 + 121 * (i - 141) + j < 18352) by omega,
            show 18352 + 121 * (i - 141) + j < 22587 by omega,
            ↓reduceIte, hk, hm, show i - 141 < MERKLE_SLOTS by unfold MERKLE_SLOTS; omega, ↓reduceDIte]
        · have hw : wirePos i = 22587 + 105 * (i - 176) := by
            unfold wirePos; split_ifs <;> omega
          rw [if_neg hR, if_neg (by omega), if_neg h141, if_neg h176] at hj
          rw [hw]
          have hk : (22587 + 105 * (i - 176) + j - 22587) / 105 = i - 176 := by omega
          have hm : (22587 + 105 * (i - 176) + j - 22587) % 105 = j := by omega
          simp only [sigBit, show ¬ (22587 + 105 * (i - 176) + j < 1187) by omega,
            show ¬ (22587 + 105 * (i - 176) + j < 2639) by omega,
            show ¬ (22587 + 105 * (i - 176) + j < 2736) by omega,
            show ¬ (22587 + 105 * (i - 176) + j < 18352) by omega,
            show ¬ (22587 + 105 * (i - 176) + j < 22587) by omega,
            show 22587 + 105 * (i - 176) + j < 23112 by omega,
            ↓reduceIte, hk, hm, show 35 + (i - 176) < MERKLE_SLOTS by unfold MERKLE_SLOTS; omega, ↓reduceDIte]
          exact congrArg (fun k => (p.merkle (carrySwapFin k)).getLsbD j) (Fin.ext (by simp; omega))

theorem nodeLo0_getLsbD (N : Node) {j : Nat} (hj : j < 64) : (nodeLo0 N).getLsbD j = N.getLsbD j := by
  simp [nodeLo0, BitVec.getLsbD_extractLsb', hj]

theorem nodeLo1_getLsbD (N : Node) {j : Nat} (hj : j < 64) : (nodeLo1 N).getLsbD j = N.getLsbD (64 + j) := by
  rw [← BitVec.testBit_toNat, nodeLo1_toNat, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
    BitVec.testBit_toNat]
  simp [hj, Nat.add_comm]

theorem nodeHi_getLsbD (N : Node) : (BitVec.ofNat 64 (nodeHiBit N)).getLsbD 0 = N.getLsbD 128 := by
  have hN := N.isLt
  rw [← BitVec.testBit_toNat, bv_ofNat_toNat_of_lt (by rw [nodeHiBit_eq_div]; omega), nodeHiBit_eq_div,
    ← BitVec.testBit_toNat, Nat.testBit_div_two_pow, Nat.zero_add]

theorem sigWin_one (sig : Bytes S_BYTES) (pos : Nat) : sigWin sig pos 1 = (sig.getLsbD pos).toNat := by
  unfold sigWin
  have h := Nat.testBit_div_two_pow (n := pos) sig.toNat 0
  rw [Nat.zero_add, BitVec.testBit_toNat, Nat.testBit_zero] at h
  cases hb : sig.getLsbD pos <;> rw [hb] at h <;> simp at h <;> simp <;> omega

/-! ### 7. Machine step helpers (shared by `SigUnpack` / `SigPack`) -/

theorem and_not1_of_even {w : Word} (h : w.toNat % 2 = 0) : w &&& ~~~1#64 = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_one, hi, decide_true, Bool.true_and]
  by_cases hi0 : i = 0
  · subst hi0
    have hw0 : w.getLsbD 0 = false := by
      rw [BitVec.getLsbD, Nat.testBit_zero]
      exact decide_eq_false (by omega)
    rw [hw0]; simp
  · simp [hi0]

theorem pc_next (base : Word) (i : Nat) :
    base + BitVec.ofNat 64 (4 * i) + 4#64 = base + BitVec.ofNat 64 (4 * (i + 1)) := by
  rw [BitVec.add_assoc, show (4#64 : Word) = BitVec.ofNat 64 4 from rfl, bv_ofNat_add,
    show 4 * i + 4 = 4 * (i + 1) by ring]

/-- One `jal ra, target` (`call`) instruction at code index `idx`. -/
theorem jal_call {image : Image} {base : Word} {code : List (BitVec 32)} (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) (off : BitVec 21) (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off))) (target : Word)
    (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 off = target)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * idx)) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = target ∧ v.getReg .x1 = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1] u v ∧ (∀ a, v.getMem a = u.getMem a) :=
  ⟨_, Steps.of_jal_ra_code hcode idx w off hw hdec _ _ (pc_next base idx) htgt u hpc, rfl,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
    (setReg_regsPreserved (by decide) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp),
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]⟩

theorem step_lwu {image : Image} {base : Word} {code : List (BitVec 32)} (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) {rd rs : Reg} (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.LWU rd rs 0#12))) (hrd : rd ≠ .x0)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * idx)) (hv : accessValid (u.getReg rs) 4 = true) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      v.getReg rd = (u.getWord32 (u.getReg rs)).zeroExtend 64 ∧
      RegsPreserved [rd] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hse : u.getReg rs + signExtend12 0#12 = u.getReg rs := by
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hf : fetch image u = some (.base (.LWU rd rs 0#12)) := by rw [CodeAt.fetch_at hcode idx w hw u hpc, hdec]
  have hst := Steps.of_lwu hf (by rw [hse]; exact hv)
  refine ⟨_, hst, ?_, ?_, ?_, ?_⟩
  · change u.pc + 4#64 = _; rw [hpc, pc_next]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hse]
  · exact (setReg_regsPreserved (by simp) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  · intro a; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem step_lbu {image : Image} {base : Word} {code : List (BitVec 32)} (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) {rd rs : Reg} (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.LBU rd rs 0#12))) (hrd : rd ≠ .x0)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * idx)) (hv : accessValid (u.getReg rs) 1 = true) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      v.getReg rd = (u.getByte (u.getReg rs)).zeroExtend 64 ∧
      RegsPreserved [rd] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hse : u.getReg rs + signExtend12 0#12 = u.getReg rs := by
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hf : fetch image u = some (.base (.LBU rd rs 0#12)) := by rw [CodeAt.fetch_at hcode idx w hw u hpc, hdec]
  have hst := Steps.of_lbu hf (by rw [hse]; exact hv)
  refine ⟨_, hst, ?_, ?_, ?_, ?_⟩
  · change u.pc + 4#64 = _; rw [hpc, pc_next]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd, hse]
  · exact (setReg_regsPreserved (by simp) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  · intro a; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem step_sw {image : Image} {base : Word} {code : List (BitVec 32)} (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) {rs1 rs2 : Reg} (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.SW rs1 rs2 0#12)))
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * idx)) (hv : accessValid (u.getReg rs1) 4 = true) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      (∀ a, v.getMem a = (u.setWord32 (u.getReg rs1) ((u.getReg rs2).truncate 32)).getMem a) ∧
      RegsPreserved [] u v := by
  have hse : u.getReg rs1 + signExtend12 0#12 = u.getReg rs1 := by
    rw [show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hf : fetch image u = some (.base (.SW rs1 rs2 0#12)) := by rw [CodeAt.fetch_at hcode idx w hw u hpc, hdec]
  have hst := Steps.of_sw hf (by rw [hse]; exact hv)
  refine ⟨_, hst, ?_, ?_, ?_⟩
  · change u.pc + 4#64 = _; rw [hpc, pc_next]
  · intro a; rw [MachineState.getMem_setPC, hse]
  · exact (setWord32_regsPreserved [] u _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)

theorem step_sb {image : Image} {base : Word} {code : List (BitVec 32)} (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) {rs1 rs2 : Reg} {off : BitVec 12} (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.SB rs1 rs2 off)))
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * idx))
    (hv : accessValid (u.getReg rs1 + signExtend12 off) 1 = true) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      (∀ a, v.getMem a = (u.setByte (u.getReg rs1 + signExtend12 off) ((u.getReg rs2).truncate 8)).getMem a) ∧
      RegsPreserved [] u v := by
  have hf : fetch image u = some (.base (.SB rs1 rs2 off)) := by rw [CodeAt.fetch_at hcode idx w hw u hpc, hdec]
  have hst := Steps.of_sb hf hv
  refine ⟨_, hst, ?_, ?_, ?_⟩
  · change u.pc + 4#64 = _; rw [hpc, pc_next]
  · intro a; rw [MachineState.getMem_setPC]
  · exact (setByte_regsPreserved [] u _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)

theorem getWord32_congr {u v : MachineState} (h : ∀ a, v.getMem a = u.getMem a) (a : Word) :
    v.getWord32 a = u.getWord32 a := by unfold MachineState.getWord32; rw [h]

theorem getByte_congr {u v : MachineState} (h : ∀ a, v.getMem a = u.getMem a) (a : Word) :
    v.getByte a = u.getByte a := by unfold MachineState.getByte; rw [h]

/-- A 32-bit store inside the dword-aligned range `[lo, hi)` leaves every dword outside it unchanged. -/
theorem setWord32_frame (s : MachineState) (a : Word) (v : BitVec 32) {lo hi : Nat} (hlo : lo ≤ a.toNat)
    (hhi : a.toNat < hi) (hlo8 : lo % 8 = 0) (hhi8 : hi % 8 = 0) (wa : Word) (hwa : wa.toNat < lo ∨ hi ≤ wa.toNat) :
    (s.setWord32 a v).getMem wa = s.getMem wa :=
  getMem_setWord32_ne s a v wa (by intro h; rw [h, alignToDword_toNat] at hwa; omega)

/-- A byte store inside the dword-aligned range `[lo, hi)` leaves every dword outside it unchanged. -/
theorem setByte_frame (s : MachineState) (a : Word) (b : BitVec 8) {lo hi : Nat} (hlo : lo ≤ a.toNat)
    (hhi : a.toNat < hi) (hlo8 : lo % 8 = 0) (hhi8 : hi % 8 = 0) (wa : Word) (hwa : wa.toNat < lo ∨ hi ≤ wa.toNat) :
    (s.setByte a b).getMem wa = s.getMem wa :=
  getMem_setByte_ne s a b wa (by intro h; rw [h, alignToDword_toNat] at hwa; omega)

theorem trunc32_zext32 (w : BitVec 32) : (w.zeroExtend 64).truncate 32 = w := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (lt_trans w.isLt (by norm_num)), Nat.mod_eq_of_lt w.isLt]

/-- `HtParamsTableAt` survives any frame that keeps `[0x2c00, 0x2e00)`. -/
theorem htParams_of_getMem {s t : MachineState} (h : HtParamsTableAt s)
    (hm : ∀ a : Word, 0x2c00 ≤ a.toNat → a.toNat < 0x2e00 → t.getMem a = s.getMem a) : HtParamsTableAt t := by
  intro l hl
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h l hl
  have hb : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)).toNat = 0x2c00 + 128 * l := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega)]; simp [ADDR_HT_PARAMS]; omega
  have hk : ∀ k : Nat, k < 128 →
      (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k).toNat = 0x2c00 + 128 * l + k := by
    intro k hk; rw [BitVec.toNat_add, hb, bv_ofNat_toNat_of_lt (by omega)]; omega
  have g : ∀ k : Nat, k < 128 → t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) =
      s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) :=
    fun k hk' => hm _ (by rw [hk k hk']; omega) (by rw [hk k hk']; omega)
  exact ⟨by rw [hm _ (by rw [hb]; omega) (by rw [hb]; omega), h0], by rw [g 8 (by norm_num)]; exact h1,
    by rw [g 16 (by norm_num)]; exact h2, by rw [g 24 (by norm_num)]; exact h3, by rw [g 32 (by norm_num)]; exact h4,
    by rw [g 40 (by norm_num)]; exact h5, by rw [g 48 (by norm_num)]; exact h6, by rw [g 56 (by norm_num)]; exact h7,
    by rw [g 64 (by norm_num)]; exact h8, by rw [g 72 (by norm_num)]; exact h9, by rw [g 80 (by norm_num)]; exact h10,
    by rw [g 88 (by norm_num)]; exact h11, by rw [g 96 (by norm_num)]; exact h12,
    by rw [g 104 (by norm_num)]; exact h13, by rw [g 112 (by norm_num)]; exact h14⟩

/-- `HP_RADIX` (`+64`) of `HT_PARAMS[l]` is `htMaxCtr l`. -/
theorem HtParamsTableAt.radix {s : MachineState} (h : HtParamsTableAt s) {l : Nat} (hl : l < 4) :
    s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64) = BitVec.ofNat 64 (htMaxCtr l) :=
  (h l hl).2.2.2.2.2.2.2.2.1

theorem _root_.ShrincsGolfCandidate.Bgs4.Machine.Base.RegsPreserved.sigCat {c₁ c₂ : List Reg}
    {s t u : MachineState} (h₁ : RegsPreserved c₁ s t) (h₂ : RegsPreserved c₂ t u) :
    RegsPreserved (c₁ ++ c₂) s u :=
  h₁.trans h₂ (fun r h => List.mem_append_left _ h) (fun r h => List.mem_append_right _ h)

/-! ### 8. Shared stack / counter / compare helpers -/

/-- Stack precondition (as `bgs_edge_guard`): `sp` dword-aligned, above `WBUF` (`0x6000`), inside RAM. -/
def SpOK (sp : Word) : Prop := sp.toNat % 8 = 0 ∧ 0x6000 ≤ sp.toNat ∧ sp.toNat ≤ MEMORY_BYTES

/-- `CTRS[1 + l]` (`ADDR_CTRS + 8 (l + 1)`): hypertree counter `l`. -/
def ctrW (l : Nat) : Word := BitVec.ofNat 64 (0x1358 + 8 * l)

theorem ctrW_toNat {l : Nat} (hl : l < 4) : (ctrW l).toNat = 0x1358 + 8 * l := by
  unfold ctrW; rw [bv_ofNat_toNat_of_lt (by omega)]

theorem ctrW_eq_addr (l : Nat) : ctrW l = ADDR_CTRS + BitVec.ofNat 64 (8 * (l + 1)) := by
  unfold ctrW; rw [show ADDR_CTRS = BitVec.ofNat 64 0x1350 from rfl, bv_ofNat_add]; congr 1; omega

theorem bv_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  unfold BitVec.ult; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

/-- `wireNb` before the carried-width tweak: `57` slot / Merkle, `58` chain. -/
def wireNb0 (i : Nat) : Nat := if i < 13 then 57 else if i < 141 then 58 else 57

theorem wireNb_eq (i : Nat) : wireNb i = wireNb0 i - (if i < 176 then 0 else 16) := by
  unfold wireNb wireNb0; split_ifs <;> omega

/-- `sltiu t0, s1, 141; sltiu t1, s1, 13; addi t, t0, 57; sub t, t, t1` (`kind_nb`) computes `wireNb0 s1`. -/
theorem kindNb_eval (i : Nat) (hi : i < 2 ^ 63) :
    BinOp.eval .sub (BinOp.eval .add (BinOp.eval .sltu (BitVec.ofNat 64 i) 141#64) 57#64)
      (BinOp.eval .sltu (BitVec.ofNat 64 i) 13#64) = BitVec.ofNat 64 (wireNb0 i) := by
  simp only [BinOp.eval]
  rw [show (141#64 : Word) = BitVec.ofNat 64 141 from rfl, show (13#64 : Word) = BitVec.ofNat 64 13 from rfl,
    bv_ult_ofNat (by omega) (by norm_num), bv_ult_ofNat (by omega) (by norm_num)]
  unfold wireNb0
  by_cases h13 : i < 13
  · simp only [h13, show i < 141 by omega, decide_true, ↓reduceIte]; decide
  · by_cases h141 : i < 141
    · simp only [h13, h141, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]; decide
    · simp only [h13, h141, decide_false, ↓reduceIte, Bool.false_eq_true]; decide

/-- `sltiu t1, s1, 13` is the slot flag (`1` iff `i < 13`). -/
theorem sltu13_eval (i : Nat) (hi : i < 2 ^ 63) :
    BinOp.eval .sltu (BitVec.ofNat 64 i) 13#64 = BitVec.ofNat 64 (if i < 13 then 1 else 0) := by
  simp only [BinOp.eval]
  rw [show (13#64 : Word) = BitVec.ofNat 64 13 from rfl, bv_ult_ofNat (by omega) (by norm_num)]
  by_cases h13 : i < 13
  · simp only [h13, decide_true, ↓reduceIte]; rfl
  · simp only [h13, decide_false, ↓reduceIte, Bool.false_eq_true]; rfl

/-- `LimbsAt` survives a state with identical memory. -/
theorem LimbsAt.of_getMem' {u v : MachineState} {ls : List Nat} (h : LimbsAt u ls)
    (hm : ∀ a, v.getMem a = u.getMem a) : LimbsAt v ls := fun i hi => by rw [getWord32_congr hm]; exact h i hi

theorem setWord32_congr {u v : MachineState} (h : ∀ a, v.getMem a = u.getMem a) (A : Word) (x : BitVec 32)
    (a : Word) : (v.setWord32 A x).getMem a = (u.setWord32 A x).getMem a := by
  simp only [MachineState.setWord32]
  by_cases ha : a = alignToDword A
  · subst ha; simp only [MachineState.getMem_setMem_eq, h]
  · simp only [MachineState.getMem_setMem_ne ha, h]

theorem setByte_congr {u v : MachineState} (h : ∀ a, v.getMem a = u.getMem a) (A : Word) (x : BitVec 8)
    (a : Word) : (v.setByte A x).getMem a = (u.setByte A x).getMem a := by
  simp only [MachineState.setByte]
  by_cases ha : a = alignToDword A
  · subst ha; simp only [MachineState.getMem_setMem_eq, h]
  · simp only [MachineState.getMem_setMem_ne ha, h]

end ShrincsGolfCandidate.Bgs4.Machine.SigCodec
