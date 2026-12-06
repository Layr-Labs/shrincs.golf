import ShrincsGolfCandidate.Bgs4.Machine.SigMem
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

/-!
# `S = 2,873 B` (`W10-2873`) codec bridges (`SigCodec.lean`)

Machine-independent glue between the RV64IM codec kernels (`SigMem.lean`) and `Scheme.decodeSig` /
`Scheme.encodeSig` (`SchemeCodec.lean`, `CONTRACT_2899.md` §7–§8):
1. `SigBytesAt` / `SigBitsAt`: the signature at `SIG = 80` (byte view, as the loader writes it, and the
   dword-bit view `get_bits` reads); `getBits_sigWin` turns a `get_bits` window into `sigWin sig pos n`.
2. Wire nodes in register form: `node121_regs` (slot / Merkle, `lo` = 121 bits, `nb = 57`), `node122_regs`
   (chain, `lo` = 122 bits, `nb = 58`), `rNode_regs` (`R`, raw 97 bits), and `hiDigit_regs` (`pack_sig`).
3. `SMALL` radices: `smallRadices = htMaxCtr 0..3 ++ 12 × [141] ++ 168 × [67]` (the same list as
   `FracCodec.Inst2899.smallRadices 67 141`), the digit formula `decode_getD`, prefix products
   (`smallRadices_take_lo` / `smallRadices_take_hi`: `CTRP · hiProd j`) and the chunked-division digits
   (`chunkDigit`): `4` counters, `3` chunks of `141⁴`, `42` chunks of `67⁴`.
4. Limb vectors (`limbsOfNat`, `ofLimbs_getD`, `smallLimb_lo` / `smallLimb_37`: `SMALL` = `38` limbs,
   limb `37` = bits `[1184, 1186)`).
5. Horner suffixes (`encode_drop_succ`, `encode_drop_lt`) for `pack_sig`'s `muladd_limbs` chain.
6. Wire positions (`wirePos`, `wireW`, `hcount`) and `sigBit_wire`: bit `wirePos i + j` of `encodeSig p` is
   bit `j` of `NARR[i]`.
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


/-- Reading the MSB of the last signature byte (`SIG + 2872 = 2952`) tests pad bit `22983`. -/
theorem sig_pad_bit {s : MachineState} {sig : Bytes S_BYTES} (h : SigBitsAt s sig) :
    ((s.getByte (BitVec.ofNat 64 (80 + S_BYTES - 1))).zeroExtend 64 >>> 7 = 0#64) ↔
      sig.getLsbD 22983 = false := by
  have hb := h 22983 (by unfold S_BYTES; omega)
  have hbyte : (s.getByte (BitVec.ofNat 64 (80 + S_BYTES - 1))).getLsbD 7 = sig.getLsbD 22983 := by
    unfold MachineState.getByte
    rw [extractByte_getLsbD]
    have hlt : (BitVec.ofNat 64 (80 + S_BYTES - 1)).toNat = 2952 := by
      unfold S_BYTES; exact bv_ofNat_toNat_of_lt (by norm_num)
    have hal : alignToDword (BitVec.ofNat 64 (80 + S_BYTES - 1)) = sigDw (22983 / 64) := by
      apply BitVec.eq_of_toNat_eq
      rw [alignToDword_toNat, hlt]; unfold sigDw; rw [bv_ofNat_toNat_of_lt (by norm_num)]
    have hbo : byteOffset (BitVec.ofNat 64 (80 + S_BYTES - 1)) = 0 := by
      rw [byteOffset_eq, hlt]
    rw [hal, hbo]; simpa using hb
  set b := s.getByte (BitVec.ofNat 64 (80 + S_BYTES - 1))
  have hval : ((b.zeroExtend 64) >>> 7).toNat = b.toNat / 128 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change (BitVec.setWidth 64 b).toNat / 2 ^ 7 = b.toNat / 128
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans b.isLt (by decide))]
  have hbit7 : b.getLsbD 7 = decide (b.toNat / 128 = 1) := by
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    have hlt256 : b.toNat < 256 := b.isLt
    have hq2 : b.toNat / 128 < 2 := by omega
    by_cases h0 : b.toNat / 128 = 0
    · simp [h0]
    · have h1 : b.toNat / 128 = 1 := by omega
      simp [h1]
  rw [← hbyte, hbit7]
  constructor
  · intro hz
    have h0 : b.toNat / 128 = 0 := by
      have := congrArg BitVec.toNat hz; rw [hval] at this; exact this
    simp [h0]
  · intro hf
    have h0 : b.toNat / 128 = 0 := by
      have hlt256 : b.toNat < 256 := b.isLt
      simp only [decide_eq_false_iff_not] at hf; omega
    apply BitVec.eq_of_toNat_eq; rw [hval, h0]; rfl

/-! ### 2. Wire nodes in register form and Sign/Verify NARR views -/

/-- A slot or Merkle wire node `lo + d · 2^121` (`lo` = 121 signature bits at `pos`) in register form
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

/-- The raw `97`-bit `R` wire node (`NARR[13] = R.setWidth 129`) in register form. -/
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
  have hw30 := sigWin_lt sig (pos + 64) 33
  refine ⟨?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo0_toNat, hN, bv_ofNat_toNat_of_lt (sigWin_lt _ _ _), s1]
  · apply BitVec.eq_of_toNat_eq
    rw [nodeLo1_toNat, hN, bv_ofNat_toNat_of_lt (by omega), s2]
    omega
  · rw [nodeHiBit_eq_div, hN, Nat.div_eq_of_lt (lt_trans hw (by norm_num))]

/-- Carried wire node `ofParts (sig.extractLsb' pos rb) sq` in verify's 3-dword `NARR` form
    `(lo0, lo1_part, sq)` (`rb = htCarryRawBits l ∈ {109, 108}`). -/
theorem carriedNode_regs (sig : Bytes S_BYTES) (l pos sq : Nat) (hsq : sq < htCarrySqRadix l) :
    let w := ofParts (sig.extractLsb' pos (htCarryRawBits l)) sq
    BitVec.ofNat 64 (w.toNat % 2 ^ 64) = BitVec.ofNat 64 (sigWin sig pos 64) ∧
    BitVec.ofNat 64 ((w.toNat % 2 ^ htCarryRawBits l) / 2 ^ 64) =
      BitVec.ofNat 64 (sigWin sig (pos + 64) (htCarryRawBits l - 64)) ∧
    BitVec.ofNat 64 (w.toNat / 2 ^ htCarryRawBits l) = BitVec.ofNat 64 sq := by
  dsimp only
  have hrb_eq : htCarryRawBits l = 64 + (htCarryRawBits l - 64) := by
    match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htCarryRawBits]
  have hN := ofParts_toNat (carried_fits l) (sig.extractLsb' pos (htCarryRawBits l)) hsq
  rw [extractLsb'_toNat_sigWin] at hN
  have hlo : sigWin sig pos (htCarryRawBits l) < 2 ^ htCarryRawBits l := sigWin_lt _ _ _
  have hmod : (ofParts (sig.extractLsb' pos (htCarryRawBits l)) sq).toNat % 2 ^ htCarryRawBits l =
      sigWin sig pos (htCarryRawBits l) := by
    rw [hN, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
  have hdiv : (ofParts (sig.extractLsb' pos (htCarryRawBits l)) sq).toNat / 2 ^ htCarryRawBits l = sq :=
    ofParts_hi (carried_fits l) _ hsq
  have hsp := sigWin_split sig pos 64 (htCarryRawBits l - 64)
  rw [← hrb_eq] at hsp
  refine ⟨?_, ?_, by rw [hdiv]⟩
  · congr 1
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 64 ≤ htCarryRawBits l)), hmod, hsp.1]
  · congr 1
    rw [hmod, hsp.2]

/-- `pack_sig`'s hi digit `(lo1 >> nb) | (hi << (64 - nb))` is `node / 2^(64 + nb)` (`nb ∈ {57, 58}`). -/
theorem hiDigit_regs (N : Node) (nb : Nat) (hnb : nb = 57 ∨ nb = 58) :
    (nodeLo1 N >>> nb) ||| (BitVec.ofNat 64 (nodeHiBit N) <<< (64 - nb)) =
      BitVec.ofNat 64 (N.toNat / 2 ^ (64 + nb)) := by
  have hN := N.isLt
  have hhi : nodeHiBit N < 2 := by rw [nodeHiBit_eq_div]; omega
  apply BitVec.eq_of_toNat_eq
  have hlo : (nodeLo1 N >>> nb).toNat < 2 ^ (64 - nb) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, nodeLo1_toNat]
    rcases hnb with rfl | rfl <;> omega
  rw [bv_or_shl_toNat _ _ (64 - nb) (by omega) hlo, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    nodeLo1_toNat, bv_ofNat_toNat_of_lt (by omega), nodeHiBit_eq_div]
  rw [bv_ofNat_toNat_of_lt (by rcases hnb with rfl | rfl <;> omega)]
  rcases hnb with rfl | rfl <;> omega

/-- `pack_sig`'s carried `sq` extraction on a full Merkle `auth[l][0]` (`InMerkle a0` => `nodeHiBit a0 = 0`):
    `(nodeLo1 a0 >>> (htCarryRawBits l - 64)) / htCarryT l = auth0Sq l a0`. -/
theorem carriedSq_regs (l : Nat) {a0 : Node} (ha0 : InMerkle a0) :
    rv64_divu (nodeLo1 a0 >>> (htCarryRawBits l - 64)) (BitVec.ofNat 64 (htCarryT l)) =
      BitVec.ofNat 64 (auth0Sq l a0) := by
  have hlt128 : a0.toNat < 2 ^ 128 := lt_trans ha0 (by unfold MERKLE_RADIX; norm_num)
  have hsh : (nodeLo1 a0 >>> (htCarryRawBits l - 64)).toNat = a0.toNat / 2 ^ htCarryRawBits l := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, nodeLo1_toNat,
      Nat.mod_eq_of_lt (by omega : a0.toNat / 2 ^ 64 < 2 ^ 64), Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
    match l with | 0 | 1 | 2 => decide | _ + 3 => simp [htCarryRawBits]
  have hTlt : htCarryT l < 2 ^ 64 := by
    unfold htCarryT; split <;> norm_num
  have hTpos : 0 < htCarryT l := htCarryT_pos l
  have hq : a0.toNat / 2 ^ htCarryRawBits l < 2 ^ 64 := by
    rw [← hsh]; exact (nodeLo1 a0 >>> (htCarryRawBits l - 64)).isLt
  have heq : nodeLo1 a0 >>> (htCarryRawBits l - 64) = BitVec.ofNat 64 (a0.toNat / 2 ^ htCarryRawBits l) := by
    apply BitVec.eq_of_toNat_eq; rw [hsh, bv_ofNat_toNat_of_lt hq]
  rw [heq, rv64_divu_ofNat' _ _ hq hTpos hTlt]; rfl

/-- Raw bits `< htCarryRawBits l` of `auth0Strip l a0` equal those of `a0`. -/
theorem auth0Strip_getLsbD (l : Nat) {a0 : Node} (ha0 : InMerkle a0) {j : Nat} (hj : j < htCarryRawBits l) :
    (auth0Strip l a0).getLsbD j = a0.getLsbD j := by
  have hto := ofParts_toNat (carried_fits l) (a0.setWidth (htCarryRawBits l)) (auth0Sq_lt ha0)
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat]
  change (ofParts (a0.setWidth (htCarryRawBits l)) (auth0Sq l a0)).toNat.testBit j = a0.toNat.testBit j
  rw [hto, testBit_add_mul_two_pow (a0.setWidth (htCarryRawBits l)).isLt, if_pos hj,
    BitVec.toNat_setWidth, Nat.testBit_mod_two_pow]; simp [hj]

/-- `H_msg`-carried wire node `ofParts (sig.extractLsb' pos 106) sq38` in verify's 3-dword `NARR` form
    `(lo0, lo1_part, sq38)` (`NARR[180] = auth[3][8]`). -/
theorem hmsgCarriedNode_regs (sig : Bytes S_BYTES) (pos sq : Nat) (hsq : sq < HMSG_CARRY_SQ_RADIX) :
    let w := ofParts (sig.extractLsb' pos HMSG_CARRY_RAW_BITS) sq
    BitVec.ofNat 64 (w.toNat % 2 ^ 64) = BitVec.ofNat 64 (sigWin sig pos 64) ∧
    BitVec.ofNat 64 ((w.toNat % 2 ^ HMSG_CARRY_RAW_BITS) / 2 ^ 64) =
      BitVec.ofNat 64 (sigWin sig (pos + 64) (HMSG_CARRY_RAW_BITS - 64)) ∧
    BitVec.ofNat 64 (w.toNat / 2 ^ HMSG_CARRY_RAW_BITS) = BitVec.ofNat 64 sq := by
  dsimp only
  have hrb_eq : HMSG_CARRY_RAW_BITS = 64 + (HMSG_CARRY_RAW_BITS - 64) := by decide
  have hN := ofParts_toNat hmsgCarried_fits (sig.extractLsb' pos HMSG_CARRY_RAW_BITS) hsq
  rw [extractLsb'_toNat_sigWin] at hN
  have hlo : sigWin sig pos HMSG_CARRY_RAW_BITS < 2 ^ HMSG_CARRY_RAW_BITS := sigWin_lt _ _ _
  have hmod : (ofParts (sig.extractLsb' pos HMSG_CARRY_RAW_BITS) sq).toNat % 2 ^ HMSG_CARRY_RAW_BITS =
      sigWin sig pos HMSG_CARRY_RAW_BITS := by
    rw [hN, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
  have hdiv : (ofParts (sig.extractLsb' pos HMSG_CARRY_RAW_BITS) sq).toNat / 2 ^ HMSG_CARRY_RAW_BITS = sq :=
    ofParts_hi hmsgCarried_fits _ hsq
  have hsp := sigWin_split sig pos 64 (HMSG_CARRY_RAW_BITS - 64)
  rw [← hrb_eq] at hsp
  refine ⟨?_, ?_, by rw [hdiv]⟩
  · congr 1
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 64 ≤ HMSG_CARRY_RAW_BITS)), hmod, hsp.1]
  · congr 1
    rw [hmod, hsp.2]

/-- `pack_sig`'s `sq38` extraction on a full Merkle `auth[3][8]` (`InMerkle a38` => `nodeHiBit a38 = 0`):
    `(nodeLo1 a38 >>> 42) / HMSG_CARRY_T = auth38Sq a38`. -/
theorem hmsgCarriedSq_regs {a38 : Node} (ha38 : InMerkle a38) :
    rv64_divu (nodeLo1 a38 >>> (HMSG_CARRY_RAW_BITS - 64)) (BitVec.ofNat 64 HMSG_CARRY_T) =
      BitVec.ofNat 64 (auth38Sq a38) := by
  have hlt128 : a38.toNat < 2 ^ 128 := lt_trans ha38 (by unfold MERKLE_RADIX; norm_num)
  have hsh : (nodeLo1 a38 >>> (HMSG_CARRY_RAW_BITS - 64)).toNat = a38.toNat / 2 ^ HMSG_CARRY_RAW_BITS := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, nodeLo1_toNat,
      Nat.mod_eq_of_lt (by omega : a38.toNat / 2 ^ 64 < 2 ^ 64), Nat.div_div_eq_div_mul, ← pow_add]
    congr 2
  have hq : a38.toNat / 2 ^ HMSG_CARRY_RAW_BITS < 2 ^ 64 := by
    rw [← hsh]; exact (nodeLo1 a38 >>> (HMSG_CARRY_RAW_BITS - 64)).isLt
  have heq : nodeLo1 a38 >>> (HMSG_CARRY_RAW_BITS - 64) = BitVec.ofNat 64 (a38.toNat / 2 ^ HMSG_CARRY_RAW_BITS) := by
    apply BitVec.eq_of_toNat_eq; rw [hsh, bv_ofNat_toNat_of_lt hq]
  rw [heq, rv64_divu_ofNat' _ _ hq (by decide) (by decide)]; rfl

/-- Raw bits `< 106` of `auth38Strip a38` equal those of `a38`. -/
theorem auth38Strip_getLsbD {a38 : Node} (ha38 : InMerkle a38) {j : Nat} (hj : j < HMSG_CARRY_RAW_BITS) :
    (auth38Strip a38).getLsbD j = a38.getLsbD j := by
  have hto := ofParts_toNat hmsgCarried_fits (a38.setWidth HMSG_CARRY_RAW_BITS) (auth38Sq_lt ha38)
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat]
  change (ofParts (a38.setWidth HMSG_CARRY_RAW_BITS) (auth38Sq a38)).toNat.testBit j = a38.toNat.testBit j
  rw [hto, testBit_add_mul_two_pow (a38.setWidth HMSG_CARRY_RAW_BITS).isLt, if_pos hj,
    BitVec.toNat_setWidth, Nat.testBit_mod_two_pow]; simp [hj]

/-- Whether `NARR` slot `i < 180` is one of the 4 HT carried `auth[l][0]` slots (`143, 152, 161, 171`). -/
def narrCarryLayer (i : Nat) : Option Nat :=
  if i < 139 then none else merkleCarryLayer (i - 139)

/-- Verify-side `NARR[i]` layout: ordinary `NarrAt` on non-carried slots; `(lo0, lo1_part, sq)` on the 5 carried slots
    (`143, 152, 161, 171` = HT `auth[l][0]`, and `179` = `H_msg` `auth[3][8]`). -/
def NarrAtVer (s : MachineState) (i : Nat) (w : Node) : Prop :=
  match narrCarryLayer i with
  | some l =>
    s.getMem (narrW i 0) = BitVec.ofNat 64 (w.toNat % 2 ^ 64) ∧
    s.getMem (narrW i 8) = BitVec.ofNat 64 ((w.toNat % 2 ^ htCarryRawBits l) / 2 ^ 64) ∧
    s.getMem (narrW i 16) = BitVec.ofNat 64 (w.toNat / 2 ^ htCarryRawBits l)
  | none =>
    if i = 179 then
      s.getMem (narrW i 0) = BitVec.ofNat 64 (w.toNat % 2 ^ 64) ∧
      s.getMem (narrW i 8) = BitVec.ofNat 64 ((w.toNat % 2 ^ HMSG_CARRY_RAW_BITS) / 2 ^ 64) ∧
      s.getMem (narrW i 16) = BitVec.ofNat 64 (w.toNat / 2 ^ HMSG_CARRY_RAW_BITS)
    else NarrAt s i w

/-- All `180` wire nodes of `p` in verify's `NARR` layout (`unpack_sig` postcondition). -/
def NarrSigAtVer (s : MachineState) (p : ParsedSig) : Prop :=
  ∀ i < N_NARR, NarrAtVer s i (narrNodeOf p i)

/-- Sign-side `NARR[i]` layout: ordinary `NarrAt` on non-carried slots; full Merkle `a0`/`a38` stripping to `w`
    on the 5 carried slots (`143, 152, 161, 171` and `179`). -/
def NarrAtSign (s : MachineState) (i : Nat) (w : Node) : Prop :=
  match narrCarryLayer i with
  | some l => ∃ a0 : Node, InMerkle a0 ∧ auth0Strip l a0 = w ∧ NarrAt s i a0
  | none =>
    if i = 179 then ∃ a38 : Node, InMerkle a38 ∧ auth38Strip a38 = w ∧ NarrAt s i a38
    else NarrAt s i w

/-- All `180` wire nodes of `p` in sign's `NARR` layout (`pack_sig` precondition). -/
def NarrSigAtSign (s : MachineState) (p : ParsedSig) : Prop :=
  ∀ i < N_NARR, NarrAtSign s i (narrNodeOf p i)

theorem NarrSigAtVer.narrAt_of_nonCarried {s : MachineState} {p : ParsedSig}
    (h : NarrSigAtVer s p) {i : Nat} (hi : i < N_NARR) (hnc : narrCarryLayer i = none) (h179 : i ≠ 179) :
    NarrAt s i (narrNodeOf p i) := by
  have hi' := h i hi; unfold NarrAtVer at hi'; rw [hnc, if_neg h179] at hi'; exact hi'

theorem NarrSigAtVer.narrAt_lt139 {s : MachineState} {p : ParsedSig}
    (h : NarrSigAtVer s p) {i : Nat} (hi : i < 139) :
    NarrAt s i (narrNodeOf p i) :=
  h.narrAt_of_nonCarried (by unfold N_NARR; omega) (by unfold narrCarryLayer; rw [if_pos hi]) (by omega)

theorem NarrSigAtVer.carried_at {s : MachineState} {p : ParsedSig}
    (h : NarrSigAtVer s p) {l : Nat} (hl : l < 4) :
    let i := 139 + htAuthBase l
    let w := p.merkle ⟨htAuthBase l, by match l with | 0 | 1 | 2 => decide | 3 => decide⟩
    s.getMem (narrW i 0) = BitVec.ofNat 64 (w.toNat % 2 ^ 64) ∧
    s.getMem (narrW i 8) = BitVec.ofNat 64 ((w.toNat % 2 ^ htCarryRawBits l) / 2 ^ 64) ∧
    s.getMem (narrW i 16) = BitVec.ofNat 64 (w.toNat / 2 ^ htCarryRawBits l) := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simpa [NarrAtVer, narrCarryLayer, narrNodeOf, htAuthBase, merkleCarryLayer] using h 143 (by decide)
  · simpa [NarrAtVer, narrCarryLayer, narrNodeOf, htAuthBase, merkleCarryLayer] using h 152 (by decide)
  · simpa [NarrAtVer, narrCarryLayer, narrNodeOf, htAuthBase, merkleCarryLayer] using h 161 (by decide)
  · simpa [NarrAtVer, narrCarryLayer, narrNodeOf, htAuthBase, merkleCarryLayer] using h 171 (by decide)

theorem NarrSigAtVer.hmsgCarried_at {s : MachineState} {p : ParsedSig}
    (h : NarrSigAtVer s p) :
    let w := p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩
    s.getMem (narrW 179 0) = BitVec.ofNat 64 (w.toNat % 2 ^ 64) ∧
    s.getMem (narrW 179 8) = BitVec.ofNat 64 ((w.toNat % 2 ^ HMSG_CARRY_RAW_BITS) / 2 ^ 64) ∧
    s.getMem (narrW 179 16) = BitVec.ofNat 64 (w.toNat / 2 ^ HMSG_CARRY_RAW_BITS) := by
  simpa [NarrAtVer, narrCarryLayer, narrNodeOf, HMSG_CARRY_SLOT, merkleCarryLayer] using h 179 (by decide)

/-! ### 3. `SMALL` radices and chunked-division digits (`W10-2873`) -/

/-- Product of the first `l` HT counter radices (`htMaxCtr 0..l-1`). -/
def ctrProd : Nat → Nat
  | 0 => 1
  | l + 1 => ctrProd l * htMaxCtr l

/-- Product of all `4` HT counter radices. -/
def CTRP : Nat := ctrProd 4

theorem ctrProd_pos (l : Nat) : 0 < ctrProd l := by
  induction l with
  | zero => exact Nat.one_pos
  | succ l ih => exact Nat.mul_pos ih (htMaxCtr_pos l)

/-- Carried `sq` radix `k < 5`: `htCarrySqRadix 0..3` (`5, 5, 6, 6`), then `HMSG_CARRY_SQ_RADIX = 7`. -/
def sqRad (k : Nat) : Nat := if k < 4 then htCarrySqRadix k else HMSG_CARRY_SQ_RADIX

theorem sqRad_pos (k : Nat) : 0 < sqRad k := by
  unfold sqRad; split_ifs
  · exact htCarrySqRadix_pos k
  · decide

/-- Product of the first `k` carried `sq` radices (`sqRad 0..k-1`). -/
def sqProd : Nat → Nat
  | 0 => 1
  | k + 1 => sqProd k * sqRad k

/-- Product of all `5` carried `sq` radices (`5 * 5 * 6 * 6 * 7 = 6,300`). -/
def SQP : Nat := sqProd 5

theorem sqProd_pos (k : Nat) : 0 < sqProd k := by
  induction k with
  | zero => exact Nat.one_pos
  | succ k ih => exact Nat.mul_pos ih (sqRad_pos k)

theorem SQP_val : SQP = 6300 := by decide

/-- Non-carried hi-digit radix `j < 174`: `141` for step-1 (`j < 13`), `67` for chain / non-carried Merkle (`j ≥ 13`). -/
def hiRad (j : Nat) : Nat := if j < 13 then 141 else 67

/-- Prefix product of the first `j` non-carried hi radices. -/
def hiProd (j : Nat) : Nat := if j ≤ 13 then 141 ^ j else 141 ^ 13 * 67 ^ (j - 13)

theorem hiRad_pos (j : Nat) : 0 < hiRad j := by unfold hiRad; split_ifs <;> norm_num

theorem hiProd_pos (j : Nat) : 0 < hiProd j := by unfold hiProd; split_ifs <;> positivity

theorem hiProd_succ (j : Nat) : hiProd (j + 1) = hiProd j * hiRad j := by
  unfold hiProd hiRad
  by_cases h : j < 13
  · rw [if_pos (by omega), if_pos (by omega), if_pos h, pow_succ]
  · rw [if_neg (by omega), if_neg h]
    by_cases h13 : j = 13
    · subst h13; rw [if_pos le_rfl]; simp
    · rw [if_neg (by omega), show j + 1 - 13 = (j - 13) + 1 by omega, pow_succ]; ring

theorem smallRadices_eq :
    smallRadices = [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3, 5, 5, 6, 6, 7] ++
      (List.replicate 13 141 ++ List.replicate 161 67) := by
  decide +kernel

theorem smallRadices_length : smallRadices.length = 183 := by
  rw [smallRadices, List.length_ofFn]

theorem smallRadices_getD_lo {l : Nat} (hl : l < 4) : smallRadices.getD l 0 = htMaxCtr l := by
  rw [smallRadices_eq]
  interval_cases l <;> rfl

theorem smallRadices_getD_sq {k : Nat} (hk : k < 5) : smallRadices.getD (4 + k) 0 = sqRad k := by
  rw [smallRadices_eq]
  interval_cases k <;> rfl

theorem smallRadices_getD_sq_ht {l : Nat} (hl : l < 4) : smallRadices.getD (4 + l) 0 = htCarrySqRadix l := by
  rw [smallRadices_getD_sq (by omega)]; unfold sqRad; rw [if_pos hl]

theorem smallRadices_getD_sq38 : smallRadices.getD 8 0 = HMSG_CARRY_SQ_RADIX := by
  exact smallRadices_getD_sq (k := 4) (by decide)

theorem smallRadices_getD_hi {j : Nat} (hj : j < 174) : smallRadices.getD (9 + j) 0 = hiRad j := by
  rw [smallRadices_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  have hl : [htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3, 5, 5, 6, 6, 7].length = 9 := rfl
  rw [hl, show 9 + j - 9 = j by omega]
  unfold hiRad
  by_cases h13 : j < 13
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate, if_pos h13, if_pos h13]; rfl
  · rw [List.getElem?_append_right (by simp; omega), List.length_replicate, List.getElem?_replicate,
      if_pos (by omega), if_neg h13]; rfl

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

theorem smallRadices_take_sq {k : Nat} (hk : k ≤ 5) : (smallRadices.take (4 + k)).prod = CTRP * sqProd k := by
  induction k with
  | zero => rw [smallRadices_take_lo le_rfl]; simp [CTRP, sqProd]
  | succ k ih =>
    rw [show 4 + (k + 1) = (4 + k) + 1 by omega, prod_take_succ_getD _ _ (by rw [smallRadices_length]; omega),
      ih (by omega), smallRadices_getD_sq (by omega), Nat.mul_assoc]; rfl

theorem smallRadices_take_hi {j : Nat} (hj : j ≤ 174) :
    (smallRadices.take (9 + j)).prod = CTRP * SQP * hiProd j := by
  induction j with
  | zero => rw [smallRadices_take_sq le_rfl]; simp [SQP, hiProd]
  | succ j ih =>
    rw [show 9 + (j + 1) = (9 + j) + 1 by omega, prod_take_succ_getD _ _ (by rw [smallRadices_length]; omega),
      ih (by omega), smallRadices_getD_hi (by omega), hiProd_succ, Nat.mul_assoc]

theorem smallRadices_prod : smallRadices.prod = CTRP * SQP * hiProd 174 := by
  rw [← smallRadices_take_hi (le_refl 174), List.take_of_length_le (by rw [smallRadices_length])]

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

/-- Carried `sq` digit `k < 5` (`SMALL` digit `4 + k`; `k = 4` is `sq38`) of `V`. -/
def sqdig (V k : Nat) : Nat := (V / (CTRP * sqProd k)) % sqRad k

theorem sqdig_lt (V k : Nat) : sqdig V k < sqRad k := Nat.mod_lt _ (sqRad_pos k)

theorem sqdig_lt_ht (V : Nat) {l : Nat} (hl : l < 4) : sqdig V l < htCarrySqRadix l := by
  have := sqdig_lt V l; unfold sqRad at this; rwa [if_pos hl] at this

theorem sqdig_lt_38 (V : Nat) : sqdig V 4 < HMSG_CARRY_SQ_RADIX := sqdig_lt V 4

theorem decode_small_sq (V : Nat) {k : Nat} (hk : k < 5) :
    (FracCodec.decode smallRadices V).getD (4 + k) 0 = sqdig V k := by
  rw [decode_getD _ _ _ (by rw [smallRadices_length]; omega), smallRadices_take_sq (by omega),
    smallRadices_getD_sq hk]; rfl

/-- Extracting all 5 `sq` digits (`5, 5, 6, 6, 7`) from ONE chunk `rem = (V / CTRP) % 6300`. -/
theorem sqdig_of_chunk (V : Nat) :
    let rem := (V / CTRP) % SQP
    sqdig V 0 = rem % 5 ∧
    sqdig V 1 = (rem / 5) % 5 ∧
    sqdig V 2 = ((rem / 5) / 5) % 6 ∧
    sqdig V 3 = (((rem / 5) / 5) / 6) % 6 ∧
    sqdig V 4 = (((rem / 5) / 5) / 6) / 6 := by
  dsimp only
  have hsq0 : sqProd 0 = 1 := rfl
  have hsq1 : sqProd 1 = 5 := rfl
  have hsq2 : sqProd 2 = 25 := rfl
  have hsq3 : sqProd 3 = 150 := rfl
  have hsq4 : sqProd 4 = 900 := rfl
  unfold sqdig
  rw [hsq0, hsq1, hsq2, hsq3, hsq4, SQP_val]
  simp only [sqRad, htCarrySqRadix, HMSG_CARRY_SQ_RADIX, Nat.mul_one, ← Nat.div_div_eq_div_mul]
  norm_num only; simp only [↓reduceIte]
  set Q0 := V / CTRP
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show (6300 : Nat) = 5 * 1260 by decide, Nat.mod_mul_right_mod]
  · rw [show (6300 : Nat) = 5 * 1260 by decide, Nat.mod_mul_right_div_self,
        show (1260 : Nat) = 5 * 252 by decide, Nat.mod_mul_right_mod]
  · rw [show (6300 : Nat) = 5 * 1260 by decide, Nat.mod_mul_right_div_self,
        show (1260 : Nat) = 5 * 252 by decide, Nat.mod_mul_right_div_self,
        show (252 : Nat) = 6 * 42 by decide, Nat.mod_mul_right_mod,
        show (25 : Nat) = 5 * 5 by decide, ← Nat.div_div_eq_div_mul]
  · rw [show (6300 : Nat) = 5 * 1260 by decide, Nat.mod_mul_right_div_self,
        show (1260 : Nat) = 5 * 252 by decide, Nat.mod_mul_right_div_self,
        show (252 : Nat) = 6 * 42 by decide, Nat.mod_mul_right_div_self,
        show (42 : Nat) = 6 * 7 by decide, Nat.mod_mul_right_mod,
        show (150 : Nat) = 25 * 6 by decide, show (25 : Nat) = 5 * 5 by decide,
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  · rw [show (6300 : Nat) = 5 * 1260 by decide, Nat.mod_mul_right_div_self,
        show (1260 : Nat) = 5 * 252 by decide, Nat.mod_mul_right_div_self,
        show (252 : Nat) = 6 * 42 by decide, Nat.mod_mul_right_div_self,
        show (42 : Nat) = 6 * 7 by decide, Nat.mod_mul_right_div_self,
        show (900 : Nat) = 150 * 6 by decide, show (150 : Nat) = 25 * 6 by decide,
        show (25 : Nat) = 5 * 5 by decide,
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]

/-- Decoded non-carried hi digit `j` (`SMALL` digit `9 + j`, `j < 174`) of `V`. -/
def hdig (V j : Nat) : Nat := (V / (CTRP * SQP * hiProd j)) % hiRad j

theorem hdig_lt (V j : Nat) : hdig V j < hiRad j := Nat.mod_lt _ (hiRad_pos j)

theorem hdig_lt141 (V j : Nat) : hdig V j < 141 :=
  lt_of_lt_of_le (hdig_lt V j) (by unfold hiRad; split_ifs <;> norm_num)

/-- Non-carried hi digit `j` (`SMALL` digit `9 + j`) of `decode smallRadices V`. -/
theorem decode_small_hi (V : Nat) {j : Nat} (hj : j < 174) :
    (FracCodec.decode smallRadices V).getD (9 + j) 0 = hdig V j := by
  rw [decode_getD _ _ _ (by rw [smallRadices_length]; omega), smallRadices_take_hi (by omega),
    smallRadices_getD_hi hj]; rfl

/-- Step-1 hi digits (`j < 13`, base `141`). -/
theorem hdig_g0 (V : Nat) {j : Nat} (hj : j < 13) : hdig V j = (V / (CTRP * SQP * 141 ^ j)) % 141 := by
  unfold hdig hiProd hiRad; rw [if_pos (by omega), if_pos hj]

/-- Chain / non-carried Merkle hi digits (`13 ≤ j`, base `67`). -/
theorem hdig_g1 (V : Nat) {j : Nat} (hj : 13 ≤ j) :
    hdig V j = (V / (CTRP * SQP * 141 ^ 13 * 67 ^ (j - 13))) % 67 := by
  unfold hdig hiProd hiRad
  by_cases h : j = 13
  · subst h; rw [if_pos le_rfl, if_neg (by omega)]; simp
  · rw [if_neg (by omega), if_neg (by omega)]; congr 2; ring

/-- Digit `m < 4` of a base-`B` chunk `Q mod B⁴`. -/
theorem chunkDigit (B Q m : Nat) (hm : m < 4) : ((Q % B ^ 4) / B ^ m) % B = (Q / B ^ m) % B := by
  rw [show B ^ 4 = B ^ m * B ^ (4 - m) by rw [← pow_add]; congr 1; omega, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self B (by omega))

/-- Limb-shrinking threshold inequalities for `unpack_sig` (`37 -> 31 -> 22 -> 12`). -/
theorem shrink_bound_31 : 67 ^ 161 < 2 ^ (32 * 31) := by decide +kernel
theorem shrink_bound_22 : 67 ^ 111 < 2 ^ (32 * 22) := by decide +kernel
theorem shrink_bound_12 : 67 ^ 61 < 2 ^ (32 * 12) := by decide +kernel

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

/-- The initial `SMALL` limbs: `V = SIG bits [0, 1163)`; limbs `0..35` are `SIG` words, limb `36` is `word 36 &&& 2047`. -/
theorem smallLimb_lo (x : Nat) {i : Nat} (hi : i ≤ 35) :
    ((x % 2 ^ 1163) / 2 ^ (32 * i)) % 2 ^ 32 = (x / 2 ^ (32 * i)) % 2 ^ 32 := by
  rw [show (2 : Nat) ^ 1163 = 2 ^ (32 * i) * 2 ^ (1163 - 32 * i) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

theorem smallLimb_36 (x : Nat) :
    ((x % 2 ^ 1163) / 2 ^ (32 * 36)) % 2 ^ 32 = ((x / 2 ^ (32 * 36)) % 2 ^ 32) % 2 ^ 11 := by
  rw [show (2 : Nat) ^ 1163 = 2 ^ (32 * 36) * 2 ^ 11 by rw [← pow_add], Nat.mod_mul_right_div_self,
    Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by positivity)) (by decide)),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 11 ≤ 32))]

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

theorem smallDigits_length (p : ParsedSig) : (smallDigits p).length = 183 := by
  rw [smallDigits, List.length_ofFn]

theorem smallDigits_getD (p : ParsedSig) {i : Nat} (hi : i < 183) : (smallDigits p).getD i 0 = smallDigitAt p i := by
  simp only [smallDigits, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some]

theorem smallDigits_getD_lo (p : ParsedSig) {l : Nat} (hl : l < 4) :
    (smallDigits p).getD l 0 = p.ctrsHt ⟨l, by unfold D_LAYERS; omega⟩ := by
  rw [smallDigits_getD p (by omega)]
  unfold smallDigitAt
  rw [dif_pos (by unfold D_LAYERS; omega)]

theorem smallDigits_getD_sq (p : ParsedSig) {l : Nat} (hl : l < 4) :
    (smallDigits p).getD (4 + l) 0 =
      (p.merkle ⟨htAuthBase l, by match l with | 0 | 1 | 2 => decide | 3 => decide⟩).toNat /
        2 ^ htCarryRawBits l := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> {
    rw [smallDigits_getD p (by omega)]
    simp [smallDigitAt, D_LAYERS, htAuthBase, MERKLE_SLOTS]
  }

theorem smallDigits_getD_sq38 (p : ParsedSig) :
    (smallDigits p).getD 8 0 = (p.merkle ⟨HMSG_CARRY_SLOT, by decide⟩).toNat / 2 ^ HMSG_CARRY_RAW_BITS := by
  rw [smallDigits_getD p (by decide)]
  simp [smallDigitAt, D_LAYERS]

/-! ### 6. Wire positions and `sigBit` -/

/-- First bit of wire node `i` (`NARR` order) in the raw stream (`[1163, 22983)`). -/
def wirePos (i : Nat) : Nat :=
  if i ≤ 13 then 1163 + 121 * i else if i < 139 then 2833 + 122 * (i - 14) else merkleBitOff (i - 139)

/-- `lo` width beyond the first dword of wire node `i`: `57` step-1, `33` R, `58` chain,
    `45` carried HT (`143,152,161,171`), `44` carried `H_msg` (`179`), `57` non-carried Merkle. -/
def wireNb (i : Nat) : Nat :=
  if i < 13 then 57
  else if i = 13 then 33
  else if i < 139 then 58
  else merkleRawBits (i - 139) - 64

/-- Raw-stream width of wire node `i`: `64 + wireNb i` (`121, 97, 122, 109, 108, 121`). -/
def wireW (i : Nat) : Nat := 64 + wireNb i

/-- Number of non-carried hi digits among wire nodes `0..n-1` (skips `13, 143, 152, 161, 171, 179`). -/
def hcount (n : Nat) : Nat :=
  n - (if 13 < n then 1 else 0)
    - (if 143 < n then 1 else 0)
    - (if 152 < n then 1 else 0)
    - (if 161 < n then 1 else 0)
    - (if 171 < n then 1 else 0)
    - (if 179 < n then 1 else 0)

theorem hcount_0 : hcount 0 = 0 := rfl
theorem hcount_179 : hcount 179 = 174 := rfl
theorem hcount_180 : hcount 180 = 174 := rfl

theorem hcount_succ_nonCarried {i : Nat} (hR : i ≠ 13) (hnc : narrCarryLayer i = none) (h179 : i ≠ 179) :
    hcount (i + 1) = hcount i + 1 := by
  have h1 : i ≠ 143 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
  have h2 : i ≠ 152 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
  have h3 : i ≠ 161 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
  have h4 : i ≠ 171 := fun h => by subst h; simp [narrCarryLayer, merkleCarryLayer] at hnc
  have hstep : ∀ c, i ≠ c → (if c < i + 1 then 1 else 0) = (if c < i then 1 else 0) := by
    intro c hc; by_cases h : c < i <;> simp [h, show (c < i + 1) ↔ c < i by omega]
  unfold hcount
  rw [hstep 13 hR, hstep 143 h1, hstep 152 h2, hstep 161 h3, hstep 171 h4, hstep 179 h179]
  have hle : (if 13 < i then 1 else 0) + (if 143 < i then 1 else 0) + (if 152 < i then 1 else 0) +
      (if 161 < i then 1 else 0) + (if 171 < i then 1 else 0) + (if 179 < i then 1 else 0) ≤ i := by
    split_ifs <;> omega
  omega

theorem hcount_succ_skip {i : Nat} (h : i = 13 ∨ narrCarryLayer i ≠ none ∨ i = 179) :
    hcount (i + 1) = hcount i := by
  rcases h with rfl | hne | rfl
  · decide
  · have hc : i = 143 ∨ i = 152 ∨ i = 161 ∨ i = 171 := by
      unfold narrCarryLayer at hne
      by_cases h139 : i < 139
      · rw [if_pos h139] at hne; exact absurd rfl hne
      · rw [if_neg h139] at hne; unfold merkleCarryLayer at hne
        split at hne <;> first | exact absurd rfl hne | omega
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  · decide

theorem wirePos_succ {i : Nat} (hi : i < 180) : wirePos (i + 1) = wirePos i + wireW i := by
  have hall : (List.range 180).all (fun k => decide (wirePos (k + 1) = wirePos k + wireW k)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr hi))

theorem wirePos_0 : wirePos 0 = 1163 := rfl
theorem wirePos_180 : wirePos 180 = 22983 := by decide

theorem wirePos_le {i : Nat} (hi : i ≤ 180) : wirePos i ≤ 22983 := by
  have hall : (List.range 181).all (fun k => decide (wirePos k ≤ 22983)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr (by omega)))

theorem wirePos_ge {i : Nat} (hi : i ≤ 180) : 1163 ≤ wirePos i := by
  have hall : (List.range 181).all (fun k => decide (1163 ≤ wirePos k)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall i (List.mem_range.mpr (by omega)))

theorem sigBit_small (p : ParsedSig) {b : Nat} (hb : b < 1163) : sigBit p b = (smallOf p).testBit b := by
  simp [sigBit, hb]

theorem sigBit_pad (p : ParsedSig) : sigBit p 22983 = false := by simp [sigBit]

/-- Bit `j` of wire node `i` (`j < wireW i`) is `sigBit p (wirePos i + j)`. -/
theorem sigBit_wire (p : ParsedSig) {i j : Nat} (hi : i < 180) (hj : j < wireW i) :
    sigBit p (wirePos i + j) = (narrNodeOf p i).getLsbD j := by
  by_cases h13 : i < 13
  · have hw : wirePos i = 1163 + 121 * i := by unfold wirePos; rw [if_pos (by omega)]
    have hW : wireW i = 121 := by unfold wireW wireNb; rw [if_pos h13]
    rw [hW] at hj
    have e : narrNodeOf p i = p.step1 ⟨i, by unfold STEP1_SLOTS; omega⟩ := by
      unfold narrNodeOf; rw [dif_pos h13]
    rw [hw, e]
    have hk : (1163 + 121 * i + j - 1163) / 121 = i := by omega
    have hm : (1163 + 121 * i + j - 1163) % 121 = j := by omega
    simp only [sigBit, show ¬ (1163 + 121 * i + j < 1163) by omega, show 1163 + 121 * i + j < 2736 by omega,
      ↓reduceIte, hk, hm, show i < STEP1_SLOTS by unfold STEP1_SLOTS; omega, ↓reduceDIte]
  · by_cases hR : i = 13
    · subst hR
      have hW : wireW 13 = 97 := rfl
      rw [hW] at hj
      rw [show narrNodeOf p 13 = p.r.setWidth 129 from narrNodeOf_R p, BitVec.getLsbD_setWidth,
        show wirePos 13 = 2736 from rfl]
      simp only [sigBit, show ¬ (2736 + j < 1163) by omega, show ¬ (2736 + j < 2736) by omega,
        show 2736 + j < 2833 by omega, ↓reduceIte, Nat.add_sub_cancel_left, show j < 129 by omega,
        decide_true, Bool.true_and]
    · by_cases h139 : i < 139
      · have hw : wirePos i = 2833 + 122 * (i - 14) := by unfold wirePos; rw [if_neg (by omega), if_pos h139]
        have hW : wireW i = 122 := by unfold wireW wireNb; rw [if_neg h13, if_neg hR, if_pos h139]
        rw [hW] at hj
        have e : narrNodeOf p i = p.chains ⟨i - 14, by unfold CHAIN_SLOTS; omega⟩ := by
          unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_pos h139]
        rw [hw, e]
        have hk : (2833 + 122 * (i - 14) + j - 2833) / 122 = i - 14 := by omega
        have hm : (2833 + 122 * (i - 14) + j - 2833) % 122 = j := by omega
        simp only [sigBit, show ¬ (2833 + 122 * (i - 14) + j < 1163) by omega,
          show ¬ (2833 + 122 * (i - 14) + j < 2736) by omega, show ¬ (2833 + 122 * (i - 14) + j < 2833) by omega,
          show 2833 + 122 * (i - 14) + j < 18083 by omega, ↓reduceIte, hk, hm,
          show i - 14 < CHAIN_SLOTS by unfold CHAIN_SLOTS; omega, ↓reduceDIte]
      · have hk_lt : i - 139 < MERKLE_SLOTS := by unfold MERKLE_SLOTS; omega
        have hw : wirePos i = merkleBitOff (i - 139) := by unfold wirePos; rw [if_neg (by omega), if_neg h139]
        have hW : wireW i = merkleRawBits (i - 139) := by
          unfold wireW wireNb; rw [if_neg h13, if_neg hR, if_neg h139]
          have h64 : 64 ≤ merkleRawBits (i - 139) := by
            have hall : (List.range 41).all (fun k => decide (64 ≤ merkleRawBits k)) = true := by decide +kernel
            exact of_decide_eq_true (List.all_eq_true.mp hall (i - 139) (List.mem_range.mpr (by unfold MERKLE_SLOTS at hk_lt; omega)))
          omega
        rw [hW] at hj
        have e : narrNodeOf p i = p.merkle ⟨i - 139, hk_lt⟩ := by
          unfold narrNodeOf; rw [dif_neg h13, if_neg hR, dif_neg h139, dif_pos hi]
        rw [hw, e]
        have hpos_ge : 18083 ≤ merkleBitOff (i - 139) := by
          have hall : (List.range 41).all (fun k => decide (18083 ≤ merkleBitOff k)) = true := by decide +kernel
          exact of_decide_eq_true (List.all_eq_true.mp hall (i - 139) (List.mem_range.mpr (by unfold MERKLE_SLOTS at hk_lt; omega)))
        have hpos_lt : merkleBitOff (i - 139) + j < 22983 := by
          have hall : (List.range 41).all (fun k => decide (merkleBitOff k + merkleRawBits k ≤ 22983)) = true := by decide +kernel
          have hle := of_decide_eq_true (List.all_eq_true.mp hall (i - 139) (List.mem_range.mpr (by unfold MERKLE_SLOTS at hk_lt; omega)))
          omega
        have hslot : merkleSlotOfBit (merkleBitOff (i - 139) + j) = i - 139 := by
          have hinv : ∀ k < 41, ∀ m < merkleRawBits k, merkleSlotOfBit (merkleBitOff k + m) = k := by
            intro k hk m hm
            have hall : (List.range 41).all (fun k =>
                (List.range (merkleRawBits k)).all (fun m => decide (merkleSlotOfBit (merkleBitOff k + m) = k))) = true := by
              decide +kernel
            exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall k (List.mem_range.mpr hk)) m (List.mem_range.mpr hm))
          exact hinv (i - 139) (by unfold MERKLE_SLOTS at hk_lt; omega) j hj
        simp only [sigBit, show ¬ (merkleBitOff (i - 139) + j < 1163) by omega,
          show ¬ (merkleBitOff (i - 139) + j < 2736) by omega, show ¬ (merkleBitOff (i - 139) + j < 2833) by omega,
          show ¬ (merkleBitOff (i - 139) + j < 18083) by omega, show merkleBitOff (i - 139) + j < 22983 by omega,
          ↓reduceIte, hslot, hk_lt, ↓reduceDIte, Nat.add_sub_cancel_left]

theorem nodeLo0_getLsbD (N : Node) {j : Nat} (hj : j < 64) : (nodeLo0 N).getLsbD j = N.getLsbD j := by
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, nodeLo0_toNat, Nat.testBit_mod_two_pow]; simp [hj]

theorem nodeLo1_getLsbD (N : Node) {j : Nat} (hj : j < 64) : (nodeLo1 N).getLsbD j = N.getLsbD (64 + j) := by
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, nodeLo1_toNat, Nat.testBit_mod_two_pow]
  simp only [hj, decide_true, Bool.true_and]
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

theorem nodeHi_getLsbD (N : Node) : (BitVec.ofNat 64 (nodeHiBit N)).getLsbD 0 = N.getLsbD 128 := by
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat,
    bv_ofNat_toNat_of_lt (by rw [nodeHiBit_eq_div]; have := N.isLt; omega),
    nodeHiBit_eq_div, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

theorem sigWin_one (sig : Bytes S_BYTES) (pos : Nat) : sigWin sig pos 1 = (sig.getLsbD pos).toNat := by
  unfold sigWin
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : (sig.toNat / 2 ^ pos) % 2 < 2 := Nat.mod_lt _ (by decide)
  cases h : (sig.toNat / 2 ^ pos) % 2 with
  | zero => simp
  | succ n =>
    have hn : n = 0 := by omega
    subst hn; simp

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

theorem step_lhu {image : Image} {base : Word} {code : List (BitVec 32)} (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) {rd rs : Reg} {off : BitVec 12} (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.LHU rd rs off))) (hrd : rd ≠ .x0)
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * idx))
    (hv : accessValid (u.getReg rs + signExtend12 off) 2 = true) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      v.getReg rd = (u.getHalfword (u.getReg rs + signExtend12 off)).zeroExtend 64 ∧
      RegsPreserved [rd] u v ∧ (∀ a, v.getMem a = u.getMem a) := by
  have hf : fetch image u = some (.base (.LHU rd rs off)) := by rw [CodeAt.fetch_at hcode idx w hw u hpc, hdec]
  have hst := Steps.of_lhu hf hv
  refine ⟨_, hst, ?_, ?_, ?_, ?_⟩
  · change u.pc + 4#64 = _; rw [hpc, pc_next]
  · rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd]
  · exact (setReg_regsPreserved (by simp) u _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  · intro a; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

theorem step_sh {image : Image} {base : Word} {code : List (BitVec 32)} (hcode : CodeAt image base code)
    (idx : Nat) (w : BitVec 32) {rs1 rs2 : Reg} {off : BitVec 12} (hw : code[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.SH rs1 rs2 off)))
    (u : MachineState) (hpc : u.pc = base + BitVec.ofNat 64 (4 * idx))
    (hv : accessValid (u.getReg rs1 + signExtend12 off) 2 = true) :
    ∃ v, Steps image u 1 1 v ∧ v.pc = base + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      (∀ a, v.getMem a = (u.setHalfword (u.getReg rs1 + signExtend12 off) ((u.getReg rs2).truncate 16)).getMem a) ∧
      RegsPreserved [] u v := by
  have hf : fetch image u = some (.base (.SH rs1 rs2 off)) := by rw [CodeAt.fetch_at hcode idx w hw u hpc, hdec]
  have hst := Steps.of_sh hf hv
  refine ⟨_, hst, ?_, ?_, ?_⟩
  · change u.pc + 4#64 = _; rw [hpc, pc_next]
  · intro a; rw [MachineState.getMem_setPC]
  · exact (setHalfword_regsPreserved [] u _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)

theorem getHalfword_congr {u v : MachineState} (h : ∀ a, v.getMem a = u.getMem a) (a : Word) :
    v.getHalfword a = u.getHalfword a := by unfold MachineState.getHalfword; rw [h]

theorem setHalfword_frame (s : MachineState) (a : Word) (v : BitVec 16) {lo hi : Nat} (hlo : lo ≤ a.toNat)
    (hhi : a.toNat < hi) (hlo8 : lo % 8 = 0) (hhi8 : hi % 8 = 0) (wa : Word) (hwa : wa.toNat < lo ∨ hi ≤ wa.toNat) :
    (s.setHalfword a v).getMem wa = s.getMem wa :=
  getMem_setHalfword_ne s a v wa (by intro h; rw [h, alignToDword_toNat] at hwa; omega)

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
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h l hl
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
    by rw [g 88 (by norm_num)]; exact h11, by rw [g 96 (by norm_num)]; exact h12, by rw [g 104 (by norm_num)]; exact h13,
    by rw [g 112 (by norm_num)]; exact h14, by rw [g 120 (by norm_num)]; exact h15⟩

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

/-- `sltiu t0, s1, 139; sltiu t1, s1, 13; addi t, t0, 57; sub t, t, t1` (`kind_nb`) computes `wireNb s1`. -/
theorem kindNb_eval (i : Nat) (hi : i < 2 ^ 63) (hR : i ≠ 13) (hnc : narrCarryLayer i = none) (h179 : i ≠ 179) :
    BinOp.eval .sub (BinOp.eval .add (BinOp.eval .sltu (BitVec.ofNat 64 i) 139#64) 57#64)
      (BinOp.eval .sltu (BitVec.ofNat 64 i) 13#64) = BitVec.ofNat 64 (wireNb i) := by
  simp only [BinOp.eval]
  rw [show (139#64 : Word) = BitVec.ofNat 64 139 from rfl, show (13#64 : Word) = BitVec.ofNat 64 13 from rfl,
    bv_ult_ofNat (by omega) (by norm_num), bv_ult_ofNat (by omega) (by norm_num)]
  unfold wireNb
  by_cases h13 : i < 13
  · simp only [h13, show i < 139 by omega, decide_true, ↓reduceIte]; decide
  · by_cases h139 : i < 139
    · simp only [h13, hR, h139, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true]; decide
    · have hmc : merkleCarryLayer (i - 139) = none := by unfold narrCarryLayer at hnc; rwa [if_neg h139] at hnc
      have hrb : merkleRawBits (i - 139) - 64 = 57 := by
        unfold merkleRawBits; rw [if_neg (by unfold HMSG_CARRY_SLOT; omega), hmc]; decide
      simp only [h13, hR, h139, hrb, decide_false, ↓reduceIte, Bool.false_eq_true]; decide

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
