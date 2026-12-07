import ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyHelpers
import ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv

/-!
# Compact HT Verification Helpers (`GolfHtVerifyHelpers.lean`)

Drop-in compact replacement `CODE_golf_ht_verify` (`178` insns = `712 B`, saving `93` insns = `372 B`
vs `CODE_ht_verify`'s `271` insns = `1,084 B`) and its supporting lemmas:
1. `CODE_golf_ht_verify` and `jal ra` fetch lemmas (`42, 49, 72, 102, 119, 120, 158, 159`).
2. `lyLfPack` algebraic bit-packing lemmas for `H_wots`, `F_HT`, `WOTS_LEAF`, and `H_HT`.
3. `WotsEndsInBufTail` (4-word tail zeroing `[0x1760..0x177f]` instead of 48-word loop).
4. Shared-code subroutine specs reusing existing `verifyImage` code slices:
   - `hashMergeM_hwots_spec`: calling `CODE_hash_merge_m` for `wireHWots` (`a4 = hiL <<< 8`, `a7 = hiR <<< 8`).
   - `hashMergeM_ecall_spec`: calling `CODE_hash_merge_m[16..19]` for 384-byte `wireWotsLeaf`.
   - `uwm_restore_tail_spec`: tail-jumping to `CODE_unrank_wots_mitm[227..241]` for epilogue restore.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfHtVerifyHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfUnrankWotsProof
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyHelpers
open ShrincsGolfCandidate.M167_2832.Machine.SgIdealInv

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Compact `CODE_golf_ht_verify` (`178` insns = `712 B`) -/

def CODE_golf_ht_verify : List (BitVec 32) := [
  0xf9010113#32, 0x00113023#32, 0x00813423#32, 0x00913823#32, 0x01213c23#32, 0x03313023#32, 0x03413423#32, 0x03513823#32,
  0x03613c23#32, 0x05713023#32, 0x05813423#32, 0x05913823#32, 0x05a13c23#32, 0x07b13023#32, 0x00000413#32, 0x010004b7#32,
  0xbf048493#32, 0x00001a37#32, 0x00002bb7#32, 0x0e0a3303#32, 0x0004bd03#32, 0x0104be03#32, 0x01cd03b3#32, 0x00735933#32,
  0x00341393#32, 0x007a02b3#32, 0x0e82b983#32, 0x0702b303#32, 0x01099993#32, 0x00c41c93#32, 0x0199e9b3#32, 0x0049d393#32,
  0x0043e393#32, 0x01831f13#32, 0x00879893#32, 0x00070813#32, 0x00068793#32, 0x00861713#32, 0x00058693#32, 0x00050613#32,
  0x00090593#32, 0x01e3e533#32, 0xd78ff0ef#32, 0x040a3503#32, 0x048a3583#32, 0x050a3603#32, 0x0484b683#32, 0x0504b703#32,
  0x0584b783#32, 0xe60ff0ef#32, 0x0404b283#32, 0x1e557a63#32, 0x0304b303#32, 0x026573b3#32, 0x00441e13#32, 0x01ca02b3#32,
  0x0a02be03#32, 0x0a82be83#32, 0x026e0f33#32, 0x026e3fb3#32, 0x026e8e33#32, 0x01cf8fb3#32, 0x007f0f33#32, 0x007f3e33#32,
  0x01cf8fb3#32, 0x038fde13#32, 0x08500e93#32, 0x1bde7a63#32, 0x37ea3023#32, 0x37fa3423#32, 0x360a3823#32, 0x00040513#32,
  0xb19ff0ef#32, 0x760a3023#32, 0x760a3423#32, 0x760a3823#32, 0x760a3c23#32, 0x0184bc03#32, 0x0704bd83#32, 0x00000a93#32,
  0x00000b13#32, 0x310a3283#32, 0x005a9663#32, 0x00140293#32, 0x00c0006f#32, 0x000d8293#32, 0x001d8d93#32, 0x00529293#32,
  0x005b82b3#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x01ca9293#32, 0x0059e6b3#32, 0x00090713#32, 0x003a9313#32,
  0x006a02b3#32, 0x2602b803#32, 0x0204b783#32, 0xfff78793#32, 0x410787b3#32, 0x00100893#32, 0xcd8ff0ef#32, 0x004a9293#32,
  0x005a0333#32, 0x60a33823#32, 0x60b33c23#32, 0x015612b3#32, 0x005b6b33#32, 0x001a8a93#32, 0xf98ae6e3#32, 0x600a0513#32,
  0x1009e313#32, 0x028b1393#32, 0x00736333#32, 0x00653023#32, 0x01253423#32, 0x00000293#32, 0x18000593#32, 0xc84ff0ef#32,
  0xc0cff0ef#32, 0x0109d993#32, 0x00343293#32, 0x405d0c33#32, 0x0784bb03#32, 0x005b1b13#32, 0x017b0b33#32, 0x00000a93#32,
  0x360a0293#32, 0x020a8063#32, 0x340a0293#32, 0xffd40313#32, 0xff8a8393#32, 0x00736333#32, 0x00030663#32, 0x000b0293#32,
  0x020b0b13#32, 0x00050613#32, 0x00058693#32, 0x00000713#32, 0x0002b783#32, 0x0082b803#32, 0x0102b883#32, 0x0019f313#32,
  0x00030e63#32, 0x00078613#32, 0x00080693#32, 0x00088713#32, 0x00050793#32, 0x00058813#32, 0x00000893#32, 0x0019d993#32,
  0x200ce513#32, 0x01099293#32, 0x00556533#32, 0x01ca9293#32, 0x00556533#32, 0x00090593#32, 0xba8ff0ef#32, 0xb70ff0ef#32,
  0x001a8a93#32, 0xf78aeee3#32, 0x00140413#32, 0x00400293#32, 0x02540863#32, 0x00000793#32, 0x00099863#32, 0x000b3683#32,
  0x008b3703#32, 0x0140006f#32, 0x00050693#32, 0x00058713#32, 0x000b3503#32, 0x008b3583#32, 0x08048493#32, 0xd91ff06f#32,
  0x00245513#32, 0xd01ff06f#32
]

theorem CODE_golf_ht_verify_length : CODE_golf_ht_verify.length = 178 := by decide

theorem ghv_insn_42  : CODE_golf_ht_verify[42]?  = some 0xd78ff0ef#32 := by decide
theorem ghv_insn_49  : CODE_golf_ht_verify[49]?  = some 0xe60ff0ef#32 := by decide
theorem ghv_insn_72  : CODE_golf_ht_verify[72]?  = some 0xb19ff0ef#32 := by decide
theorem ghv_insn_102 : CODE_golf_ht_verify[102]? = some 0xcd8ff0ef#32 := by decide
theorem ghv_insn_119 : CODE_golf_ht_verify[119]? = some 0xc84ff0ef#32 := by decide
theorem ghv_insn_120 : CODE_golf_ht_verify[120]? = some 0xc0cff0ef#32 := by decide
theorem ghv_insn_158 : CODE_golf_ht_verify[158]? = some 0xba8ff0ef#32 := by decide
theorem ghv_insn_159 : CODE_golf_ht_verify[159]? = some 0xb70ff0ef#32 := by decide

/-! ### Bit-Packing & Node Helpers -/

theorem inMerkle_nodeHiBit_zero {nd : Node} (h : InMerkle nd) : nodeHiBit nd = 0 := by
  have hlt : nd.toNat < 2 ^ 128 := inMerkle_lt128 h
  unfold nodeHiBit
  have hbit : nd[128] = false := by
    rw [← BitVec.getLsbD_eq_getElem]
    change nd.toNat.testBit 128 = false
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
  simp [hbit]

/-- Packed `(ly << 12) | (lf << 16)` stored in `s3` across `H_wots`, chains, and leaf hash. -/
def lyLfPack (ly lf : Nat) : Word := BitVec.ofNat 64 (ly * 2 ^ 12 + lf * 2 ^ 16)

theorem lyLfPack_eq_or (ly lf : Nat) (hly : ly < 4) (hlf : lf < 4096) :
    (BitVec.ofNat 64 lf <<< 16) ||| (BitVec.ofNat 64 ly <<< 12) = lyLfPack ly lf := by
  have h1 : BitVec.ofNat 64 ly <<< 12 = BitVec.ofNat 64 (ly * 2 ^ 12) :=
    bv_shl_ofNat_eq ly 12 (by decide) (by omega)
  rw [BitVec.or_comm, h1]
  exact bv_or_shift_eq_add (by omega) (by decide) (by omega)

theorem lyLfPack_shr16 (ly lf : Nat) (hly : ly < 4) (hlf : lf < 4096) :
    lyLfPack ly lf >>> 16 = BitVec.ofNat 64 lf := by
  unfold lyLfPack
  rw [bv_shr_ofNat_eq _ 16 (by omega)]
  apply congrArg (BitVec.ofNat 64)
  omega

theorem lyLfPack_hwots_base (ly lf ctr : Nat) (hly : ly < 4) (hlf : lf < 4096) (hctr : ctr < 2 ^ 24) :
    ((lyLfPack ly lf >>> 4) ||| 4#64) ||| (BitVec.ofNat 64 ctr <<< 24) =
      BitVec.ofNat 64 (4 + ly * 2 ^ 8 + lf * 2 ^ 12 + ctr * 2 ^ 24) := by
  have hshr : lyLfPack ly lf >>> 4 = BitVec.ofNat 64 (ly * 2 ^ 8 + lf * 2 ^ 12) := by
    unfold lyLfPack
    rw [bv_shr_ofNat_eq _ 4 (by omega)]
    apply congrArg (BitVec.ofNat 64)
    omega
  have h4 : BitVec.ofNat 64 (ly * 2 ^ 8 + lf * 2 ^ 12) ||| 4#64 =
      BitVec.ofNat 64 (4 + ly * 2 ^ 8 + lf * 2 ^ 12) := by
    have hmul : ly * 2 ^ 8 + lf * 2 ^ 12 = (ly + lf * 16) * 2 ^ 8 := by ring
    rw [BitVec.or_comm, hmul, ← bv_shl_ofNat_eq (ly + lf * 16) 8 (by decide) (by omega)]
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
      bv_or_shift_eq_add (by decide) (by decide) (by omega)]
    apply congrArg (BitVec.ofNat 64); ring
  rw [hshr, h4]
  have hctr64 : ctr * 2 ^ 24 < 2 ^ 64 := by
    have h48 : (2 : Nat) ^ 24 * 2 ^ 24 = 2 ^ 48 := by rw [← pow_add]
    have h1 := Nat.mul_lt_mul_of_pos_right hctr (by positivity : 0 < 2 ^ 24)
    have h2 : (2 : Nat) ^ 48 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  exact bv_or_shift_eq_add (by omega) (by decide) hctr64

theorem hwots_merge_hdr0 (ly lf ctr : Nat) (left right : Node)
    (hly : ly < 4) (hlf : lf < 4096) (hctr : ctr < 2 ^ 24) :
    BitVec.ofNat 64 (4 + ly * 2 ^ 8 + lf * 2 ^ 12 + ctr * 2 ^ 24) |||
      ((((BitVec.ofNat 64 (nodeHiBit right) <<< 8) <<< 1) |||
        (BitVec.ofNat 64 (nodeHiBit left) <<< 8)) <<< 40) =
      BitVec.ofNat 64 (TAG_H_WOTS + (ly % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 +
        (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit left * 2 ^ 48 + nodeHiBit right * 2 ^ 49) := by
  have hhl : nodeHiBit left < 2 := nodeHiBit_lt2 left
  have hhr : nodeHiBit right < 2 := nodeHiBit_lt2 right
  have hhi : ((((BitVec.ofNat 64 (nodeHiBit right) <<< 8) <<< 1) |||
      (BitVec.ofNat 64 (nodeHiBit left) <<< 8)) <<< 40) =
      BitVec.ofNat 64 (nodeHiBit left + 2 * nodeHiBit right) <<< 48 := by
    rcases (show nodeHiBit left = 0 ∨ nodeHiBit left = 1 by omega) with hl | hl <;>
      rcases (show nodeHiBit right = 0 ∨ nodeHiBit right = 1 by omega) with hr | hr <;>
      simp only [hl, hr] <;> decide
  rw [hhi]
  have hbase_lt : 4 + ly * 2 ^ 8 + lf * 2 ^ 12 + ctr * 2 ^ 24 < 2 ^ 48 := by
    have h48 : (2 : Nat) ^ 24 * 2 ^ 24 = 2 ^ 48 := by rw [← pow_add]
    have hle : (ctr + 1) * 2 ^ 24 ≤ 2 ^ 24 * 2 ^ 24 := Nat.mul_le_mul_right _ hctr
    have hexp : (ctr + 1) * 2 ^ 24 = ctr * 2 ^ 24 + 2 ^ 24 := by ring
    omega
  have hhi_lt : (nodeHiBit left + 2 * nodeHiBit right) * 2 ^ 48 < 2 ^ 64 := by
    have : 4 * 2 ^ 48 ≤ 2 ^ 64 := by norm_num
    have hle : (nodeHiBit left + 2 * nodeHiBit right) * 2 ^ 48 ≤ 3 * 2 ^ 48 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  rw [bv_or_shift_eq_add hbase_lt (by decide) hhi_lt]
  apply congrArg (BitVec.ofNat 64)
  rw [Nat.mod_eq_of_lt (by omega : ly < 16), Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hctr]
  unfold TAG_H_WOTS; ring

theorem lyLfPack_fHt (ly lf c : Nat) (hly : ly < 4) (hlf : lf < 4096) (hc : c < 32) :
    lyLfPack ly lf ||| (BitVec.ofNat 64 c <<< 28) = packHdr0 0 KIND_F_HT ly lf c 0 0 := by
  have hlt1 : ly * 2 ^ 12 + lf * 2 ^ 16 < 2 ^ 28 := by
    have h1 : ly * 2 ^ 12 ≤ 3 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
    have h2 : lf * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
    have h3 : 3 * 2 ^ 12 + 4095 * 2 ^ 16 < 2 ^ 28 := by decide
    linarith
  have hlt : c * 2 ^ 28 < 2 ^ 64 := by
    have h1 : c * 2 ^ 28 < 2 ^ 5 * 2 ^ 28 := Nat.mul_lt_mul_of_pos_right hc (Nat.pow_pos (by decide))
    have h2 : (2 : Nat) ^ 5 * 2 ^ 28 ≤ 2 ^ 64 := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide)
    exact lt_of_lt_of_le h1 h2
  unfold lyLfPack
  rw [bv_or_shift_eq_add hlt1 (by decide) hlt]
  unfold packHdr0 KIND_F_HT
  apply congrArg (BitVec.ofNat 64)
  rw [Nat.mod_eq_of_lt (by omega : ly < 16), Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]
  ring

theorem lyLfPack_wotsLeaf (ly lf hiMask : Nat) (hly : ly < 4) (hlf : lf < 4096) (hhi : hiMask < 2 ^ 24) :
    (lyLfPack ly lf ||| 256#64) ||| (BitVec.ofNat 64 hiMask <<< 40) =
      packHdr0 0 KIND_WOTS_LEAF ly lf 0 0 hiMask := by
  have h1 : lyLfPack ly lf ||| 256#64 = packHdr0 0 KIND_WOTS_LEAF ly lf 0 0 0 := by
    unfold lyLfPack
    have hmul : ly * 2 ^ 12 + lf * 2 ^ 16 = (ly + lf * 16) * 2 ^ 12 := by ring
    rw [BitVec.or_comm, hmul, ← bv_shl_ofNat_eq (ly + lf * 16) 12 (by decide) (by omega),
      show (256#64 : Word) = BitVec.ofNat 64 256 from rfl,
      bv_or_shift_eq_add (by decide) (by decide) (by omega)]
    unfold packHdr0 KIND_WOTS_LEAF
    apply congrArg (BitVec.ofNat 64)
    rw [Nat.mod_eq_of_lt (by omega : ly < 16), Nat.mod_eq_of_lt hlf]
    ring
  rw [h1]
  exact packHdr0_or_hiMask KIND_WOTS_LEAF ly lf 0 0 hiMask hhi

theorem packHdr0_hHt_golf (ly idx h : Nat) (hly : ly < 4) (hidx : idx < 4096) (hh : h < 32) :
    (((BitVec.ofNat 64 ly <<< 12) ||| 512#64) ||| (BitVec.ofNat 64 idx <<< 16)) |||
      (BitVec.ofNat 64 h <<< 28) = packHdr0 0 KIND_H_HT ly idx h 0 0 := by
  rw [BitVec.or_comm (BitVec.ofNat 64 ly <<< 12) 512#64]
  exact packHdr0_hHt_rv64 ly idx h (by omega) hidx hh

theorem bv_or_sub3_sub8_eq_zero (ly k : Nat) (hly : ly < 4) (hk : k < 9) :
    (((BitVec.ofNat 64 ly + 18446744073709551613#64) |||
      (BitVec.ofNat 64 k + 18446744073709551608#64)) == 0#64) = decide (ly = 3 ∧ k = 8) := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem htClimbN_eq_sub_sltiu (ly : Nat) (hly : ly < 4) :
    BitVec.ofNat 64 (htHeight ly) -
      (if (BitVec.ofNat 64 ly).ult 3#64 then (1#64 : Word) else 0#64) =
      BitVec.ofNat 64 (htClimbN ly) := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

/-! ### Tail-Zeroed WOTS Buffer Predicate (`[0x1760..0x177f]`) -/

/-- Like `WotsEndsInBuf`, but only requires tail words `max 44 (2 + 2*ends.length) .. 47` to be zero.
    Once `ends.length ≥ 21`, `2 + 2*ends.length ≥ 44`, yielding full `WotsEndsInBuf`. -/
def WotsEndsInBufTail (s : MachineState) (ends : List Node) : Prop :=
  (∀ i (hi : i < ends.length),
    s.getMem (ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * i)) = nodeLo0 ends[i] ∧
    s.getMem (ADDR_WBUF + BitVec.ofNat 64 (24 + 16 * i)) = nodeLo1 ends[i]) ∧
  (∀ j, 44 ≤ j → 2 + 2 * ends.length ≤ j → j < 48 →
    s.getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j)) = 0#64)

theorem wotsEndsInBuf_of_tail {s : MachineState} {ends : List Node}
    (h : WotsEndsInBufTail s ends) (h21 : 21 ≤ ends.length) :
    WotsEndsInBuf s ends :=
  ⟨h.1, fun j hj1 hj2 => h.2 j (by omega) hj1 hj2⟩

/-! ### Shared-Code Specs: `hash_merge_m` for `H_wots` & `WOTS_LEAF`, and `unrank_wots_mitm` Epilogue -/

private def ghHmmBlk : List (BitVec 32) := CODE_hash_merge_m.take 18
shrincs_block ghHmmSym := symRun {} ghHmmBlk 0x1000#64 24
private theorem ghHmmIndep : allPcIndep ghHmmBlk = true := rfl
private theorem ghHmmPres  : regFilePreserved hashMergeMClob ghHmmSym.res.st.regs = true := rfl

/-- Calling `CODE_hash_merge_m` at offset `+0` with `a4 = hiL <<< 8`, `a7 = hiR <<< 8`
    computes the exact 1-block `wireHWots` ECALL! -/
theorem hashMergeM_hwots_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_m) (s : MachineState) (hpc : s.pc = base)
    (ly tree lf ctr : Nat) (l r : Node)
    (hly : ly < 4) (hlf : lf < 4096) (hctr : ctr < 2 ^ 24)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 (4 + ly * 2 ^ 8 + lf * 2 ^ 12 + ctr * 2 ^ 24))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = nodeLo0 l)
    (ha3 : s.getReg .x13 = nodeLo1 l)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit l) <<< 8)
    (ha5 : s.getReg .x15 = nodeLo0 r)
    (ha6 : s.getReg .x16 = nodeLo1 r)
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit r) <<< 8) :
    SimRun image s (hQuery (wireHWots ly tree lf ctr l r)) 20
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨20, 19 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hsub : CodeAt image base ghHmmBlk := by
    simpa [ghHmmBlk] using CodeAt.sub hcode 0 18 (by decide)
  have hobl : ghHmmSym.res.obligs s := by simp [Result.obligs, ghHmmSym.res, Oblig.all]
  have hst1 := symRun_reloc ghHmmSym ghHmmIndep hsub s hpc hobl
  set u := ghHmmSym.res.st.toState s (ghHmmSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [hu, SymState.toState_pc, ghHmmSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved hashMergeMClob s u := SymState.regsPreserved ghHmmPres s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [ghHmmSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 18 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, ghHmmSym.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, ghHmmSym.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, ghHmmSym.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, ghHmmSym.res, RegFile.get, E.eval, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = wireHWots ly tree lf ctr l r := by
    unfold wireHWots
    apply hashInput_eq_mkQuery u ADDR_HBUF 1 (by decide) _ hu10 hu11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, ↓reduceIte,
        hu, SymState.toState_getMem, ghHmmSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, ha0, ha4, ha7]
      exact hwots_merge_hdr0 ly lf ctr l r hly hlf hctr
    · simp [hu, SymState.toState_getMem, ghHmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha1]
    · simp [hu, SymState.toState_getMem, ghHmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha2]
    · simp [hu, SymState.toState_getMem, ghHmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha3]
    · simp [hu, SymState.toState_getMem, ghHmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha5]
    · simp [hu, SymState.toState_getMem, ghHmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha6]
    · simp [hu, SymState.toState_getMem, ghHmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    · simp [hu, SymState.toState_getMem, ghHmmSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 19) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 19 rfl (writeHash u ans) hpc2)
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [hu12] at hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
    rw [writeHash_getReg, hregs1 .x1 (by decide)]
  · rw [MachineState.getMem_setPC]; exact hw.1
  · rw [MachineState.getMem_setPC]; exact hw.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.2
  · intro reg hreg; rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs1 reg hreg
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact hmem1 a ha
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, wireHWots, mkQuery_blocks]; decide

private def ghHmmEcPre : List (BitVec 32) := sliceCode CODE_hash_merge_m 16 2
shrincs_block ghHmmEcSym := symRun {} ghHmmEcPre 0x1000#64 6
private theorem ghHmmEcIndep : allPcIndep ghHmmEcPre = true := rfl
private theorem ghHmmEcMem   : ghHmmEcSym.res.st.mem = [] := rfl
private theorem ghHmmEcPres  : regFilePreserved [.x12] ghHmmEcSym.res.st.regs = true := rfl

/-- Calling `CODE_hash_merge_m[16..19]` (`base + 64`) sets `a2 = ADDR_HOUT`, runs the 6-block
    `wireWotsLeaf` ECALL, and returns! -/
theorem hashMergeM_ecall_wotsLeaf_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_m) (s : MachineState)
    (hpc : s.pc = base + 64#64)
    (ly tree lf : Nat) (ends : List Node) (hlen : ends.length ≤ 22)
    (hx5 : s.getReg .x5 = 0#64)
    (hx10 : s.getReg .x10 = ADDR_WBUF)
    (hx11 : s.getReg .x11 = 384#64)
    (hw0 : s.getMem ADDR_WBUF = packHdr0 0 KIND_WOTS_LEAF ly lf 0 0 (hiMaskOf ends))
    (hw1 : s.getMem (ADDR_WBUF + 8#64) = BitVec.ofNat 64 tree)
    (hbuf : WotsEndsInBuf s ends) :
    SimRun image s (hQuery (wireWotsLeaf ly tree lf ends)) 4
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved [.x12] s t ∧
        MemEqOutside [(0x1040, 0x1060)] s t ∧
        c = ⟨4, 3 + 6 * ORACLE_QUERY_RISCV_CYCLES, 6, 1⟩) := by
  have hsub : CodeAt image (base + 64#64) ghHmmEcPre := by
    simpa [ghHmmEcPre, sliceCode] using CodeAt.sub hcode 16 2 (by decide)
  have hst1 := symRun_reloc ghHmmEcSym ghHmmEcIndep hsub s hpc
    (by simp [Result.obligs, ghHmmEcSym.res, Oblig.all])
  set u := ghHmmEcSym.res.st.toState s _ with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [hu, SymState.toState_pc, ghHmmEcSym.res, E.eval]
    have h64 : (64#64 : Word) = BitVec.ofNat 64 (4 * 16) := rfl
    rw [h64]; exact bv_reloc_off base _ _ _ rfl
  have hreg1 : RegsPreserved [.x12] s u := SymState.regsPreserved ghHmmEcPres s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil ghHmmEcMem s _
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 18 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5  : u.getReg .x5  = 0#64 := by rw [hreg1 .x5 (by decide), hx5]
  have hu10 : u.getReg .x10 = ADDR_WBUF := by rw [hreg1 .x10 (by decide), hx10]
  have hu11 : u.getReg .x11 = 384#64 := by rw [hreg1 .x11 (by decide), hx11]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, ghHmmEcSym.res, RegFile.get, E.eval, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_WBUF ADDR_HOUT 6 hu10 hu11 hu12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hbufU : WotsEndsInBuf u ends :=
    ⟨fun i hi => ⟨(hmem1 _).trans (hbuf.1 i hi).1, (hmem1 _).trans (hbuf.1 i hi).2⟩,
     fun j hj1 hj2 => (hmem1 _).trans (hbuf.2 j hj1 hj2)⟩
  have hq : hashInput u = wireWotsLeaf ly tree lf ends :=
    wotsBuf_hashInput_eq_wireWotsLeaf u ly tree lf ends hlen hu10 hu11
      ((hmem1 _).trans hw0) ((hmem1 _).trans hw1) hbufU
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 19) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 19 rfl (writeHash u ans) hpc2)
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans
  rw [hu12] at hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _
    rw [writeHash_getReg, hreg1 .x1 (by decide)]
  · rw [MachineState.getMem_setPC]; exact hw.1
  · rw [MachineState.getMem_setPC]; exact hw.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.2
  · intro reg hreg; rw [MachineState.getReg_setPC, writeHash_getReg]; exact hreg1 reg hreg
  · intro a ha
    have h0 := ha (0x1040, 0x1060) (by simp)
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact hmem1 a
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, wireWotsLeaf, wireCircuit, mkQuery_blocks]; decide

/-- Saved slots for `ra, s0..s11` at `sp' + 0 .. sp' + 96` (matching `CODE_unrank_wots_mitm` epilogue). -/
def SavedSlots112 (s u : MachineState) (sp' : Word) : Prop :=
  u.getMem sp' = s.getReg .x1 ∧ u.getMem (sp' + 8#64) = s.getReg .x8 ∧
  u.getMem (sp' + 16#64) = s.getReg .x9 ∧ u.getMem (sp' + 24#64) = s.getReg .x18 ∧
  u.getMem (sp' + 32#64) = s.getReg .x19 ∧ u.getMem (sp' + 40#64) = s.getReg .x20 ∧
  u.getMem (sp' + 48#64) = s.getReg .x21 ∧ u.getMem (sp' + 56#64) = s.getReg .x22 ∧
  u.getMem (sp' + 64#64) = s.getReg .x23 ∧ u.getMem (sp' + 72#64) = s.getReg .x24 ∧
  u.getMem (sp' + 80#64) = s.getReg .x25 ∧ u.getMem (sp' + 88#64) = s.getReg .x26 ∧
  u.getMem (sp' + 96#64) = s.getReg .x27

theorem savedSlots112_of_memEqOutside {ranges : List (Nat × Nat)} {s u v : MachineState} {sp : Word}
    (hspLo : 0x50000 + 160 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (hsav : SavedSlots112 s u (BitVec.ofNat 64 (sp.toNat - 112)))
    (hm : MemEqOutside ranges u v)
    (hout : ∀ r ∈ ranges, r.2 ≤ sp.toNat - 112 ∨ sp.toNat - 8 ≤ r.1) :
    SavedSlots112 s v (BitVec.ofNat 64 (sp.toNat - 112)) := by
  set sp' := BitVec.ofNat 64 (sp.toNat - 112)
  have hsp'_toNat : sp'.toNat = sp.toNat - 112 := bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hget : ∀ k < 13, v.getMem (sp' + BitVec.ofNat 64 (8 * k)) = u.getMem (sp' + BitVec.ofNat 64 (8 * k)) := fun k hk => by
    have htn : (sp' + BitVec.ofNat 64 (8 * k)).toNat = sp.toNat - 112 + 8 * k := by
      rw [BitVec.toNat_add, hsp'_toNat, bv_ofNat_toNat_of_lt (by omega)]
      exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
    exact hm _ fun r hr => by rw [htn]; rcases hout r hr with h | h <;> omega
  refine ⟨(show v.getMem sp' = u.getMem sp' by simpa using hget 0 (by decide)).trans hsav.1,
    (hget 1 (by decide)).trans hsav.2.1, (hget 2 (by decide)).trans hsav.2.2.1,
    (hget 3 (by decide)).trans hsav.2.2.2.1, (hget 4 (by decide)).trans hsav.2.2.2.2.1,
    (hget 5 (by decide)).trans hsav.2.2.2.2.2.1, (hget 6 (by decide)).trans hsav.2.2.2.2.2.2.1,
    (hget 7 (by decide)).trans hsav.2.2.2.2.2.2.2.1, (hget 8 (by decide)).trans hsav.2.2.2.2.2.2.2.2.1,
    (hget 9 (by decide)).trans hsav.2.2.2.2.2.2.2.2.2.1, (hget 10 (by decide)).trans hsav.2.2.2.2.2.2.2.2.2.2.1,
    (hget 11 (by decide)).trans hsav.2.2.2.2.2.2.2.2.2.2.2.1, (hget 12 (by decide)).trans hsav.2.2.2.2.2.2.2.2.2.2.2.2⟩

private def ghUwmRestore : List (BitVec 32) := sliceCode CODE_unrank_wots_mitm 227 14
shrincs_block ghSymUwmRestore := symRun {} ghUwmRestore 0x1000#64 20
private theorem ghIndepUwmRestore : allPcIndep ghUwmRestore = true := rfl
private theorem ghMemUwmRestore   : ghSymUwmRestore.res.st.mem = [] := rfl
private theorem ghPresUwmRestore  :
    regFilePreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
      ghSymUwmRestore.res.st.regs = true := rfl
private theorem ghUwmRetInsn : CODE_unrank_wots_mitm[241]? = some 0x00008067#32 := by decide

/-- Tail-calling `CODE_unrank_wots_mitm[227..241]` restores `ra, s0..s11`, adds `112` to `sp`,
    preserves `a0`, and returns to `s.getReg .x1 &&& ~~~1#64`. -/
theorem uwm_restore_tail_spec {image : Image} {uwmBase sp : Word}
    (huwm : CodeAt image uwmBase CODE_unrank_wots_mitm)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x50000 + 160 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s u : MachineState) (clob : List Reg)
    (hclob : clob.all (fun r => (callerClob ++ ([.x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg)).contains r) = true)
    (hx2s : s.getReg .x2 = sp)
    (hx2u : u.getReg .x2 = BitVec.ofNat 64 (sp.toNat - 112))
    (hsav : SavedSlots112 s u (BitVec.ofNat 64 (sp.toNat - 112)))
    (hregPre : RegsPreserved clob s u)
    (hpc : u.pc = uwmBase + BitVec.ofNat 64 (4 * 227)) :
    ∃ t : MachineState,
      Steps image u 15 15 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = u.getReg .x10 ∧
      RegsPreserved callerClob s t ∧
      (∀ a, t.getMem a = u.getMem a) := by
  set sp' := BitVec.ofNat 64 (sp.toNat - 112)
  have hsp'_toNat : sp'.toNat = sp.toNat - 112 := bv_ofNat_toNat_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hoff : ∀ k < 104, (sp' + BitVec.ofNat 64 k).toNat = sp.toNat - 112 + k := fun k hk => by
    rw [BitVec.toNat_add, hsp'_toNat, bv_ofNat_toNat_of_lt (by omega)]
    exact Nat.mod_eq_of_lt (by unfold RODATA_LO at hspHi; omega)
  have hval : ∀ k < 13, accessValid (sp' + BitVec.ofNat 64 (8 * k)) 8 = true := fun k hk =>
    accessValid_of_nat _ 8 (by rw [hoff (8 * k) (by omega)]; unfold RODATA_LO MEMORY_BYTES at *; omega)
      (by rw [hoff (8 * k) (by omega)]; omega)
  have hsubRes : CodeAt image (uwmBase + BitVec.ofNat 64 (4 * 227)) ghUwmRestore := by
    simpa [ghUwmRestore, sliceCode] using CodeAt.sub huwm 227 14 (by decide)
  have hstRes := symRun_reloc ghSymUwmRestore ghIndepUwmRestore hsubRes u hpc
    (by simp only [Result.obligs, ghSymUwmRestore.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx2u, BitVec.add_zero, show accessValid sp' 8 = true by simpa using hval 0 (by decide),
          hval 1 (by decide), hval 2 (by decide), hval 3 (by decide), hval 4 (by decide),
          hval 5 (by decide), hval 6 (by decide), hval 7 (by decide), hval 8 (by decide),
          hval 9 (by decide), hval 10 (by decide), hval 11 (by decide), hval 12 (by decide), and_self])
  set u2 := ghSymUwmRestore.res.st.toState u _ with hu2
  have hu2pc : u2.pc = uwmBase + BitVec.ofNat 64 (4 * 241) := by
    simp only [hu2, SymState.toState_pc, ghSymUwmRestore.res, E.eval]; exact bv_reloc_off uwmBase _ _ _ rfl
  have hret := Steps.of_ret huwm 241 ghUwmRetInsn u2 hu2pc
  set t := u2.setPC (u2.getReg .x1 &&& ~~~1#64) with ht
  have hregRes : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u u2 :=
    SymState.regsPreserved ghPresUwmRestore u _
  have hu2_ra : u2.getReg .x1 = s.getReg .x1 := by
    simp only [hu2, SymState.toState_getReg, ghSymUwmRestore.res, RegFile.get, E.eval, Addr.eval,
      hx2u, BitVec.add_zero]; exact hsav.1
  refine ⟨t, Steps.of_eq (hstRes.trans hret) (by simp [ghSymUwmRestore.res]) (by simp [ghSymUwmRestore.res]),
    by rw [ht, hu2_ra]; rfl,
    by rw [ht, MachineState.getReg_setPC, hregRes .x10 (by decide)],
    ?_,
    fun a => by rw [ht, MachineState.getMem_setPC, SymState.memEq_of_nil ghMemUwmRestore]⟩
  intro r hr; rw [ht, MachineState.getReg_setPC]
  by_cases hr2 : r = .x2
  · subst hr2; simp only [hu2, SymState.toState_getReg, ghSymUwmRestore.res, RegFile.get, E.eval, BinOp.eval, hx2u]
    rw [hx2s]; exact bv_sub_add_cancel_nat (by omega)
  · by_cases hrs : r ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs
      rcases hrs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [hu2, SymState.toState_getReg, ghSymUwmRestore.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.1
      · simp only [hu2, SymState.toState_getReg, ghSymUwmRestore.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghSymUwmRestore.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghSymUwmRestore.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghSymUwmRestore.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghSymUwmRestore.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghSymUwmRestore.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghSymUwmRestore.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghSymUwmRestore.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghSymUwmRestore.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghSymUwmRestore.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghSymUwmRestore.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.2.2.2.2.2.2.2
    · have hnotR : r ∉ ([.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg) := by
        intro h; simp at h; rcases h with rfl | rfl | h
        · exact hr (by decide)
        · exact hr2 rfl
        · exact hrs (by simp [h])
      have hnotL : r ∉ clob := by
        intro h
        have hmem := reg_mem_of_subset hclob h
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2
        · exact hr h1
        · rcases h2 with rfl | h3
          · exact hr2 rfl
          · exact hrs (by simp [h3])
      rw [hregRes r hnotR, hregPre r hnotL]

end ShrincsGolfCandidate.M167_2832.Machine.GolfHtVerifyHelpers
