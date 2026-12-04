import ShrincsGolfCandidate.Wct5.Machine.Helpers
import ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers
import ShrincsGolfCandidate.Wct5.Machine.VerTree
import ShrincsGolfCandidate.Wct5.Security.FiniteTable

/-!
# RV64IM Verification Proof for `submission.run .verify` (Wave 4B `M2-3424`)

Proves the master lockstep simulation theorem `verify_execSim` relating
`Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input)` to
`Scheme.verifyIdeal input`, and derives all six `Certificate` verification requirements:
- `verify_output`
- `verify_compressions`
- `verify_calls`
- `verify_cycles` (`≤ 684800`)
- `verify_compressionLimit`
- `verify_termination` (`< CYCLE_LIMIT`)
-/

namespace ShrincsGolfCandidate.Wct5.Machine.VerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open ShrincsGolfCandidate.Wct5.Wire
open ShrincsGolfCandidate.Wct5.Codebook
open ShrincsGolfCandidate.Wct5.Scheme
open ShrincsGolfCandidate.Wct5.Machine.Rv
open ShrincsGolfCandidate.Wct5.Machine.Images
open ShrincsGolfCandidate.Wct5.Machine.Helpers
open ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers
open ShrincsGolfCandidate.Wct5.Machine.VerTree
open ShrincsGolfCandidate.Wct5.Security.FiniteTable

set_option maxRecDepth 4000

/-! ============================================================================
    SECTION 1: Top-Level Code Slice, `CodeAt`, and Bitvector / Memory Helpers
    ============================================================================ -/

/-- The 227 top-level RV64IM instructions of `verifyImage` (`0x1000..0x1388`). -/
def verifyTopCode : List (BitVec 32) := [
  0x000012b7#32, 0xda828293#32, 0x0002b303#32, 0x02735313#32, 0x02031313#32, 0x00336313#32,
  0x000013b7#32, 0x0063b023#32, 0x05003e03#32, 0x05803e83#32, 0x01c3b423#32, 0x01d3b823#32,
  0x03003e03#32, 0x01c3bc23#32, 0x03803e03#32, 0x03c3b023#32, 0x04003e03#32, 0x03c3b423#32,
  0x04803e03#32, 0x03c3b823#32, 0x0203bc23#32, 0x00000293#32, 0x00038513#32, 0x04000593#32,
  0x00001637#32, 0x24060613#32, 0x00000073#32, 0x021000ef#32, 0x30050863#32, 0x000013b7#32,
  0x24038393#32, 0x0003be03#32, 0x002e1d13#32, 0x015d5d13#32, 0x00400513#32, 0x02c00593#32,
  0x02000613#32, 0x614000ef#32, 0x00000b13#32, 0x00000a93#32, 0x02800b93#32, 0x00000d93#32,
  0x00200293#32, 0x005b1a63#32, 0x00500513#32, 0x02400593#32, 0x01800613#32, 0x5ec000ef#32,
  0x000012b7#32, 0x24828293#32, 0x001b5313#32, 0x00331313#32, 0x006282b3#32, 0x0002b383#32,
  0x001b7313#32, 0x00030463#32, 0x0203d393#32, 0x1ff3fa13#32, 0x0093d513#32, 0x00200293#32,
  0x025b5063#32, 0x00004e37#32, 0xfffe0e13#32, 0x01c57533#32, 0x00300593#32, 0x02b00613#32,
  0x00300c93#32, 0x01c0006f#32, 0x00020e37#32, 0xfffe0e13#32, 0x01c57533#32, 0x00400593#32,
  0x02300613#32, 0x00400c93#32, 0x608000ef#32, 0x00ab8533#32, 0x019b85b3#32, 0x7dc000ef#32,
  0x24050463#32, 0x00100413#32, 0x000b0493#32, 0x000d0913#32, 0x00900993#32, 0x000b8513#32,
  0x23c000ef#32, 0x019b8bb3#32, 0x000012b7#32, 0x70028293#32, 0x004b1313#32, 0x006282b3#32,
  0x00e2b023#32, 0x00f2b423#32, 0x01681333#32, 0x006dedb3#32, 0x001b0b13#32, 0x00500293#32,
  0xf25b44e3#32, 0x00001337#32, 0x60000293#32, 0x02ad9393#32, 0x0072e2b3#32, 0x00533023#32,
  0x01a33423#32, 0x000013b7#32, 0x70038393#32, 0x0003be03#32, 0x01c33823#32, 0x0083be03#32,
  0x01c33c23#32, 0x0103be03#32, 0x03c33023#32, 0x0183be03#32, 0x03c33423#32, 0x0203be03#32,
  0x03c33823#32, 0x0283be03#32, 0x03c33c23#32, 0x0303be03#32, 0x05c33023#32, 0x0383be03#32,
  0x05c33423#32, 0x0403be03#32, 0x05c33823#32, 0x0483be03#32, 0x05c33c23#32, 0x06033023#32,
  0x06033423#32, 0x06033823#32, 0x06033c23#32, 0x00000293#32, 0x00030513#32, 0x08000593#32,
  0x00001637#32, 0x20060613#32, 0x00000073#32, 0x00000b13#32, 0x00800993#32, 0x00300293#32,
  0x005b5463#32, 0x00900993#32, 0x00100293#32, 0x013292b3#32, 0xfff28293#32, 0x005d7a33#32,
  0x013d5933#32, 0x01700293#32, 0x025b02b3#32, 0x07428293#32, 0x0032d313#32, 0x0072f393#32,
  0x00001e37#32, 0xd90e0e13#32, 0x006e0e33#32, 0x000e4303#32, 0x001e4e83#32, 0x008e9e93#32,
  0x01d36333#32, 0x002e4e83#32, 0x010e9e93#32, 0x01d36333#32, 0x003e4e83#32, 0x018e9e93#32,
  0x01d36333#32, 0x00735333#32, 0x02931313#32, 0x02935313#32, 0x00400293#32, 0x008b1393#32,
  0x0072e2b3#32, 0x00ca1393#32, 0x0072e2b3#32, 0x01831393#32, 0x0072e2b3#32, 0x00001337#32,
  0x000013b7#32, 0x20038393#32, 0x00533023#32, 0x01233423#32, 0x0003be03#32, 0x01c33823#32,
  0x0083be03#32, 0x01c33c23#32, 0x0103be03#32, 0x03c33023#32, 0x0183be03#32, 0x03c33423#32,
  0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00030513#32, 0x04000593#32, 0x00001637#32,
  0x20060613#32, 0x00000073#32, 0x1f000613#32, 0x00c00c93#32, 0x00300293#32, 0x005b4a63#32,
  0x1f100613#32, 0x00b00c93#32, 0x005b0463#32, 0x1ef00613#32, 0x48c000ef#32, 0x04050a63#32,
  0x00bb8533#32, 0x019b85b3#32, 0x5d8000ef#32, 0x04050263#32, 0x00000413#32, 0x000b0493#32,
  0x000b8513#32, 0x040000ef#32, 0x019b8bb3#32, 0x00090d13#32, 0x001b0b13#32, 0x00500293#32,
  0xec5b40e3#32, 0x02003283#32, 0x02803303#32, 0x00571a63#32, 0x00679863#32, 0x00100293#32,
  0x00000513#32, 0x00000073#32, 0x00100293#32, 0x00100513#32, 0x00000073#32
]

private theorem verifyTopCode_len : verifyTopCode.length = 227 := rfl

set_option maxRecDepth 8000 in
private theorem verifyTopCode_take_eq :
    (verifyImage.code.drop (((0x1000#64 : Word).toNat - 0x1000) / 4)).take verifyTopCode.length =
      verifyTopCode := by
  change (verifyCode.drop 0).take 227 = verifyTopCode
  rfl

theorem codeAt_verifyTop : CodeAt verifyImage 0x1000#64 verifyTopCode :=
  CodeAt.of_take (by decide) (by decide) (by rw [verifyTopCode_len]; decide) verifyTopCode_take_eq

private def SP_INIT : Word := BitVec.ofNat 64 MEMORY_BYTES

private theorem RegsPreserved.trans_same {cs : List Reg} {s1 s2 s3 : MachineState}
    (h1 : RegsPreserved cs s1 s2) (h2 : RegsPreserved cs s2 s3) : RegsPreserved cs s1 s3 :=
  fun r hr => (h2 r hr).trans (h1 r hr)

private theorem regsPreserved_mono {cs1 cs2 : List Reg} {s1 s2 : MachineState}
    (h : RegsPreserved cs1 s1 s2) (hsub : ∀ r ∈ cs1, r ∈ cs2) : RegsPreserved cs2 s1 s2 :=
  fun r hr => h r (fun hc => hr (hsub r hc))

private theorem bv_ofNat_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]

private theorem bv_reloc_pc (base off δ : Word) :
    (0x1000#64 + δ) + (base + off - 0x1000#64) = base + (off + δ) := by bv_omega

private theorem bv_reloc_pc0 (base δ : Word) :
    (0x1000#64 + δ) + (base - 0x1000#64) = base + δ := by bv_omega

private theorem sp_init_al : SP_INIT.toNat % 8 = 0 := by decide
private theorem sp_init_lo : 0x2000 ≤ SP_INIT.toNat := by decide
private theorem sp_init_hi : SP_INIT.toNat ≤ MEMORY_BYTES := by decide

private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

private theorem bv_ofNat_slt_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) :=
  bv_ofNat_slt (lt_trans ha (by decide)) (lt_trans hb (by decide))

private theorem bv_ofNat_shr_small {a k : Nat} (ha : a < 0x10000000) :
    BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) :=
  bv_ofNat_shr (lt_trans ha (by decide))

private theorem hiMaskOf_lt_pow (nodes : List Node) : hiMaskOf nodes < 2 ^ nodes.length := by
  have aux : ∀ (l : List Node) (base acc : Nat),
      acc < 2 ^ base →
      (l.zipIdx base).foldl (fun a (nd, i) => a + nodeHiBit nd * 2 ^ i) acc < 2 ^ (base + l.length) := by
    intro l
    induction l with
    | nil => intro base acc hacc; simpa using hacc
    | cons x xs ih =>
      intro base acc hacc
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
      have hb : nodeHiBit x * 2 ^ base ≤ 2 ^ base := by unfold nodeHiBit; split <;> simp
      have hstep : acc + nodeHiBit x * 2 ^ base < 2 ^ (base + 1) := by rw [pow_succ]; omega
      have := ih (base + 1) (acc + nodeHiBit x * 2 ^ base) hstep
      rwa [show base + 1 + xs.length = base + (xs.length + 1) by omega] at this
  unfold hiMaskOf
  simpa using aux nodes 0 0 (by norm_num)

private theorem hiMaskOf_append_singleton (xs : List Node) (e : Node) :
    hiMaskOf (xs ++ [e]) = hiMaskOf xs + nodeHiBit e * 2 ^ xs.length := by
  unfold hiMaskOf
  have hzip : (xs ++ [e]).zipIdx 0 = xs.zipIdx 0 ++ [(e, xs.length)] := by
    rw [List.zipIdx_append]; simp
  rw [hzip, List.foldl_append]
  rfl

private theorem testBit_toNat_eq_getLsbD {n : Nat} (v : BitVec n) (i : Nat) :
    v.toNat.testBit i = v.getLsbD i := rfl

private theorem getLsbD_mask64 (k i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hi]

private theorem pack_wireHMsg_w0 (w : Word) (ctrFts : BitVec 25)
    (hw : w.extractLsb' 39 25 = ctrFts) :
    (((w >>> 39) <<< 32) ||| 3#64) =
      BitVec.ofNat 64 (TAG_H_MSG + (ctrFts.toNat % 2 ^ 32) * 2 ^ 32) := by
  have hext : (w >>> 39) = BitVec.ofNat 64 ctrFts.toNat := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h25 : i < 25
    · rw [testBit_toNat_eq_getLsbD, ← hw, BitVec.getLsbD_extractLsb']
      simp only [h25, decide_true, Bool.true_and]
    · have h0 : Nat.testBit ctrFts.toNat i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ctrFts.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      have hw0 : w.getLsbD (39 + i) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hw0, h0]
  rw [hext, BitVec.or_comm, show (3#64 : Word) = BitVec.ofNat 64 3 by rfl]
  have hlt25 : ctrFts.toNat < 2 ^ 25 := ctrFts.isLt
  have hlt32 : ctrFts.toNat < 2 ^ 32 := lt_trans hlt25 (by decide)
  have hmul : ctrFts.toNat * 2 ^ 32 < 2 ^ 64 := by
    calc ctrFts.toNat * 2 ^ 32 ≤ (2 ^ 25 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hlt25)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add (by decide : 3 < 2 ^ 32) (by decide) hmul, Nat.mod_eq_of_lt hlt32]
  rfl

private theorem hmsg_pos_extract (ans : BitVec 256) :
    (((ans.extractLsb' 0 64) <<< 2) >>> 21) = BitVec.ofNat 64 (ans.extractLsb' 19 43).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h43 : i < 43
  · have hlt64 : 21 + i < 64 := by omega
    have hnot2 : ¬ (21 + i < 2) := by omega
    have heq : 21 + i - 2 = 19 + i := by omega
    simp only [hlt64, hnot2, heq, decide_true, decide_false, Bool.not_false, Bool.true_and]
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
    simp [h43, show 19 + i < 64 by omega]
  · have hge : ¬ (21 + i < 64) := by omega
    have h0 : Nat.testBit (ans.extractLsb' 19 43).toNat i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (ans.extractLsb' 19 43).isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h0]; simp [hge]

private theorem wct_coord_extract (ans : BitVec 256) (j : Fin 5) :
    let word := ans.extractLsb' (64 * (1 + j.val / 2)) 64
    let w := if j.val % 2 = 0 then word else word >>> 32
    let mask : Word := if j.val < 2 then 0x3FFF#64 else 0x1FFFF#64
    (w &&& 0x1FF#64) = BitVec.ofNat 64 (extractRawCoord ans j).1.val ∧
    ((w >>> 9) &&& mask) = BitVec.ofNat 64 (extractRawCoord ans j).2.val := by
  dsimp only [extractRawCoord]
  have hbase : 64 * (1 + j.val / 2) + 32 * (j.val % 2) = 64 + 32 * j.val := by omega
  have hw_bit : ∀ k, k < 26 →
      (if j.val % 2 = 0 then ans.extractLsb' (64 * (1 + j.val / 2)) 64
       else ans.extractLsb' (64 * (1 + j.val / 2)) 64 >>> 32).getLsbD k =
        ans.getLsbD (64 + 32 * j.val + k) := by
    intro k hk
    rw [← hbase]
    by_cases hmod : j.val % 2 = 0
    · simp [hmod, show k < 64 by omega]
    · have hmod1 : j.val % 2 = 1 := by omega
      simp [hmod1, show 32 + k < 64 by omega, Nat.add_assoc]
  constructor
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, show (0x1FF#64 : Word) = BitVec.ofNat 64 (2 ^ 9 - 1) by rfl,
        getLsbD_mask64 9 i hi, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    by_cases h9 : i < 9
    · simp only [h9, decide_true, Bool.and_true]
      rw [hw_bit i (by omega), testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
      simp [h9]
    · simp only [h9, decide_false, Bool.and_false]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  · by_cases hj2 : j.val < 2
    · have hrb : wctRb j.val = 14 := by simp [wctRb, WCT_RB_A, hj2]
      simp only [hj2, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
          show (0x3FFF#64 : Word) = BitVec.ofNat 64 (2 ^ 14 - 1) by rfl,
          getLsbD_mask64 14 i hi, BitVec.getLsbD_ofNat]
      simp only [hi, decide_true, Bool.true_and]
      by_cases h14 : i < 14
      · simp only [h14, decide_true, Bool.and_true]
        rw [hw_bit (9 + i) (by omega), testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
        simp [hrb, h14, Nat.add_assoc]
      · simp only [h14, decide_false, Bool.and_false]
        symm
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _)
          (Nat.pow_le_pow_right (by decide) (by omega)))
    · have hrb : wctRb j.val = 17 := by simp [wctRb, WCT_RB_B, hj2]
      simp only [hj2, ↓reduceIte]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
          show (0x1FFFF#64 : Word) = BitVec.ofNat 64 (2 ^ 17 - 1) by rfl,
          getLsbD_mask64 17 i hi, BitVec.getLsbD_ofNat]
      simp only [hi, decide_true, Bool.true_and]
      by_cases h17 : i < 17
      · simp only [h17, decide_true, Bool.and_true]
        rw [hw_bit (9 + i) (by omega), testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
        simp [hrb, h17, Nat.add_assoc]
      · simp only [h17, decide_false, Bool.and_false]
        symm
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _)
          (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem pack_forestRoot_w0 (roots : List Node) (hlen : roots.length = WCT_K) :
    0x600#64 ||| (BitVec.ofNat 64 (hiMaskOf roots) <<< 42) =
      packHdr0 TAG_CIRCUIT KIND_FOREST_ROOT 0 0 0 0 (hiMaskOf roots) := by
  have hhm : hiMaskOf roots < 2 ^ 5 := by
    rw [← show WCT_K = 5 by rfl, ← hlen]; exact hiMaskOf_lt_pow roots
  have hmul : hiMaskOf roots * 2 ^ 42 < 2 ^ 64 := by
    calc hiMaskOf roots * 2 ^ 42 ≤ (2 ^ 5 - 1) * 2 ^ 42 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hhm)
      _ < 2 ^ 64 := by norm_num
  have hhm20 : hiMaskOf roots < 2 ^ 20 := lt_trans hhm (by decide)
  rw [show (0x600#64 : Word) = BitVec.ofNat 64 0x600 by rfl,
      bv_or_shift_eq_add (by decide : 0x600 < 2 ^ 42) (by decide) hmul]
  unfold packHdr0 TAG_CIRCUIT KIND_FOREST_ROOT
  rw [Nat.mod_eq_of_lt hhm20]
  exact congrArg (BitVec.ofNat 64) (by norm_num)

private theorem bv_extract_ctrHt (sig : Bytes S_BYTES) (l : Fin D_LAYERS) :
    let bitOff := 116 + 23 * l.val
    let byteOff := bitOff / 8
    let sh := bitOff % 8
    let b0 : Word := (sig.extractLsb' (8 * (OFF_HI + byteOff)) 8).zeroExtend 64
    let b1 : Word := (sig.extractLsb' (8 * (OFF_HI + byteOff + 1)) 8).zeroExtend 64
    let b2 : Word := (sig.extractLsb' (8 * (OFF_HI + byteOff + 2)) 8).zeroExtend 64
    let b3 : Word := (sig.extractLsb' (8 * (OFF_HI + byteOff + 3)) 8).zeroExtend 64
    let raw : Word := (((b0 ||| (b1 <<< 8)) ||| (b2 <<< 16)) ||| (b3 <<< 24))
    (((raw >>> sh) <<< 41) >>> 41) =
      BitVec.ofNat 64 (sig.extractLsb' (OFF_CTR_HT_BIT + 23 * l.val) 23).toNat := by
  intro bitOff byteOff sh b0 b1 b2 b3 raw
  have hsh : sh < 8 := Nat.mod_lt _ (by decide)
  have hdiv : 8 * byteOff + sh = bitOff := Nat.div_add_mod bitOff 8
  have hoff : 8 * (OFF_HI + byteOff) + sh = OFF_CTR_HT_BIT + 23 * l.val := by
    dsimp only [OFF_CTR_HT_BIT, HI_BITS, bitOff] at *; omega
  have hraw_bit : ∀ k, k < 32 → raw.getLsbD k = sig.getLsbD (8 * (OFF_HI + byteOff) + k) := by
    intro k hk
    dsimp only [raw, b0, b1, b2, b3]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
    by_cases h8 : k < 8
    · simp [h8, show k < 16 by omega, show k < 24 by omega, show k < 64 by omega]
    · by_cases h16 : k < 16
      · simp [h8, h16, show k < 24 by omega, show k < 64 by omega, show k - 8 < 64 by omega, show k - 8 < 8 by omega,
          show 8 * (OFF_HI + byteOff + 1) + (k - 8) = 8 * (OFF_HI + byteOff) + k by omega]
      · by_cases h24 : k < 24
        · simp [h8, h16, h24, show k < 64 by omega, show ¬ (k - 8 < 8) by omega,
            show k - 16 < 64 by omega, show k - 16 < 8 by omega,
            show 8 * (OFF_HI + byteOff + 2) + (k - 16) = 8 * (OFF_HI + byteOff) + k by omega]
        · simp [h8, h16, h24, show k < 64 by omega, show ¬ (k - 8 < 8) by omega,
            show ¬ (k - 16 < 8) by omega, show k - 24 < 64 by omega, show k - 24 < 8 by omega,
            show 8 * (OFF_HI + byteOff + 3) + (k - 24) = 8 * (OFF_HI + byteOff) + k by omega]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and]
  by_cases h23 : i < 23
  · have hlt64 : 41 + i < 64 := by omega
    have hnot41 : ¬ (41 + i < 41) := by omega
    have hsub : 41 + i - 41 = i := by omega
    simp only [hlt64, hnot41, hsub, decide_true, decide_false, Bool.not_false, Bool.true_and]
    rw [hraw_bit (sh + i) (by omega), testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
    simp only [h23, decide_true, Bool.true_and]
    exact congrArg sig.getLsbD (by omega)
  · have hge : ¬ (41 + i < 64) := by omega
    have h0 : Nat.testBit (sig.extractLsb' (OFF_CTR_HT_BIT + 23 * l.val) 23).toNat i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h0]; simp [hge]

private theorem pack_wireHWots_w0 (l leaf ctrL : Nat)
    (hl : l < 16) (hlf : leaf < 4096) (hc : ctrL < 2 ^ 24) :
    (((4#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
        (BitVec.ofNat 64 ctrL <<< 24)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 +
        (ctrL % 2 ^ 24) * 2 ^ 24) := by
  rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl]
  rw [bv_or_shift_eq_add (by decide : 4 < 2 ^ 8) (by decide) (by omega)]
  have ha2 : 4 + l * 2 ^ 8 < 2 ^ 12 := by omega
  have hb2 : leaf * 2 ^ 12 < 2 ^ 64 := by omega
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : 4 + l * 2 ^ 8 + leaf * 2 ^ 12 < 2 ^ 24 := by omega
  have hb3 : ctrL * 2 ^ 24 < 2 ^ 64 := by
    calc ctrL * 2 ^ 24 ≤ (2 ^ 24 - 1) * 2 ^ 24 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hc)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  rw [show TAG_H_WOTS = 4 by rfl, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]

private theorem bv_and_two_pow_sub_one {remPos hl : Nat} (hrem : remPos < 2 ^ 43) (hhl : hl ≤ 16) :
    (BitVec.ofNat 64 remPos &&& ((1#64 <<< hl) + 0xffffffffffffffff#64)) =
      BitVec.ofNat 64 (remPos % 2 ^ hl) := by
  have hpow : 1 ≤ 2 ^ hl := Nat.one_le_pow hl 2 (by decide)
  have hpow_lt : 2 ^ hl < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hmask : (1#64 <<< hl) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ hl - 1) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_shl, Nat.one_mul]
    have h1 := bv_ofNat_add_neg1 (n := 2 ^ hl - 1) (by omega)
    rwa [Nat.sub_add_cancel hpow] at h1
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt (lt_trans hrem (by decide)),
      bv_ofNat_toNat_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod,
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by omega)) hpow_lt)]

private theorem raw256_extract128_eq_iff (raw : BitVec 256) (pk : PublicKey) :
    raw.extractLsb' 0 128 = pk ↔
      raw.extractLsb' 0 64 = pk.extractLsb' 0 64 ∧ raw.extractLsb' 64 64 = pk.extractLsb' 64 64 := by
  constructor
  · intro h; subst h
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi])
  · rintro ⟨h0, h1⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h64 : i < 64
    · have hb := congrArg (fun w : Word => w.getLsbD i) h0
      simpa [h64, hi] using hb
    · have hb := congrArg (fun w : Word => w.getLsbD (i - 64)) h1
      simpa [show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega, hi] using hb

/-! ### Memory Invariant Predicates (`InputsIntact`, `DigValid`, `HoutValid`) -/

/-- All memory words below `0x1000` (inputs `pk`, `msg`, `sig`) are unchanged from `s₀`. -/
private def InputsIntact (s₀ s : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x1000 → s.getMem a = s₀.getMem a

private theorem InputsIntact.refl (s₀ : MachineState) : InputsIntact s₀ s₀ := fun _ _ => rfl

private theorem InputsIntact.trans {s₀ s₁ s₂ : MachineState}
    (h1 : InputsIntact s₀ s₁) (h2 : InputsIntact s₁ s₂) : InputsIntact s₀ s₂ :=
  fun a ha => (h2 a ha).trans (h1 a ha)

private theorem InputsIntact.of_memEqOutside {ranges : List (Nat × Nat)} {s₀ s t : MachineState}
    (h1 : InputsIntact s₀ s) (h2 : MemEqOutside ranges s t)
    (hlo : ∀ rng ∈ ranges, 0x1000 ≤ rng.1) : InputsIntact s₀ t :=
  fun a ha => (h2 a fun rng hrng => Or.inl (lt_of_lt_of_le ha (hlo rng hrng))).trans (h1 a ha)

private theorem InputsIntact.getByte {s₀ s : MachineState} (h : InputsIntact s₀ s)
    (a : Word) (ha : a.toNat < 0x1000) : s.getByte a = s₀.getByte a := by
  unfold MachineState.getByte
  rw [h (alignToDword a) (by rw [alignToDword_toNat]; omega)]

private theorem InputsIntact.sigNodeLoAt {s₀ s : MachineState} (h : InputsIntact s₀ s)
    {idx : Nat} (hidx : idx < TOTAL_NODES) {lo : BitVec 128} (hnd : SigNodeLoAt s₀ idx lo) :
    SigNodeLoAt s idx lo := by
  have hlt8 : LAYOUT_SIG + OFF_NODES + 16 * idx + 8 < 0x1000 := by
    dsimp only [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at hidx ⊢; omega
  exact ⟨by rw [h _ (by rw [bv_ofNat_toNat_small (by omega)]; omega)]; exact hnd.1,
         by rw [h _ (by rw [bv_ofNat_toNat_small (by omega)]; omega)]; exact hnd.2⟩

private theorem InputsIntact.sigHiBitAt {s₀ s : MachineState} (h : InputsIntact s₀ s)
    {b : Nat} (hb : b < HI_BITS) {bit : Bool} (hbit : SigHiBitAt s₀ b bit) :
    SigHiBitAt s b bit := by
  have hlt : LAYOUT_SIG + OFF_HI + b / 8 < 0x1000 := by
    dsimp only [LAYOUT_SIG, OFF_HI, HI_BITS] at hb ⊢; omega
  unfold SigHiBitAt at hbit ⊢
  rw [h.getByte _ (by rw [bv_ofNat_toNat_small (by omega)]; omega)]
  exact hbit

/-- Saved `H_msg` output sits at `ADDR_DIG[0..32)`. -/
private def DigValid (mAns : BitVec 256) (s : MachineState) : Prop :=
  ∀ k < 4, s.getMem (ADDR_DIG + BitVec.ofNat 64 (8 * k)) = mAns.extractLsb' (64 * k) 64

private theorem DigValid.of_memEqOutside {ranges : List (Nat × Nat)} {mAns : BitVec 256}
    {s t : MachineState} (h1 : DigValid mAns s) (h2 : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, 0x1260 ≤ rng.1 ∨ rng.2 ≤ 0x1240) : DigValid mAns t := by
  intro k hk
  rw [h2]
  · exact h1 k hk
  · intro rng hrng
    rw [show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
    rcases hdisj rng hrng with h | h <;> omega

/-- Current 256-bit HT child root sits at `ADDR_HOUT[0..32)`. -/
private def HoutValid (raw : BitVec 256) (s : MachineState) : Prop :=
  ∀ k < 4, s.getMem (ADDR_HOUT + BitVec.ofNat 64 (8 * k)) = raw.extractLsb' (64 * k) 64

private theorem wctCntValid_of_memEqOutside {wc lc vc : Nat} {ranges : List (Nat × Nat)}
    {s t : MachineState} (hlc : lc ≤ 5) (hvc : vc < 64)
    (h1 : WctCntTableValid wc lc vc s) (h2 : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hdisj : ∀ rng ∈ ranges, 0x1680 ≤ rng.1 ∨ rng.2 ≤ 0x1400) : WctCntTableValid wc lc vc t := by
  intro m hm sum hs
  rw [h2.getHalfword hal]
  · exact h1 m hm sum hs
  · intro rng hrng
    rw [show ADDR_CNT = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
        bv_ofNat_toNat_small (by omega)]
    rcases hdisj rng hrng with h | h <;> omega

/-! ============================================================================
    SECTION 2: Initial State Memory Layout (`initialState submission .verify`)
    ============================================================================ -/

private theorem initialState_verify_eq (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    initialState submission .verify (msg, pk, sig) =
      (((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
          (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 SP_INIT := by
  unfold initialState submission inputBuffers
  change ((((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) verifyImage.data).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_PK) (bytes pk)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase verifyImage)) = _
  have hdb : Riscv.dataBase verifyImage = MEMORY_BYTES := by decide
  have hdata : verifyImage.data = [] := rfl
  have hnil : ∀ (s : MachineState) (a : Word), s.writeBytesAsWords a [] = s := fun s a => by
    unfold MachineState.writeBytesAsWords; rfl
  rw [hdb, hdata, hnil]
  rfl

private theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      have hlen : ((b :: bs').drop 8).length < (b :: bs').length := by simp
      rw [ih _ hlen]
      rfl

private theorem initialState_verify_pc (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    (initialState submission .verify (msg, pk, sig)).pc = 0x1000#64 := by
  rw [initialState_verify_eq]
  simp only [MachineState.setReg, pc_writeBytesAsWords]
  rfl

private theorem initialState_verify_sp (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    (initialState submission .verify (msg, pk, sig)).getReg .x2 = SP_INIT := by
  rw [initialState_verify_eq, MachineState.getReg_setReg_eq (by decide)]

private theorem initialState_verify_sigBytes (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (i : Nat) (hi : i < S_BYTES) :
    (initialState submission .verify (msg, pk, sig)).getByte (BitVec.ofNat 64 (LAYOUT_SIG + i)) =
      sig.extractLsb' (8 * i) 8 := by
  rw [initialState_verify_eq]
  change (MachineState.writeBytesAsWords _ (BitVec.ofNat 64 LAYOUT_SIG) (bytes sig)).getByte
    (BitVec.ofNat 64 (LAYOUT_SIG + i)) = _
  rw [← bv_ofNat_add]
  exact getByte_writeBytesAsWords_bytes _ _ sig (by decide) (by decide) i hi

private theorem initialState_verify_pk (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (k : Nat) (hk : k < 2) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) =
      pk.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [← bv_ofNat_add]
    refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_PK) pk (by decide) (by decide) ?_ k (by omega)
    intro i hi
    exact getByte_writeBytesAsWords_bytes _ _ pk (by decide) (by decide) i hi
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, S_BYTES] at hj ⊢; omega)] at h1
    simp [LAYOUT_PK, LAYOUT_SIG] at h1; omega

private theorem initialState_verify_msg (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (k : Nat) (hk : k < 4) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) =
      msg.extractLsb' (64 * k) 64 := by
  rw [initialState_verify_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [getMem_writeBytesAsWords_ne]
    · rw [← bv_ofNat_add]
      refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_MSG) msg (by decide) (by decide) ?_ k (by omega)
      intro i hi
      exact getByte_writeBytesAsWords_bytes _ _ msg (by decide) (by decide) i hi
    · intro j hj
      simp only [bytes, List.length_map, List.length_range] at hj
      rw [bv_ofNat_add]
      intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
          bv_ofNat_toNat_small (by simp [LAYOUT_PK]; omega)] at h1
      simp [LAYOUT_MSG, LAYOUT_PK] at h1; omega
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by simp [LAYOUT_MSG]; omega),
        bv_ofNat_toNat_small (by simp [LAYOUT_SIG, S_BYTES] at hj ⊢; omega)] at h1
    simp [LAYOUT_MSG, LAYOUT_SIG] at h1; omega

private theorem initialState_verify_sig_r (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    {p : ParsedSig} (hdec : decodeSig sig = some p) :
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 LAYOUT_SIG) = p.r.extractLsb' 0 64 ∧
    (initialState submission .verify (msg, pk, sig)).getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = p.r.extractLsb' 64 64 := by
  have hbytes : ∀ i < S_BYTES, (initialState submission .verify (msg, pk, sig)).getByte
      (BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i) = sig.extractLsb' (8 * i) 8 := fun i hi => by
    rw [bv_ofNat_add]; exact initialState_verify_sigBytes msg pk sig i hi
  unfold decodeSig at hdec; injection hdec with hp; subst hp
  have hm0 := getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_SIG) sig (by decide) (by decide) hbytes 0 (by decide)
  have hm1 := getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_SIG) sig (by decide) (by decide) hbytes 1 (by decide)
  constructor
  · have ha : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * 0) = BitVec.ofNat 64 LAYOUT_SIG := by decide
    rw [ha] at hm0; rw [hm0]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  · have ha : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * 1) = BitVec.ofNat 64 (LAYOUT_SIG + 8) := by decide
    rw [ha] at hm1; rw [hm1]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

private theorem initialState_verify_ctrFts (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    {p : ParsedSig} (hdec : decodeSig sig = some p) :
    ((initialState submission .verify (msg, pk, sig)).getMem
      (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN))).extractLsb' 39 25 = p.ctrFts := by
  have hbytes : ∀ i < S_BYTES, (initialState submission .verify (msg, pk, sig)).getByte
      (BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i) = sig.extractLsb' (8 * i) 8 := fun i hi => by
    rw [bv_ofNat_add]; exact initialState_verify_sigBytes msg pk sig i hi
  unfold decodeSig at hdec; injection hdec with hp; subst hp
  have hm := getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_SIG) sig (by decide) (by decide) hbytes 427 (by decide)
  have ha : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * 427) =
      BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN) := by decide
  rw [ha] at hm; rw [hm]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, show 39 + i < 64 by omega]
  exact congrArg sig.getLsbD (by unfold OFF_CTR_FTS_BIT OFF_CTR_HT_BIT OFF_HI HI_BITS D_LAYERS; omega)

/-! ============================================================================
    SECTION 3: Symbolic Basic Blocks of `verifyTopCode`
    ============================================================================ -/

private def vrBlkHMsg0       : List (BitVec 32) := (verifyTopCode.drop 0).take 26
private def vrBlkHMsgChk     : List (BitVec 32) := (verifyTopCode.drop 28).take 1
private def vrBlkHMsgPos     : List (BitVec 32) := (verifyTopCode.drop 29).take 8
private def vrBlkWctInit     : List (BitVec 32) := (verifyTopCode.drop 38).take 4
private def vrBlkWctBwcChk   : List (BitVec 32) := (verifyTopCode.drop 42).take 2
private def vrBlkWctBwcArgs  : List (BitVec 32) := (verifyTopCode.drop 44).take 3
private def vrBlkWctCoord0   : List (BitVec 32) := (verifyTopCode.drop 48).take 8
private def vrBlkWctCoordSh  : List (BitVec 32) := (verifyTopCode.drop 56).take 1
private def vrBlkWctCoord1   : List (BitVec 32) := (verifyTopCode.drop 57).take 4
private def vrBlkWctShapeA   : List (BitVec 32) := (verifyTopCode.drop 61).take 7
private def vrBlkWctShapeB   : List (BitVec 32) := (verifyTopCode.drop 68).take 6
private def vrBlkWctChzPre   : List (BitVec 32) := (verifyTopCode.drop 75).take 2
private def vrBlkWctChzChk   : List (BitVec 32) := (verifyTopCode.drop 78).take 1
private def vrBlkWctCallP    : List (BitVec 32) := (verifyTopCode.drop 79).take 5
private def vrBlkWctPost     : List (BitVec 32) := (verifyTopCode.drop 85).take 12
private def vrBlkFrPre       : List (BitVec 32) := (verifyTopCode.drop 97).take 37
private def vrBlkFrPost      : List (BitVec 32) := (verifyTopCode.drop 135).take 1
private def vrBlkHtH0        : List (BitVec 32) := (verifyTopCode.drop 136).take 3
private def vrBlkHtH1        : List (BitVec 32) := (verifyTopCode.drop 139).take 1
private def vrBlkHtAddr      : List (BitVec 32) := (verifyTopCode.drop 140).take 13
private def vrBlkHtSh1       : List (BitVec 32) := (verifyTopCode.drop 155).take 2
private def vrBlkHtSh2       : List (BitVec 32) := (verifyTopCode.drop 158).take 2
private def vrBlkHtHdr       : List (BitVec 32) := (verifyTopCode.drop 161).take 12
private def vrBlkHtBuf       : List (BitVec 32) := (verifyTopCode.drop 173).take 20
private def vrBlkHtV0        : List (BitVec 32) := (verifyTopCode.drop 194).take 4
private def vrBlkHtV1        : List (BitVec 32) := (verifyTopCode.drop 198).take 3
private def vrBlkHtV2        : List (BitVec 32) := (verifyTopCode.drop 201).take 1
private def vrBlkHtDwChk     : List (BitVec 32) := (verifyTopCode.drop 203).take 1
private def vrBlkHtChzPre    : List (BitVec 32) := (verifyTopCode.drop 204).take 2
private def vrBlkHtChzChk    : List (BitVec 32) := (verifyTopCode.drop 207).take 1
private def vrBlkHtCallP     : List (BitVec 32) := (verifyTopCode.drop 208).take 3
private def vrBlkHtPost      : List (BitVec 32) := (verifyTopCode.drop 212).take 5
private def vrBlkPk0         : List (BitVec 32) := (verifyTopCode.drop 217).take 3
private def vrBlkPk1         : List (BitVec 32) := (verifyTopCode.drop 220).take 1
private def vrBlkOk          : List (BitVec 32) := (verifyTopCode.drop 221).take 2
private def vrBlkFail        : List (BitVec 32) := (verifyTopCode.drop 224).take 2

shrincs_block vrSymHMsg0       := symRun {} vrBlkHMsg0       0x1000#64 32
shrincs_block vrSymHMsgChk     := symRun {} vrBlkHMsgChk     0x1000#64 8
shrincs_block vrSymHMsgPos     := symRun {} vrBlkHMsgPos     0x1000#64 12
shrincs_block vrSymWctInit     := symRun {} vrBlkWctInit     0x1000#64 8
shrincs_block vrSymWctBwcChk   := symRun {} vrBlkWctBwcChk   0x1000#64 8
shrincs_block vrSymWctBwcArgs  := symRun {} vrBlkWctBwcArgs  0x1000#64 8
shrincs_block vrSymWctCoord0   := symRun {} vrBlkWctCoord0   0x1000#64 12
shrincs_block vrSymWctCoordSh  := symRun {} vrBlkWctCoordSh  0x1000#64 8
shrincs_block vrSymWctCoord1   := symRun {} vrBlkWctCoord1   0x1000#64 8
shrincs_block vrSymWctShapeA   := symRun {} vrBlkWctShapeA   0x1000#64 12
shrincs_block vrSymWctShapeB   := symRun {} vrBlkWctShapeB   0x1000#64 12
shrincs_block vrSymWctChzPre   := symRun {} vrBlkWctChzPre   0x1000#64 8
shrincs_block vrSymWctChzChk   := symRun {} vrBlkWctChzChk   0x1000#64 8
shrincs_block vrSymWctCallP    := symRun {} vrBlkWctCallP    0x1000#64 10
shrincs_block vrSymWctPost     := symRun {} vrBlkWctPost     0x1000#64 16
shrincs_block vrSymFrPre       := symRun {} vrBlkFrPre       0x1000#64 42
shrincs_block vrSymFrPost      := symRun {} vrBlkFrPost      0x1000#64 8
shrincs_block vrSymHtH0        := symRun {} vrBlkHtH0        0x1000#64 8
shrincs_block vrSymHtH1        := symRun {} vrBlkHtH1        0x1000#64 8
shrincs_block vrSymHtAddr      := symRun {} vrBlkHtAddr      0x1000#64 18
shrincs_block vrSymHtSh1       := symRun {} vrBlkHtSh1       0x1000#64 8
shrincs_block vrSymHtSh2       := symRun {} vrBlkHtSh2       0x1000#64 8
shrincs_block vrSymHtHdr       := symRun {} vrBlkHtHdr       0x1000#64 18
shrincs_block vrSymHtBuf       := symRun {} vrBlkHtBuf       0x1000#64 26
shrincs_block vrSymHtV0        := symRun {} vrBlkHtV0        0x1000#64 8
shrincs_block vrSymHtV1        := symRun {} vrBlkHtV1        0x1000#64 8
shrincs_block vrSymHtV2        := symRun {} vrBlkHtV2        0x1000#64 8
shrincs_block vrSymHtDwChk     := symRun {} vrBlkHtDwChk     0x1000#64 8
shrincs_block vrSymHtChzPre    := symRun {} vrBlkHtChzPre    0x1000#64 8
shrincs_block vrSymHtChzChk    := symRun {} vrBlkHtChzChk    0x1000#64 8
shrincs_block vrSymHtCallP     := symRun {} vrBlkHtCallP     0x1000#64 8
shrincs_block vrSymHtPost      := symRun {} vrBlkHtPost      0x1000#64 10
shrincs_block vrSymPk0         := symRun {} vrBlkPk0         0x1000#64 8
shrincs_block vrSymPk1         := symRun {} vrBlkPk1         0x1000#64 8
shrincs_block vrSymOk          := symRun {} vrBlkOk          0x1000#64 8
shrincs_block vrSymFail        := symRun {} vrBlkFail        0x1000#64 8

private theorem vrIndepHMsg0       : allPcIndep vrBlkHMsg0       = true := rfl
private theorem vrIndepHMsgChk     : allPcIndep vrBlkHMsgChk     = true := rfl
private theorem vrIndepHMsgPos     : allPcIndep vrBlkHMsgPos     = true := rfl
private theorem vrIndepWctInit     : allPcIndep vrBlkWctInit     = true := rfl
private theorem vrIndepWctBwcChk   : allPcIndep vrBlkWctBwcChk   = true := rfl
private theorem vrIndepWctBwcArgs  : allPcIndep vrBlkWctBwcArgs  = true := rfl
private theorem vrIndepWctCoord0   : allPcIndep vrBlkWctCoord0   = true := rfl
private theorem vrIndepWctCoordSh  : allPcIndep vrBlkWctCoordSh  = true := rfl
private theorem vrIndepWctCoord1   : allPcIndep vrBlkWctCoord1   = true := rfl
private theorem vrIndepWctShapeA   : allPcIndep vrBlkWctShapeA   = true := rfl
private theorem vrIndepWctShapeB   : allPcIndep vrBlkWctShapeB   = true := rfl
private theorem vrIndepWctChzPre   : allPcIndep vrBlkWctChzPre   = true := rfl
private theorem vrIndepWctChzChk   : allPcIndep vrBlkWctChzChk   = true := rfl
private theorem vrIndepWctCallP    : allPcIndep vrBlkWctCallP    = true := rfl
private theorem vrIndepWctPost     : allPcIndep vrBlkWctPost     = true := rfl
private theorem vrIndepFrPre       : allPcIndep vrBlkFrPre       = true := rfl
private theorem vrIndepFrPost      : allPcIndep vrBlkFrPost      = true := rfl
private theorem vrIndepHtH0        : allPcIndep vrBlkHtH0        = true := rfl
private theorem vrIndepHtH1        : allPcIndep vrBlkHtH1        = true := rfl
private theorem vrIndepHtAddr      : allPcIndep vrBlkHtAddr      = true := rfl
private theorem vrIndepHtSh1       : allPcIndep vrBlkHtSh1       = true := rfl
private theorem vrIndepHtSh2       : allPcIndep vrBlkHtSh2       = true := rfl
private theorem vrIndepHtHdr       : allPcIndep vrBlkHtHdr       = true := rfl
private theorem vrIndepHtBuf       : allPcIndep vrBlkHtBuf       = true := rfl
private theorem vrIndepHtV0        : allPcIndep vrBlkHtV0        = true := rfl
private theorem vrIndepHtV1        : allPcIndep vrBlkHtV1        = true := rfl
private theorem vrIndepHtV2        : allPcIndep vrBlkHtV2        = true := rfl
private theorem vrIndepHtDwChk     : allPcIndep vrBlkHtDwChk     = true := rfl
private theorem vrIndepHtChzPre    : allPcIndep vrBlkHtChzPre    = true := rfl
private theorem vrIndepHtChzChk    : allPcIndep vrBlkHtChzChk    = true := rfl
private theorem vrIndepHtCallP     : allPcIndep vrBlkHtCallP     = true := rfl
private theorem vrIndepHtPost      : allPcIndep vrBlkHtPost      = true := rfl
private theorem vrIndepPk0         : allPcIndep vrBlkPk0         = true := rfl
private theorem vrIndepPk1         : allPcIndep vrBlkPk1         = true := rfl
private theorem vrIndepOk          : allPcIndep vrBlkOk          = true := rfl
private theorem vrIndepFail        : allPcIndep vrBlkFail        = true := rfl

private theorem vrPresHMsg0       : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] vrSymHMsg0.res.st.regs = true := rfl
private theorem vrPresHMsgChk     : regFilePreserved [] vrSymHMsgChk.res.st.regs = true := rfl
private theorem vrPresHMsgPos     : regFilePreserved [.x7, .x10, .x11, .x12, .x26, .x28] vrSymHMsgPos.res.st.regs = true := rfl
private theorem vrPresWctInit     : regFilePreserved [.x21, .x22, .x23, .x27] vrSymWctInit.res.st.regs = true := rfl
private theorem vrPresWctBwcChk   : regFilePreserved [.x5] vrSymWctBwcChk.res.st.regs = true := rfl
private theorem vrPresWctBwcArgs  : regFilePreserved [.x10, .x11, .x12] vrSymWctBwcArgs.res.st.regs = true := rfl
private theorem vrPresWctCoord0   : regFilePreserved [.x5, .x6, .x7] vrSymWctCoord0.res.st.regs = true := rfl
private theorem vrPresWctCoordSh  : regFilePreserved [.x7] vrSymWctCoordSh.res.st.regs = true := rfl
private theorem vrPresWctCoord1   : regFilePreserved [.x5, .x10, .x20] vrSymWctCoord1.res.st.regs = true := rfl
private theorem vrPresWctShapeA   : regFilePreserved [.x10, .x11, .x12, .x25, .x28] vrSymWctShapeA.res.st.regs = true := rfl
private theorem vrPresWctShapeB   : regFilePreserved [.x10, .x11, .x12, .x25, .x28] vrSymWctShapeB.res.st.regs = true := rfl
private theorem vrPresWctChzPre   : regFilePreserved [.x10, .x11] vrSymWctChzPre.res.st.regs = true := rfl
private theorem vrPresWctChzChk   : regFilePreserved [] vrSymWctChzChk.res.st.regs = true := rfl
private theorem vrPresWctCallP    : regFilePreserved [.x8, .x9, .x10, .x18, .x19] vrSymWctCallP.res.st.regs = true := rfl
private theorem vrPresWctPost     : regFilePreserved [.x5, .x6, .x22, .x23, .x27] vrSymWctPost.res.st.regs = true := rfl
private theorem vrPresFrPre       : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] vrSymFrPre.res.st.regs = true := rfl
private theorem vrPresFrPost      : regFilePreserved [.x22] vrSymFrPost.res.st.regs = true := rfl
private theorem vrPresHtH0        : regFilePreserved [.x5, .x19] vrSymHtH0.res.st.regs = true := rfl
private theorem vrPresHtH1        : regFilePreserved [.x19] vrSymHtH1.res.st.regs = true := rfl
private theorem vrPresHtAddr      : regFilePreserved [.x5, .x6, .x7, .x18, .x20, .x28] vrSymHtAddr.res.st.regs = true := rfl
private theorem vrPresHtSh1       : regFilePreserved [.x6, .x29] vrSymHtSh1.res.st.regs = true := rfl
private theorem vrPresHtSh2       : regFilePreserved [.x6, .x29] vrSymHtSh2.res.st.regs = true := rfl
private theorem vrPresHtHdr       : regFilePreserved [.x5, .x6, .x7, .x29] vrSymHtHdr.res.st.regs = true := rfl
private theorem vrPresHtBuf       : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] vrSymHtBuf.res.st.regs = true := rfl
private theorem vrPresHtV0        : regFilePreserved [.x5, .x12, .x25] vrSymHtV0.res.st.regs = true := rfl
private theorem vrPresHtV1        : regFilePreserved [.x12, .x25] vrSymHtV1.res.st.regs = true := rfl
private theorem vrPresHtV2        : regFilePreserved [.x12] vrSymHtV2.res.st.regs = true := rfl
private theorem vrPresHtDwChk     : regFilePreserved [] vrSymHtDwChk.res.st.regs = true := rfl
private theorem vrPresHtChzPre    : regFilePreserved [.x10, .x11] vrSymHtChzPre.res.st.regs = true := rfl
private theorem vrPresHtChzChk    : regFilePreserved [] vrSymHtChzChk.res.st.regs = true := rfl
private theorem vrPresHtCallP     : regFilePreserved [.x8, .x9, .x10] vrSymHtCallP.res.st.regs = true := rfl
private theorem vrPresHtPost      : regFilePreserved [.x5, .x22, .x23, .x26] vrSymHtPost.res.st.regs = true := rfl
private theorem vrPresPk0         : regFilePreserved [.x5, .x6] vrSymPk0.res.st.regs = true := rfl
private theorem vrPresPk1         : regFilePreserved [] vrSymPk1.res.st.regs = true := rfl
private theorem vrPresOk          : regFilePreserved [.x5, .x10] vrSymOk.res.st.regs = true := rfl
private theorem vrPresFail        : regFilePreserved [.x5, .x10] vrSymFail.res.st.regs = true := rfl

private theorem vrMemNilHMsgChk    : vrSymHMsgChk.res.st.mem = [] := rfl
private theorem vrMemNilHMsgPos    : vrSymHMsgPos.res.st.mem = [] := rfl
private theorem vrMemNilWctInit    : vrSymWctInit.res.st.mem = [] := rfl
private theorem vrMemNilWctBwcChk  : vrSymWctBwcChk.res.st.mem = [] := rfl
private theorem vrMemNilWctBwcArgs : vrSymWctBwcArgs.res.st.mem = [] := rfl
private theorem vrMemNilWctCoord0  : vrSymWctCoord0.res.st.mem = [] := rfl
private theorem vrMemNilWctCoordSh : vrSymWctCoordSh.res.st.mem = [] := rfl
private theorem vrMemNilWctCoord1  : vrSymWctCoord1.res.st.mem = [] := rfl
private theorem vrMemNilWctShapeA  : vrSymWctShapeA.res.st.mem = [] := rfl
private theorem vrMemNilWctShapeB  : vrSymWctShapeB.res.st.mem = [] := rfl
private theorem vrMemNilWctChzPre  : vrSymWctChzPre.res.st.mem = [] := rfl
private theorem vrMemNilWctChzChk  : vrSymWctChzChk.res.st.mem = [] := rfl
private theorem vrMemNilWctCallP   : vrSymWctCallP.res.st.mem = [] := rfl
private theorem vrMemNilFrPost     : vrSymFrPost.res.st.mem = [] := rfl
private theorem vrMemNilHtH0       : vrSymHtH0.res.st.mem = [] := rfl
private theorem vrMemNilHtH1       : vrSymHtH1.res.st.mem = [] := rfl
private theorem vrMemNilHtAddr     : vrSymHtAddr.res.st.mem = [] := rfl
private theorem vrMemNilHtSh1      : vrSymHtSh1.res.st.mem = [] := rfl
private theorem vrMemNilHtSh2      : vrSymHtSh2.res.st.mem = [] := rfl
private theorem vrMemNilHtHdr      : vrSymHtHdr.res.st.mem = [] := rfl
private theorem vrMemNilHtV0       : vrSymHtV0.res.st.mem = [] := rfl
private theorem vrMemNilHtV1       : vrSymHtV1.res.st.mem = [] := rfl
private theorem vrMemNilHtV2       : vrSymHtV2.res.st.mem = [] := rfl
private theorem vrMemNilHtDwChk    : vrSymHtDwChk.res.st.mem = [] := rfl
private theorem vrMemNilHtChzPre   : vrSymHtChzPre.res.st.mem = [] := rfl
private theorem vrMemNilHtChzChk   : vrSymHtChzChk.res.st.mem = [] := rfl
private theorem vrMemNilHtCallP    : vrSymHtCallP.res.st.mem = [] := rfl
private theorem vrMemNilHtPost     : vrSymHtPost.res.st.mem = [] := rfl
private theorem vrMemNilPk0        : vrSymPk0.res.st.mem = [] := rfl
private theorem vrMemNilPk1        : vrSymPk1.res.st.mem = [] := rfl
private theorem vrMemNilOk         : vrSymOk.res.st.mem = [] := rfl
private theorem vrMemNilFail       : vrSymFail.res.st.mem = [] := rfl

private theorem decode_lbu_x6_x28_0  : decodeInstruction 0x000e4303#32 = some (.base (.LBU .x6 .x28 0#12)) := rfl
private theorem decode_lbu_x29_x28_1 : decodeInstruction 0x001e4e83#32 = some (.base (.LBU .x29 .x28 1#12)) := rfl
private theorem decode_lbu_x29_x28_2 : decodeInstruction 0x002e4e83#32 = some (.base (.LBU .x29 .x28 2#12)) := rfl
private theorem decode_lbu_x29_x28_3 : decodeInstruction 0x003e4e83#32 = some (.base (.LBU .x29 .x28 3#12)) := rfl
private theorem decode_jal_ch   : decodeInstruction 0x021000ef#32 = some (.base (.JAL .x1 0x820#21)) := rfl
private theorem decode_jal_bwc1 : decodeInstruction 0x614000ef#32 = some (.base (.JAL .x1 0x614#21)) := rfl
private theorem decode_jal_bwc2 : decodeInstruction 0x5ec000ef#32 = some (.base (.JAL .x1 0x5ec#21)) := rfl
private theorem decode_jal_wu   : decodeInstruction 0x608000ef#32 = some (.base (.JAL .x1 0x608#21)) := rfl
private theorem decode_jal_chz1 : decodeInstruction 0x7dc000ef#32 = some (.base (.JAL .x1 0x7dc#21)) := rfl
private theorem decode_jal_vt1  : decodeInstruction 0x23c000ef#32 = some (.base (.JAL .x1 0x23c#21)) := rfl
private theorem decode_jal_dw   : decodeInstruction 0x48c000ef#32 = some (.base (.JAL .x1 0x48c#21)) := rfl
private theorem decode_jal_chz2 : decodeInstruction 0x5d8000ef#32 = some (.base (.JAL .x1 0x5d8#21)) := rfl
private theorem decode_jal_vt2  : decodeInstruction 0x040000ef#32 = some (.base (.JAL .x1 0x040#21)) := rfl

private theorem top_fetch_eq (idx : Nat) (w : BitVec 32) (hw : verifyTopCode[idx]? = some w)
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx)) :
    fetch verifyImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_verifyTop idx w hw s hpc

/-! ============================================================================
    SECTION 4: Halt / Reject Helper (`ver_fail`)
    ============================================================================ -/

private theorem verFail_steps (s : MachineState) (hpc : s.pc = VR_PC_ver_fail) :
    ∃ t : MachineState,
      Steps verifyImage s 2 2 t ∧
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 1#64 := by
  have hsub : CodeAt verifyImage VR_PC_ver_fail vrBlkFail := by
    simpa [vrBlkFail, VR_PC_ver_fail] using CodeAt.sub codeAt_verifyTop 224 2 (by rw [verifyTopCode_len]; decide)
  have hst : Steps verifyImage s 2 2 _ := symRun_reloc vrSymFail vrIndepFail hsub s hpc trivial
  set t := vrSymFail.res.st.toState s (vrSymFail.res.pc.eval s + (VR_PC_ver_fail - 0x1000#64))
  have htpc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 226) := by
    simp only [t, SymState.toState_pc, vrSymFail.res, E.eval]
    exact bv_reloc_pc0 VR_PC_ver_fail 8#64
  have hecall : verifyTopCode[226]? = some 0x00000073#32 := rfl
  refine ⟨t, hst, ?_, ?_, ?_⟩
  · rw [top_fetch_eq 226 _ hecall t htpc, decode_ecall]
  · simp [t, vrSymFail.res, RegFile.get, E.eval]
  · simp [t, vrSymFail.res, RegFile.get, E.eval]

private theorem verFail_simRun (s : MachineState) (hpc : s.pc = VR_PC_ver_fail) :
    SimRun verifyImage s (pure (none : Option Unit)) 2
      (fun t res c =>
        res = none ∧
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = 1#64 ∧
        c = ⟨2, 2, 0, 0⟩) := by
  obtain ⟨t, hst, hf, hx5, hx10⟩ := verFail_steps s hpc
  refine (SimRun.of_steps_val (none : Option Unit) hst).conseq le_rfl ?_
  rintro u res c ⟨rfl, rfl, rfl⟩ _
  exact ⟨rfl, hf, hx5, hx10, rfl⟩

/-! ============================================================================
    SECTION 5: Phase 3 — WCT-Forest Loop (`ver_wct_loop`)
    ============================================================================ -/

private theorem wctSigBase_step (j : Nat) (hj : j < WCT_K) :
    wctSigBase j + wctLc j + WCT_HC = wctSigBase (j + 1) := by
  unfold WCT_K at hj; interval_cases j <;> rfl

private theorem wctSigBase_bound (j : Nat) (hj : j < WCT_K) :
    wctSigBase j + wctLc j + WCT_HC ≤ TOTAL_NODES := by
  unfold WCT_K at hj; interval_cases j <;> decide

private theorem wctChainHiBase_step (j : Nat) (hj : j < WCT_K) :
    wctChainHiBase j + wctHiCap j = wctChainHiBase (j + 1) := by
  unfold WCT_K at hj; interval_cases j <;> rfl

private theorem wctChainHiBase_bound (j : Nat) (hj : j < WCT_K) :
    wctChainHiBase j + wctHiCap j ≤ HI_BITS := by
  unfold WCT_K at hj; interval_cases j <;> decide

private theorem wctUnrankFun_odd_le' (j : Nat) (r : Fin (wctM j)) :
    oddPrefix (wctUnrankFun j r) (wctLc j) ≤ wctHiCap j :=
  wctUnrankFun_odd_le j r

set_option maxHeartbeats 400000 in
/-- Pure-step preamble of one WCT iteration (`[42..84]`): optional Shape-B `build_wct_cnt` at `j = 2`,
    coord extraction, 2-shape `wct_unrank`, mandatory `check_hi_zero` (jumping to `ver_fail` on `false`),
    and `ver_tree` call setup when `check_hi_zero = true`. -/
private theorem verWct_step_pre (s₀ : MachineState) (mAns : BitVec 256)
    (coords : (j : Fin 5) → Fin 512 × Fin (wctM j.val))
    (hcoords : ∀ j : Fin 5, (coords j).1 = (extractRawCoord mAns j).1 ∧ (coords j).2.val = (extractRawCoord mAns j).2.val)
    (hiBits : BitVec HI_BITS)
    (hhi₀ : ∀ b < HI_BITS, SigHiBitAt s₀ b (hiBits.getLsbD b))
    (pos j : Nat) (hj : j < WCT_K) (s : MachineState)
    (hpc : s.pc = VR_PC_ver_wct_loop)
    (hs22 : s.getReg .x22 = BitVec.ofNat 64 j)
    (hs23 : s.getReg .x23 = BitVec.ofNat 64 (wctChainHiBase j))
    (hs26 : s.getReg .x26 = BitVec.ofNat 64 pos)
    (hinp : InputsIntact s₀ s)
    (hdig : DigValid mAns s)
    (hcnt : j ≠ 2 → WctCntTableValid (wctWc j) (wctLc j) (wctVc j) s) :
    let (child, rank) := coords ⟨j, hj⟩
    let vf := wctUnrankFun j rank
    let chz := checkHiZero hiBits (wctChainHiBase j) (oddPrefix vf (wctLc j)) (wctHiCap j)
    ∃ (k : Nat) (t : MachineState),
      k ≤ 510 + (if j = 2 then 39660 else 0) ∧
      Steps verifyImage s k k t ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x18, .x19, .x20, .x25, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x1300, 0x1308), (0x1400, 0x1680)] s t ∧
      (if chz then
        t.pc = VR_PC_ver_tree ∧
        t.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 85) ∧
        t.getReg .x8 = 1#64 ∧
        t.getReg .x9 = BitVec.ofNat 64 j ∧
        t.getReg .x10 = BitVec.ofNat 64 (wctChainHiBase j) ∧
        t.getReg .x18 = BitVec.ofNat 64 pos ∧
        t.getReg .x19 = BitVec.ofNat 64 WCT_HC ∧
        t.getReg .x20 = BitVec.ofNat 64 child.val ∧
        t.getReg .x25 = BitVec.ofNat 64 (wctHiCap j) ∧
        WctCntTableValid (wctWc j) (wctLc j) (wctVc j) t ∧
        (∀ ci < wctLc j, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
      else
        t.pc = VR_PC_ver_fail) := by
  have hj5 : j < 5 := hj
  have hsubBwcChk  : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 42)) vrBlkWctBwcChk :=
    CodeAt.sub codeAt_verifyTop 42 2 (by rw [verifyTopCode_len]; decide)
  have hsubBwcArgs : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 44)) vrBlkWctBwcArgs :=
    CodeAt.sub codeAt_verifyTop 44 3 (by rw [verifyTopCode_len]; decide)
  have hsubC0      : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 48)) vrBlkWctCoord0 :=
    CodeAt.sub codeAt_verifyTop 48 8 (by rw [verifyTopCode_len]; decide)
  have hsubSh      : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 56)) vrBlkWctCoordSh :=
    CodeAt.sub codeAt_verifyTop 56 1 (by rw [verifyTopCode_len]; decide)
  have hsubC1      : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 57)) vrBlkWctCoord1 :=
    CodeAt.sub codeAt_verifyTop 57 4 (by rw [verifyTopCode_len]; decide)
  have hsubShA     : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 61)) vrBlkWctShapeA :=
    CodeAt.sub codeAt_verifyTop 61 7 (by rw [verifyTopCode_len]; decide)
  have hsubShB     : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 68)) vrBlkWctShapeB :=
    CodeAt.sub codeAt_verifyTop 68 6 (by rw [verifyTopCode_len]; decide)
  have hsubChzPre  : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 75)) vrBlkWctChzPre :=
    CodeAt.sub codeAt_verifyTop 75 2 (by rw [verifyTopCode_len]; decide)
  have hsubChzChk  : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 78)) vrBlkWctChzChk :=
    CodeAt.sub codeAt_verifyTop 78 1 (by rw [verifyTopCode_len]; decide)
  have hsubCP      : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 79)) vrBlkWctCallP :=
    CodeAt.sub codeAt_verifyTop 79 5 (by rw [verifyTopCode_len]; decide)
  have hjal_bwc2 : verifyTopCode[47]? = some 0x5ec000ef#32 := rfl
  have hjal_wu   : verifyTopCode[74]? = some 0x608000ef#32 := rfl
  have hjal_chz  : verifyTopCode[77]? = some 0x7dc000ef#32 := rfl
  have hjal_vt   : verifyTopCode[84]? = some 0x23c000ef#32 := rfl
  -- Step 1: [42..47] optional Shape-B build_wct_cnt when j = 2
  have hpc42 : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 42) := by rw [hpc]; rfl
  have hstBwcChk : Steps verifyImage s 2 2 _ :=
    symRun_reloc vrSymWctBwcChk vrIndepWctBwcChk hsubBwcChk s hpc42 trivial
  set s0a := vrSymWctBwcChk.res.st.toState s
    (vrSymWctBwcChk.res.pc.eval s + (0x1000#64 + BitVec.ofNat 64 (4 * 42) - 0x1000#64))
  have hregs0a : RegsPreserved [.x5] s s0a := SymState.regsPreserved vrPresWctBwcChk s _
  have hmem0a : ∀ a, s0a.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilWctBwcChk s _
  have hbwc2_step : ∃ (kB : Nat) (s0 : MachineState),
      kB ≤ 2 + (if j = 2 then 39660 else 0) ∧
      Steps verifyImage s kB kB s0 ∧
      s0.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 48) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s s0 ∧
      MemEqOutside buildWctCntMem s s0 ∧
      WctCntTableValid (wctWc j) (wctLc j) (wctVc j) s0 := by
    by_cases hj2 : j = 2
    · subst hj2
      have hpc0a : s0a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 44) := by
        simp only [s0a, SymState.toState_pc, vrSymWctBwcChk.res, E.eval, CmpOp.eval, hs22,
          show (BitVec.ofNat 64 2 != 2#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 42)) 8#64
      have hstArgs : Steps verifyImage s0a 3 3 _ :=
        symRun_reloc vrSymWctBwcArgs vrIndepWctBwcArgs hsubBwcArgs s0a hpc0a trivial
      set s0b := vrSymWctBwcArgs.res.st.toState s0a
        (vrSymWctBwcArgs.res.pc.eval s0a + (0x1000#64 + BitVec.ofNat 64 (4 * 44) - 0x1000#64))
      have hregs0b : RegsPreserved [.x10, .x11, .x12] s0a s0b := SymState.regsPreserved vrPresWctBwcArgs s0a _
      have hmem0b : ∀ a, s0b.getMem a = s0a.getMem a := SymState.memEq_of_nil vrMemNilWctBwcArgs s0a _
      have hpc0b : s0b.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 47) := by
        simp only [s0b, SymState.toState_pc, vrSymWctBwcArgs.res, E.eval]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 44)) 0xc#64
      have hfJal : fetch verifyImage s0b = some (.base (.JAL .x1 0x5ec#21)) := by
        rw [top_fetch_eq 47 _ hjal_bwc2 s0b hpc0b, decode_jal_bwc2]
      have hstJal := Steps.of_jal_ra hfJal
      set s0c := (s0b.setReg .x1 (s0b.pc + 4#64)).setPC (s0b.pc + signExtend21 0x5ec#21)
      have hpc0c : s0c.pc = VR_PC_build_wct_cnt := by
        change s0b.pc + signExtend21 0x5ec#21 = _; rw [hpc0b]; decide
      have hs0c_ra : s0c.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 48) := by
        dsimp only [s0c]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc0b]; decide
      obtain ⟨kBwc, s0, hkBwc, hstBwc, hpc0', hcnt0, hregsBwc, hmemBwc⟩ :=
        buildWctCnt_spec codeAt_buildWctCnt_verify WCT_WC_B WCT_LC_B WCT_VC_B
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (fun m hm sum hs => dpBounded_wctB_lt hm hs) s0c hpc0c
          (by dsimp only [s0c]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
              simp [s0b, vrSymWctBwcArgs.res, RegFile.get, E.eval, WCT_LC_B])
          (by dsimp only [s0c]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
              simp [s0b, vrSymWctBwcArgs.res, RegFile.get, E.eval, WCT_VC_B])
          (by dsimp only [s0c]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
              simp [s0b, vrSymWctBwcArgs.res, RegFile.get, E.eval, WCT_WC_B])
      have hpc0 : s0.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 48) := by rw [hpc0', hs0c_ra]; decide
      have hregs0 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30, .x31] s s0 := by
        refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregsBwc (by decide))
        refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
        refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s0b _)
        refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs0b (by decide))
        exact regsPreserved_mono hregs0a (by decide)
      have hmem0 : MemEqOutside buildWctCntMem s s0 := fun a ha => by
        rw [hmemBwc a ha]
        dsimp only [s0c]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem0b a, hmem0a a]
      refine ⟨2 + 3 + 1 + kBwc, s0, ?_, Steps.of_eq (((hstBwcChk.trans hstArgs).trans hstJal).trans hstBwc) (by omega) (by omega),
        hpc0, hregs0, hmem0, ?_⟩
      · dsimp only [WCT_WC_B, WCT_LC_B, WCT_VC_B] at hkBwc; simp only [↓reduceIte]; omega
      · simpa [wctWc, wctLc, wctVc] using hcnt0
    · have hne2 : (BitVec.ofNat 64 j != 2#64) = true := by
        have h : j = 0 ∨ j = 1 ∨ j = 3 ∨ j = 4 := by omega
        rcases h with rfl | rfl | rfl | rfl <;> decide
      have hpc0a : s0a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 48) := by
        simp only [s0a, SymState.toState_pc, vrSymWctBwcChk.res, E.eval, CmpOp.eval, hs22, hne2, ↓reduceIte]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 42)) 0x18#64
      refine ⟨2, s0a, by simp [hj2], hstBwcChk, hpc0a, regsPreserved_mono hregs0a (by decide),
        fun a _ => hmem0a a, ?_⟩
      intro m hm sum hs; unfold MachineState.getHalfword; rw [hmem0a]; exact hcnt hj2 m hm sum hs
  obtain ⟨kB, s0, hkB, hstB, hpc0, hregs0, hmem0, hcnt0⟩ := hbwc2_step
  have hs0_22 : s0.getReg .x22 = BitVec.ofNat 64 j := by rw [hregs0 .x22 (by decide), hs22]
  have hs0_23 : s0.getReg .x23 = BitVec.ofNat 64 (wctChainHiBase j) := by rw [hregs0 .x23 (by decide), hs23]
  have hs0_26 : s0.getReg .x26 = BitVec.ofNat 64 pos := by rw [hregs0 .x26 (by decide), hs26]
  have hdig0 : DigValid mAns s0 :=
    hdig.of_memEqOutside hmem0 (fun rng hrng => by simp [buildWctCntMem] at hrng; subst hrng; omega)
  have hinp0 : InputsIntact s₀ s0 :=
    hinp.of_memEqOutside hmem0 (fun rng hrng => by simp [buildWctCntMem] at hrng; subst hrng; decide)
  -- Step 2: [48..55] vrBlkWctCoord0
  have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
  have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have haddr_c0 : (((BitVec.ofNat 64 j >>> 1) <<< 3)) + 0x1248#64 =
      ADDR_DIG + BitVec.ofNat 64 (8 * (1 + j / 2)) := by
    rw [bv_ofNat_shr_small (by omega), bv_ofNat_shl, show (0x1248#64 : Word) = BitVec.ofNat 64 0x1248 by rfl,
        show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add, bv_ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hoblC0 : vrSymWctCoord0.res.obligs s0 := by
    simp only [Result.obligs, Oblig.all, vrSymWctCoord0.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs0_22, hsh1, hsh3, haddr_c0, show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add]
    unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega
  have hstC0 : Steps verifyImage s0 8 8 _ := symRun_reloc vrSymWctCoord0 vrIndepWctCoord0 hsubC0 s0 hpc0 hoblC0
  set s1 := vrSymWctCoord0.res.st.toState s0
    (vrSymWctCoord0.res.pc.eval s0 + (0x1000#64 + BitVec.ofNat 64 (4 * 48) - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7] s0 s1 := SymState.regsPreserved vrPresWctCoord0 s0 _
  have hmem1 : ∀ a, s1.getMem a = s0.getMem a := SymState.memEq_of_nil vrMemNilWctCoord0 s0 _
  have hs1_t2 : s1.getReg .x7 = mAns.extractLsb' (64 * (1 + j / 2)) 64 := by
    simp only [s1, SymState.toState_getReg, vrSymWctCoord0.res, RegFile.get, E.eval, BinOp.eval,
      hs0_22, hsh1, hsh3, haddr_c0]
    exact hdig0 (1 + j / 2) (by omega)
  have hj_and1 : (BitVec.ofNat 64 j &&& 1#64) = BitVec.ofNat 64 (j % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega), show (1#64 : Word).toNat = 1 by rfl,
        Nat.and_one_is_mod, bv_ofNat_toNat_small (by omega)]
  -- Step 3: [56] optional srli t2, t2, 32
  have hsh_step : ∃ (kSh : Nat) (s2 : MachineState),
      kSh ≤ 1 ∧ Steps verifyImage s1 kSh kSh s2 ∧
      s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 57) ∧
      s2.getReg .x7 = (if j % 2 = 0 then mAns.extractLsb' (64 * (1 + j / 2)) 64
                       else mAns.extractLsb' (64 * (1 + j / 2)) 64 >>> 32) ∧
      RegsPreserved [.x7] s1 s2 ∧ (∀ a, s2.getMem a = s1.getMem a) := by
    by_cases hmod : j % 2 = 0
    · have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 57) := by
        simp only [s1, SymState.toState_pc, vrSymWctCoord0.res, E.eval, CmpOp.eval, BinOp.eval,
          hs0_22, hj_and1, hmod, beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 48)) 0x24#64
      exact ⟨0, s1, by omega, Steps.refl s1, hpc1, by simp [hmod, hs1_t2], RegsPreserved.refl _ _, fun _ => rfl⟩
    · have hmod1 : j % 2 = 1 := by omega
      have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 56) := by
        simp only [s1, SymState.toState_pc, vrSymWctCoord0.res, E.eval, CmpOp.eval, BinOp.eval,
          hs0_22, hj_and1, hmod1, show (BitVec.ofNat 64 1 == 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 48)) 0x20#64
      have hstSh : Steps verifyImage s1 1 1 _ := symRun_reloc vrSymWctCoordSh vrIndepWctCoordSh hsubSh s1 hpc1 trivial
      set s2 := vrSymWctCoordSh.res.st.toState s1
        (vrSymWctCoordSh.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 56) - 0x1000#64))
      refine ⟨1, s2, le_rfl, hstSh, ?_, ?_, SymState.regsPreserved vrPresWctCoordSh s1 _,
        SymState.memEq_of_nil vrMemNilWctCoordSh s1 _⟩
      · simp only [s2, SymState.toState_pc, vrSymWctCoordSh.res, E.eval]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 56)) 4#64
      · simp only [s2, SymState.toState_getReg, vrSymWctCoordSh.res, RegFile.get, E.eval, BinOp.eval,
          hs1_t2, hmod, ↓reduceIte]
        rfl
  obtain ⟨kSh, s2, hkSh, hstSh, hpc2, hs2_t2, hregs2, hmem2⟩ := hsh_step
  have hs2_22 : s2.getReg .x22 = BitVec.ofNat 64 j := by rw [hregs2 .x22 (by decide), hregs1 .x22 (by decide), hs0_22]
  -- Step 4: [57..60] vrBlkWctCoord1 + [61..73] Shape A / Shape B mask & args
  have hstC1 : Steps verifyImage s2 4 4 _ := symRun_reloc vrSymWctCoord1 vrIndepWctCoord1 hsubC1 s2 hpc2 trivial
  set s3a := vrSymWctCoord1.res.st.toState s2
    (vrSymWctCoord1.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 57) - 0x1000#64))
  have hregs3a : RegsPreserved [.x5, .x10, .x20] s2 s3a := SymState.regsPreserved vrPresWctCoord1 s2 _
  have hmem3a : ∀ a, s3a.getMem a = s2.getMem a := SymState.memEq_of_nil vrMemNilWctCoord1 s2 _
  have hce := wct_coord_extract mAns ⟨j, hj5⟩
  dsimp only at hce
  have hs3a_s4 : s3a.getReg .x20 = BitVec.ofNat 64 (coords ⟨j, hj5⟩).1.val := by
    simp only [s3a, SymState.toState_getReg, vrSymWctCoord1.res, RegFile.get, E.eval, BinOp.eval, hs2_t2]
    rw [show (0x1ff#64 : Word) = 0x1FF#64 by rfl, hce.1, (hcoords ⟨j, hj5⟩).1]
  have hs3a_a0 : s3a.getReg .x10 = (if j % 2 = 0 then mAns.extractLsb' (64 * (1 + j / 2)) 64
      else mAns.extractLsb' (64 * (1 + j / 2)) 64 >>> 32) >>> 9 := by
    simp only [s3a, SymState.toState_getReg, vrSymWctCoord1.res, RegFile.get, E.eval, BinOp.eval, hs2_t2]
    rfl
  have hslt_j2 : BitVec.slt (BitVec.ofNat 64 j) 2#64 = decide (j < 2) := bv_ofNat_slt_small (by omega) (by decide)
  have hshape_step : ∃ (kS : Nat) (s3 : MachineState),
      kS ≤ 7 ∧ Steps verifyImage s3a kS kS s3 ∧
      s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 74) ∧
      s3.getReg .x10 = BitVec.ofNat 64 (coords ⟨j, hj5⟩).2.val ∧
      s3.getReg .x11 = BitVec.ofNat 64 (wctLc j - 1) ∧
      s3.getReg .x12 = BitVec.ofNat 64 (wctVc j) ∧
      s3.getReg .x25 = BitVec.ofNat 64 (wctHiCap j) ∧
      RegsPreserved [.x10, .x11, .x12, .x25, .x28] s3a s3 ∧
      (∀ a, s3.getMem a = s3a.getMem a) := by
    by_cases hj2 : j < 2
    · have hpc3a : s3a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 61) := by
        simp only [s3a, SymState.toState_pc, vrSymWctCoord1.res, E.eval, CmpOp.eval, hs2_22, hslt_j2,
          hj2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 57)) 0x10#64
      have hstA : Steps verifyImage s3a 7 7 _ := symRun_reloc vrSymWctShapeA vrIndepWctShapeA hsubShA s3a hpc3a trivial
      set s3 := vrSymWctShapeA.res.st.toState s3a
        (vrSymWctShapeA.res.pc.eval s3a + (0x1000#64 + BitVec.ofNat 64 (4 * 61) - 0x1000#64))
      refine ⟨7, s3, le_rfl, hstA, ?_, ?_, ?_, ?_, ?_,
        SymState.regsPreserved vrPresWctShapeA s3a _, SymState.memEq_of_nil vrMemNilWctShapeA s3a _⟩
      · simp only [s3, SymState.toState_pc, vrSymWctShapeA.res, E.eval]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 61)) 0x34#64
      · simp only [s3, SymState.toState_getReg, vrSymWctShapeA.res, RegFile.get, E.eval, BinOp.eval, hs3a_a0]
        have h2 := hce.2; simp only [hj2, ↓reduceIte] at h2
        rw [show (16383#64 : Word) = 0x3FFF#64 by rfl, h2, (hcoords ⟨j, hj5⟩).2]
      · simp [s3, vrSymWctShapeA.res, RegFile.get, E.eval, wctLc, WCT_LC_A, hj2]
      · simp [s3, vrSymWctShapeA.res, RegFile.get, E.eval, wctVc, WCT_VC_A, hj2]
      · simp [s3, vrSymWctShapeA.res, RegFile.get, E.eval, wctHiCap, WCT_HI_CAP_A, hj2]
    · have hpc3a : s3a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 68) := by
        simp only [s3a, SymState.toState_pc, vrSymWctCoord1.res, E.eval, CmpOp.eval, hs2_22, hslt_j2,
          hj2, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 57)) 0x2c#64
      have hstB : Steps verifyImage s3a 6 6 _ := symRun_reloc vrSymWctShapeB vrIndepWctShapeB hsubShB s3a hpc3a trivial
      set s3 := vrSymWctShapeB.res.st.toState s3a
        (vrSymWctShapeB.res.pc.eval s3a + (0x1000#64 + BitVec.ofNat 64 (4 * 68) - 0x1000#64))
      refine ⟨6, s3, by omega, hstB, ?_, ?_, ?_, ?_, ?_,
        SymState.regsPreserved vrPresWctShapeB s3a _, SymState.memEq_of_nil vrMemNilWctShapeB s3a _⟩
      · simp only [s3, SymState.toState_pc, vrSymWctShapeB.res, E.eval]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 68)) 0x18#64
      · simp only [s3, SymState.toState_getReg, vrSymWctShapeB.res, RegFile.get, E.eval, BinOp.eval, hs3a_a0]
        have h2 := hce.2; simp only [hj2, ↓reduceIte] at h2
        rw [show (131071#64 : Word) = 0x1FFFF#64 by rfl, h2, (hcoords ⟨j, hj5⟩).2]
      · simp [s3, vrSymWctShapeB.res, RegFile.get, E.eval, wctLc, WCT_LC_B, hj2]
      · simp [s3, vrSymWctShapeB.res, RegFile.get, E.eval, wctVc, WCT_VC_B, hj2]
      · simp [s3, vrSymWctShapeB.res, RegFile.get, E.eval, wctHiCap, WCT_HI_CAP_B, hj2]
  obtain ⟨kS, s3, hkS, hstS, hpc3, hs3_a0, hs3_a1, hs3_a2, hs3_s9, hregs3, hmem3⟩ := hshape_step
  have hmem0_3 : ∀ a, s3.getMem a = s0.getMem a := fun a => by rw [hmem3 a, hmem3a a, hmem2 a, hmem1 a]
  -- Step 5: [74] jal ra, wct_unrank
  have hfJalWu : fetch verifyImage s3 = some (.base (.JAL .x1 0x608#21)) := by
    rw [top_fetch_eq 74 _ hjal_wu s3 hpc3, decode_jal_wu]
  have hstJalWu := Steps.of_jal_ra hfJalWu
  set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x608#21)
  have hpc4 : s4.pc = VR_PC_wct_unrank := by
    change s3.pc + signExtend21 0x608#21 = _; rw [hpc3]; decide
  have hs4_ra : s4.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 75) := by
    dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc3]; decide
  have hcnt4 : WctCntTableValid (wctWc j) (wctLc j) (wctVc j) s4 := fun m hm sum hs => by
    unfold MachineState.getHalfword; dsimp only [s4]
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem0_3]; exact hcnt0 m hm sum hs
  obtain ⟨kWu, s5, hkWu, hstWu, hpc5', hs5_a0, hdig5, hregs5, hmem5⟩ :=
    wctUnrank_spec codeAt_wctUnrank_verify j (coords ⟨j, hj5⟩).2 s4 hpc4
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_a0])
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_a1])
      (by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_a2])
      hcnt4
  have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 75) := by rw [hpc5', hs4_ra]; decide
  -- Step 6: [75..78] vrBlkWctChzPre + jal ra, check_hi_zero + vrBlkWctChzChk
  have hstChzPre : Steps verifyImage s5 2 2 _ :=
    symRun_reloc vrSymWctChzPre vrIndepWctChzPre hsubChzPre s5 hpc5 trivial
  set s6 := vrSymWctChzPre.res.st.toState s5
    (vrSymWctChzPre.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 75) - 0x1000#64))
  have hregs6 : RegsPreserved [.x10, .x11] s5 s6 := SymState.regsPreserved vrPresWctChzPre s5 _
  have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil vrMemNilWctChzPre s5 _
  have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 77) := by
    simp only [s6, SymState.toState_pc, vrSymWctChzPre.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 75)) 8#64
  have hregs_s0_s5 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x13, .x11, .x12, .x20, .x25, .x28, .x29, .x30, .x31] s0 s5 := by
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs5 (by decide))
    refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
    refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s3 _)
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs3 (by decide))
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs3a (by decide))
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs2 (by decide))
    exact regsPreserved_mono hregs1 (by decide)
  have hs5_23 : s5.getReg .x23 = BitVec.ofNat 64 (wctChainHiBase j) := by rw [hregs_s0_s5 .x23 (by decide), hs0_23]
  have hs5_25 : s5.getReg .x25 = BitVec.ofNat 64 (wctHiCap j) := by
    rw [hregs5 .x25 (by decide)]
    dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_s9]
  have hfJalChz : fetch verifyImage s6 = some (.base (.JAL .x1 0x7dc#21)) := by
    rw [top_fetch_eq 77 _ hjal_chz s6 hpc6, decode_jal_chz1]
  have hstJalChz := Steps.of_jal_ra hfJalChz
  set s7 := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 0x7dc#21)
  have hpc7 : s7.pc = VR_PC_check_hi_zero := by
    change s6.pc + signExtend21 0x7dc#21 = _; rw [hpc6]; decide
  have hs7_ra : s7.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 78) := by
    dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc6]; decide
  have hinp7 : InputsIntact s₀ s7 := by
    intro a ha
    dsimp only [s7]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6 a,
      hmem5 a (by simp [wctUnrankMem]; omega)]
    dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem0_3 a, hinp0 a ha]
  obtain ⟨kChz, s8, hkChz, hstChz, hpc8', hs8_a0, hregs8, hmem8⟩ :=
    checkHiZero_spec codeAt_checkHiZero_verify hiBits (wctChainHiBase j)
      (oddPrefix (wctUnrankFun j (coords ⟨j, hj5⟩).2) (wctLc j)) (wctHiCap j)
      (wctUnrankFun_odd_le' j (coords ⟨j, hj5⟩).2) (wctChainHiBase_bound j hj)
      s7 hpc7
      (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [s6, SymState.toState_getReg, vrSymWctChzPre.res, RegFile.get, E.eval, BinOp.eval,
            hs5_23, hs5_a0, bv_ofNat_add])
      (by dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
          simp only [s6, SymState.toState_getReg, vrSymWctChzPre.res, RegFile.get, E.eval, BinOp.eval,
            hs5_23, hs5_25, bv_ofNat_add])
      (fun b hb => hinp7.sigHiBitAt hb (hhi₀ b hb))
  have hkChz_le : kChz ≤ 51 := by
    have hcap : wctHiCap j ≤ 4 := by unfold WCT_K at hj; interval_cases j <;> decide
    omega
  have hpc8 : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 78) := by rw [hpc8', hs7_ra]; decide
  have hstChzChk : Steps verifyImage s8 1 1 _ :=
    symRun_reloc vrSymWctChzChk vrIndepWctChzChk hsubChzChk s8 hpc8 trivial
  set s9 := vrSymWctChzChk.res.st.toState s8
    (vrSymWctChzChk.res.pc.eval s8 + (0x1000#64 + BitVec.ofNat 64 (4 * 78) - 0x1000#64))
  have hregs9 : RegsPreserved [] s8 s9 := SymState.regsPreserved vrPresWctChzChk s8 _
  have hmem9 : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil vrMemNilWctChzChk s8 _
  have hmem_s_s9 : MemEqOutside [(0x1300, 0x1308), (0x1400, 0x1680)] s s9 := fun a ha => by
    have h13 : a.toNat < 0x1300 ∨ 0x1308 ≤ a.toNat := ha (0x1300, 0x1308) (by simp)
    have h14 : a.toNat < 0x1400 ∨ 0x1680 ≤ a.toNat := ha (0x1400, 0x1680) (by simp)
    rw [hmem9 a, hmem8 a]
    dsimp only [s7]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6 a,
      hmem5 a (by simp [wctUnrankMem]; exact h13)]
    dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem0_3 a,
      hmem0 a (by simp [buildWctCntMem]; exact h14)]
  have hregs_s_s9 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x18, .x19, .x20, .x25, .x28, .x29, .x30, .x31] s s9 := by
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs9 (by decide))
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs8 (by decide))
    refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
    refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s6 _)
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs6 (by decide))
    refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs_s0_s5 (by decide))
    exact regsPreserved_mono hregs0 (by decide)
  have hst_s_s9 : Steps verifyImage s (kB + 8 + kSh + 4 + kS + 1 + kWu + 2 + 1 + kChz + 1)
      (kB + 8 + kSh + 4 + kS + 1 + kWu + 2 + 1 + kChz + 1) s9 :=
    Steps.of_eq ((((((((((hstB.trans hstC0).trans hstSh).trans hstC1).trans hstS).trans hstJalWu).trans hstWu).trans hstChzPre).trans hstJalChz).trans hstChz).trans hstChzChk)
      (by omega) (by omega)
  cases hchz : checkHiZero hiBits (wctChainHiBase j) (oddPrefix (wctUnrankFun j (coords ⟨j, hj5⟩).2) (wctLc j)) (wctHiCap j) with
  | false =>
    rw [hchz] at hs8_a0
    have hpc9 : s9.pc = VR_PC_ver_fail := by
      simp only [s9, SymState.toState_pc, vrSymWctChzChk.res, E.eval, CmpOp.eval, hs8_a0,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, VR_PC_ver_fail]
      decide
    refine ⟨kB + 8 + kSh + 4 + kS + 1 + kWu + 2 + 1 + kChz + 1, s9,
      by split_ifs at hkB ⊢ <;> omega, hst_s_s9, hregs_s_s9, hmem_s_s9, ?_⟩
    simpa [hchz] using hpc9
  | true =>
    rw [hchz] at hs8_a0
    have hpc9 : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 79) := by
      simp only [s9, SymState.toState_pc, vrSymWctChzChk.res, E.eval, CmpOp.eval, hs8_a0,
        ↓reduceIte, show (1#64 == 0#64) = false by decide, Bool.false_eq_true]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 78)) 4#64
    -- Step 7: [79..83] vrBlkWctCallP + [84] jal ra, ver_tree
    have hstCP : Steps verifyImage s9 5 5 _ :=
      symRun_reloc vrSymWctCallP vrIndepWctCallP hsubCP s9 hpc9 trivial
    set s10 := vrSymWctCallP.res.st.toState s9
      (vrSymWctCallP.res.pc.eval s9 + (0x1000#64 + BitVec.ofNat 64 (4 * 79) - 0x1000#64))
    have hregs10 : RegsPreserved [.x8, .x9, .x10, .x18, .x19] s9 s10 := SymState.regsPreserved vrPresWctCallP s9 _
    have hmem10 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil vrMemNilWctCallP s9 _
    have hpc10 : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 84) := by
      simp only [s10, SymState.toState_pc, vrSymWctCallP.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 79)) 0x14#64
    have hfJalVt : fetch verifyImage s10 = some (.base (.JAL .x1 0x23c#21)) := by
      rw [top_fetch_eq 84 _ hjal_vt s10 hpc10, decode_jal_vt1]
    have hstJalVt := Steps.of_jal_ra hfJalVt
    set s11 := (s10.setReg .x1 (s10.pc + 4#64)).setPC (s10.pc + signExtend21 0x23c#21)
    have hpc11 : s11.pc = VR_PC_ver_tree := by
      change s10.pc + signExtend21 0x23c#21 = _; rw [hpc10]; decide
    have hs11_ra : s11.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 85) := by
      dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc10]; decide
    have hregs_s9_s11 : RegsPreserved [.x1, .x8, .x9, .x10, .x18, .x19] s9 s11 := by
      refine RegsPreserved.trans_same (regsPreserved_mono hregs10 (by decide)) ?_
      exact RegsPreserved.trans_same (setReg_regsPreserved (by decide) s10 _) (setPC_regsPreserved _ _ _)
    have hregs_s_s11 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x18, .x19, .x20, .x25, .x28, .x29, .x30, .x31] s s11 :=
      RegsPreserved.trans_same hregs_s_s9 (regsPreserved_mono hregs_s9_s11 (by decide))
    have hmem_s9_s11 : ∀ a, s11.getMem a = s9.getMem a := fun a => by
      dsimp only [s11]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem10 a]
    have hmem_s_s11 : MemEqOutside [(0x1300, 0x1308), (0x1400, 0x1680)] s s11 := fun a ha =>
      (hmem_s9_s11 a).trans (hmem_s_s9 a ha)
    have hmem_s5_s11 : ∀ a, s11.getMem a = s5.getMem a := fun a => by
      rw [hmem_s9_s11 a, hmem9 a, hmem8 a]
      dsimp only [s7]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6 a]
    have hs9_22 : s9.getReg .x22 = BitVec.ofNat 64 j := by rw [hregs_s_s9 .x22 (by decide), hs22]
    have hs9_23 : s9.getReg .x23 = BitVec.ofNat 64 (wctChainHiBase j) := by rw [hregs_s_s9 .x23 (by decide), hs23]
    have hs9_26 : s9.getReg .x26 = BitVec.ofNat 64 pos := by rw [hregs_s_s9 .x26 (by decide), hs26]
    have hs9_20 : s9.getReg .x20 = BitVec.ofNat 64 (coords ⟨j, hj5⟩).1.val := by
      rw [hregs9 .x20 (by simp), hregs8 .x20 (by decide)]
      dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregs6 .x20 (by decide), hregs5 .x20 (by decide)]
      dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregs3 .x20 (by decide), hs3a_s4]
    have hs9_25 : s9.getReg .x25 = BitVec.ofNat 64 (wctHiCap j) := by
      rw [hregs9 .x25 (by simp), hregs8 .x25 (by decide)]
      dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregs6 .x25 (by decide), hs5_25]
    refine ⟨kB + 8 + kSh + 4 + kS + 1 + kWu + 2 + 1 + kChz + 1 + 5 + 1, s11,
      by split_ifs at hkB ⊢ <;> omega, Steps.of_eq ((hst_s_s9.trans hstCP).trans hstJalVt) (by omega) (by omega),
      hregs_s_s11, hmem_s_s11, ?_⟩
    simp only [hchz, ↓reduceIte]
    refine ⟨hpc11, hs11_ra, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp [s10, vrSymWctCallP.res, RegFile.get, E.eval]
    · dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp [s10, vrSymWctCallP.res, RegFile.get, E.eval, hs9_22]
    · dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp [s10, vrSymWctCallP.res, RegFile.get, E.eval, hs9_23]
    · dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp [s10, vrSymWctCallP.res, RegFile.get, E.eval, hs9_26]
    · dsimp only [s11]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp [s10, vrSymWctCallP.res, RegFile.get, E.eval, WCT_HC]
    · rw [hregs_s9_s11 .x20 (by decide), hs9_20]
    · rw [hregs_s9_s11 .x25 (by decide), hs9_25]
    · have hcnt5 : WctCntTableValid (wctWc j) (wctLc j) (wctVc j) s5 :=
        wctCntValid_of_memEqOutside (by unfold WCT_K at hj; interval_cases j <;> decide)
          (by unfold WCT_K at hj; interval_cases j <;> decide) hcnt4 hmem5
          (fun rng hrng => by simp [wctUnrankMem] at hrng; subst hrng; decide)
          (fun rng hrng => by simp [wctUnrankMem] at hrng; subst hrng; omega)
      intro m hm sum hs; unfold MachineState.getHalfword; rw [hmem_s5_s11]; exact hcnt5 m hm sum hs
    · intro ci hci
      have hgb : s11.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s5.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
        unfold MachineState.getByte; rw [hmem_s5_s11]
      rw [hgb, hdig5 ci hci]

private theorem verifyWctLoop_succ (pos : Nat) (coords : (j : Fin 5) → Fin 512 × Fin (wctM j.val))
    (nodeLo : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (rem' j : Nat) (hj : WCT_K - (rem' + 1) = j) (hjlt : j < 5) (roots : List Node) :
    verifyWctLoop pos coords nodeLo hiBits (rem' + 1) roots =
      (let (child, rank) := coords ⟨j, hjlt⟩
       let vf := wctUnrankFun j rank
       let lc := wctLc j
       if checkHiZero hiBits (wctChainHiBase j) (oddPrefix vf lc) (wctHiCap j) then
         let base := wctSigBase j
         let chains := unpackChains nodeLo hiBits base (wctChainHiBase j) lc vf
         let auth := unpackAuth nodeLo hiBits (base + lc) (wctAuthHiBase j) WCT_HC
         do
           let rawRootJ ← verifyTreeM true j pos child.val WCT_HC vf chains auth
           verifyWctLoop pos coords nodeLo hiBits rem' (ansNode rawRootJ :: roots)
       else pure none) := by
  subst hj; rfl

set_option maxHeartbeats 400000 in
private theorem verWct_loop (s₀ : MachineState) (p : ParsedSig) (mAns : BitVec 256)
    (coords : (j : Fin 5) → Fin 512 × Fin (wctM j.val))
    (hcoords : ∀ j : Fin 5, (coords j).1 = (extractRawCoord mAns j).1 ∧ (coords j).2.val = (extractRawCoord mAns j).2.val)
    (pos : Nat)
    (_hpos : pos < 2 ^ 43)
    (hnodeLo₀ : ∀ k : Fin TOTAL_NODES, SigNodeLoAt s₀ k.val (p.nodeLo k))
    (hhi₀ : ∀ b < HI_BITS, SigHiBitAt s₀ b (p.hiBits.getLsbD b)) :
    ∀ (rem j : Nat) (roots : List Node) (s : MachineState),
      1 ≤ rem → j + rem = WCT_K → roots.length = j →
      s.pc = VR_PC_ver_wct_loop →
      s.getReg .x2 = SP_INIT →
      s.getReg .x21 = BitVec.ofNat 64 (wctSigBase j) →
      s.getReg .x22 = BitVec.ofNat 64 j →
      s.getReg .x23 = BitVec.ofNat 64 (wctChainHiBase j) →
      s.getReg .x26 = BitVec.ofNat 64 pos →
      s.getReg .x27 = BitVec.ofNat 64 (hiMaskOf roots.reverse) →
      InputsIntact s₀ s →
      DigValid mAns s →
      (j ≠ 2 → WctCntTableValid (wctWc j) (wctLc j) (wctVc j) s) →
      (∀ k (hk : k < roots.reverse.length),
        s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 roots.reverse[k] ∧
        s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 roots.reverse[k]) →
      SimRun verifyImage s (verifyWctLoop pos coords p.nodeLo p.hiBits rem roots)
        (2400 * rem + (if j ≤ 2 then 39660 else 0))
        (fun t res cost =>
          InputsIntact s₀ t ∧
          cost.steps ≤ 2400 * rem + (if j ≤ 2 then 39660 else 0) ∧
          cost.cycles ≤ 9500 * rem + (if j ≤ 2 then 39660 else 0) ∧
          match res with
          | none => t.pc = VR_PC_ver_fail
          | some treeRoots =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 97) ∧
              t.getReg .x2 = SP_INIT ∧
              t.getReg .x21 = BitVec.ofNat 64 68 ∧
              t.getReg .x23 = BitVec.ofNat 64 58 ∧
              t.getReg .x26 = BitVec.ofNat 64 pos ∧
              t.getReg .x27 = BitVec.ofNat 64 (hiMaskOf treeRoots) ∧
              treeRoots.length = WCT_K ∧
              (∀ k (hk : k < treeRoots.length),
                t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 treeRoots[k] ∧
                t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 treeRoots[k])) := by
  have hsubPost : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 85)) vrBlkWctPost :=
    CodeAt.sub codeAt_verifyTop 85 12 (by rw [verifyTopCode_len]; decide)
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro j roots s _ hjrem hlen hpc hsp hs21 hs22 hs23 hs26 hs27 hinp hdig hcnt hfroot
    have hjlt : j < WCT_K := by unfold WCT_K at *; omega
    have hj5 : j < 5 := hjlt
    have hj_eq : WCT_K - (rem' + 1) = j := by omega
    have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
    obtain ⟨kPre, s11, hkPre, hPreSteps, hregs_s_s11, hmem_s_s11, hprePost⟩ :=
      verWct_step_pre s₀ mAns coords hcoords p.hiBits hhi₀ pos j hjlt s hpc hs22 hs23 hs26 hinp hdig hcnt
    rcases hcoord : coords ⟨j, hjlt⟩ with ⟨child, rank⟩
    dsimp only at hprePost
    rw [hcoord] at hprePost
    have hinp11 : InputsIntact s₀ s11 :=
      hinp.of_memEqOutside hmem_s_s11 (fun rng hrng => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl <;> decide)
    rw [verifyWctLoop_succ pos coords p.nodeLo p.hiBits rem' j hj_eq hj5 roots]
    simp only [hcoord]
    set vf := wctUnrankFun j rank
    cases hchz : checkHiZero p.hiBits (wctChainHiBase j) (oddPrefix vf (wctLc j)) (wctHiCap j) with
    | false =>
      simp only [hchz, Bool.false_eq_true, ↓reduceIte] at hprePost ⊢
      have hkPre_le : kPre ≤ 2400 * (rem' + 1) + (if j ≤ 2 then 39660 else 0) := by
        split_ifs at hkPre ⊢ <;> omega
      refine (SimRun.of_steps_val (none : Option (List Node)) hPreSteps).conseq
        (m₂ := 2400 * (rem' + 1) + (if j ≤ 2 then 39660 else 0)) hkPre_le ?_
      rintro u res c ⟨rfl, rfl, rfl⟩ _
      exact ⟨hinp11, hkPre_le, le_trans hkPre_le (by split_ifs <;> omega), hprePost⟩
    | true =>
      simp only [hchz, ↓reduceIte] at hprePost ⊢
      obtain ⟨hpc11, hs11_ra, hs11_x8, hs11_x9, hs11_x10, hs11_x18, hs11_x19, hs11_x20, hs11_x25, hcnt11, hdig11⟩ := hprePost
      have hdig11' : DigValid mAns s11 :=
        hdig.of_memEqOutside hmem_s_s11 (fun rng hrng => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> omega)
      have hchBound : wctChainHiBase j + oddPrefix vf (treeL true j) ≤ HI_BITS := by
        have hodd := wctUnrankFun_odd_le' j rank
        have hcb := wctChainHiBase_bound j hjlt
        change wctChainHiBase j + oddPrefix vf (wctLc j) ≤ HI_BITS; dsimp only [vf]; omega
      have hvt := verTree_spec true j pos WCT_HC child.val (wctSigBase j) (wctChainHiBase j) vf p.nodeLo p.hiBits
        hjlt (by decide) (by decide) (lt_trans child.isLt (by decide))
        (by simpa [treeL] using wctSigBase_bound j hjlt) hchBound
        (fun ci hci => by
          simp only [treeL, treeMaxStep, ↓reduceIte] at hci ⊢
          have hlt := wctUnrankFun_lt j rank hci
          dsimp only [vf]; unfold wctWc WCT_WC_A WCT_WC_B at hlt ⊢; split_ifs at hlt ⊢ <;> omega)
        s11 hpc11 hs11_x8 hs11_x9 hs11_x18 hs11_x19 hs11_x20
        (by rw [hregs_s_s11 .x21 (by decide), hs21]) hs11_x10
        (by rw [hregs_s_s11 .x2 (by decide), hsp]; exact sp_init_al)
        (by rw [hregs_s_s11 .x2 (by decide), hsp]; exact sp_init_lo)
        (by rw [hregs_s_s11 .x2 (by decide), hsp]; exact sp_init_hi)
        (fun ci hci => by simp only [treeL, ↓reduceIte] at hci; exact hdig11 ci hci)
        (fun k => hinp11.sigNodeLoAt k.isLt (hnodeLo₀ k))
        (fun b hb => hinp11.sigHiBitAt hb (hhi₀ b hb))
      have hsumV : (∑ ci ∈ Finset.range (treeL true j), vf ci) = wctVc j := by
        simpa [treeL] using wctUnrankFun_sum j rank
      have hvtSteps_le : verTreeMaxSteps true j WCT_HC (∑ ci ∈ Finset.range (treeL true j), vf ci) ≤ 1840 := by
        rw [hsumV]; exact (by decide : ∀ k < 5, verTreeMaxSteps true k WCT_HC (wctVc k) ≤ 1840) j hjlt
      have hvtCyc_le : verTreeMaxCycles true j WCT_HC (∑ ci ∈ Finset.range (treeL true j), vf ci) ≤ 8810 := by
        rw [hsumV]; exact (by decide : ∀ k < 5, verTreeMaxCycles true k WCT_HC (wctVc k) ≤ 8810) j hjlt
      have hPreVt := SimRun.steps_then hPreSteps hvt
      let postOut (u : MachineState) : MachineState :=
        vrSymWctPost.res.st.toState u (vrSymWctPost.res.pc.eval u + (0x1000#64 + BitVec.ofNat 64 (4 * 85) - 0x1000#64))
      have hVtPost := SimRun.then_steps hPreVt (k := 12) (cyc := 12) (f := postOut)
        (fun u rawRootJ _ ⟨_, ⟨hpcU', _, _, _, _, _, _, _, _, hregU, _, _, _⟩, _, _⟩ _ => by
          have hpcU : u.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 85) := by
            rw [hpcU', hs11_ra]; decide
          have hu22 : u.getReg .x22 = BitVec.ofNat 64 j := by
            rw [hregU .x22 (by decide), hregs_s_s11 .x22 (by decide), hs22]
          have hoblP : vrSymWctPost.res.obligs u := by
            have haddr0 : (BitVec.ofNat 64 j <<< 4) + 0x1700#64 = BitVec.ofNat 64 (0x1700 + 16 * j) := by
              rw [bv_ofNat_shl, show (0x1700#64 : Word) = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add]
              exact congrArg (BitVec.ofNat 64) (by omega)
            have haddr8 : (BitVec.ofNat 64 j <<< 4) + 0x1708#64 = BitVec.ofNat 64 (0x1700 + 16 * j + 8) := by
              rw [bv_ofNat_shl, show (0x1708#64 : Word) = BitVec.ofNat 64 0x1708 by rfl, bv_ofNat_add]
              exact congrArg (BitVec.ofNat 64) (by omega)
            simp only [Result.obligs, Oblig.all, vrSymWctPost.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hu22, hsh4, haddr0, haddr8]
            constructor
            · unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]
              rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega
            · unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]
              rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega
          exact symRun_reloc vrSymWctPost vrIndepWctPost hsubPost u hpcU hoblP)
      let Pnext : MachineState → Option (List Node) → ExecCost → Prop := fun t res cost =>
        InputsIntact s₀ t ∧
        cost.steps ≤ 2400 * rem' + (if j < 2 then 39660 else 0) ∧
        cost.cycles ≤ 9500 * rem' + (if j < 2 then 39660 else 0) ∧
        match res with
        | none => t.pc = VR_PC_ver_fail
        | some treeRoots =>
            t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 97) ∧
            t.getReg .x2 = SP_INIT ∧
            t.getReg .x21 = BitVec.ofNat 64 68 ∧
            t.getReg .x23 = BitVec.ofNat 64 58 ∧
            t.getReg .x26 = BitVec.ofNat 64 pos ∧
            t.getReg .x27 = BitVec.ofNat 64 (hiMaskOf treeRoots) ∧
            treeRoots.length = WCT_K ∧
            (∀ k (hk : k < treeRoots.length),
              t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 treeRoots[k] ∧
              t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 treeRoots[k])
      refine (SimRun.bind hVtPost (m₂ := 2400 * rem' + (if j < 2 then 39660 else 0)) (P₂ := fun _ _ _ => Pnext)
        (fun sPost rawRootJ _ ⟨u, _, ⟨_, ⟨_, hu14, hu15, hu16, hu21, _, _, _, _, hregU, hmemU, _, _⟩, _, _⟩, _, hsPost, _⟩ _ => by
          subst hsPost
          have hpar : (WCT_HC % 2 == 1) = true := rfl
          have hans : ansNodeParity (WCT_HC % 2 == 1) rawRootJ = ansNode rawRootJ := rfl
          rw [hans] at hu14 hu15 hu16
          have hregsPost : RegsPreserved [.x5, .x6, .x22, .x23, .x27] u (postOut u) :=
            SymState.regsPreserved vrPresWctPost u _
          have hu2 : u.getReg .x2 = SP_INIT := by
            rw [hregU .x2 (by decide), hregs_s_s11 .x2 (by decide), hsp]
          have hu22 : u.getReg .x22 = BitVec.ofNat 64 j := by
            rw [hregU .x22 (by decide), hregs_s_s11 .x22 (by decide), hs22]
          have hu23 : u.getReg .x23 = BitVec.ofNat 64 (wctChainHiBase j) := by
            rw [hregU .x23 (by decide), hregs_s_s11 .x23 (by decide), hs23]
          have hu25 : u.getReg .x25 = BitVec.ofNat 64 (wctHiCap j) := by
            rw [hregU .x25 (by decide), hs11_x25]
          have hu26 : u.getReg .x26 = BitVec.ofNat 64 pos := by
            rw [hregU .x26 (by decide), hregs_s_s11 .x26 (by decide), hs26]
          have hu27 : u.getReg .x27 = BitVec.ofNat 64 (hiMaskOf roots.reverse) := by
            rw [hregU .x27 (by decide), hregs_s_s11 .x27 (by decide), hs27]
          have hu21' : u.getReg .x21 = BitVec.ofNat 64 (wctSigBase (j + 1)) := by
            rw [hu21]; simp only [treeL, ↓reduceIte, wctSigBase_step j hjlt]
          have hsp_eq : s11.getReg .x2 = SP_INIT := by rw [hregs_s_s11 .x2 (by decide), hsp]
          rw [hsp_eq] at hmemU
          have haddrF0 : (BitVec.ofNat 64 j <<< 4) + 0x1700#64 =
              ADDR_FROOT + BitVec.ofNat 64 (16 * j) := by
            rw [bv_ofNat_shl, show (0x1700#64 : Word) = ADDR_FROOT by rfl, BitVec.add_comm]
            exact congrArg (ADDR_FROOT + ·) (congrArg (BitVec.ofNat 64) (by omega))
          have haddrF8 : (BitVec.ofNat 64 j <<< 4) + 0x1708#64 =
              ADDR_FROOT + BitVec.ofNat 64 (16 * j + 8) := by
            rw [bv_ofNat_shl, show (0x1708#64 : Word) = BitVec.ofNat 64 0x1708 by rfl,
                show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add]
            exact congrArg (BitVec.ofNat 64) (by omega)
          have hmemPost_ne : ∀ a : Word,
              a ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j) →
              a ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j + 8) →
              (postOut u).getMem a = u.getMem a := by
            intro a hne0 hne8
            simp only [postOut, SymState.toState_getMem, vrSymWctPost.res, memEval, Addr.eval, E.eval,
              BinOp.eval, hu22, hsh4, haddrF0, haddrF8]
            simp [hne0, hne8]
          have hmemU_out : ∀ a : Word, (a.toNat < 0x1000 ∨ (0x1240 ≤ a.toNat ∧ a.toNat < 0x1260) ∨
              (0x1400 ≤ a.toNat ∧ a.toNat < 0x1680) ∨ (0x1700 ≤ a.toNat ∧ a.toNat < 0x1750)) →
              u.getMem a = s11.getMem a := fun a ha => by
            have hspN : SP_INIT.toNat = MEMORY_BYTES := by decide
            apply hmemU a; intro rng hrng
            simp only [verTreeMem, hspN, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl <;> (rcases ha with h | h | h | h <;> omega)
          have hinpPost : InputsIntact s₀ (postOut u) := fun a ha => by
            rw [hmemPost_ne a
              (by intro h; rw [h, show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_small (by omega)] at ha; omega)
              (by intro h; rw [h, show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_small (by omega)] at ha; omega),
              hmemU_out a (Or.inl ha), hinp11 a ha]
          have hroots' : (ansNode rawRootJ :: roots).reverse = roots.reverse ++ [ansNode rawRootJ] := by simp
          have hpost_27 : (postOut u).getReg .x27 = BitVec.ofNat 64 (hiMaskOf (ansNode rawRootJ :: roots).reverse) := by
            have hj_mod64 : (BitVec.ofNat 64 j).toNat % 64 = j := by rw [bv_ofNat_toNat_small (by omega)]; omega
            simp only [postOut, SymState.toState_getReg, vrSymWctPost.res, RegFile.get, E.eval, BinOp.eval,
              hu27, hu16, hu22, hj_mod64]
            rw [hroots', hiMaskOf_append_singleton, List.length_reverse, hlen]
            have hhm_lt : hiMaskOf roots.reverse < 2 ^ j := by
              rw [← hlen, ← List.length_reverse]; exact hiMaskOf_lt_pow roots.reverse
            have hnb : nodeHiBit (ansNode rawRootJ) < 2 := by unfold nodeHiBit; split <;> decide
            have hmul_lt : nodeHiBit (ansNode rawRootJ) * 2 ^ j < 2 ^ 64 := by
              have h2j : 2 ^ j ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by omega)
              calc nodeHiBit (ansNode rawRootJ) * 2 ^ j ≤ 1 * 2 ^ 5 := Nat.mul_le_mul (by omega) h2j
                _ < 2 ^ 64 := by norm_num
            exact bv_or_shift_eq_add hhm_lt (by omega) hmul_lt
          have hpost_23 : (postOut u).getReg .x23 = BitVec.ofNat 64 (wctChainHiBase (j + 1)) := by
            simp only [postOut, SymState.toState_getReg, vrSymWctPost.res, RegFile.get, E.eval, BinOp.eval,
              hu23, hu25, bv_ofNat_add, wctChainHiBase_step j hjlt]
          have hfrootPost : ∀ k (hk : k < (ansNode rawRootJ :: roots).reverse.length),
              (postOut u).getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 (ansNode rawRootJ :: roots).reverse[k] ∧
              (postOut u).getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 (ansNode rawRootJ :: roots).reverse[k] := by
            intro k hk
            have hk' : k < j + 1 := by simp [hlen] at hk; omega
            by_cases hkj : k = j
            · subst hkj
              have hel : (ansNode rawRootJ :: roots).reverse[k] = ansNode rawRootJ := by
                simp only [hroots', List.getElem_append_right (by rw [List.length_reverse, hlen]),
                  List.length_reverse, hlen, Nat.sub_self, List.getElem_cons_zero]
              rw [hel]
              have hne08 : ADDR_FROOT + BitVec.ofNat 64 (16 * k) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8) := by
                intro h; have := congrArg BitVec.toNat h
                rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add,
                    bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this; omega
              constructor
              · simp only [postOut, SymState.toState_getMem, vrSymWctPost.res, memEval, Addr.eval, E.eval,
                  BinOp.eval, hu22, hsh4, haddrF0, haddrF8, hu14, hne08, ↓reduceIte]
              · simp only [postOut, SymState.toState_getMem, vrSymWctPost.res, memEval, Addr.eval, E.eval,
                  BinOp.eval, hu22, hsh4, haddrF8, hu15, ↓reduceIte]
            · have hklt : k < roots.reverse.length := by rw [List.length_reverse, hlen]; omega
              have hel : (ansNode rawRootJ :: roots).reverse[k] = roots.reverse[k] := by
                simp only [hroots', List.getElem_append_left hklt]
              rw [hel]
              have hneA : ∀ d ∈ ([0, 8] : List Nat), ∀ e ∈ ([0, 8] : List Nat),
                  ADDR_FROOT + BitVec.ofNat 64 (16 * k + d) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j + e) := by
                intro d hd e he h
                have := congrArg BitVec.toNat h
                rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add,
                    bv_ofNat_toNat_small (by simp at hd; omega),
                    bv_ofNat_toNat_small (by simp at he; omega)] at this
                simp at hd he; rcases hd with rfl | rfl <;> rcases he with rfl | rfl <;> omega
              have hmemF : ∀ a : Word, (0x1700 ≤ a.toNat ∧ a.toNat < 0x1750) → s11.getMem a = s.getMem a := fun a ha =>
                hmem_s_s11 a (fun rng hrng => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl <;> omega)
              constructor
              · rw [hmemPost_ne _ (by simpa using hneA 0 (by simp) 0 (by simp))
                    (by simpa using hneA 0 (by simp) 8 (by simp)),
                  hmemU_out _ (Or.inr (Or.inr (Or.inr (by
                    rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add,
                        bv_ofNat_toNat_small (by omega)]; omega)))),
                  hmemF _ (by rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_small (by omega)]; omega)]
                exact (hfroot k hklt).1
              · rw [hmemPost_ne _ (by simpa using hneA 8 (by simp) 0 (by simp))
                    (by simpa using hneA 8 (by simp) 8 (by simp)),
                  hmemU_out _ (Or.inr (Or.inr (Or.inr (by
                    rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add,
                        bv_ofNat_toNat_small (by omega)]; omega)))),
                  hmemF _ (by rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_small (by omega)]; omega)]
                exact (hfroot k hklt).2
          have hslt : BitVec.slt (BitVec.ofNat 64 (j + 1)) 5#64 = decide (j + 1 < 5) :=
            bv_ofNat_slt_small (by omega) (by decide)
          cases rem' with
          | zero =>
            have hj4 : j = 4 := by unfold WCT_K at hjrem; omega
            have hpcEnd : (postOut u).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 97) := by
              simp only [postOut, SymState.toState_pc, vrSymWctPost.res, E.eval, CmpOp.eval, BinOp.eval,
                hu22, bv_ofNat_add, hj4]
              decide
            refine (SimRun.of_steps_val (some (ansNode rawRootJ :: roots).reverse) (Steps.refl (postOut u))).conseq
              (m₂ := 2400 * 0 + if j < 2 then 39660 else 0) (by omega) ?_
            rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
            refine ⟨hinpPost, by simp [hj4], by simp [hj4], hpcEnd,
              by rw [hregsPost .x2 (by decide), hu2],
              by rw [hregsPost .x21 (by decide), hu21', hj4]; rfl,
              by rw [hpost_23, hj4]; rfl,
              by rw [hregsPost .x26 (by decide), hu26],
              hpost_27, by simp [hlen, hj4, WCT_K], hfrootPost⟩
          | succ rem'' =>
            have hj_lt4 : j + 1 < 5 := by unfold WCT_K at hjrem; omega
            have hpcLoop : (postOut u).pc = VR_PC_ver_wct_loop := by
              simp only [postOut, SymState.toState_pc, vrSymWctPost.res, E.eval, CmpOp.eval, BinOp.eval,
                hu22, bv_ofNat_add, hslt, hj_lt4, decide_true, ↓reduceIte, VR_PC_ver_wct_loop]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 85)) 0xffffffffffffff54#64
            have hdigPost : DigValid mAns (postOut u) := fun k hk => by
              rw [hmemPost_ne _
                (by intro h; have := congrArg BitVec.toNat h
                    rw [show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl,
                        show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl,
                        bv_ofNat_add, bv_ofNat_add,
                        bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this; omega)
                (by intro h; have := congrArg BitVec.toNat h
                    rw [show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl,
                        show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl,
                        bv_ofNat_add, bv_ofNat_add,
                        bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this; omega),
                hmemU_out _ (Or.inr (Or.inl (by
                  rw [show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add,
                      bv_ofNat_toNat_small (by omega)]; omega))),
                hdig11' k hk]
            have hcntPost : j + 1 ≠ 2 → WctCntTableValid (wctWc (j + 1)) (wctLc (j + 1)) (wctVc (j + 1)) (postOut u) := by
              intro hne2 m hm sum hs
              have hsame : wctWc (j + 1) = wctWc j ∧ wctLc (j + 1) = wctLc j ∧ wctVc (j + 1) = wctVc j := by
                have h : j = 0 ∨ j = 2 ∨ j = 3 := by omega
                rcases h with rfl | rfl | rfl <;> decide
              rw [hsame.2.1] at hm; rw [hsame.2.2] at hs; rw [hsame.1]
              unfold MachineState.getHalfword
              have hlo : 0x1400 ≤ (alignToDword (ADDR_CNT + BitVec.ofNat 64 (128 * m + 2 * sum))).toNat ∧
                  (alignToDword (ADDR_CNT + BitVec.ofNat 64 (128 * m + 2 * sum))).toNat < 0x1680 := by
                have hlc5 : wctLc j ≤ 5 := (by decide : ∀ k < 5, wctLc k ≤ 5) j hj5
                have hvc64 : wctVc j < 64 := (by decide : ∀ k < 5, wctVc k < 64) j hj5
                rw [alignToDword_toNat, show ADDR_CNT = BitVec.ofNat 64 0x1400 by rfl,
                    bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
                omega
              rw [hmemPost_ne _
                (by intro h; rw [h, show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add,
                      bv_ofNat_toNat_small (by omega)] at hlo; omega)
                (by intro h; rw [h, show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add,
                      bv_ofNat_toNat_small (by omega)] at hlo; omega),
                hmemU_out _ (Or.inr (Or.inr (Or.inl hlo)))]
              exact hcnt11 m hm sum hs
            have hrec := ih (j + 1) (ansNode rawRootJ :: roots) (postOut u)
              (by omega) (by omega) (by simp [hlen]) hpcLoop
              (by rw [hregsPost .x2 (by decide), hu2])
              (by rw [hregsPost .x21 (by decide), hu21'])
              (by simp only [postOut, SymState.toState_getReg, vrSymWctPost.res, RegFile.get, E.eval,
                    BinOp.eval, hu22, bv_ofNat_add])
              hpost_23
              (by rw [hregsPost .x26 (by decide), hu26])
              hpost_27 hinpPost hdigPost hcntPost hfrootPost
            refine hrec.conseq (m₂ := 2400 * (rem'' + 1) + (if j < 2 then 39660 else 0)) (by split_ifs <;> omega) ?_
            rintro t res c ⟨hi, hst, hcy, hm⟩ _
            exact ⟨hi, by split_ifs at hst ⊢ <;> omega, by split_ifs at hcy ⊢ <;> omega, hm⟩)).conseq
        (m₂ := 2400 * (rem' + 1) + (if j ≤ 2 then 39660 else 0))
        (by
          have hj3 : j < 2 ∨ j = 2 ∨ 2 < j := by omega
          rcases hj3 with h | rfl | h
          · simp only [h, show ¬(j = 2) by omega, show j ≤ 2 by omega, ↓reduceIte] at hkPre ⊢; omega
          · simp only [show ¬((2 : Nat) < 2) by decide, show (2 : Nat) ≤ 2 by decide, ↓reduceIte] at hkPre ⊢; omega
          · simp only [show ¬(j < 2) by omega, show ¬(j = 2) by omega, show ¬(j ≤ 2) by omega, ↓reduceIte] at hkPre ⊢; omega) ?_
      rintro t res c ⟨sPost, rawRootJ, c1, c2, ⟨u, cA, ⟨cV, ⟨_, _, _, _, _, _, _, _, _, _, _, hstV, hcyV⟩, _, rfl⟩, _, _, rfl⟩, _,
        ⟨hi, hst2, hcy2, hm⟩, _, rfl⟩ _
      refine ⟨hi, ?_, ?_, hm⟩
      · simp only [ExecCost.add] at *
        have hj3 : j < 2 ∨ j = 2 ∨ 2 < j := by omega
        rcases hj3 with h | rfl | h
        · simp only [h, show ¬(j = 2) by omega, show j ≤ 2 by omega, ↓reduceIte] at hkPre hst2 ⊢; omega
        · simp only [show ¬((2 : Nat) < 2) by decide, show (2 : Nat) ≤ 2 by decide, ↓reduceIte] at hkPre hst2 ⊢; omega
        · simp only [show ¬(j < 2) by omega, show ¬(j = 2) by omega, show ¬(j ≤ 2) by omega, ↓reduceIte] at hkPre hst2 ⊢; omega
      · simp only [ExecCost.add] at *
        have hj3 : j < 2 ∨ j = 2 ∨ 2 < j := by omega
        rcases hj3 with h | rfl | h
        · simp only [h, show ¬(j = 2) by omega, show j ≤ 2 by omega, ↓reduceIte] at hkPre hcy2 ⊢; omega
        · simp only [show ¬((2 : Nat) < 2) by decide, show (2 : Nat) ≤ 2 by decide, ↓reduceIte] at hkPre hcy2 ⊢; omega
        · simp only [show ¬(j < 2) by omega, show ¬(j = 2) by omega, show ¬(j ≤ 2) by omega, ↓reduceIte] at hkPre hcy2 ⊢; omega

/-! ============================================================================
    SECTION 6: Phase 4 — ForestRoot Hash (`0x1184..0x1220`)
    ============================================================================ -/

set_option maxHeartbeats 400000 in
private theorem verForestRoot_spec (s₀ : MachineState) (pos : Nat) (treeRoots : List Node)
    (_hpos : pos < 2 ^ 43) (hlen : treeRoots.length = WCT_K)
    (s : MachineState)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 97))
    (hsp : s.getReg .x2 = SP_INIT)
    (hs21 : s.getReg .x21 = BitVec.ofNat 64 68)
    (hs23 : s.getReg .x23 = BitVec.ofNat 64 58)
    (hs26 : s.getReg .x26 = BitVec.ofNat 64 pos)
    (hs27 : s.getReg .x27 = BitVec.ofNat 64 (hiMaskOf treeRoots))
    (hinp : InputsIntact s₀ s)
    (hfroot : ∀ k (hk : k < treeRoots.length),
      s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 treeRoots[k] ∧
      s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 treeRoots[k]) :
    SimRun verifyImage s (hQuery (wireForestRoot pos treeRoots)) 45
      (fun t frAns cost =>
        t.pc = VR_PC_ver_ht_loop ∧
        t.getReg .x2 = SP_INIT ∧
        t.getReg .x21 = BitVec.ofNat 64 68 ∧
        t.getReg .x22 = 0#64 ∧
        t.getReg .x23 = BitVec.ofNat 64 58 ∧
        t.getReg .x26 = BitVec.ofNat 64 pos ∧
        HoutValid frAns t ∧
        InputsIntact s₀ t ∧
        cost = ⟨39, 38 + 2 * ORACLE_QUERY_RISCV_CYCLES, 2, 1⟩) := by
  have hsubPre : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 97)) vrBlkFrPre :=
    CodeAt.sub codeAt_verifyTop 97 37 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 135)) vrBlkFrPost :=
    CodeAt.sub codeAt_verifyTop 135 1 (by rw [verifyTopCode_len]; decide)
  have hecall_code : verifyTopCode[134]? = some 0x00000073#32 := rfl
  have hstPre : Steps verifyImage s 37 37 _ := symRun_reloc vrSymFrPre vrIndepFrPre hsubPre s hpc trivial
  set sPre := vrSymFrPre.res.st.toState s
    (vrSymFrPre.res.pc.eval s + (0x1000#64 + BitVec.ofNat 64 (4 * 97) - 0x1000#64))
  have hregsPre : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s sPre :=
    SymState.regsPreserved vrPresFrPre s _
  have hpcPre : sPre.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 134) := by
    simp only [sPre, SymState.toState_pc, vrSymFrPre.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 97)) 0x94#64
  have hPre_x5 : sPre.getReg .x5 = 0#64 := by simp [sPre, vrSymFrPre.res, RegFile.get, E.eval]
  have hPre_x10 : sPre.getReg .x10 = ADDR_HBUF := by simp [sPre, vrSymFrPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hPre_x11 : sPre.getReg .x11 = BitVec.ofNat 64 (64 * 2) := by simp [sPre, vrSymFrPre.res, RegFile.get, E.eval]
  have hPre_x12 : sPre.getReg .x12 = ADDR_HOUT := by simp [sPre, vrSymFrPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfEcall : fetch verifyImage sPre = some (.base .ECALL) := by
    rw [top_fetch_eq 134 _ hecall_code sPre hpcPre, decode_ecall]
  have hvalid : hashArgumentsValid sPre = true :=
    hashArgumentsValid_of sPre ADDR_HBUF ADDR_HOUT 2 hPre_x10 hPre_x11 hPre_x12
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hfr : ∀ k (hk : k < 5),
      s.getMem (BitVec.ofNat 64 (0x1700 + 16 * k)) = nodeLo0 (treeRoots[k]'(by rw [hlen]; unfold WCT_K; omega)) ∧
      s.getMem (BitVec.ofNat 64 (0x1700 + 16 * k + 8)) = nodeLo1 (treeRoots[k]'(by rw [hlen]; unfold WCT_K; omega)) := fun k hk => by
    have h1 := hfroot k (by rw [hlen]; exact hk)
    simpa only [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, Nat.add_assoc] using h1
  have hquery : hashInput sPre = wireForestRoot pos treeRoots := by
    rw [hashInput_eq_mkQuery sPre ADDR_HBUF 2 (by decide) hPre_x10 hPre_x11 (by decide) (by decide)]
    unfold wireForestRoot wireCircuit
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
        j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, hs27, ↓reduceIte]
      exact pack_forestRoot_w0 treeRoots hlen
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, hs26, ↓reduceIte]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, nodesPayloadWord,
        List.getElem?_eq_getElem (by rw [hlen]; decide : 0 < treeRoots.length)]
      exact (hfr 0 (by decide)).1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, nodesPayloadWord,
        List.getElem?_eq_getElem (by rw [hlen]; decide : 0 < treeRoots.length)]
      exact (hfr 0 (by decide)).2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, nodesPayloadWord,
        List.getElem?_eq_getElem (by rw [hlen]; decide : 1 < treeRoots.length)]
      exact (hfr 1 (by decide)).1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, nodesPayloadWord,
        List.getElem?_eq_getElem (by rw [hlen]; decide : 1 < treeRoots.length)]
      exact (hfr 1 (by decide)).2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, nodesPayloadWord,
        List.getElem?_eq_getElem (by rw [hlen]; decide : 2 < treeRoots.length)]
      exact (hfr 2 (by decide)).1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, nodesPayloadWord,
        List.getElem?_eq_getElem (by rw [hlen]; decide : 2 < treeRoots.length)]
      exact (hfr 2 (by decide)).2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 8) = 0x1040#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, nodesPayloadWord,
        List.getElem?_eq_getElem (by rw [hlen]; decide : 3 < treeRoots.length)]
      exact (hfr 3 (by decide)).1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 9) = 0x1048#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, nodesPayloadWord,
        List.getElem?_eq_getElem (by rw [hlen]; decide : 3 < treeRoots.length)]
      exact (hfr 3 (by decide)).2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 10) = 0x1050#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, nodesPayloadWord,
        List.getElem?_eq_getElem (by rw [hlen]; decide : 4 < treeRoots.length)]
      exact (hfr 4 (by decide)).1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 11) = 0x1058#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, nodesPayloadWord,
        List.getElem?_eq_getElem (by rw [hlen]; decide : 4 < treeRoots.length)]
      exact (hfr 4 (by decide)).2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 12) = 0x1060#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, nodesPayloadWord,
        List.getElem?_eq_none (by rw [hlen]; decide : treeRoots.length ≤ 5)]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 13) = 0x1068#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, nodesPayloadWord,
        List.getElem?_eq_none (by rw [hlen]; decide : treeRoots.length ≤ 5)]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 14) = 0x1070#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte, nodesPayloadWord,
        List.getElem?_eq_none (by rw [hlen]; decide : treeRoots.length ≤ 6)]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 15) = 0x1078#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        Nat.reduceEqDiff, ↓reduceIte, nodesPayloadWord,
        List.getElem?_eq_none (by rw [hlen]; decide : treeRoots.length ≤ 6)]; rfl
  have hinpPre : InputsIntact s₀ sPre := by
    intro a ha
    have hne : ∀ k ∈ ([0x1000#64, 0x1008#64, 0x1010#64, 0x1018#64, 0x1020#64, 0x1028#64,
        0x1030#64, 0x1038#64, 0x1040#64, 0x1048#64, 0x1050#64, 0x1058#64,
        0x1060#64, 0x1068#64, 0x1070#64, 0x1078#64] : List Word), a ≠ k := by
      intro k hk heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq] at ha; simp at ha)
    have hmemEq : sPre.getMem a = s.getMem a := by
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval]
      simp [hne 0x1000#64 (by simp), hne 0x1008#64 (by simp), hne 0x1010#64 (by simp),
            hne 0x1018#64 (by simp), hne 0x1020#64 (by simp), hne 0x1028#64 (by simp),
            hne 0x1030#64 (by simp), hne 0x1038#64 (by simp), hne 0x1040#64 (by simp),
            hne 0x1048#64 (by simp), hne 0x1050#64 (by simp), hne 0x1058#64 (by simp),
            hne 0x1060#64 (by simp), hne 0x1068#64 (by simp), hne 0x1070#64 (by simp),
            hne 0x1078#64 (by simp)]
    rw [hmemEq, hinp a ha]
  have hPreHash := SimRun.steps_then hstPre (SimRun.of_hash hfEcall hPre_x5 hvalid hquery)
  let postOut (u : MachineState) : MachineState :=
    vrSymFrPost.res.st.toState u (vrSymFrPost.res.pc.eval u + (0x1000#64 + BitVec.ofNat 64 (4 * 135) - 0x1000#64))
  have hAll := SimRun.then_steps hPreHash (k := 1) (cyc := 1) (f := postOut)
    (fun u ans _ ⟨_, ⟨hu, _⟩, _, _⟩ _ => by
      subst hu
      have hpcU : (writeHash sPre ans).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 135) := by
        rw [writeHash_pc, hpcPre, BitVec.add_assoc]; rfl
      exact symRun_reloc vrSymFrPost vrIndepFrPost hsubPost (writeHash sPre ans) hpcU trivial)
  refine hAll.conseq (m₂ := 45) (by omega) ?_
  rintro t frAns cost ⟨u, c1, ⟨c', ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words sPre frAns
  rw [hPre_x12] at hw
  have hregsPost : RegsPreserved [.x22] (writeHash sPre frAns) (postOut (writeHash sPre frAns)) :=
    SymState.regsPreserved vrPresFrPost _ _
  have hmemPost : ∀ a, (postOut (writeHash sPre frAns)).getMem a = (writeHash sPre frAns).getMem a :=
    SymState.memEq_of_nil vrMemNilFrPost _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [postOut, SymState.toState_pc, vrSymFrPost.res, E.eval, VR_PC_ver_ht_loop]; decide
  · rw [hregsPost .x2 (by decide), writeHash_getReg, hregsPre .x2 (by decide), hsp]
  · rw [hregsPost .x21 (by decide), writeHash_getReg, hregsPre .x21 (by decide), hs21]
  · simp [postOut, vrSymFrPost.res, RegFile.get, E.eval]
  · rw [hregsPost .x23 (by decide), writeHash_getReg, hregsPre .x23 (by decide), hs23]
  · rw [hregsPost .x26 (by decide), writeHash_getReg, hregsPre .x26 (by decide), hs26]
  · intro k hk
    rw [hmemPost]
    have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · simpa using hw.1
    · exact hw.2.1
    · exact hw.2.2.1
    · exact hw.2.2.2
  · intro a ha
    rw [hmemPost a, writeHash_getMem_ne sPre frAns a
      (by rw [hPre_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha)
      (by rw [hPre_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha)
      (by rw [hPre_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha)
      (by rw [hPre_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha),
      hinpPre a ha]
  · simp [ExecCost.add, blocks_wireForestRoot, ORACLE_QUERY_RISCV_CYCLES]

/-! ============================================================================
    SECTION 7: Phase 5 — Hypertree Loop (`ver_ht_loop`)
    ============================================================================ -/

private theorem htSigBase_step (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + HT_L + htHeight l = htSigBase (l + 1) := by
  unfold D_LAYERS at hl; interval_cases l <;> rfl

private theorem htSigBase_bound (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + HT_L + htHeight l ≤ TOTAL_NODES := by
  unfold D_LAYERS at hl; interval_cases l <;> decide

private theorem htChainHiBase_step (l : Nat) (hl : l < D_LAYERS) :
    htChainHiBase l + htHiCap l = htChainHiBase (l + 1) := by
  unfold D_LAYERS at hl; interval_cases l <;> rfl

private theorem htChainHiBase_bound (l : Nat) (hl : l < D_LAYERS) :
    htChainHiBase l + htHiCap l ≤ HI_BITS := by
  unfold D_LAYERS at hl; interval_cases l <;> decide

private theorem wots_vf_sum {l : Nat} {wAns : BitVec 256} {vHt : WotsDigits}
    (h : decodeWots l wAns = some vHt) :
    (∑ i ∈ Finset.range HT_L, if hi : i < HT_L then (vHt ⟨i, hi⟩).val else 0) = htV l := by
  have h1 : (∑ i : Fin 20, (vHt i).val) =
      ∑ i : Fin 20, if hi : i.val < 20 then (vHt ⟨i.val, hi⟩).val else 0 :=
    Finset.sum_congr rfl fun i _ => by simp
  have h2 := Fin.sum_univ_eq_sum_range (fun i => if hi : i < 20 then (vHt ⟨i, hi⟩).val else 0) 20
  have hsum := ((decodeWots_some_iff l wAns vHt).mp h).2.2.2.1
  unfold wotsSum at hsum
  rw [h1, h2] at hsum
  exact hsum

private theorem verifyHtLoop_succ (nodeLo : Fin TOTAL_NODES → BitVec 128) (hiBits : BitVec HI_BITS)
    (ctrsHt : Fin D_LAYERS → BitVec 23) (rem' l remPos : Nat) (curRoot : BitVec 256)
    (hl : D_LAYERS - (rem' + 1) = l) (hllt : l < D_LAYERS) :
    verifyHtLoop nodeLo hiBits ctrsHt (rem' + 1) remPos curRoot =
      (let hl' := htHeight l
       let leaf := remPos % 2 ^ hl'
       let tree := remPos / 2 ^ hl'
       let ctrL := (ctrsHt ⟨l, hllt⟩).toNat
       do
         let wAns ← hQuery (wireHWots l tree leaf ctrL curRoot)
         match decodeWots l wAns with
         | none => pure none
         | some vHt =>
             let vf : Nat → Nat := fun ci => if h : ci < HT_L then (vHt ⟨ci, h⟩).val else 0
             if checkHiZero hiBits (htChainHiBase l) (oddPrefix vf HT_L) (htHiCap l) then
               let base := htSigBase l
               let chains := unpackChains nodeLo hiBits base (htChainHiBase l) HT_L vf
               let auth := unpackAuth nodeLo hiBits (base + HT_L) (htAuthHiBase l) hl'
               let nextRoot ← verifyTreeM false l tree leaf hl' vf chains auth
               verifyHtLoop nodeLo hiBits ctrsHt rem' tree nextRoot
             else pure none) := by
  subst hl; rfl

set_option maxHeartbeats 600000 in
private theorem verHt_loop (s₀ : MachineState) (sig : Bytes S_BYTES) (p : ParsedSig)
    (hdec : decodeSig sig = some p)
    (hsigBytes₀ : ∀ i < S_BYTES, s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + i)) = sig.extractLsb' (8 * i) 8)
    (hnodeLo₀ : ∀ k : Fin TOTAL_NODES, SigNodeLoAt s₀ k.val (p.nodeLo k))
    (hhi₀ : ∀ b < HI_BITS, SigHiBitAt s₀ b (p.hiBits.getLsbD b)) :
    ∀ (rem l remPos : Nat) (curRoot : BitVec 256) (s : MachineState),
      1 ≤ rem → l + rem = D_LAYERS → remPos < 2 ^ 43 →
      s.pc = VR_PC_ver_ht_loop →
      s.getReg .x2 = SP_INIT →
      s.getReg .x21 = BitVec.ofNat 64 (htSigBase l) →
      s.getReg .x22 = BitVec.ofNat 64 l →
      s.getReg .x23 = BitVec.ofNat 64 (htChainHiBase l) →
      s.getReg .x26 = BitVec.ofNat 64 remPos →
      HoutValid curRoot s →
      InputsIntact s₀ s →
      SimRun verifyImage s (verifyHtLoop p.nodeLo p.hiBits p.ctrsHt rem remPos curRoot) (12200 * rem)
        (fun t res cost =>
          InputsIntact s₀ t ∧
          cost.steps ≤ 12200 * rem ∧
          cost.cycles ≤ 79000 * rem ∧
          match res with
          | none => t.pc = VR_PC_ver_fail
          | some topRaw =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 217) ∧
              t.getReg .x14 = topRaw.extractLsb' 0 64 ∧
              t.getReg .x15 = topRaw.extractLsb' 64 64) := by
  have hsubH0     : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 136)) vrBlkHtH0 :=
    CodeAt.sub codeAt_verifyTop 136 3 (by rw [verifyTopCode_len]; decide)
  have hsubH1     : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 139)) vrBlkHtH1 :=
    CodeAt.sub codeAt_verifyTop 139 1 (by rw [verifyTopCode_len]; decide)
  have hsubAddr   : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 140)) vrBlkHtAddr :=
    CodeAt.sub codeAt_verifyTop 140 13 (by rw [verifyTopCode_len]; decide)
  have hsubSh1    : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 155)) vrBlkHtSh1 :=
    CodeAt.sub codeAt_verifyTop 155 2 (by rw [verifyTopCode_len]; decide)
  have hsubSh2    : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 158)) vrBlkHtSh2 :=
    CodeAt.sub codeAt_verifyTop 158 2 (by rw [verifyTopCode_len]; decide)
  have hsubHdr    : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 161)) vrBlkHtHdr :=
    CodeAt.sub codeAt_verifyTop 161 12 (by rw [verifyTopCode_len]; decide)
  have hsubBuf    : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 173)) vrBlkHtBuf :=
    CodeAt.sub codeAt_verifyTop 173 20 (by rw [verifyTopCode_len]; decide)
  have hsubV0     : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 194)) vrBlkHtV0 :=
    CodeAt.sub codeAt_verifyTop 194 4 (by rw [verifyTopCode_len]; decide)
  have hsubV1     : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 198)) vrBlkHtV1 :=
    CodeAt.sub codeAt_verifyTop 198 3 (by rw [verifyTopCode_len]; decide)
  have hsubV2     : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 201)) vrBlkHtV2 :=
    CodeAt.sub codeAt_verifyTop 201 1 (by rw [verifyTopCode_len]; decide)
  have hsubDwChk  : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 203)) vrBlkHtDwChk :=
    CodeAt.sub codeAt_verifyTop 203 1 (by rw [verifyTopCode_len]; decide)
  have hsubChzPre : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 204)) vrBlkHtChzPre :=
    CodeAt.sub codeAt_verifyTop 204 2 (by rw [verifyTopCode_len]; decide)
  have hsubChzChk : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 207)) vrBlkHtChzChk :=
    CodeAt.sub codeAt_verifyTop 207 1 (by rw [verifyTopCode_len]; decide)
  have hsubCallP  : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 208)) vrBlkHtCallP :=
    CodeAt.sub codeAt_verifyTop 208 3 (by rw [verifyTopCode_len]; decide)
  have hsubPost   : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 212)) vrBlkHtPost :=
    CodeAt.sub codeAt_verifyTop 212 5 (by rw [verifyTopCode_len]; decide)
  have hlbu0_code  : verifyTopCode[153]? = some 0x000e4303#32 := rfl
  have hlbu1_code  : verifyTopCode[154]? = some 0x001e4e83#32 := rfl
  have hlbu2_code  : verifyTopCode[157]? = some 0x002e4e83#32 := rfl
  have hlbu3_code  : verifyTopCode[160]? = some 0x003e4e83#32 := rfl
  have hecall_code : verifyTopCode[193]? = some 0x00000073#32 := rfl
  have hjal_dw     : verifyTopCode[202]? = some 0x48c000ef#32 := rfl
  have hjal_chz    : verifyTopCode[206]? = some 0x5d8000ef#32 := rfl
  have hjal_vt     : verifyTopCode[211]? = some 0x040000ef#32 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro l remPos curRoot s _ hlrem hremPos hpc hsp hs21 hs22 hs23 hs26 hhout hinp
    have hllt : l < D_LAYERS := by unfold D_LAYERS at *; omega
    have hl5 : l < 5 := hllt
    have hl_eq : D_LAYERS - (rem' + 1) = l := by omega
    let hl := htHeight l
    let leaf := remPos % 2 ^ hl
    let tree := remPos / 2 ^ hl
    let lFin : Fin D_LAYERS := ⟨l, hllt⟩
    have hhl_rng : hl = 9 ∨ hl = 8 := by
      dsimp only [hl, htHeight]; by_cases h3 : l < 3 <;> simp [h3]
    have htree_lt : tree < 2 ^ 43 := lt_of_le_of_lt (Nat.div_le_self _ _) hremPos
    -- 1. [136..139] s3 = htHeight l
    have hpc0 : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 136) := by rw [hpc]; rfl
    have hstH0 : Steps verifyImage s 3 3 _ := symRun_reloc vrSymHtH0 vrIndepHtH0 hsubH0 s hpc0 trivial
    set s1 := vrSymHtH0.res.st.toState s
      (vrSymHtH0.res.pc.eval s + (0x1000#64 + BitVec.ofNat 64 (4 * 136) - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x19] s s1 := SymState.regsPreserved vrPresHtH0 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtH0 s _
    have hslt_l3 : BitVec.slt (BitVec.ofNat 64 l) 3#64 = decide (l < 3) := bv_ofNat_slt_small (by unfold D_LAYERS at hllt; omega) (by decide)
    have hh_step : ∃ (kH : Nat) (s2 : MachineState),
        kH ≤ 1 ∧ Steps verifyImage s1 kH kH s2 ∧
        s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 140) ∧
        s2.getReg .x19 = BitVec.ofNat 64 hl ∧
        RegsPreserved [.x19] s1 s2 ∧ (∀ a, s2.getMem a = s1.getMem a) := by
      by_cases hl3 : l < 3
      · have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 139) := by
          simp only [s1, SymState.toState_pc, vrSymHtH0.res, E.eval, CmpOp.eval, hs22, hslt_l3,
            hl3, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 136)) 0xc#64
        have hstH1 : Steps verifyImage s1 1 1 _ := symRun_reloc vrSymHtH1 vrIndepHtH1 hsubH1 s1 hpc1 trivial
        set s2 := vrSymHtH1.res.st.toState s1
          (vrSymHtH1.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 139) - 0x1000#64))
        refine ⟨1, s2, le_rfl, hstH1, ?_, ?_, SymState.regsPreserved vrPresHtH1 s1 _,
          SymState.memEq_of_nil vrMemNilHtH1 s1 _⟩
        · simp only [s2, SymState.toState_pc, vrSymHtH1.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 139)) 4#64
        · simp [s2, vrSymHtH1.res, RegFile.get, E.eval, hl, htHeight, hl3]
      · have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 140) := by
          simp only [s1, SymState.toState_pc, vrSymHtH0.res, E.eval, CmpOp.eval, hs22, hslt_l3,
            hl3, decide_false, Bool.not_false, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 136)) 0x10#64
        refine ⟨0, s1, by omega, Steps.refl s1, hpc1, ?_, RegsPreserved.refl _ _, fun _ => rfl⟩
        simp [s1, vrSymHtH0.res, RegFile.get, E.eval, hl, htHeight, hl3]
    obtain ⟨kH, s2, hkH, hstH1, hpc2, hs2_s3, hregs2, hmem2⟩ := hh_step
    have hs2_s6 : s2.getReg .x22 = BitVec.ofNat 64 l := by rw [hregs2 .x22 (by decide), hregs1 .x22 (by decide), hs22]
    have hs2_s10 : s2.getReg .x26 = BitVec.ofNat 64 remPos := by rw [hregs2 .x26 (by decide), hregs1 .x26 (by decide), hs26]
    -- 2. [140..152] vrBlkHtAddr (13 steps, 16 cycles due to mul!)
    have hstAddr : Steps verifyImage s2 13 16 _ := symRun_reloc vrSymHtAddr vrIndepHtAddr hsubAddr s2 hpc2 trivial
    set s3 := vrSymHtAddr.res.st.toState s2
      (vrSymHtAddr.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 140) - 0x1000#64))
    have hregs3 : RegsPreserved [.x5, .x6, .x7, .x18, .x20, .x28] s2 s3 := SymState.regsPreserved vrPresHtAddr s2 _
    have hmem3 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil vrMemNilHtAddr s2 _
    have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 153) := by
      simp only [s3, SymState.toState_pc, vrSymHtAddr.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 140)) 0x34#64
    have hhl_mod64 : (BitVec.ofNat 64 hl).toNat % 64 = hl := by
      rw [bv_ofNat_toNat_small (by omega)]; omega
    have hs3_s4 : s3.getReg .x20 = BitVec.ofNat 64 leaf := by
      simp only [s3, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval,
        hs2_s10, hs2_s3, hhl_mod64]
      exact bv_and_two_pow_sub_one hremPos (by omega)
    have hs3_s2 : s3.getReg .x18 = BitVec.ofNat 64 tree := by
      simp only [s3, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval,
        hs2_s10, hs2_s3, hhl_mod64]
      exact bv_ofNat_shr (lt_trans hremPos (by decide))
    let bitOff := 116 + 23 * l
    let byteOff := bitOff / 8
    let sh := bitOff % 8
    have hmul23 : BitVec.ofNat 64 l * 23#64 + 116#64 = BitVec.ofNat 64 bitOff := by
      rw [show (23#64 : Word) = BitVec.ofNat 64 23 by rfl,
          show (116#64 : Word) = BitVec.ofNat 64 116 by rfl, bv_ofNat_mul, bv_ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by dsimp only [bitOff]; omega)
    have hs3_t2 : s3.getReg .x7 = BitVec.ofNat 64 sh := by
      simp only [s3, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval,
        hs2_s6, hmul23]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, bv_ofNat_toNat_small (by dsimp only [bitOff]; unfold D_LAYERS at hllt; omega),
          show (7#64 : Word).toNat = 7 by rfl, show (7 : Nat) = 2 ^ 3 - 1 by rfl,
          Nat.and_two_pow_sub_one_eq_mod, bv_ofNat_toNat_small (by dsimp only [sh]; omega)]
    have hs3_t3 : s3.getReg .x28 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff) := by
      have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
      simp only [s3, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval,
        hs2_s6, hmul23, hsh3]
      rw [bv_ofNat_shr_small (by dsimp only [bitOff]; unfold D_LAYERS at hllt; omega),
          show (3472#64 : Word) = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI) by decide,
          BitVec.add_comm, bv_ofNat_add]
      rfl
    -- 3. [153..160] 4x lbu + shifts for 23-bit ctr_ht[l]
    have hbyte_s3 : ∀ k < 4,
        s3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff + k)) =
          sig.extractLsb' (8 * (OFF_HI + byteOff + k)) 8 := by
      intro k hk
      have hltS : OFF_HI + byteOff + k < S_BYTES := by
        have hbo : byteOff ≤ 26 := by dsimp only [byteOff, bitOff]; omega
        dsimp only [OFF_HI, S_BYTES]; omega
      have hlt1000 : LAYOUT_SIG + (OFF_HI + byteOff + k) < 0x1000 := by
        dsimp only [LAYOUT_SIG, S_BYTES] at hltS ⊢; omega
      have hm3 : s3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff + k)) =
          s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff + k)) := by
        unfold MachineState.getByte; rw [hmem3, hmem2, hmem1]
      rw [hm3, hinp.getByte _ (by rw [bv_ofNat_toNat_small (by omega)]; omega),
          show LAYOUT_SIG + OFF_HI + byteOff + k = LAYOUT_SIG + (OFF_HI + byteOff + k) by omega,
          hsigBytes₀ _ hltS]
    have haddr_off : ∀ (k : Nat), k < 4 →
        BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff) + signExtend12 (BitVec.ofNat 12 k) =
          BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff + k) := by
      intro k hk
      have hse : signExtend12 (BitVec.ofNat 12 k) = BitVec.ofNat 64 k := by interval_cases k <;> decide
      rw [hse, bv_ofNat_add]
    have hval_off : ∀ (k : Nat), k < 4 →
        accessValid (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff + k)) 1 = true := by
      intro k hk
      have hltM : LAYOUT_SIG + OFF_HI + byteOff + k < MEMORY_BYTES := by
        dsimp only [byteOff, bitOff, LAYOUT_SIG, OFF_HI, MEMORY_BYTES]
        unfold D_LAYERS at hllt; omega
      unfold accessValid rangeValid; simp only [Bool.and_eq_true, decide_eq_true_eq]
      rw [bv_ofNat_toNat_small (lt_trans hltM (by decide))]; omega
    -- [153] lbu t1, 0(t3)
    have hfLbu0 : fetch verifyImage s3 = some (.base (.LBU .x6 .x28 0#12)) := by
      rw [top_fetch_eq 153 _ hlbu0_code s3 hpc3, decode_lbu_x6_x28_0]
    have hstLbu0 := Steps.of_lbu hfLbu0 (by rw [hs3_t3, haddr_off 0 (by decide)]; exact hval_off 0 (by decide))
    set s4a := (s3.setReg .x6 (BitVec.zeroExtend 64 (s3.getByte (s3.getReg .x28 + signExtend12 0#12)))).setPC (s3.pc + 4#64)
    have hpc4a : s4a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 154) := by
      dsimp only [s4a]; change _ + 4#64 = _; rw [hpc3]; decide
    have hs4a_t1 : s4a.getReg .x6 = (sig.extractLsb' (8 * (OFF_HI + byteOff)) 8).zeroExtend 64 := by
      dsimp only [s4a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hs3_t3, haddr_off 0 (by decide), hbyte_s3 0 (by decide)]; simp
    have hs4a_t3 : s4a.getReg .x28 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff) := by
      dsimp only [s4a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_t3]
    -- [154] lbu t4, 1(t3)
    have hfLbu1 : fetch verifyImage s4a = some (.base (.LBU .x29 .x28 1#12)) := by
      rw [top_fetch_eq 154 _ hlbu1_code s4a hpc4a, decode_lbu_x29_x28_1]
    have hstLbu1 := Steps.of_lbu hfLbu1 (by rw [hs4a_t3, haddr_off 1 (by decide)]; exact hval_off 1 (by decide))
    set s4b := (s4a.setReg .x29 (BitVec.zeroExtend 64 (s4a.getByte (s4a.getReg .x28 + signExtend12 1#12)))).setPC (s4a.pc + 4#64)
    have hpc4b : s4b.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 155) := by
      dsimp only [s4b]; change _ + 4#64 = _; rw [hpc4a]; decide
    have hs4b_t1 : s4b.getReg .x6 = (sig.extractLsb' (8 * (OFF_HI + byteOff)) 8).zeroExtend 64 := by
      dsimp only [s4b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs4a_t1]
    have hs4b_t4 : s4b.getReg .x29 = (sig.extractLsb' (8 * (OFF_HI + byteOff + 1)) 8).zeroExtend 64 := by
      dsimp only [s4b]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hs4a_t3, haddr_off 1 (by decide)]
      have hgb : s4a.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff + 1)) =
          s3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff + 1)) := rfl
      rw [hgb, hbyte_s3 1 (by decide)]
    -- [155..156] vrBlkHtSh1
    have hstSh1 : Steps verifyImage s4b 2 2 _ := symRun_reloc vrSymHtSh1 vrIndepHtSh1 hsubSh1 s4b hpc4b trivial
    set s4c := vrSymHtSh1.res.st.toState s4b
      (vrSymHtSh1.res.pc.eval s4b + (0x1000#64 + BitVec.ofNat 64 (4 * 155) - 0x1000#64))
    have hregs4c : RegsPreserved [.x6, .x29] s4b s4c := SymState.regsPreserved vrPresHtSh1 s4b _
    have hmem4c : ∀ a, s4c.getMem a = s4b.getMem a := SymState.memEq_of_nil vrMemNilHtSh1 s4b _
    have hpc4c : s4c.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 157) := by
      simp only [s4c, SymState.toState_pc, vrSymHtSh1.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 155)) 8#64
    have hs4c_t3 : s4c.getReg .x28 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff) := by
      rw [hregs4c .x28 (by decide)]; dsimp only [s4b]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs4a_t3]
    have hs4c_t1 : s4c.getReg .x6 =
        (sig.extractLsb' (8 * (OFF_HI + byteOff)) 8).zeroExtend 64 |||
        ((sig.extractLsb' (8 * (OFF_HI + byteOff + 1)) 8).zeroExtend 64 <<< 8) := by
      simp only [s4c, SymState.toState_getReg, vrSymHtSh1.res, RegFile.get, E.eval, BinOp.eval,
        hs4b_t1, hs4b_t4]; rfl
    -- [157] lbu t4, 2(t3)
    have hfLbu2 : fetch verifyImage s4c = some (.base (.LBU .x29 .x28 2#12)) := by
      rw [top_fetch_eq 157 _ hlbu2_code s4c hpc4c, decode_lbu_x29_x28_2]
    have hstLbu2 := Steps.of_lbu hfLbu2 (by rw [hs4c_t3, haddr_off 2 (by decide)]; exact hval_off 2 (by decide))
    set s4d := (s4c.setReg .x29 (BitVec.zeroExtend 64 (s4c.getByte (s4c.getReg .x28 + signExtend12 2#12)))).setPC (s4c.pc + 4#64)
    have hpc4d : s4d.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 158) := by
      dsimp only [s4d]; change _ + 4#64 = _; rw [hpc4c]; decide
    have hs4d_t1 : s4d.getReg .x6 = s4c.getReg .x6 := by
      dsimp only [s4d]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    have hs4d_t4 : s4d.getReg .x29 = (sig.extractLsb' (8 * (OFF_HI + byteOff + 2)) 8).zeroExtend 64 := by
      dsimp only [s4d]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hs4c_t3, haddr_off 2 (by decide)]
      have hgb : s4c.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff + 2)) =
          s3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff + 2)) := by
        unfold MachineState.getByte; rw [hmem4c]; rfl
      rw [hgb, hbyte_s3 2 (by decide)]
    -- [158..159] vrBlkHtSh2
    have hstSh2 : Steps verifyImage s4d 2 2 _ := symRun_reloc vrSymHtSh2 vrIndepHtSh2 hsubSh2 s4d hpc4d trivial
    set s4e := vrSymHtSh2.res.st.toState s4d
      (vrSymHtSh2.res.pc.eval s4d + (0x1000#64 + BitVec.ofNat 64 (4 * 158) - 0x1000#64))
    have hregs4e : RegsPreserved [.x6, .x29] s4d s4e := SymState.regsPreserved vrPresHtSh2 s4d _
    have hmem4e : ∀ a, s4e.getMem a = s4d.getMem a := SymState.memEq_of_nil vrMemNilHtSh2 s4d _
    have hpc4e : s4e.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 160) := by
      simp only [s4e, SymState.toState_pc, vrSymHtSh2.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 158)) 8#64
    have hs4e_t3 : s4e.getReg .x28 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff) := by
      rw [hregs4e .x28 (by decide)]; dsimp only [s4d]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs4c_t3]
    have hs4e_t1 : s4e.getReg .x6 =
        ((sig.extractLsb' (8 * (OFF_HI + byteOff)) 8).zeroExtend 64 |||
         ((sig.extractLsb' (8 * (OFF_HI + byteOff + 1)) 8).zeroExtend 64 <<< 8)) |||
        ((sig.extractLsb' (8 * (OFF_HI + byteOff + 2)) 8).zeroExtend 64 <<< 16) := by
      simp only [s4e, SymState.toState_getReg, vrSymHtSh2.res, RegFile.get, E.eval, BinOp.eval,
        hs4d_t1, hs4c_t1, hs4d_t4]; rfl
    -- [160] lbu t4, 3(t3)
    have hfLbu3 : fetch verifyImage s4e = some (.base (.LBU .x29 .x28 3#12)) := by
      rw [top_fetch_eq 160 _ hlbu3_code s4e hpc4e, decode_lbu_x29_x28_3]
    have hstLbu3 := Steps.of_lbu hfLbu3 (by rw [hs4e_t3, haddr_off 3 (by decide)]; exact hval_off 3 (by decide))
    set s6 := (s4e.setReg .x29 (BitVec.zeroExtend 64 (s4e.getByte (s4e.getReg .x28 + signExtend12 3#12)))).setPC (s4e.pc + 4#64)
    have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 161) := by
      dsimp only [s6]; change _ + 4#64 = _; rw [hpc4e]; decide
    have hregs_s3_s6 : RegsPreserved [.x6, .x29] s3 s6 := by
      refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
      refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s4e _)
      refine RegsPreserved.trans_same ?_ hregs4e
      refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
      refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s4c _)
      refine RegsPreserved.trans_same ?_ hregs4c
      refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
      refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s4a _)
      exact RegsPreserved.trans_same (setReg_regsPreserved (by decide) s3 _) (setPC_regsPreserved _ _ _)
    have hmem_s3_s6 : ∀ a, s6.getMem a = s3.getMem a := fun a => by
      dsimp only [s6]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem4e a]
      dsimp only [s4d]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem4c a]; rfl
    have hs6_t1 : s6.getReg .x6 = s4e.getReg .x6 := by
      dsimp only [s6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    have hs6_t4 : s6.getReg .x29 = (sig.extractLsb' (8 * (OFF_HI + byteOff + 3)) 8).zeroExtend 64 := by
      dsimp only [s6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
        hs4e_t3, haddr_off 3 (by decide)]
      have hgb : s4e.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff + 3)) =
          s3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + byteOff + 3)) := by
        unfold MachineState.getByte; rw [hmem4e]; dsimp only [s4d]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem4c]; rfl
      rw [hgb, hbyte_s3 3 (by decide)]
    -- 4. [161..172] vrBlkHtHdr + [173..192] vrBlkHtBuf
    have hstHdr : Steps verifyImage s6 12 12 _ := symRun_reloc vrSymHtHdr vrIndepHtHdr hsubHdr s6 hpc6 trivial
    set s7 := vrSymHtHdr.res.st.toState s6
      (vrSymHtHdr.res.pc.eval s6 + (0x1000#64 + BitVec.ofNat 64 (4 * 161) - 0x1000#64))
    have hregs7 : RegsPreserved [.x5, .x6, .x7, .x29] s6 s7 := SymState.regsPreserved vrPresHtHdr s6 _
    have hmem7 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil vrMemNilHtHdr s6 _
    have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 173) := by
      simp only [s7, SymState.toState_pc, vrSymHtHdr.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 161)) 0x30#64
    have hregs_s_s6 : RegsPreserved [.x5, .x6, .x7, .x18, .x19, .x20, .x28, .x29] s s6 := by
      refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs_s3_s6 (by decide))
      refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs3 (by decide))
      refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs2 (by decide))
      exact regsPreserved_mono hregs1 (by decide)
    have hs6_s6 : s6.getReg .x22 = BitVec.ofNat 64 l := by rw [hregs_s_s6 .x22 (by decide), hs22]
    have hs6_s4 : s6.getReg .x20 = BitVec.ofNat 64 leaf := by rw [hregs_s3_s6 .x20 (by decide), hs3_s4]
    have hs6_t2 : s6.getReg .x7 = BitVec.ofNat 64 sh := by rw [hregs_s3_s6 .x7 (by decide), hs3_t2]
    have hctrL_eq : p.ctrsHt lFin = sig.extractLsb' (OFF_CTR_HT_BIT + 23 * l) 23 := by
      unfold decodeSig at hdec; injection hdec with hp; rw [← hp]
    have hs7_x5 : s7.getReg .x5 = BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 +
        (leaf % 4096) * 2 ^ 12 + ((p.ctrsHt lFin).toNat % 2 ^ 24) * 2 ^ 24) := by
      have hsh_mod : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
        rw [bv_ofNat_toNat_small (by dsimp only [sh]; omega)]; dsimp only [sh]; omega
      have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
      have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
      have hsh24 : (24#64 : Word).toNat % 64 = 24 := rfl
      have hsh41 : (41#64 : Word).toNat % 64 = 41 := rfl
      simp only [s7, SymState.toState_getReg, vrSymHtHdr.res, RegFile.get, E.eval, BinOp.eval,
        hs6_t1, hs4e_t1, hs6_t4, hs6_t2, hs6_s6, hs6_s4, hsh_mod, hsh8, hsh12, hsh24, hsh41]
      rw [bv_extract_ctrHt sig lFin, ← hctrL_eq]
      have hleaf_lt : leaf < 4096 := by
        have h1 : remPos % 2 ^ hl < 2 ^ hl := Nat.mod_lt _ (Nat.two_pow_pos hl)
        dsimp only [leaf]; rcases hhl_rng with h | h <;> (rw [h] at h1 ⊢; omega)
      exact pack_wireHWots_w0 l leaf (p.ctrsHt lFin).toNat (by unfold D_LAYERS at hllt; omega)
        hleaf_lt (lt_trans (p.ctrsHt lFin).isLt (by decide))
    have hmem_s_s7 : ∀ a, s7.getMem a = s.getMem a := fun a => by
      rw [hmem7 a, hmem_s3_s6 a, hmem3 a, hmem2 a, hmem1 a]
    have hstBuf : Steps verifyImage s7 20 20 _ := symRun_reloc vrSymHtBuf vrIndepHtBuf hsubBuf s7 hpc7 trivial
    set s8 := vrSymHtBuf.res.st.toState s7
      (vrSymHtBuf.res.pc.eval s7 + (0x1000#64 + BitVec.ofNat 64 (4 * 173) - 0x1000#64))
    have hregs8 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s7 s8 := SymState.regsPreserved vrPresHtBuf s7 _
    have hpc8 : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 193) := by
      simp only [s8, SymState.toState_pc, vrSymHtBuf.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 173)) 0x50#64
    have hregs_s_s8 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x18, .x19, .x20, .x28, .x29] s s8 := by
      refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs8 (by decide))
      refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs7 (by decide))
      exact regsPreserved_mono hregs_s_s6 (by decide)
    have hs7_18 : s7.getReg .x18 = BitVec.ofNat 64 tree := by
      rw [hregs7 .x18 (by decide), hregs_s3_s6 .x18 (by decide), hs3_s2]
    have hs8_x5 : s8.getReg .x5 = 0#64 := by simp [s8, vrSymHtBuf.res, RegFile.get, E.eval]
    have hs8_x10 : s8.getReg .x10 = ADDR_HBUF := by simp [s8, vrSymHtBuf.res, RegFile.get, E.eval, ADDR_HBUF]
    have hs8_x11 : s8.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s8, vrSymHtBuf.res, RegFile.get, E.eval]
    have hs8_x12 : s8.getReg .x12 = ADDR_HOUT := by simp [s8, vrSymHtBuf.res, RegFile.get, E.eval, ADDR_HOUT]
    have hfEcall : fetch verifyImage s8 = some (.base .ECALL) := by
      rw [top_fetch_eq 193 _ hecall_code s8 hpc8, decode_ecall]
    have hvalid : hashArgumentsValid s8 = true :=
      hashArgumentsValid_of s8 ADDR_HBUF ADDR_HOUT 1 hs8_x10 hs8_x11 hs8_x12
        le_rfl (by decide) (by decide) (by decide) (by decide)
    have hhout7 : ∀ k < 4, s7.getMem (BitVec.ofNat 64 (0x1200 + 8 * k)) = curRoot.extractLsb' (64 * k) 64 := by
      intro k hk; rw [hmem_s_s7]
      simpa [show ADDR_HOUT = BitVec.ofNat 64 0x1200 by rfl, bv_ofNat_add] using hhout k hk
    have hquery : hashInput s8 = wireHWots l tree leaf (p.ctrsHt lFin).toNat curRoot := by
      rw [hashInput_eq_mkQuery s8 ADDR_HBUF 1 le_rfl hs8_x10 hs8_x11 (by decide) (by decide)]
      unfold wireHWots
      apply mkQuery_congr; intro j hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, hs7_x5, ↓reduceIte]
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, hs7_18, ↓reduceIte]
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
        simpa using hhout7 0 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
        simpa using hhout7 1 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
        simpa using hhout7 2 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
        simpa using hhout7 3 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          Nat.reduceEqDiff, ↓reduceIte]; rfl
    have hinp8 : InputsIntact s₀ s8 := by
      intro a ha
      have hne : ∀ k ∈ ([0x1000#64, 0x1008#64, 0x1010#64, 0x1018#64, 0x1020#64, 0x1028#64,
          0x1030#64, 0x1038#64] : List Word), a ≠ k := by
        intro k hk heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq] at ha; simp at ha)
      have hm : s8.getMem a = s7.getMem a := by
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval]
        simp [hne 0x1000#64 (by simp), hne 0x1008#64 (by simp), hne 0x1010#64 (by simp),
              hne 0x1018#64 (by simp), hne 0x1020#64 (by simp), hne 0x1028#64 (by simp),
              hne 0x1030#64 (by simp), hne 0x1038#64 (by simp)]
      rw [hm, hmem_s_s7 a, hinp a ha]
    have hPreSteps : Steps verifyImage s (3 + kH + 13 + 1 + 1 + 2 + 1 + 2 + 1 + 12 + 20)
        (3 + kH + 16 + 1 + 1 + 2 + 1 + 2 + 1 + 12 + 20) s8 :=
      Steps.of_eq ((((((((((hstH0.trans hstH1).trans hstAddr).trans hstLbu0).trans hstLbu1).trans hstSh1).trans hstLbu2).trans hstSh2).trans hstLbu3).trans hstHdr).trans hstBuf)
        (by omega) (by omega)
    have hPreHash := SimRun.steps_then hPreSteps (SimRun.of_hash hfEcall hs8_x5 hvalid hquery)
    -- 5. Unfold verifyHtLoop and bind hQuery (wireHWots ...) with V_ht/hiCap + decode_wots + check_hi_zero + ver_tree + loop!
    rw [verifyHtLoop_succ p.nodeLo p.hiBits p.ctrsHt rem' l remPos curRoot hl_eq hllt]
    let Pht2 : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
      InputsIntact s₀ t ∧
      c.steps ≤ 12140 + 12200 * rem' ∧
      c.cycles ≤ 78800 + 79000 * rem' ∧
      match res with
      | none => t.pc = VR_PC_ver_fail
      | some topRaw =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 217) ∧
          t.getReg .x14 = topRaw.extractLsb' 0 64 ∧
          t.getReg .x15 = topRaw.extractLsb' 64 64
    refine (SimRun.bind hPreHash (m₂ := 12140 + 12200 * rem') (P₂ := fun _ _ _ => Pht2)
      (fun sHash wAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
      subst hsHash_eq
      have hpcH : (writeHash s8 wAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 194) := by
        rw [writeHash_pc, hpc8, BitVec.add_assoc]; rfl
      have hwWords := writeHash_getMem_words s8 wAns
      rw [hs8_x12] at hwWords
      have hinpH : InputsIntact s₀ (writeHash s8 wAns) := fun a ha => by
        rw [writeHash_getMem_ne s8 wAns a
          (by rw [hs8_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha)
          (by rw [hs8_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha)
          (by rw [hs8_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha)
          (by rw [hs8_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha),
          hinp8 a ha]
      -- [194..201] set a2 = htV l and s9 = htHiCap l
      have hsH_s6 : (writeHash s8 wAns).getReg .x22 = BitVec.ofNat 64 l := by
        rw [writeHash_getReg, hregs_s_s8 .x22 (by decide), hs22]
      have hv_step : ∃ (kV : Nat) (sV : MachineState),
          kV ≤ 8 ∧ Steps verifyImage (writeHash s8 wAns) kV kV sV ∧
          sV.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 202) ∧
          sV.getReg .x12 = BitVec.ofNat 64 (htV l) ∧
          sV.getReg .x25 = BitVec.ofNat 64 (htHiCap l) ∧
          RegsPreserved [.x5, .x12, .x25] (writeHash s8 wAns) sV ∧
          (∀ a, sV.getMem a = (writeHash s8 wAns).getMem a) := by
        have hstV0 : Steps verifyImage (writeHash s8 wAns) 4 4 _ :=
          symRun_reloc vrSymHtV0 vrIndepHtV0 hsubV0 (writeHash s8 wAns) hpcH trivial
        set sVa := vrSymHtV0.res.st.toState (writeHash s8 wAns)
          (vrSymHtV0.res.pc.eval (writeHash s8 wAns) + (0x1000#64 + BitVec.ofNat 64 (4 * 194) - 0x1000#64))
        have hregsVa : RegsPreserved [.x5, .x12, .x25] (writeHash s8 wAns) sVa :=
          SymState.regsPreserved vrPresHtV0 _ _
        have hmemVa : ∀ a, sVa.getMem a = (writeHash s8 wAns).getMem a :=
          SymState.memEq_of_nil vrMemNilHtV0 _ _
        by_cases hl3 : l < 3
        · have hpcVa : sVa.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 202) := by
            simp only [sVa, SymState.toState_pc, vrSymHtV0.res, E.eval, CmpOp.eval, hsH_s6, hslt_l3,
              hl3, decide_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 194)) 0x20#64
          refine ⟨4, sVa, by omega, hstV0, hpcVa, ?_, ?_, hregsVa, hmemVa⟩
          · simp only [sVa, SymState.toState_getReg, vrSymHtV0.res, RegFile.get, E.eval]
            have h012 : l = 0 ∨ l = 1 ∨ l = 2 := by omega
            rcases h012 with rfl | rfl | rfl <;> rfl
          · simp [sVa, vrSymHtV0.res, RegFile.get, E.eval, htHiCap, hl3]
        · have hpcVa : sVa.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 198) := by
            simp only [sVa, SymState.toState_pc, vrSymHtV0.res, E.eval, CmpOp.eval, hsH_s6, hslt_l3,
              hl3, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 194)) 0x10#64
          have hstV1 : Steps verifyImage sVa 3 3 _ := symRun_reloc vrSymHtV1 vrIndepHtV1 hsubV1 sVa hpcVa trivial
          set sVb := vrSymHtV1.res.st.toState sVa
            (vrSymHtV1.res.pc.eval sVa + (0x1000#64 + BitVec.ofNat 64 (4 * 198) - 0x1000#64))
          have hregsVb : RegsPreserved [.x12, .x25] sVa sVb := SymState.regsPreserved vrPresHtV1 sVa _
          have hmemVb : ∀ a, sVb.getMem a = sVa.getMem a := SymState.memEq_of_nil vrMemNilHtV1 sVa _
          have hsVa_s6 : sVa.getReg .x22 = BitVec.ofNat 64 l := by rw [hregsVa .x22 (by decide), hsH_s6]
          have hsVa_t0 : sVa.getReg .x5 = 3#64 := by simp [sVa, vrSymHtV0.res, RegFile.get, E.eval]
          by_cases hl_eq3 : l = 3
          · subst hl_eq3
            have hpcVb : sVb.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 202) := by
              simp only [sVb, SymState.toState_pc, vrSymHtV1.res, E.eval, CmpOp.eval, hsVa_s6, hsVa_t0,
                show (BitVec.ofNat 64 3 == 3#64) = true by decide, ↓reduceIte]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 198)) 0x10#64
            refine ⟨7, sVb, by omega, hstV0.trans hstV1, hpcVb, ?_, ?_,
              RegsPreserved.trans_same hregsVa (regsPreserved_mono hregsVb (by decide)),
              fun a => (hmemVb a).trans (hmemVa a)⟩
            · simp [sVb, vrSymHtV1.res, RegFile.get, E.eval, htV]
            · simp [sVb, vrSymHtV1.res, RegFile.get, E.eval, htHiCap]
          · have hl4 : l = 4 := by unfold D_LAYERS at hllt; omega
            subst hl4
            have hpcVb : sVb.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 201) := by
              simp only [sVb, SymState.toState_pc, vrSymHtV1.res, E.eval, CmpOp.eval, hsVa_s6, hsVa_t0,
                show (BitVec.ofNat 64 4 == 3#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 198)) 0xc#64
            have hstV2 : Steps verifyImage sVb 1 1 _ := symRun_reloc vrSymHtV2 vrIndepHtV2 hsubV2 sVb hpcVb trivial
            set sVc := vrSymHtV2.res.st.toState sVb
              (vrSymHtV2.res.pc.eval sVb + (0x1000#64 + BitVec.ofNat 64 (4 * 201) - 0x1000#64))
            have hregsVc : RegsPreserved [.x12] sVb sVc := SymState.regsPreserved vrPresHtV2 sVb _
            have hmemVc : ∀ a, sVc.getMem a = sVb.getMem a := SymState.memEq_of_nil vrMemNilHtV2 sVb _
            refine ⟨8, sVc, le_rfl, (hstV0.trans hstV1).trans hstV2, ?_, ?_, ?_,
              RegsPreserved.trans_same (RegsPreserved.trans_same hregsVa (regsPreserved_mono hregsVb (by decide)))
                (regsPreserved_mono hregsVc (by decide)),
              fun a => (hmemVc a).trans ((hmemVb a).trans (hmemVa a))⟩
            · simp only [sVc, SymState.toState_pc, vrSymHtV2.res, E.eval]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 201)) 4#64
            · simp [sVc, vrSymHtV2.res, RegFile.get, E.eval, htV]
            · rw [hregsVc .x25 (by decide)]; simp [sVb, vrSymHtV1.res, RegFile.get, E.eval, htHiCap]
      obtain ⟨kV, sV, hkV, hstV, hpcV, hsV_a2, hsV_s9, hregsV, hmemV⟩ := hv_step
      -- [202] jal ra, decode_wots
      have hfJalDw : fetch verifyImage sV = some (.base (.JAL .x1 0x48c#21)) := by
        rw [top_fetch_eq 202 _ hjal_dw sV hpcV, decode_jal_dw]
      have hstJalDw := Steps.of_jal_ra hfJalDw
      set s9 := (sV.setReg .x1 (sV.pc + 4#64)).setPC (sV.pc + signExtend21 0x48c#21)
      have hpc9 : s9.pc = VR_PC_decode_wots := by
        change sV.pc + signExtend21 0x48c#21 = _; rw [hpcV]; decide
      have hs9_ra : s9.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 203) := by
        dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpcV]; decide
      have hs9_a2 : s9.getReg .x12 = BitVec.ofNat 64 (htV l) := by
        dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hsV_a2]
      obtain ⟨kDw, cDw, s10, hkDw, hcDw, hstDw, hpc10', hdwPost, hregs10, hmem10⟩ :=
        decodeWots_spec codeAt_decodeWots_verify l wAns s9 hpc9 hs9_a2
          (by dsimp only [s9]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemV]; exact hwWords.1)
          (by dsimp only [s9]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemV]; exact hwWords.2.1)
          (by dsimp only [s9]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemV]; exact hwWords.2.2.1)
          (by dsimp only [s9]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemV]; exact hwWords.2.2.2)
      have hpc10 : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 203) := by rw [hpc10', hs9_ra]; decide
      -- [203] vrBlkHtDwChk
      have hstDwChk : Steps verifyImage s10 1 1 _ :=
        symRun_reloc vrSymHtDwChk vrIndepHtDwChk hsubDwChk s10 hpc10 trivial
      set s11 := vrSymHtDwChk.res.st.toState s10
        (vrSymHtDwChk.res.pc.eval s10 + (0x1000#64 + BitVec.ofNat 64 (4 * 203) - 0x1000#64))
      have hregs11 : RegsPreserved [] s10 s11 := SymState.regsPreserved vrPresHtDwChk s10 _
      have hmem11 : ∀ a, s11.getMem a = s10.getMem a := SymState.memEq_of_nil vrMemNilHtDwChk s10 _
      have hinp11 : InputsIntact s₀ s11 := fun a ha => by
        rw [hmem11 a, hmem10 a (by simp [decodeWotsMem]; omega)]
        dsimp only [s9]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemV a, hinpH a ha]
      have hstTo11 : Steps verifyImage (writeHash s8 wAns) (kV + 1 + kDw + 1) (kV + 1 + cDw + 1) s11 :=
        Steps.of_eq (((hstV.trans hstJalDw).trans hstDw).trans hstDwChk) (by omega) (by omega)
      cases hdw : decodeWots l wAns with
      | none =>
        rw [hdw] at hdwPost
        have hpc11 : s11.pc = VR_PC_ver_fail := by
          simp only [s11, SymState.toState_pc, vrSymHtDwChk.res, E.eval, CmpOp.eval, hdwPost,
            beq_self_eq_true, ↓reduceIte, VR_PC_ver_fail]; decide
        refine (SimRun.of_steps_val (none : Option (BitVec 256)) hstTo11).conseq
          (m₂ := 12140 + 12200 * rem') (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hinp11, by dsimp only; omega, by dsimp only; omega, hpc11⟩
      | some vHt =>
        rw [hdw] at hdwPost
        obtain ⟨hs10_a0, hs10_a1, hdig10⟩ := hdwPost
        have hpc11 : s11.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 204) := by
          simp only [s11, SymState.toState_pc, vrSymHtDwChk.res, E.eval, CmpOp.eval, hs10_a0,
            show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 203)) 4#64
        -- [204..207] vrBlkHtChzPre + jal ra, check_hi_zero + vrBlkHtChzChk
        have hstChzPre : Steps verifyImage s11 2 2 _ :=
          symRun_reloc vrSymHtChzPre vrIndepHtChzPre hsubChzPre s11 hpc11 trivial
        set s12 := vrSymHtChzPre.res.st.toState s11
          (vrSymHtChzPre.res.pc.eval s11 + (0x1000#64 + BitVec.ofNat 64 (4 * 204) - 0x1000#64))
        have hregs12 : RegsPreserved [.x10, .x11] s11 s12 := SymState.regsPreserved vrPresHtChzPre s11 _
        have hmem12 : ∀ a, s12.getMem a = s11.getMem a := SymState.memEq_of_nil vrMemNilHtChzPre s11 _
        have hpc12 : s12.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 206) := by
          simp only [s12, SymState.toState_pc, vrSymHtChzPre.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 204)) 8#64
        have hregs_H_s11 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x25, .x28, .x29, .x30, .x31]
            (writeHash s8 wAns) s11 := by
          refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs11 (by decide))
          refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs10 (by decide))
          refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
          refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) sV _)
          exact regsPreserved_mono hregsV (by decide)
        have hs11_23 : s11.getReg .x23 = BitVec.ofNat 64 (htChainHiBase l) := by
          rw [hregs_H_s11 .x23 (by decide), writeHash_getReg, hregs_s_s8 .x23 (by decide), hs23]
        have hs11_25 : s11.getReg .x25 = BitVec.ofNat 64 (htHiCap l) := by
          rw [hregs11 .x25 (by simp), hregs10 .x25 (by decide)]
          dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hsV_s9]
        have hs11_11 : s11.getReg .x11 = BitVec.ofNat 64 (wotsOddCount vHt) := by
          rw [hregs11 .x11 (by simp), hs10_a1]
        have hfJalChz : fetch verifyImage s12 = some (.base (.JAL .x1 0x5d8#21)) := by
          rw [top_fetch_eq 206 _ hjal_chz s12 hpc12, decode_jal_chz2]
        have hstJalChz := Steps.of_jal_ra hfJalChz
        set s13 := (s12.setReg .x1 (s12.pc + 4#64)).setPC (s12.pc + signExtend21 0x5d8#21)
        have hpc13 : s13.pc = VR_PC_check_hi_zero := by
          change s12.pc + signExtend21 0x5d8#21 = _; rw [hpc12]; decide
        have hs13_ra : s13.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 207) := by
          dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc12]; decide
        set vf : Nat → Nat := fun ci => if h : ci < HT_L then (vHt ⟨ci, h⟩).val else 0
        have hodd_eq : oddPrefix vf HT_L = wotsOddCount vHt := (wotsOddCount_eq_oddPrefix vHt).symm
        have hodd_le : oddPrefix vf HT_L ≤ htHiCap l := by
          rw [hodd_eq]
          exact wotsOddCount_le_htHiCap hllt ((decodeWots_some_iff l wAns vHt).mp hdw).2.2.2.1 ((decodeWots_some_iff l wAns vHt).mp hdw).2.2.2.2
        have hinp13 : InputsIntact s₀ s13 := fun a ha => by
          dsimp only [s13]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem12 a, hinp11 a ha]
        obtain ⟨kChz, s14, hkChz, hstChz, hpc14', hs14_a0, hregs14, hmem14⟩ :=
          checkHiZero_spec codeAt_checkHiZero_verify p.hiBits (htChainHiBase l) (oddPrefix vf HT_L) (htHiCap l)
            hodd_le (htChainHiBase_bound l hllt) s13 hpc13
            (by dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
                simp only [s12, SymState.toState_getReg, vrSymHtChzPre.res, RegFile.get, E.eval, BinOp.eval,
                  hs11_23, hs11_11, hodd_eq, bv_ofNat_add])
            (by dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
                simp only [s12, SymState.toState_getReg, vrSymHtChzPre.res, RegFile.get, E.eval, BinOp.eval,
                  hs11_23, hs11_25, bv_ofNat_add])
            (fun b hb => hinp13.sigHiBitAt hb (hhi₀ b hb))
        have hkChz_le : kChz ≤ 147 := by
          have hcap : htHiCap l ≤ 12 := (by decide : ∀ k < 5, htHiCap k ≤ 12) l hllt
          omega
        have hpc14 : s14.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 207) := by rw [hpc14', hs13_ra]; decide
        have hstChzChk : Steps verifyImage s14 1 1 _ :=
          symRun_reloc vrSymHtChzChk vrIndepHtChzChk hsubChzChk s14 hpc14 trivial
        set s15 := vrSymHtChzChk.res.st.toState s14
          (vrSymHtChzChk.res.pc.eval s14 + (0x1000#64 + BitVec.ofNat 64 (4 * 207) - 0x1000#64))
        have hregs15 : RegsPreserved [] s14 s15 := SymState.regsPreserved vrPresHtChzChk s14 _
        have hmem15 : ∀ a, s15.getMem a = s14.getMem a := SymState.memEq_of_nil vrMemNilHtChzChk s14 _
        have hinp15 : InputsIntact s₀ s15 := fun a ha => by rw [hmem15 a, hmem14 a, hinp13 a ha]
        have hstTo15 : Steps verifyImage (writeHash s8 wAns)
            (kV + 1 + kDw + 1 + 2 + 1 + kChz + 1) (kV + 1 + cDw + 1 + 2 + 1 + kChz + 1) s15 :=
          Steps.of_eq ((((hstTo11.trans hstChzPre).trans hstJalChz).trans hstChz).trans hstChzChk)
            (by omega) (by omega)
        dsimp only at *
        cases hchz : checkHiZero p.hiBits (htChainHiBase l) (oddPrefix vf HT_L) (htHiCap l) with
        | false =>
          rw [hchz] at hs14_a0
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hpc15 : s15.pc = VR_PC_ver_fail := by
            simp only [s15, SymState.toState_pc, vrSymHtChzChk.res, E.eval, CmpOp.eval, hs14_a0,
              Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, VR_PC_ver_fail]; decide
          refine (SimRun.of_steps_val (none : Option (BitVec 256)) hstTo15).conseq
            (m₂ := 12140 + 12200 * rem') (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          exact ⟨hinp15, by dsimp only; omega, by dsimp only; omega, hpc15⟩
        | true =>
          rw [hchz] at hs14_a0
          simp only [↓reduceIte]
          have hpc15 : s15.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 208) := by
            simp only [s15, SymState.toState_pc, vrSymHtChzChk.res, E.eval, CmpOp.eval, hs14_a0,
              ↓reduceIte, show (1#64 == 0#64) = false by decide, Bool.false_eq_true]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 207)) 4#64
          -- [208..211] vrBlkHtCallP + jal ra, ver_tree
          have hstCP : Steps verifyImage s15 3 3 _ :=
            symRun_reloc vrSymHtCallP vrIndepHtCallP hsubCallP s15 hpc15 trivial
          set s16 := vrSymHtCallP.res.st.toState s15
            (vrSymHtCallP.res.pc.eval s15 + (0x1000#64 + BitVec.ofNat 64 (4 * 208) - 0x1000#64))
          have hregs16 : RegsPreserved [.x8, .x9, .x10] s15 s16 := SymState.regsPreserved vrPresHtCallP s15 _
          have hmem16 : ∀ a, s16.getMem a = s15.getMem a := SymState.memEq_of_nil vrMemNilHtCallP s15 _
          have hpc16 : s16.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 211) := by
            simp only [s16, SymState.toState_pc, vrSymHtCallP.res, E.eval]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 208)) 0xc#64
          have hfJalVt : fetch verifyImage s16 = some (.base (.JAL .x1 0x040#21)) := by
            rw [top_fetch_eq 211 _ hjal_vt s16 hpc16, decode_jal_vt2]
          have hstJalVt := Steps.of_jal_ra hfJalVt
          set s17 := (s16.setReg .x1 (s16.pc + 4#64)).setPC (s16.pc + signExtend21 0x040#21)
          have hpc17 : s17.pc = VR_PC_ver_tree := by
            change s16.pc + signExtend21 0x040#21 = _; rw [hpc16]; decide
          have hs17_ra : s17.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 212) := by
            dsimp only [s17]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc16]; decide
          have hregs_s11_s17 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11] s11 s17 := by
            refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
            refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s16 _)
            refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs16 (by decide))
            refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs15 (by decide))
            refine RegsPreserved.trans_same ?_ (regsPreserved_mono hregs14 (by decide))
            refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
            refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s12 _)
            exact regsPreserved_mono hregs12 (by decide)
          have hregs_H_s17 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x25, .x28, .x29, .x30, .x31]
              (writeHash s8 wAns) s17 :=
            RegsPreserved.trans_same (regsPreserved_mono hregs_H_s11 (by decide))
              (regsPreserved_mono hregs_s11_s17 (by decide))
          have hmem_s10_s17 : ∀ a, s17.getMem a = s10.getMem a := fun a => by
            dsimp only [s17]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem16 a, hmem15 a, hmem14 a]
            dsimp only [s13]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem12 a, hmem11 a]
          have hinp17 : InputsIntact s₀ s17 := fun a ha => by
            dsimp only [s17]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem16 a, hinp15 a ha]
          have hs15_22 : s15.getReg .x22 = BitVec.ofNat 64 l := by
            rw [hregs15 .x22 (by simp), hregs14 .x22 (by decide)]
            dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hregs12 .x22 (by decide), hregs_H_s11 .x22 (by decide), hsH_s6]
          have hs15_23 : s15.getReg .x23 = BitVec.ofNat 64 (htChainHiBase l) := by
            rw [hregs15 .x23 (by simp), hregs14 .x23 (by decide)]
            dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
              hregs12 .x23 (by decide), hs11_23]
          have hs17_sp : s17.getReg .x2 = SP_INIT := by
            rw [hregs_H_s17 .x2 (by decide), writeHash_getReg, hregs_s_s8 .x2 (by decide), hsp]
          have hs17_s2 : s17.getReg .x18 = BitVec.ofNat 64 tree := by
            rw [hregs_H_s17 .x18 (by decide), writeHash_getReg, hregs8 .x18 (by decide), hs7_18]
          have hs17_s3 : s17.getReg .x19 = BitVec.ofNat 64 hl := by
            rw [hregs_H_s17 .x19 (by decide), writeHash_getReg, hregs8 .x19 (by decide),
                hregs7 .x19 (by decide), hregs_s3_s6 .x19 (by decide), hregs3 .x19 (by decide), hs2_s3]
          have hs17_s4 : s17.getReg .x20 = BitVec.ofNat 64 leaf := by
            rw [hregs_H_s17 .x20 (by decide), writeHash_getReg, hregs8 .x20 (by decide),
                hregs7 .x20 (by decide), hs6_s4]
          have hs17_s5 : s17.getReg .x21 = BitVec.ofNat 64 (htSigBase l) := by
            rw [hregs_H_s17 .x21 (by decide), writeHash_getReg, hregs_s_s8 .x21 (by decide), hs21]
          have hs17_s6 : s17.getReg .x22 = BitVec.ofNat 64 l := by
            rw [hregs_H_s17 .x22 (by decide), hsH_s6]
          have hs17_s7 : s17.getReg .x23 = BitVec.ofNat 64 (htChainHiBase l) := by
            rw [hregs_H_s17 .x23 (by decide), writeHash_getReg, hregs_s_s8 .x23 (by decide), hs23]
          have hs17_s9 : s17.getReg .x25 = BitVec.ofNat 64 (htHiCap l) := by
            rw [hregs_s11_s17 .x25 (by decide), hs11_25]
          have hleaf_lt : leaf < 4096 := by
            have h1 : remPos % 2 ^ hl < 2 ^ hl := Nat.mod_lt _ (Nat.two_pow_pos hl)
            dsimp only [leaf]; rcases hhl_rng with h | h <;> (rw [h] at h1 ⊢; omega)
          have hchBound : htChainHiBase l + oddPrefix vf (treeL false l) ≤ HI_BITS := by
            have hcb := htChainHiBase_bound l hllt
            simp only [treeL, Bool.false_eq_true, ↓reduceIte]; omega
          have hvt := verTree_spec false l tree hl leaf (htSigBase l) (htChainHiBase l) vf p.nodeLo p.hiBits
            hllt (by omega) (by omega) hleaf_lt
            (by simpa [treeL, hl] using htSigBase_bound l hllt) hchBound
            (fun ci hci => by
              simp only [treeL, treeMaxStep, Bool.false_eq_true, ↓reduceIte] at hci ⊢
              simp only [vf, hci, ↓reduceDIte]
              have := (vHt ⟨ci, hci⟩).isLt; unfold HT_W at *; omega)
            s17 hpc17
            (by dsimp only [s17]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
                simp [s16, vrSymHtCallP.res, RegFile.get, E.eval])
            (by dsimp only [s17]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
                simp [s16, vrSymHtCallP.res, RegFile.get, E.eval, hs15_22])
            hs17_s2 hs17_s3 hs17_s4 hs17_s5
            (by dsimp only [s17]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
                simp [s16, vrSymHtCallP.res, RegFile.get, E.eval, hs15_23])
            (by rw [hs17_sp]; exact sp_init_al)
            (by rw [hs17_sp]; exact sp_init_lo)
            (by rw [hs17_sp]; exact sp_init_hi)
            (fun ci hci => by
              simp only [treeL, Bool.false_eq_true, ↓reduceIte] at hci
              have hgb : s17.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s10.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
                unfold MachineState.getByte; rw [hmem_s10_s17]
              rw [hgb, hdig10 ⟨ci, hci⟩]; simp only [vf, hci, ↓reduceDIte])
            (fun k => hinp17.sigNodeLoAt k.isLt (hnodeLo₀ k))
            (fun b hb => hinp17.sigHiBitAt hb (hhi₀ b hb))
          have hsumV : (∑ ci ∈ Finset.range (treeL false l), vf ci) = htV l := by
            simpa [treeL] using wots_vf_sum hdw
          have hvtSteps_le : verTreeMaxSteps false l hl (∑ ci ∈ Finset.range (treeL false l), vf ci) ≤ 11690 := by
            rw [hsumV]; exact (by decide : ∀ k < 5, verTreeMaxSteps false k (htHeight k) (htV k) ≤ 11690) l hllt
          have hvtCyc_le : verTreeMaxCycles false l hl (∑ ci ∈ Finset.range (treeL false l), vf ci) ≤ 77740 := by
            rw [hsumV]; exact (by decide : ∀ k < 5, verTreeMaxCycles false k (htHeight k) (htV k) ≤ 77740) l hllt
          have hPreVt := SimRun.steps_then (Steps.of_eq ((hstTo15.trans hstCP).trans hstJalVt) (by rfl) (by rfl)) hvt
          let postOut (u : MachineState) : MachineState :=
            vrSymHtPost.res.st.toState u (vrSymHtPost.res.pc.eval u + (0x1000#64 + BitVec.ofNat 64 (4 * 212) - 0x1000#64))
          have hVtPost := SimRun.then_steps hPreVt (k := 5) (cyc := 5) (f := postOut)
            (fun u nextRoot _ ⟨_, ⟨hpcU', _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _⟩ _ => by
              have hpcU : u.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 212) := by
                rw [hpcU', hs17_ra]; decide
              exact symRun_reloc vrSymHtPost vrIndepHtPost hsubPost u hpcU trivial)
          let PhtRec : MachineState → Option (BitVec 256) → ExecCost → Prop := fun t res c =>
            InputsIntact s₀ t ∧
            c.steps ≤ 12200 * rem' ∧
            c.cycles ≤ 79000 * rem' ∧
            match res with
            | none => t.pc = VR_PC_ver_fail
            | some topRaw =>
                t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 217) ∧
                t.getReg .x14 = topRaw.extractLsb' 0 64 ∧
                t.getReg .x15 = topRaw.extractLsb' 64 64
          refine (SimRun.bind hVtPost (m₂ := 12200 * rem') (P₂ := fun _ _ _ => PhtRec)
            (fun sPost nextRoot _ ⟨u, _, ⟨_, ⟨_, hu14, hu15, _, hu21, huH0, huH1, huH2, huH3, hregU, hmemU, _, _⟩, _, _⟩, _, hsPost, _⟩ _ => by
              subst hsPost
              have hregsPost : RegsPreserved [.x5, .x22, .x23, .x26] u (postOut u) :=
                SymState.regsPreserved vrPresHtPost u _
              have hmemPost : ∀ a, (postOut u).getMem a = u.getMem a :=
                SymState.memEq_of_nil vrMemNilHtPost u _
              have hu2 : u.getReg .x2 = SP_INIT := by rw [hregU .x2 (by decide), hs17_sp]
              have hu18 : u.getReg .x18 = BitVec.ofNat 64 tree := by rw [hregU .x18 (by decide), hs17_s2]
              have hu22 : u.getReg .x22 = BitVec.ofNat 64 l := by rw [hregU .x22 (by decide), hs17_s6]
              have hu23 : u.getReg .x23 = BitVec.ofNat 64 (htChainHiBase l) := by rw [hregU .x23 (by decide), hs17_s7]
              have hu25 : u.getReg .x25 = BitVec.ofNat 64 (htHiCap l) := by rw [hregU .x25 (by decide), hs17_s9]
              have hu21' : u.getReg .x21 = BitVec.ofNat 64 (htSigBase (l + 1)) := by
                rw [hu21]; simp only [treeL, Bool.false_eq_true, ↓reduceIte, hl, htSigBase_step l hllt]
              have hpost_23 : (postOut u).getReg .x23 = BitVec.ofNat 64 (htChainHiBase (l + 1)) := by
                simp only [postOut, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval,
                  hu23, hu25, bv_ofNat_add, htChainHiBase_step l hllt]
              have hinpPost : InputsIntact s₀ (postOut u) := fun a ha => by
                rw [hmemPost a]
                rw [hs17_sp] at hmemU
                have hspN : SP_INIT.toNat = MEMORY_BYTES := by decide
                rw [hmemU a (fun rng hrng => by
                  simp only [verTreeMem, hspN, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl | rfl | rfl <;> omega),
                  hinp17 a ha]
              have hhoutPost : HoutValid nextRoot (postOut u) := by
                intro k hk
                rw [hmemPost]
                have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                rcases hc with rfl | rfl | rfl | rfl
                · simpa using huH0
                · exact huH1
                · exact huH2
                · exact huH3
              have hslt : BitVec.slt (BitVec.ofNat 64 (l + 1)) 5#64 = decide (l + 1 < 5) :=
                bv_ofNat_slt_small (by omega) (by decide)
              cases rem' with
              | zero =>
                have hl4 : l = 4 := by unfold D_LAYERS at hlrem; omega
                have hpcEnd : (postOut u).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 217) := by
                  simp only [postOut, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                    hu22, bv_ofNat_add, hl4]
                  decide
                refine (SimRun.of_steps_val _ (Steps.refl (postOut u))).conseq (m₂ := 0) (by omega) ?_
                rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
                refine ⟨hinpPost, by simp, by simp, hpcEnd, ?_, ?_⟩
                · rw [hregsPost .x14 (by decide), hu14, nodeLo0_ansNodeParity]
                · rw [hregsPost .x15 (by decide), hu15, nodeLo1_ansNodeParity]
              | succ rem'' =>
                have hl_lt4 : l + 1 < 5 := by unfold D_LAYERS at hlrem; omega
                have hpcLoop : (postOut u).pc = VR_PC_ver_ht_loop := by
                  simp only [postOut, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                    hu22, bv_ofNat_add, hslt, hl_lt4, decide_true, ↓reduceIte, VR_PC_ver_ht_loop]
                  exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 212)) 0xfffffffffffffed0#64
                exact ih (l + 1) tree nextRoot (postOut u) (by omega) (by omega) htree_lt hpcLoop
                  (by rw [hregsPost .x2 (by decide), hu2])
                  (by rw [hregsPost .x21 (by decide), hu21'])
                  (by simp only [postOut, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval,
                        BinOp.eval, hu22, bv_ofNat_add])
                  hpost_23
                  (by simp only [postOut, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, hu18])
                  hhoutPost hinpPost)).conseq (m₂ := 12140 + 12200 * rem') (by omega) ?_
          rintro t res c ⟨sPost, nextRoot, c1, c2, ⟨u, cA, ⟨cV, ⟨_, _, _, _, _, _, _, _, _, _, _, hstV, hcyV⟩, _, rfl⟩, _, _, rfl⟩, _,
            ⟨hi, hst2, hcy2, hm⟩, _, rfl⟩ _
          refine ⟨hi, ?_, ?_, hm⟩
          · simp only [ExecCost.add] at *; omega
          · simp only [ExecCost.add] at *; omega)).conseq (m₂ := 12200 * (rem' + 1)) (by omega) ?_
    rintro t res c ⟨sHash, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hi, hst2, hcy2, hm⟩, _, rfl⟩ _
    refine ⟨hi, ?_, ?_, hm⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES] at *; omega

/-! ============================================================================
    SECTION 8: Master Lockstep Simulation (`verify_execSim`) & Certificate Theorems
    ============================================================================ -/

/-- Phase 6 (`0x1364..0x1388`): final 128-bit PK check (or immediate fail when `htRes = none`). -/
private theorem verify_phase6_pk (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (htRes : Option (BitVec 256)) (s14 : MachineState)
    (hinp14 : InputsIntact s₀ s14)
    (hmatch14 : match htRes with
      | none => s14.pc = VR_PC_ver_fail
      | some topRaw =>
          s14.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 217) ∧
          s14.getReg .x14 = topRaw.extractLsb' 0 64 ∧
          s14.getReg .x15 = topRaw.extractLsb' 64 64) :
    SimRun verifyImage s14
      (match htRes with
       | none => pure none
       | some topRaw => if topRaw.extractLsb' 0 128 = pk then pure (some ()) else pure none) 6
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles ≤ 6) := by
  have hsubPk0 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 217)) vrBlkPk0 :=
    CodeAt.sub codeAt_verifyTop 217 3 (by rw [verifyTopCode_len]; decide)
  have hsubPk1 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 220)) vrBlkPk1 :=
    CodeAt.sub codeAt_verifyTop 220 1 (by rw [verifyTopCode_len]; decide)
  have hsubOk : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 221)) vrBlkOk :=
    CodeAt.sub codeAt_verifyTop 221 2 (by rw [verifyTopCode_len]; decide)
  have hecallOk_code : verifyTopCode[223]? = some 0x00000073#32 := rfl
  cases htRes with
  | none =>
    refine (verFail_simRun s14 hmatch14).conseq (m₂ := 6) (by omega) ?_
    rintro t res c ⟨rfl, hf, hx5, hx10, rfl⟩ _
    exact ⟨hf, hx5, by simp [hx10], by simp⟩
  | some topRaw =>
    obtain ⟨hpc14, hs14_14, hs14_15⟩ := hmatch14
    have hstPk0 : Steps verifyImage s14 3 3 _ :=
      symRun_reloc vrSymPk0 vrIndepPk0 hsubPk0 s14 hpc14 trivial
    set s15 := vrSymPk0.res.st.toState s14
      (vrSymPk0.res.pc.eval s14 + (0x1000#64 + BitVec.ofNat 64 (4 * 217) - 0x1000#64))
    have hregs15 : RegsPreserved [.x5, .x6] s14 s15 := SymState.regsPreserved vrPresPk0 s14 _
    have hpk0 : s14.getMem 0x20#64 = pk.extractLsb' 0 64 := by
      rw [hinp14 0x20#64 (by decide)]
      simpa [LAYOUT_PK] using hpk₀ 0 (by decide)
    have hpk1 : s14.getMem 0x28#64 = pk.extractLsb' 64 64 := by
      rw [hinp14 0x28#64 (by decide)]
      simpa [LAYOUT_PK] using hpk₀ 1 (by decide)
    have hs15_x6 : s15.getReg .x6 = pk.extractLsb' 64 64 := by
      simp only [s15, SymState.toState_getReg, vrSymPk0.res, RegFile.get, E.eval, hpk1]
    have hs15_15 : s15.getReg .x15 = topRaw.extractLsb' 64 64 := by
      rw [hregs15 .x15 (by decide), hs14_15]
    by_cases hlo0 : topRaw.extractLsb' 0 64 = pk.extractLsb' 0 64
    · have hpc15 : s15.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 220) := by
        simp only [s15, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval,
          hs14_14, hpk0, hlo0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 217)) 0xc#64
      have hstPk1 : Steps verifyImage s15 1 1 _ :=
        symRun_reloc vrSymPk1 vrIndepPk1 hsubPk1 s15 hpc15 trivial
      set s16 := vrSymPk1.res.st.toState s15
        (vrSymPk1.res.pc.eval s15 + (0x1000#64 + BitVec.ofNat 64 (4 * 220) - 0x1000#64))
      by_cases hlo1 : topRaw.extractLsb' 64 64 = pk.extractLsb' 64 64
      · have hpk_eq : topRaw.extractLsb' 0 128 = pk := (raw256_extract128_eq_iff topRaw pk).mpr ⟨hlo0, hlo1⟩
        simp only [hpk_eq, ↓reduceIte]
        have hpc16 : s16.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 221) := by
          simp only [s16, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval,
            hs15_15, hs15_x6, hlo1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 220)) 4#64
        have hstOk : Steps verifyImage s16 2 2 _ :=
          symRun_reloc vrSymOk vrIndepOk hsubOk s16 hpc16 trivial
        set s17 := vrSymOk.res.st.toState s16
          (vrSymOk.res.pc.eval s16 + (0x1000#64 + BitVec.ofNat 64 (4 * 221) - 0x1000#64))
        have hpc17 : s17.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 223) := by
          simp only [s17, SymState.toState_pc, vrSymOk.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 221)) 8#64
        refine (SimRun.of_steps_val (some ()) ((hstPk0.trans hstPk1).trans hstOk)).conseq le_rfl ?_
        rintro _ _ _ ⟨rfl, rfl, rfl⟩ _
        refine ⟨by rw [top_fetch_eq 223 _ hecallOk_code s17 hpc17, decode_ecall],
          by simp [s17, vrSymOk.res, RegFile.get, E.eval],
          by simp [s17, vrSymOk.res, RegFile.get, E.eval], by omega⟩
      · have hpk_ne : topRaw.extractLsb' 0 128 ≠ pk := fun h => hlo1 ((raw256_extract128_eq_iff topRaw pk).mp h).2
        simp only [hpk_ne, ↓reduceIte]
        have hpc16 : s16.pc = VR_PC_ver_fail := by
          have hbne : (topRaw.extractLsb' 64 64 != pk.extractLsb' 64 64) = true := bne_iff_ne.mpr hlo1
          simp only [s16, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval,
            hs15_15, hs15_x6, hbne, ↓reduceIte, VR_PC_ver_fail]; decide
        refine (SimRun.steps_then (hstPk0.trans hstPk1) (verFail_simRun s16 hpc16)).conseq (m₂ := 6) (by omega) ?_
        rintro t res c ⟨cF, ⟨rfl, hf, hx5, hx10, rfl⟩, _, rfl⟩ _
        exact ⟨hf, hx5, by simp [hx10], by simp [ExecCost.add]⟩
    · have hpk_ne : topRaw.extractLsb' 0 128 ≠ pk := fun h => hlo0 ((raw256_extract128_eq_iff topRaw pk).mp h).1
      simp only [hpk_ne, ↓reduceIte]
      have hpc15 : s15.pc = VR_PC_ver_fail := by
        have hbne : (topRaw.extractLsb' 0 64 != pk.extractLsb' 0 64) = true := bne_iff_ne.mpr hlo0
        simp only [s15, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval,
          hs14_14, hpk0, hbne, ↓reduceIte, VR_PC_ver_fail]; decide
      refine (SimRun.steps_then hstPk0 (verFail_simRun s15 hpc15)).conseq (m₂ := 6) (by omega) ?_
      rintro t res c ⟨cF, ⟨rfl, hf, hx5, hx10, rfl⟩, _, rfl⟩ _
      exact ⟨hf, hx5, by simp [hx10], by simp [ExecCost.add]⟩

/-- Phases 4 + 5 + 6 combined: `wireForestRoot` -> `verifyHtLoop` -> final PK check. -/
private theorem verify_tail_fr_to_pk (s₀ : MachineState) (pk : PublicKey) (sig : Bytes S_BYTES) (p : ParsedSig)
    (hdec : decodeSig sig = some p)
    (hsigBytes₀ : ∀ i < S_BYTES, s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + i)) = sig.extractLsb' (8 * i) 8)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hnodeLo₀ : ∀ k : Fin TOTAL_NODES, SigNodeLoAt s₀ k.val (p.nodeLo k))
    (hhi₀ : ∀ b < HI_BITS, SigHiBitAt s₀ b (p.hiBits.getLsbD b))
    (pos : Nat) (hpos : pos < 2 ^ 43)
    (wctRes : Option (List Node))
    (s12 : MachineState)
    (hinp12 : InputsIntact s₀ s12)
    (hmatch12 : match wctRes with
      | none => s12.pc = VR_PC_ver_fail
      | some treeRoots =>
          s12.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 97) ∧
          s12.getReg .x2 = SP_INIT ∧
          s12.getReg .x21 = BitVec.ofNat 64 68 ∧
          s12.getReg .x23 = BitVec.ofNat 64 58 ∧
          s12.getReg .x26 = BitVec.ofNat 64 pos ∧
          s12.getReg .x27 = BitVec.ofNat 64 (hiMaskOf treeRoots) ∧
          treeRoots.length = WCT_K ∧
          (∀ k (hk : k < treeRoots.length),
            s12.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 treeRoots[k] ∧
            s12.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 treeRoots[k])) :
    SimRun verifyImage s12
      (match wctRes with
       | none => pure none
       | some treeRoots => do
           let frAns ← hQuery (wireForestRoot pos treeRoots)
           let htRes ← verifyHtLoop p.nodeLo p.hiBits p.ctrsHt D_LAYERS pos frAns
           match htRes with
           | none => pure none
           | some topRaw => if topRaw.extractLsb' 0 128 = pk then pure (some ()) else pure none)
      61051
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles ≤ 395400) := by
  cases wctRes with
  | none =>
    refine (verFail_simRun s12 hmatch12).conseq (m₂ := 61051) (by omega) ?_
    rintro t res c ⟨rfl, hf, hx5, hx10, rfl⟩ _
    exact ⟨hf, hx5, by simp [hx10], by simp⟩
  | some treeRoots =>
    obtain ⟨hpc12, hsp12, hs12_21, hs12_23, hs12_26, hs12_27, hlenTR, hfroot12⟩ := hmatch12
    have hFrRun := verForestRoot_spec s₀ pos treeRoots hpos hlenTR s12 hpc12
      hsp12 hs12_21 hs12_23 hs12_26 hs12_27 hinp12 hfroot12
    let Ppk : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
      cost.cycles ≤ 6
    let PhtPk : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
      cost.cycles ≤ 395010
    refine (SimRun.bind hFrRun (m₂ := 61006) (P₂ := fun _ _ _ => PhtPk)
      (fun s13 frAns _ ⟨hpc13, hsp13, hs13_21, hs13_22, hs13_23, hs13_26, hhout13, hinp13, _⟩ _ => by
        have hHtRun := verHt_loop s₀ sig p hdec hsigBytes₀ hnodeLo₀ hhi₀ D_LAYERS 0 pos frAns s13
          (by decide) rfl hpos hpc13 hsp13
          (by simpa [htSigBase] using hs13_21) hs13_22 (by simpa [htChainHiBase] using hs13_23)
          hs13_26 hhout13 hinp13
        refine (SimRun.bind hHtRun (m₂ := 6) (P₂ := fun _ _ _ => Ppk)
          (fun s14 htRes _ ⟨hinp14, _, _, hmatch14⟩ _ =>
            verify_phase6_pk s₀ pk hpk₀ htRes s14 hinp14 hmatch14)).conseq (m₂ := 61006)
          (by unfold D_LAYERS; omega) ?_
        rintro t idealOut c ⟨s14, htRes, cHt, cPk, ⟨_, _, hcyHt, _⟩, _, ⟨hf, hx5, hout, hcyPk⟩, _, rfl⟩ _
        refine ⟨hf, hx5, hout, ?_⟩
        simp only [ExecCost.add, D_LAYERS] at hcyHt ⊢; omega)).conseq (m₂ := 61051) (by omega) ?_
    rintro t idealOut cost ⟨s13, frAns, cFr, cRest, ⟨_, _, _, _, _, _, _, _, hcFr⟩, _,
      ⟨hf, hx5, hout, hcyR⟩, _, rfl⟩ _
    rw [hcFr]
    refine ⟨hf, hx5, hout, ?_⟩
    simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES]; omega

set_option maxHeartbeats 400000 in
/-- Phase 2 post-`H_msg` (`0x106c..0x10a8`): `check_hmsg` + `pos` + Shape-A `build_wct_cnt` + `wctInit`. -/
private theorem verify_phase2_bwc (s₀ : MachineState) (pk : PublicKey) (sig : Bytes S_BYTES) (p : ParsedSig) (mAns : BitVec 256)
    (hdec : decodeSig sig = some p)
    (hsigBytes₀ : ∀ i < S_BYTES, s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + i)) = sig.extractLsb' (8 * i) 8)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hnodeLo₀ : ∀ k : Fin TOTAL_NODES, SigNodeLoAt s₀ k.val (p.nodeLo k))
    (hhi₀ : ∀ b < HI_BITS, SigHiBitAt s₀ b (p.hiBits.getLsbD b))
    (sH : MachineState)
    (hpcH : sH.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 27))
    (hspH : sH.getReg .x2 = SP_INIT)
    (hdigH : DigValid mAns sH)
    (hinpH : InputsIntact s₀ sH) :
    SimRun verifyImage sH
      (match decodeHMsg mAns with
       | none => pure none
       | some (posBv, coords) => do
           match ← verifyWctLoop posBv.toNat coords p.nodeLo p.hiBits WCT_K [] with
           | none => pure none
           | some treeRoots => do
               let frAns ← hQuery (wireForestRoot posBv.toNat treeRoots)
               match ← verifyHtLoop p.nodeLo p.hiBits p.ctrsHt D_LAYERS posBv.toNat frAns with
               | none => pure none
               | some topRaw => if topRaw.extractLsb' 0 128 = pk then pure (some ()) else pure none)
      161000
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles ≤ 535000) := by
  have hsubChk     : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 28)) vrBlkHMsgChk :=
    CodeAt.sub codeAt_verifyTop 28 1 (by rw [verifyTopCode_len]; decide)
  have hsubPos     : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 29)) vrBlkHMsgPos :=
    CodeAt.sub codeAt_verifyTop 29 8 (by rw [verifyTopCode_len]; decide)
  have hsubWctInit : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 38)) vrBlkWctInit :=
    CodeAt.sub codeAt_verifyTop 38 4 (by rw [verifyTopCode_len]; decide)
  have hjal_ch_code  : verifyTopCode[27]? = some 0x021000ef#32 := rfl
  have hjal_bwc_code : verifyTopCode[37]? = some 0x614000ef#32 := rfl
  -- 1. [27] jal ra, check_hmsg + checkHMsg_spec + [28] vrBlkHMsgChk
  have hfJalCh : fetch verifyImage sH = some (.base (.JAL .x1 0x820#21)) := by
    rw [top_fetch_eq 27 _ hjal_ch_code sH hpcH, decode_jal_ch]
  have hstJalCh := Steps.of_jal_ra hfJalCh
  set sC0 := (sH.setReg .x1 (sH.pc + 4#64)).setPC (sH.pc + signExtend21 0x820#21)
  have hpcC0 : sC0.pc = VR_PC_check_hmsg := by
    change sH.pc + signExtend21 0x820#21 = _; rw [hpcH]; decide
  have hsC0_ra : sC0.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 28) := by
    dsimp only [sC0]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpcH]; decide
  have hmemC0 : ∀ a, sC0.getMem a = sH.getMem a := fun _ => rfl
  obtain ⟨kCh, sC1, hkCh, hstCh, hpcC1', hsC1_a0, hregsCh, hmemCh⟩ :=
    checkHMsg_spec codeAt_checkHMsg_verify mAns sC0 hpcC0
      (by rw [hmemC0]; simpa using hdigH 0 (by decide))
      (by rw [hmemC0]; exact hdigH 1 (by decide))
      (by rw [hmemC0]; exact hdigH 2 (by decide))
      (by rw [hmemC0]; exact hdigH 3 (by decide))
  have hpcC1 : sC1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 28) := by rw [hpcC1', hsC0_ra]; decide
  have hstChk : Steps verifyImage sC1 1 1 _ :=
    symRun_reloc vrSymHMsgChk vrIndepHMsgChk hsubChk sC1 hpcC1 trivial
  set s7 := vrSymHMsgChk.res.st.toState sC1
    (vrSymHMsgChk.res.pc.eval sC1 + (0x1000#64 + BitVec.ofNat 64 (4 * 28) - 0x1000#64))
  have hregs7 : RegsPreserved [] sC1 s7 := SymState.regsPreserved vrPresHMsgChk sC1 _
  have hmem7 : ∀ a, s7.getMem a = sH.getMem a := fun a =>
    (SymState.memEq_of_nil vrMemNilHMsgChk sC1 _ a).trans ((hmemCh a).trans (hmemC0 a))
  have hChkAll : Steps verifyImage sH (1 + kCh + 1) (1 + kCh + 1) s7 :=
    Steps.of_eq ((hstJalCh.trans hstCh).trans hstChk) (by omega) (by omega)
  cases hm : decodeHMsg mAns with
  | none =>
    rw [hm] at hsC1_a0
    have hpc7 : s7.pc = VR_PC_ver_fail := by
      simp only [s7, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0,
        Option.isSome_none, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, VR_PC_ver_fail]; decide
    refine (SimRun.steps_then hChkAll (verFail_simRun s7 hpc7)).conseq (m₂ := 161000) (by omega) ?_
    rintro t res c ⟨cF, ⟨rfl, hf, hx5, hx10, rfl⟩, _, rfl⟩ _
    exact ⟨hf, hx5, by simp [hx10], by simp [ExecCost.add]; omega⟩
  | some gd =>
    rcases gd with ⟨posBv, coords⟩
    rw [hm] at hsC1_a0
    have hpos_eq : posBv = mAns.extractLsb' 19 43 := by
      unfold decodeHMsg at hm; split_ifs at hm; injection hm with h; exact (Prod.mk.inj h).1.symm
    have hcoords : ∀ j : Fin 5, (coords j).1 = (extractRawCoord mAns j).1 ∧
        (coords j).2.val = (extractRawCoord mAns j).2.val := by
      intro j; unfold decodeHMsg at hm; split_ifs at hm; injection hm with h
      have hc := congrFun (Prod.mk.inj h).2 j
      rw [← hc]; exact ⟨rfl, rfl⟩
    have hpos_lt : posBv.toNat < 2 ^ 43 := posBv.isLt
    have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 29) := by
      simp only [s7, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0,
        Option.isSome_some, ↓reduceIte, show (1#64 == 0#64) = false by decide, Bool.false_eq_true]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 28)) 4#64
    -- 2. [29..36] vrBlkHMsgPos
    have hstPos : Steps verifyImage s7 8 8 _ :=
      symRun_reloc vrSymHMsgPos vrIndepHMsgPos hsubPos s7 hpc7 trivial
    set s8 := vrSymHMsgPos.res.st.toState s7
      (vrSymHMsgPos.res.pc.eval s7 + (0x1000#64 + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
    have hregs8 : RegsPreserved [.x7, .x10, .x11, .x12, .x26, .x28] s7 s8 := SymState.regsPreserved vrPresHMsgPos s7 _
    have hmem8 : ∀ a, s8.getMem a = sH.getMem a := fun a =>
      (SymState.memEq_of_nil vrMemNilHMsgPos s7 _ a).trans (hmem7 a)
    have hpc8 : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 37) := by
      simp only [s8, SymState.toState_pc, vrSymHMsgPos.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 29)) 0x20#64
    have hs8_s10 : s8.getReg .x26 = BitVec.ofNat 64 posBv.toNat := by
      simp only [s8, SymState.toState_getReg, vrSymHMsgPos.res, RegFile.get, E.eval, BinOp.eval, hmem7]
      have h0 := hdigH 0 (by decide)
      simp only [Nat.mul_zero, BitVec.add_zero] at h0
      rw [show (4672#64 : Word) = ADDR_DIG by rfl, h0, hpos_eq]
      exact hmsg_pos_extract mAns
    -- 3. [37] jal ra, build_wct_cnt (Shape A: 4, 44, 32)
    have hfJalBwc : fetch verifyImage s8 = some (.base (.JAL .x1 0x614#21)) := by
      rw [top_fetch_eq 37 _ hjal_bwc_code s8 hpc8, decode_jal_bwc1]
    have hstJalBwc := Steps.of_jal_ra hfJalBwc
    set s9 := (s8.setReg .x1 (s8.pc + 4#64)).setPC (s8.pc + signExtend21 0x614#21)
    have hpc9 : s9.pc = VR_PC_build_wct_cnt := by
      change s8.pc + signExtend21 0x614#21 = _; rw [hpc8]; decide
    have hs9_ra : s9.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 38) := by
      dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc8]; decide
    obtain ⟨kBwc, s10, hkBwc, hstBwc, hpc10, hcnt10, hregs10, hmem10⟩ :=
      buildWctCnt_spec codeAt_buildWctCnt_verify WCT_WC_A WCT_LC_A WCT_VC_A
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun m hm sum hs => dpBounded_wctA_lt hm hs) s9 hpc9
        (by dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp [s8, vrSymHMsgPos.res, RegFile.get, E.eval, WCT_LC_A])
        (by dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp [s8, vrSymHMsgPos.res, RegFile.get, E.eval, WCT_VC_A])
        (by dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
            simp [s8, vrSymHMsgPos.res, RegFile.get, E.eval, WCT_WC_A])
    have hkBwc_le : kBwc ≤ 48000 := by dsimp only [WCT_WC_A, WCT_LC_A, WCT_VC_A] at hkBwc; omega
    have hpc10' : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 38) := by rw [hpc10, hs9_ra]; decide
    -- 4. [38..41] vrBlkWctInit
    have hstWI : Steps verifyImage s10 4 4 _ :=
      symRun_reloc vrSymWctInit vrIndepWctInit hsubWctInit s10 hpc10' trivial
    set s11 := vrSymWctInit.res.st.toState s10
      (vrSymWctInit.res.pc.eval s10 + (0x1000#64 + BitVec.ofNat 64 (4 * 38) - 0x1000#64))
    have hregs11 : RegsPreserved [.x21, .x22, .x23, .x27] s10 s11 := SymState.regsPreserved vrPresWctInit s10 _
    have hmem11 : ∀ a, s11.getMem a = s10.getMem a := SymState.memEq_of_nil vrMemNilWctInit s10 _
    have hpc11 : s11.pc = VR_PC_ver_wct_loop := by
      simp only [s11, SymState.toState_pc, vrSymWctInit.res, E.eval, VR_PC_ver_wct_loop]; decide
    have hsp11 : s11.getReg .x2 = SP_INIT := by
      rw [hregs11 .x2 (by decide), hregs10 .x2 (by decide)]
      dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregs8 .x2 (by decide), hregs7 .x2 (by simp), hregsCh .x2 (by decide)]
      dsimp only [sC0]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hspH]
    have hs11_26 : s11.getReg .x26 = BitVec.ofNat 64 posBv.toNat := by
      rw [hregs11 .x26 (by decide), hregs10 .x26 (by decide)]
      dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs8_s10]
    have hmemH_s11 : MemEqOutside buildWctCntMem sH s11 := fun a ha => by
      rw [hmem11 a, hmem10 a ha]
      dsimp only [s9]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem8 a]
    have hinp11 : InputsIntact s₀ s11 :=
      hinpH.of_memEqOutside hmemH_s11 (fun rng hrng => by simp [buildWctCntMem] at hrng; subst hrng; decide)
    have hdig11 : DigValid mAns s11 :=
      hdigH.of_memEqOutside hmemH_s11 (fun rng hrng => by simp [buildWctCntMem] at hrng; subst hrng; omega)
    have hcnt11 : (0 : Nat) ≠ 2 → WctCntTableValid (wctWc 0) (wctLc 0) (wctVc 0) s11 := fun _ m hm sum hs => by
      unfold MachineState.getHalfword; rw [hmem11]; exact hcnt10 m hm sum hs
    have hBwcSteps : Steps verifyImage sH (1 + kCh + 1 + 8 + 1 + kBwc + 4) (1 + kCh + 1 + 8 + 1 + kBwc + 4) s11 :=
      Steps.of_eq ((((hChkAll.trans hstPos).trans hstJalBwc).trans hstBwc).trans hstWI) (by omega) (by omega)
    have hWctRun := SimRun.steps_then hBwcSteps
      (verWct_loop s₀ p mAns coords hcoords posBv.toNat hpos_lt hnodeLo₀ hhi₀ WCT_K 0 [] s11 (by decide) rfl rfl hpc11
        hsp11
        (by simp [s11, vrSymWctInit.res, RegFile.get, E.eval, wctSigBase])
        (by simp [s11, vrSymWctInit.res, RegFile.get, E.eval])
        (by simp [s11, vrSymWctInit.res, RegFile.get, E.eval, wctChainHiBase])
        hs11_26
        (by simp [s11, vrSymWctInit.res, RegFile.get, E.eval, hiMaskOf])
        hinp11 hdig11 hcnt11 (fun k hk => by simp at hk))
    let PfrEnd : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
      cost.cycles ≤ 395400
    refine (SimRun.bind hWctRun (m₂ := 61051) (P₂ := fun _ _ _ => PfrEnd)
      (fun s12 wctRes _ ⟨_, ⟨hinp12, _, _, hmatch12⟩, _, _⟩ _ =>
        verify_tail_fr_to_pk s₀ pk sig p hdec hsigBytes₀ hpk₀ hnodeLo₀ hhi₀ posBv.toNat hpos_lt
          wctRes s12 hinp12 hmatch12)).conseq (m₂ := 161000)
      (by simp only [WCT_K, show (0 : Nat) ≤ 2 by decide, ↓reduceIte]; omega) ?_
    rintro t idealOut c ⟨s12, wctRes, cWct, cRest,
      ⟨cW, ⟨_, _, hcyW, _⟩, _, rfl⟩, _,
      ⟨hf, hx5, hout, hcyR⟩, _, rfl⟩ _
    refine ⟨hf, hx5, hout, ?_⟩
    simp only [ExecCost.add, WCT_K, show (0 : Nat) ≤ 2 by decide, ↓reduceIte] at hcyW ⊢; omega

set_option maxHeartbeats 400000 in
/-- Master `SimRun` parameterized over an abstract initial state `s₀` (keeps `initialState` out of kernel). -/
private theorem verify_simRun_aux (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (s₀ : MachineState)
    (hpc₀ : s₀.pc = 0x1000#64)
    (hsp₀ : s₀.getReg .x2 = SP_INIT)
    (hsigBytes₀ : ∀ i < S_BYTES, s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + i)) = sig.extractLsb' (8 * i) 8)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64)
    (hctrFts₀ : ∀ p, decodeSig sig = some p →
      (s₀.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN))).extractLsb' 39 25 = p.ctrFts)
    (hR₀ : ∀ p, decodeSig sig = some p →
      s₀.getMem (BitVec.ofNat 64 LAYOUT_SIG) = p.r.extractLsb' 0 64 ∧
      s₀.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = p.r.extractLsb' 64 64) :
    SimRun verifyImage s₀ (verifyIdeal (msg, pk, sig)) 161100
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles + 1 ≤ C_LIMIT) := by
  have hsubHM0 : CodeAt verifyImage 0x1000#64 vrBlkHMsg0 :=
    CodeAt.sub codeAt_verifyTop 0 26 (by rw [verifyTopCode_len]; decide)
  have hecallHM_code : verifyTopCode[26]? = some 0x00000073#32 := rfl
  unfold verifyIdeal
  dsimp only
  cases hdec : decodeSig sig with
  | none => exact absurd hdec (by unfold decodeSig; simp)
  | some p =>
    dsimp only
    -- Phase 1: [0..25] vrBlkHMsg0 + [26] ecall H_msg
    have hstHM0 : Steps verifyImage s₀ 26 26 _ := symRun_reloc vrSymHMsg0 vrIndepHMsg0 hsubHM0 s₀ hpc₀ trivial
    set s6 := vrSymHMsg0.res.st.toState s₀ (vrSymHMsg0.res.pc.eval s₀ + (0x1000#64 - 0x1000#64))
    have hregs6 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] s₀ s6 :=
      SymState.regsPreserved vrPresHMsg0 s₀ _
    have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 26) := by
      simp only [s6, SymState.toState_pc, vrSymHMsg0.res, E.eval]; decide
    have hsp6 : s6.getReg .x2 = SP_INIT := by rw [hregs6 .x2 (by decide), hsp₀]
    have hs6_x5 : s6.getReg .x5 = 0#64 := by simp [s6, vrSymHMsg0.res, RegFile.get, E.eval]
    have hs6_x10 : s6.getReg .x10 = ADDR_HBUF := by simp [s6, vrSymHMsg0.res, RegFile.get, E.eval, ADDR_HBUF]
    have hs6_x11 : s6.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s6, vrSymHMsg0.res, RegFile.get, E.eval]
    have hs6_x12 : s6.getReg .x12 = ADDR_DIG := by simp [s6, vrSymHMsg0.res, RegFile.get, E.eval, ADDR_DIG]
    have hfEcallHM : fetch verifyImage s6 = some (.base .ECALL) := by
      rw [top_fetch_eq 26 _ hecallHM_code s6 hpc6, decode_ecall]
    have hvalidHM : hashArgumentsValid s6 = true :=
      hashArgumentsValid_of s6 ADDR_HBUF ADDR_DIG 1 hs6_x10 hs6_x11 hs6_x12
        le_rfl (by decide) (by decide) (by decide) (by decide)
    have hqueryHM : hashInput s6 = wireHMsg p.ctrFts.toNat p.r msg := by
      rw [hashInput_eq_mkQuery s6 ADDR_HBUF 1 le_rfl hs6_x10 hs6_x11 (by decide) (by decide)]
      unfold wireHMsg
      apply mkQuery_congr; intro j hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, BinOp.eval,
          BitVec.reduceEq, ↓reduceIte]
        rw [show (3496#64 : Word) = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN) by decide]
        exact pack_wireHMsg_w0 _ p.ctrFts (hctrFts₀ p hdec)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
        simpa [LAYOUT_SIG] using (hR₀ p hdec).1
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
        simpa [LAYOUT_SIG] using (hR₀ p hdec).2
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
        simpa [LAYOUT_MSG] using hmsg₀ 0 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
        simpa [LAYOUT_MSG] using hmsg₀ 1 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
        simpa [LAYOUT_MSG] using hmsg₀ 2 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
        simpa [LAYOUT_MSG] using hmsg₀ 3 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
          Nat.reduceEqDiff, ↓reduceIte]; rfl
    have hinp6 : InputsIntact s₀ s6 := by
      intro a ha
      have hne : ∀ k ∈ ([0x1000#64, 0x1008#64, 0x1010#64, 0x1018#64, 0x1020#64, 0x1028#64,
          0x1030#64, 0x1038#64] : List Word), a ≠ k := by
        intro k hk heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq] at ha; simp at ha)
      simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval]
      simp [hne 0x1000#64 (by simp), hne 0x1008#64 (by simp), hne 0x1010#64 (by simp),
            hne 0x1018#64 (by simp), hne 0x1020#64 (by simp), hne 0x1028#64 (by simp),
            hne 0x1030#64 (by simp), hne 0x1038#64 (by simp)]
    have hHMsgRun := SimRun.steps_then hstHM0 (SimRun.of_hash hfEcallHM hs6_x5 hvalidHM hqueryHM)
    have hnodeLo₀ : ∀ k : Fin TOTAL_NODES, SigNodeLoAt s₀ k.val (p.nodeLo k) :=
      sigNodeLoAt_of_sigBytes s₀ sig p hsigBytes₀ hdec
    have hhi₀ : ∀ b < HI_BITS, SigHiBitAt s₀ b (p.hiBits.getLsbD b) :=
      sigHiBitAt_of_sigBytes s₀ sig p hsigBytes₀ hdec
    let Ptail : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
      cost.cycles ≤ 535000
    refine (SimRun.bind hHMsgRun (m₂ := 161000) (P₂ := fun _ _ _ => Ptail)
      (fun sHash mAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
      have hpcH : sHash.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 27) := by
        rw [hsHash_eq, writeHash_pc, hpc6, BitVec.add_assoc]; rfl
      have hspH : sHash.getReg .x2 = SP_INIT := by rw [hsHash_eq, writeHash_getReg, hsp6]
      have hwDig := writeHash_getMem_words s6 mAns
      rw [hs6_x12] at hwDig
      have hdigH : DigValid mAns sHash := by
        rw [hsHash_eq]
        intro k hk
        have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hc with rfl | rfl | rfl | rfl
        · simpa using hwDig.1
        · exact hwDig.2.1
        · exact hwDig.2.2.1
        · exact hwDig.2.2.2
      have hinpH : InputsIntact s₀ sHash := fun a ha => by
        rw [hsHash_eq, writeHash_getMem_ne s6 mAns a
          (by rw [hs6_x12]; intro h; rw [h] at ha; simp [ADDR_DIG] at ha)
          (by rw [hs6_x12]; intro h; rw [h] at ha; simp [ADDR_DIG] at ha)
          (by rw [hs6_x12]; intro h; rw [h] at ha; simp [ADDR_DIG] at ha)
          (by rw [hs6_x12]; intro h; rw [h] at ha; simp [ADDR_DIG] at ha),
          hinp6 a ha]
      exact verify_phase2_bwc s₀ pk sig p mAns hdec hsigBytes₀ hpk₀ hnodeLo₀ hhi₀ sHash hpcH hspH hdigH hinpH)).conseq
      (m₂ := 161100) (by omega) ?_
    rintro t idealOut cost ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
      ⟨hf, hx5, hout, hcy2⟩, _, rfl⟩ _
    refine ⟨hf, hx5, hout, ?_⟩
    simp only [ExecCost.add, blocks_wireHMsg, ORACLE_QUERY_RISCV_CYCLES, C_LIMIT] at hcy2 ⊢
    omega

/-- Master `SimRun` for the complete `verify` program from `initialState` to the HALT `ecall`. -/
private theorem verify_simRun (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    SimRun verifyImage (initialState submission .verify (msg, pk, sig)) (verifyIdeal (msg, pk, sig)) 161100
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles + 1 ≤ C_LIMIT) :=
  verify_simRun_aux msg pk sig (initialState submission .verify (msg, pk, sig))
    (initialState_verify_pc msg pk sig)
    (initialState_verify_sp msg pk sig)
    (initialState_verify_sigBytes msg pk sig)
    (initialState_verify_pk msg pk sig)
    (initialState_verify_msg msg pk sig)
    (fun _ hdec => initialState_verify_ctrFts msg pk sig hdec)
    (fun _ hdec => initialState_verify_sig_r msg pk sig hdec)

/-- Master exact lockstep simulation theorem for `verifyImage` under `CYCLE_LIMIT` fuel. -/
theorem verify_execSim (input : Input submission.sizes .verify) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some () else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles ≤ C_LIMIT)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input))
      (verifyIdeal input) := by
  rcases input with ⟨msg, pk, sig⟩
  refine (verify_simRun msg pk sig).halt (by decide : 161100 + 1 ≤ CYCLE_LIMIT) ?_
  intro t idealOut c ⟨hf, hx5, hout, hcy⟩ _
  refine ⟨hf, hx5, ?_, rfl, hcy⟩
  by_cases h0 : t.getReg .x10 = 0#64
  · simpa [h0] using hout
  · simpa [h0] using hout

/-! ### Exported `Certificate` Verification Requirements -/

private theorem run_verify_eval_fields (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    let e := evalWithAnswerFn h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input))
    (evalWithAnswerFn h (sub.run .verify input)).output = (if e.exit = .success then some () else none) ∧
    (evalWithAnswerFn h (sub.run .verify input)).compressions = e.compressions ∧
    (evalWithAnswerFn h (sub.run .verify input)).cycles = e.cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact ⟨rfl, rfl, rfl⟩

private theorem calls_eq_hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    calls h p = Helpers.hashCalls h p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change 1 + calls h (k (h q)) = 1 + Helpers.hashCalls h (k (h q))
    rw [ih (h q)]

private theorem calls_run_verify (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    calls h (sub.run .verify input) =
      calls h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input)) := by
  unfold Submission.run
  rw [calls_bind]
  simp only [calls_pure, Nat.add_zero]

private theorem idealProgram_verify (input : Input submission.sizes .verify) :
    idealProgram .verify input = verifyIdeal input := rfl

theorem verify_output (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).output =
      evalWithAnswerFn h (verifyIdeal input) := by
  rw [(run_verify_eval_fields h submission input).1]
  exact ((verify_execSim input).eval h).1

theorem verify_compressions (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).compressions =
      compBlocks h (verifyIdeal input) := by
  rw [(run_verify_eval_fields h submission input).2.1]
  exact ((verify_execSim input).eval h).2.1

theorem verify_calls (h : Hash) (input : Input submission.sizes .verify) :
    calls h (idealProgram .verify input) ≤ calls h (submission.run .verify input) := by
  rw [calls_run_verify, calls_eq_hashCalls, calls_eq_hashCalls, idealProgram_verify]
  exact le_of_eq ((verify_execSim input).hashCalls_eq h).symm

theorem verify_cycles : submission.VerificationCycles 684800 := by
  intro h input
  rw [(run_verify_eval_fields h submission input).2.2]
  exact ((verify_execSim input).eval h).2.2

theorem verify_compressionLimit : submission.VerificationCompressionLimit := by
  intro h input
  rw [verify_compressions h input]
  have hle : compBlocks h (verifyIdeal input) ≤ VERIFY_MAX_BLOCKS :=
    compBlocks_verifyIdeal_le h input
  exact le_trans (Nat.mul_le_mul_left VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR hle)
    verify_blocks_le

theorem verify_termination (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt (verify_cycles h input) (by decide)

end ShrincsGolfCandidate.Wct5.Machine.VerifyProof
