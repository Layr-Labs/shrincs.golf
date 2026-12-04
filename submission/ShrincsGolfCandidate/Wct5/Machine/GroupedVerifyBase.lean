import ShrincsGolfCandidate.Wct5.Machine.Helpers
import ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers
import ShrincsGolfCandidate.Wct5.Machine.VerTree

/-!
# Grouped H43 verifier core

Code-slice and symbolic execution lemmas for the original #135 verification
core used between the grouped digest-search continuations. Every slice is
checked against the concrete grouped verifier image.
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

set_option maxRecDepth 2000

/-! ============================================================================
    SECTION 1: Top-Level Code Slice, `CodeAt`, and Bitvector / Memory Helpers
    ============================================================================ -/

/-- The 182 top-level RV64IM instructions of `verifyImage` (`0x1000..0x12d4`). -/
def verifyTopCode : List (BitVec 32) := [
  0x2250006f#32, 0xda828293#32, 0x0002b303#32, 0x01131313#32, 0x02435313#32, 0x02031313#32,
  0x00336313#32, 0x000013b7#32, 0x0063b023#32, 0x05003e03#32, 0x05803e83#32, 0x01c3b423#32,
  0x01d3b823#32, 0x03003e03#32, 0x01c3bc23#32, 0x03803e03#32, 0x03c3b023#32, 0x04003e03#32,
  0x03c3b423#32, 0x04803e03#32, 0x03c3b823#32, 0x0203bc23#32, 0x00000293#32, 0x00038513#32,
  0x04000593#32, 0x00001637#32, 0x24060613#32, 0x00000073#32, 0x6bc000ef#32, 0x24050ce3#32,
  0x000013b7#32, 0x24038393#32, 0x0003be03#32, 0x006e1d13#32, 0x015d5d13#32, 0x51c000ef#32,
  0x00000b13#32, 0x00000a93#32, 0x00000d93#32, 0x0210006f#32, 0x24828293#32, 0x001b5313#32,
  0x00331313#32, 0x006282b3#32, 0x0002b383#32, 0x001b7313#32, 0x00030463#32, 0x0203d393#32,
  0x1ff3fa13#32, 0x0093d513#32, 0x00020e37#32, 0xfffe0e13#32, 0x01c57533#32, 0x568000ef#32,
  0x00100413#32, 0x000b0493#32, 0x000d0913#32, 0x00900993#32, 0x1f0000ef#32, 0x000012b7#32,
  0x70028293#32, 0x004b1313#32, 0x006282b3#32, 0x00e2b023#32, 0x00f2b423#32, 0x01681333#32,
  0x006dedb3#32, 0x001b0b13#32, 0x00500293#32, 0xf85b44e3#32, 0x00001337#32, 0x60000293#32,
  0x02ad9393#32, 0x0072e2b3#32, 0x00533023#32, 0x01a33423#32, 0x000013b7#32, 0x70038393#32,
  0x0003be03#32, 0x01c33823#32, 0x0083be03#32, 0x01c33c23#32, 0x0103be03#32, 0x03c33023#32,
  0x0183be03#32, 0x03c33423#32, 0x0203be03#32, 0x03c33823#32, 0x0283be03#32, 0x03c33c23#32,
  0x0303be03#32, 0x05c33023#32, 0x0383be03#32, 0x05c33423#32, 0x0403be03#32, 0x05c33823#32,
  0x0483be03#32, 0x05c33c23#32, 0x06033023#32, 0x06033423#32, 0x06033823#32, 0x06033c23#32,
  0x00000293#32, 0x00030513#32, 0x08000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32,
  0x000013b7#32, 0x20038393#32, 0x0003bb83#32, 0x0083bc03#32, 0x0103bc83#32, 0x001cfc93#32,
  0x00000b13#32, 0x00800993#32, 0x00300293#32, 0x005b5463#32, 0x00900993#32, 0x00100293#32,
  0x013292b3#32, 0xfff28293#32, 0x005d7a33#32, 0x013d5933#32, 0x000012b7#32, 0xdae28293#32,
  0x001b1313#32, 0x01630333#32, 0x006282b3#32, 0x0002c303#32, 0x0012c383#32, 0x0022ce03#32,
  0x00839393#32, 0x010e1e13#32, 0x00736333#32, 0x01c36333#32, 0x00400293#32, 0x008b1393#32,
  0x0072e2b3#32, 0x00ca1393#32, 0x0072e2b3#32, 0x01831393#32, 0x0072e2b3#32, 0x030c9393#32,
  0x0072e2b3#32, 0x00001337#32, 0x00533023#32, 0x01233423#32, 0x01733823#32, 0x01833c23#32,
  0x02033023#32, 0x02033423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00030513#32,
  0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32, 0x6d0000ef#32, 0x06050ce3#32,
  0x00000413#32, 0x000b0493#32, 0x75c000ef#32, 0x00070b93#32, 0x00078c13#32, 0x00080c93#32,
  0x00090d13#32, 0x001b0b13#32, 0x00500293#32, 0xf25b40e3#32, 0x02003283#32, 0x02803303#32,
  0x005b9a63#32, 0x006c1863#32, 0x00100293#32, 0x00000513#32, 0x00000073#32, 0x00100293#32,
  0x00100513#32, 0x00000073#32
]

theorem verifyTopCode_len : verifyTopCode.length = 182 := rfl

set_option maxRecDepth 8000 in
theorem verifyTopCode_take_eq :
    (verifyImage.code.drop (((0x1000#64 : Word).toNat - 0x1000) / 4)).take verifyTopCode.length =
      verifyTopCode := by
  change (verifyCode.drop 0).take 182 = verifyTopCode
  rfl

theorem codeAt_verifyTop : CodeAt verifyImage 0x1000#64 verifyTopCode :=
  CodeAt.of_take (by decide) (by decide) (by rw [verifyTopCode_len]; decide) verifyTopCode_take_eq

/-- The 37 RV64IM instructions of `ver_wct_new` in `verifyImage` (`0x18bc..0x194c`). -/
def verWctCode : List (BitVec 32) := [
  0x000012b7#32, 0x24828293#32, 0x001b5313#32, 0x00331313#32, 0x006282b3#32, 0x0002b383#32,
  0x001b7313#32, 0x00030463#32, 0x0203d393#32, 0x00900993#32, 0x000b1463#32, 0x00a00993#32,
  0x00100313#32, 0x01331333#32, 0xfff30313#32, 0x0063fa33#32, 0x0133d533#32, 0x00008e37#32,
  0xfffe0e13#32, 0x01c57533#32, 0xd31ff0ef#32, 0x00100413#32, 0x000b0493#32, 0x000d0913#32,
  0x9bdff0ef#32, 0x000012b7#32, 0x70028293#32, 0x004b1313#32, 0x006282b3#32, 0x00e2b023#32,
  0x00f2b423#32, 0x01681333#32, 0x006dedb3#32, 0x001b0b13#32, 0x00500293#32, 0xf65b4ae3#32,
  0xfccff06f#32
]

theorem verWctCode_len : verWctCode.length = 37 := rfl

set_option maxRecDepth 8000 in
theorem verWctCode_take_eq :
    (verifyImage.code.drop ((VR_PC_ver_wct_new.toNat - 0x1000) / 4)).take verWctCode.length =
      verWctCode := by
  change (verifyCode.drop 559).take 37 = verWctCode
  rfl

theorem codeAt_verWct_verify : CodeAt verifyImage VR_PC_ver_wct_new verWctCode :=
  CodeAt.of_take (by decide) (by decide) (by rw [verWctCode_len]; decide) verWctCode_take_eq

def SP_INIT : Word := BitVec.ofNat 64 MEMORY_BYTES

theorem sp_init_toNat : SP_INIT.toNat = MEMORY_BYTES := by decide
theorem sp_init_al : SP_INIT.toNat % 8 = 0 := by decide
theorem sp_init_lo : 0x2000 ≤ SP_INIT.toNat := by decide
theorem sp_init_hi : SP_INIT.toNat ≤ MEMORY_BYTES := by decide

theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

theorem bv_ofNat_slt_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) :=
  bv_ofNat_slt (lt_trans ha (by decide)) (lt_trans hb (by decide))

theorem bv_ofNat_shr_small {a k : Nat} (ha : a < 0x10000000) :
    BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) :=
  bv_ofNat_shr (lt_trans ha (by decide))

theorem bv_zeroExtend32_toNat (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  change (BitVec.setWidth 64 x).toNat = x.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans x.isLt (by decide))]

theorem hiMaskOf_lt_pow (nodes : List Node) : hiMaskOf nodes < 2 ^ nodes.length := by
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

theorem hiMaskOf_append_singleton (xs : List Node) (e : Node) :
    hiMaskOf (xs ++ [e]) = hiMaskOf xs + nodeHiBit e * 2 ^ xs.length := by
  unfold hiMaskOf
  have hzip : (xs ++ [e]).zipIdx 0 = xs.zipIdx 0 ++ [(e, xs.length)] := by
    rw [List.zipIdx_append]; simp
  rw [hzip, List.foldl_append]
  rfl

theorem nodeHiBit_eq_and1 (a : BitVec 256) :
    (a.extractLsb' 128 64 &&& 1#64) = BitVec.ofNat 64 (nodeHiBit (ansNode a)) := by
  rw [nodeHiBit, nodeHi_ansNode]
  have h1 : (a.extractLsb' 128 64 &&& 1#64) = 0#64 ∨ (a.extractLsb' 128 64 &&& 1#64) = 1#64 := by
    cases hb : a.getLsbD 128
    · left; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hb
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hi0]
    · right; apply BitVec.eq_of_getLsbD_eq; intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simpa using hb
      · simp [BitVec.getLsbD_and, BitVec.getLsbD_one, hi0]
  have h1eq : (1 : Word) = 1#64 := rfl
  rcases h1 with h0 | h1
  · rw [h1eq, h0]; rfl
  · rw [h1eq, h1]; rfl

theorem testBit_toNat_eq_getLsbD {n : Nat} (v : BitVec n) (i : Nat) :
    v.toNat.testBit i = v.getLsbD i := rfl

theorem getLsbD_mask64 (k i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hi]

theorem pack_wireHMsg_w0 (w : Word) (ctrFts : BitVec 28)
    (hw : w.extractLsb' 19 28 = ctrFts) :
    ((((w <<< 17) >>> 36) <<< 32) ||| 3#64) =
      BitVec.ofNat 64 (TAG_H_MSG + (ctrFts.toNat % 2 ^ 32) * 2 ^ 32) := by
  have hext : ((w <<< 17) >>> 36) = BitVec.ofNat 64 ctrFts.toNat := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
      hi, decide_true, Bool.true_and]
    by_cases h28 : i < 28
    · have hlt64 : 36 + i < 64 := by omega
      have hnot17 : ¬ (36 + i < 17) := by omega
      simp only [hlt64, hnot17, decide_true, decide_false, Bool.not_false, Bool.true_and]
      rw [testBit_toNat_eq_getLsbD, ← hw, BitVec.getLsbD_extractLsb']
      simp [h28, show 36 + i - 17 = 19 + i by omega]
    · have hge : ¬ (36 + i < 64) := by omega
      have h0 : Nat.testBit ctrFts.toNat i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ctrFts.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h0]; simp [hge]
  rw [hext, BitVec.or_comm, show (3#64 : Word) = BitVec.ofNat 64 3 by rfl]
  have hlt28 : ctrFts.toNat < 2 ^ 28 := ctrFts.isLt
  have hlt32 : ctrFts.toNat < 2 ^ 32 := lt_trans hlt28 (by decide)
  have hmul : ctrFts.toNat * 2 ^ 32 < 2 ^ 64 := by
    calc ctrFts.toNat * 2 ^ 32 ≤ (2 ^ 28 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hlt28)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add (by decide : 3 < 2 ^ 32) (by decide) hmul, Nat.mod_eq_of_lt hlt32]
  rfl

theorem hmsg_pos_extract (ans : BitVec 256) :
    (((ans.extractLsb' 0 64) <<< 6) >>> 21) = BitVec.ofNat 64 (ans.extractLsb' 15 43).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h43 : i < 43
  · have hlt64 : 21 + i < 64 := by omega
    have hnot6 : ¬ (21 + i < 6) := by omega
    have heq : 21 + i - 6 = 15 + i := by omega
    simp only [hlt64, hnot6, heq, decide_true, decide_false, Bool.not_false, Bool.true_and]
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
    simp [h43, show 15 + i < 64 by omega]
  · have hge : ¬ (21 + i < 64) := by omega
    have h0 : Nat.testBit (ans.extractLsb' 15 43).toNat i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (ans.extractLsb' 15 43).isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h0]; simp [hge]

theorem wct_coord_extract (ans : BitVec 256) (j : Fin 5) :
    let word := ans.extractLsb' (64 * (1 + j.val / 2)) 64
    let w := if j.val % 2 = 0 then word else word >>> 32
    let h := wctHeight j.val
    (w &&& ((1#64 <<< h) + 0xffffffffffffffff#64)) = BitVec.ofNat 64 (extractRawCoord ans j).1.val ∧
    ((w >>> h) &&& 0x7FFF#64) = BitVec.ofNat 64 (extractRawCoord ans j).2.val := by
  intro word w h
  dsimp only [extractRawCoord, wctH, slotBase]
  have hh_cases : h = 9 ∨ h = 10 := by unfold h wctHeight; split_ifs <;> omega
  have hmask : (1#64 <<< h) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ h - 1) := by
    rcases hh_cases with hh | hh <;> rw [hh] <;> decide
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
    rw [hmask, BitVec.getLsbD_and, getLsbD_mask64 h i hi,
        BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    by_cases hlt : i < h
    · simp only [hlt, decide_true, Bool.and_true]
      rw [hw_bit i (by rcases hh_cases with hh | hh <;> omega), testBit_toNat_eq_getLsbD,
          BitVec.getLsbD_extractLsb']
      simp [show i < wctHeight j.val from hlt]
    · simp only [hlt, decide_false, Bool.and_false]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _)
        (Nat.pow_le_pow_right (by decide) (by change h ≤ i; omega)))
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        show (0x7FFF#64 : Word) = BitVec.ofNat 64 (2 ^ 15 - 1) by rfl,
        getLsbD_mask64 15 i hi, BitVec.getLsbD_ofNat]
    simp only [hi, decide_true, Bool.true_and]
    by_cases h15 : i < 15
    · simp only [h15, decide_true, Bool.and_true]
      rw [hw_bit (h + i) (by rcases hh_cases with hh | hh <;> omega), testBit_toNat_eq_getLsbD,
          BitVec.getLsbD_extractLsb']
      dsimp only [h]
      simp [h15, Nat.add_assoc]
    · simp only [h15, decide_false, Bool.and_false]
      symm
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (BitVec.isLt _)
        (Nat.pow_le_pow_right (by decide) (by omega)))

theorem pack_forestRoot_w0 (roots : List Node) (hlen : roots.length = WCT_K) :
    0x600#64 ||| (BitVec.ofNat 64 (hiMaskOf roots) <<< 42) =
      packHdr0 TAG_CIRCUIT KIND_FOREST_ROOT 0 0 0 0 (hiMaskOf roots) := by
  have hhm : hiMaskOf roots < 2 ^ 5 := by
    rw [← show WCT_K = 5 by rfl, ← hlen]; exact hiMaskOf_lt_pow roots
  have hmul : hiMaskOf roots * 2 ^ 42 < 2 ^ 64 := by
    calc hiMaskOf roots * 2 ^ 42 ≤ (2 ^ 5 - 1) * 2 ^ 42 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hhm)
      _ < 2 ^ 64 := by norm_num
  rw [show (0x600#64 : Word) = BitVec.ofNat 64 (KIND_FOREST_ROOT * 2 ^ 8) by rfl,
      bv_or_shift_eq_add (by decide : KIND_FOREST_ROOT * 2 ^ 8 < 2 ^ 42) (by decide) hmul]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 by rfl, show KIND_FOREST_ROOT % 16 = KIND_FOREST_ROOT by rfl,
      Nat.mod_eq_of_lt (lt_trans hhm (by decide : 2 ^ 5 < 2 ^ 22))]
  simp

theorem bv_combine_u24 (c : BitVec 24) :
    (((c.extractLsb' 0 8).zeroExtend 64 ||| ((c.extractLsb' 8 8).zeroExtend 64 <<< 8)) |||
      ((c.extractLsb' 16 8).zeroExtend 64 <<< 16)) = BitVec.ofNat 64 c.toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.truncate_eq_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h8 : i < 8
  · rw [testBit_toNat_eq_getLsbD]
    simp [h8, show i < 16 by omega]
  · by_cases h16 : i < 16
    · rw [testBit_toNat_eq_getLsbD]
      simp [h8, h16, show i - 8 < 64 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h24 : i < 24
      · rw [testBit_toNat_eq_getLsbD]
        simp [h8, h16, show ¬ (i - 8 < 8) by omega, show i - 16 < 64 by omega,
          show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
      · have h0 : Nat.testBit c.toNat i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [h0]
        simp [h8, h16, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega]

theorem pack_wireHWots_w0 (l leaf ctrL : Nat) (curRoot : Node)
    (hl : l < 16) (hlf : leaf < 4096) (hc : ctrL < 2 ^ 24) :
    ((((4#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
        (BitVec.ofNat 64 ctrL <<< 24)) ||| (BitVec.ofNat 64 (nodeHiBit curRoot) <<< 48)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 +
        (ctrL % 2 ^ 24) * 2 ^ 24 + nodeHiBit curRoot * 2 ^ 48) := by
  have hb : nodeHiBit curRoot < 2 := by unfold nodeHiBit; split <;> decide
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
  have ha4 : 4 + l * 2 ^ 8 + leaf * 2 ^ 12 + ctrL * 2 ^ 24 < 2 ^ 48 := by
    calc 4 + l * 2 ^ 8 + leaf * 2 ^ 12 + ctrL * 2 ^ 24
        ≤ 4 + 15 * 2 ^ 8 + 4095 * 2 ^ 12 + (2 ^ 24 - 1) * 2 ^ 24 := by gcongr <;> omega
      _ < 2 ^ 48 := by norm_num
  have hb4 : nodeHiBit curRoot * 2 ^ 48 < 2 ^ 64 := by
    calc nodeHiBit curRoot * 2 ^ 48 ≤ 1 * 2 ^ 48 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha4 (by decide) hb4]
  rw [show TAG_H_WOTS = 4 by rfl, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hc]

theorem bv_and_two_pow_sub_one {remPos hl : Nat} (hrem : remPos < 2 ^ 43) (hhl : hl ≤ 16) :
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

theorem nodeLo_eq_iff (nd : Node) (pk : PublicKey) :
    nodeLo nd = pk ↔ nodeLo0 nd = pk.extractLsb' 0 64 ∧ nodeLo1 nd = pk.extractLsb' 64 64 := by
  constructor
  · intro h; subst h
    constructor <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [nodeLo, nodeLo0, nodeLo1, hi])
  · rintro ⟨h0, h1⟩
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h64 : i < 64
    · have hb := congrArg (fun w : Word => w.getLsbD i) h0
      simpa [nodeLo, nodeLo0, h64, hi] using hb
    · have hb := congrArg (fun w : Word => w.getLsbD (i - 64)) h1
      simpa [nodeLo, nodeLo1, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega, hi] using hb

/-! ### Memory Invariant Predicates (`InputsIntact`, `DigValid`, `FrootValid`) -/

/-- All memory words below `0x1000` (inputs `pk`, `msg`, `sig`) are unchanged from `s₀`. -/
def InputsIntact (s₀ s : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x1000 → s.getMem a = s₀.getMem a

theorem InputsIntact.refl (s₀ : MachineState) : InputsIntact s₀ s₀ := fun _ _ => rfl

theorem InputsIntact.trans {s₀ s₁ s₂ : MachineState}
    (h1 : InputsIntact s₀ s₁) (h2 : InputsIntact s₁ s₂) : InputsIntact s₀ s₂ :=
  fun a ha => (h2 a ha).trans (h1 a ha)

theorem InputsIntact.of_memEqOutside {ranges : List (Nat × Nat)} {s₀ s t : MachineState}
    (h1 : InputsIntact s₀ s) (h2 : MemEqOutside ranges s t)
    (hlo : ∀ rng ∈ ranges, 0x1000 ≤ rng.1) : InputsIntact s₀ t :=
  fun a ha => (h2 a fun rng hrng => Or.inl (lt_of_lt_of_le ha (hlo rng hrng))).trans (h1 a ha)

theorem InputsIntact.getByte {s₀ s : MachineState} (h : InputsIntact s₀ s)
    (a : Word) (ha : a.toNat < 0x1000) : s.getByte a = s₀.getByte a := by
  unfold MachineState.getByte
  rw [h (alignToDword a) (by rw [alignToDword_toNat]; omega)]

theorem InputsIntact.getWord32 {s₀ s : MachineState} (h : InputsIntact s₀ s)
    (a : Word) (ha : a.toNat < 0x1000) : s.getWord32 a = s₀.getWord32 a := by
  unfold MachineState.getWord32
  rw [h (alignToDword a) (by rw [alignToDword_toNat]; omega)]

theorem InputsIntact.sigNodeAt {s₀ s : MachineState} (h : InputsIntact s₀ s)
    {idx : Nat} (hidx : idx < TOTAL_NODES) {nd : Node} (hnd : SigNodeAt s₀ idx nd) :
    SigNodeAt s idx nd := by
  have hlt8 : LAYOUT_SIG + OFF_NODES + 16 * idx + 8 < 0x1000 := by
    dsimp only [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at hidx ⊢; omega
  have hlthi : LAYOUT_SIG + OFF_HI + idx / 8 < 0x1000 := by
    dsimp only [LAYOUT_SIG, OFF_HI, TOTAL_NODES] at hidx ⊢; omega
  exact ⟨by rw [h _ (by rw [bv_ofNat_toNat_small (by omega)]; omega)]; exact hnd.1,
         by rw [h _ (by rw [bv_ofNat_toNat_small (by omega)]; omega)]; exact hnd.2.1,
         by rw [h.getByte _ (by rw [bv_ofNat_toNat_small (by omega)]; omega)]; exact hnd.2.2⟩

/-- Saved `H_msg` output sits at `ADDR_DIG[0..32)`. -/
def DigValid (mAns : BitVec 256) (s : MachineState) : Prop :=
  ∀ k < 4, s.getMem (ADDR_DIG + BitVec.ofNat 64 (8 * k)) = mAns.extractLsb' (64 * k) 64

theorem DigValid.of_memEqOutside {ranges : List (Nat × Nat)} {mAns : BitVec 256}
    {s t : MachineState} (h1 : DigValid mAns s) (h2 : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, 0x1260 ≤ rng.1 ∨ rng.2 ≤ 0x1240) : DigValid mAns t := by
  intro k hk
  rw [h2]
  · exact h1 k hk
  · intro rng hrng
    rw [show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
    rcases hdisj rng hrng with h | h <;> omega

theorem wctCntValid_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h1 : WctCntTableValid s) (h2 : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hdisj : ∀ rng ∈ ranges, 0x1680 ≤ rng.1 ∨ rng.2 ≤ 0x1400) : WctCntTableValid t := by
  intro m hm sum hs
  rw [h2.getHalfword hal]
  · exact h1 m hm sum hs
  · intro rng hrng
    rw [show ADDR_CNT = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
        bv_ofNat_toNat_small (by dsimp only [WCT_LC, WCT_VC] at hm hs; omega)]
    rcases hdisj rng hrng with h | h <;> (dsimp only [WCT_LC, WCT_VC] at hm hs; omega)

/-! ============================================================================
    SECTION 3: Symbolic Basic Blocks of `verifyTopCode`
    ============================================================================ -/

def vrBlkHMsg0      : List (BitVec 32) := (verifyTopCode.drop 1).take 26
def vrBlkHMsgChk    : List (BitVec 32) := (verifyTopCode.drop 29).take 1
def vrBlkHMsgPos    : List (BitVec 32) := (verifyTopCode.drop 30).take 5
def vrBlkWctInit    : List (BitVec 32) := (verifyTopCode.drop 36).take 3
def vrBlkWctCoord0  : List (BitVec 32) := (verWctCode.drop 0).take 8
def vrBlkWctCoordSh : List (BitVec 32) := (verWctCode.drop 8).take 1
def vrBlkWctH0      : List (BitVec 32) := (verWctCode.drop 9).take 2
def vrBlkWctH1      : List (BitVec 32) := (verWctCode.drop 11).take 1
def vrBlkWctCoord1  : List (BitVec 32) := (verWctCode.drop 12).take 8
def vrBlkWctCallP   : List (BitVec 32) := (verWctCode.drop 21).take 3
def vrBlkWctPost    : List (BitVec 32) := (verWctCode.drop 25).take 11
def vrBlkFrPre      : List (BitVec 32) := (verifyTopCode.drop 70).take 37
def vrBlkFrPost     : List (BitVec 32) := (verifyTopCode.drop 108).take 7
def vrBlkHtH0       : List (BitVec 32) := (verifyTopCode.drop 115).take 3
def vrBlkHtH1       : List (BitVec 32) := (verifyTopCode.drop 118).take 1
def vrBlkHtAddr     : List (BitVec 32) := (verifyTopCode.drop 119).take 10
def vrBlkHtHdr      : List (BitVec 32) := (verifyTopCode.drop 132).take 13
def vrBlkHtBuf      : List (BitVec 32) := (verifyTopCode.drop 145).take 14
def vrBlkHtChk      : List (BitVec 32) := (verifyTopCode.drop 161).take 1
def vrBlkHtCallP    : List (BitVec 32) := (verifyTopCode.drop 162).take 2
def vrBlkHtPost     : List (BitVec 32) := (verifyTopCode.drop 165).take 7
def vrBlkPk0        : List (BitVec 32) := (verifyTopCode.drop 172).take 3
def vrBlkPk1        : List (BitVec 32) := (verifyTopCode.drop 175).take 1
def vrBlkOk         : List (BitVec 32) := (verifyTopCode.drop 176).take 2
def vrBlkFail       : List (BitVec 32) := (verifyTopCode.drop 179).take 2

shrincs_block vrSymHMsg0      := symRun {} vrBlkHMsg0      0x1000#64 32
shrincs_block vrSymHMsgChk    := symRun {} vrBlkHMsgChk    0x1000#64 8
shrincs_block vrSymHMsgPos    := symRun {} vrBlkHMsgPos    0x1000#64 10
shrincs_block vrSymWctInit    := symRun {} vrBlkWctInit    0x1000#64 8
shrincs_block vrSymWctCoord0  := symRun {} vrBlkWctCoord0  0x1000#64 12
shrincs_block vrSymWctCoordSh := symRun {} vrBlkWctCoordSh 0x1000#64 8
shrincs_block vrSymWctH0      := symRun {} vrBlkWctH0      0x1000#64 8
shrincs_block vrSymWctH1      := symRun {} vrBlkWctH1      0x1000#64 8
shrincs_block vrSymWctCoord1  := symRun {} vrBlkWctCoord1  0x1000#64 12
shrincs_block vrSymWctCallP   := symRun {} vrBlkWctCallP   0x1000#64 8
shrincs_block vrSymWctPost    := symRun {} vrBlkWctPost    0x1000#64 16
shrincs_block vrSymFrPre      := symRun {} vrBlkFrPre      0x1000#64 42
shrincs_block vrSymFrPost     := symRun {} vrBlkFrPost     0x1000#64 12
shrincs_block vrSymHtH0       := symRun {} vrBlkHtH0       0x1000#64 8
shrincs_block vrSymHtH1       := symRun {} vrBlkHtH1       0x1000#64 8
shrincs_block vrSymHtAddr     := symRun {} vrBlkHtAddr     0x1000#64 16
shrincs_block vrSymHtHdr      := symRun {} vrBlkHtHdr      0x1000#64 18
shrincs_block vrSymHtBuf      := symRun {} vrBlkHtBuf      0x1000#64 18
shrincs_block vrSymHtChk      := symRun {} vrBlkHtChk      0x1000#64 8
shrincs_block vrSymHtCallP    := symRun {} vrBlkHtCallP    0x1000#64 8
shrincs_block vrSymHtPost     := symRun {} vrBlkHtPost     0x1000#64 12
shrincs_block vrSymPk0        := symRun {} vrBlkPk0        0x1000#64 8
shrincs_block vrSymPk1        := symRun {} vrBlkPk1        0x1000#64 8
shrincs_block vrSymOk         := symRun {} vrBlkOk         0x1000#64 8
shrincs_block vrSymFail       := symRun {} vrBlkFail       0x1000#64 8

theorem vrIndepHMsg0      : allPcIndep vrBlkHMsg0      = true := rfl
theorem vrIndepHMsgChk    : allPcIndep vrBlkHMsgChk    = true := rfl
theorem vrIndepHMsgPos    : allPcIndep vrBlkHMsgPos    = true := rfl
theorem vrIndepWctInit    : allPcIndep vrBlkWctInit    = true := rfl
theorem vrIndepWctCoord0  : allPcIndep vrBlkWctCoord0  = true := rfl
theorem vrIndepWctCoordSh : allPcIndep vrBlkWctCoordSh = true := rfl
theorem vrIndepWctH0      : allPcIndep vrBlkWctH0      = true := rfl
theorem vrIndepWctH1      : allPcIndep vrBlkWctH1      = true := rfl
theorem vrIndepWctCoord1  : allPcIndep vrBlkWctCoord1  = true := rfl
theorem vrIndepWctCallP   : allPcIndep vrBlkWctCallP   = true := rfl
theorem vrIndepWctPost    : allPcIndep vrBlkWctPost    = true := rfl
theorem vrIndepFrPre      : allPcIndep vrBlkFrPre      = true := rfl
theorem vrIndepFrPost     : allPcIndep vrBlkFrPost     = true := rfl
theorem vrIndepHtH0       : allPcIndep vrBlkHtH0       = true := rfl
theorem vrIndepHtH1       : allPcIndep vrBlkHtH1       = true := rfl
theorem vrIndepHtAddr     : allPcIndep vrBlkHtAddr     = true := rfl
theorem vrIndepHtHdr      : allPcIndep vrBlkHtHdr      = true := rfl
theorem vrIndepHtBuf      : allPcIndep vrBlkHtBuf      = true := rfl
theorem vrIndepHtChk      : allPcIndep vrBlkHtChk      = true := rfl
theorem vrIndepHtCallP    : allPcIndep vrBlkHtCallP    = true := rfl
theorem vrIndepHtPost     : allPcIndep vrBlkHtPost     = true := rfl
theorem vrIndepPk0        : allPcIndep vrBlkPk0        = true := rfl
theorem vrIndepPk1        : allPcIndep vrBlkPk1        = true := rfl
theorem vrIndepOk         : allPcIndep vrBlkOk         = true := rfl
theorem vrIndepFail       : allPcIndep vrBlkFail       = true := rfl

theorem vrPresHMsg0      : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] vrSymHMsg0.res.st.regs = true := rfl
theorem vrPresHMsgChk    : regFilePreserved [] vrSymHMsgChk.res.st.regs = true := rfl
theorem vrPresHMsgPos    : regFilePreserved [.x7, .x26, .x28] vrSymHMsgPos.res.st.regs = true := rfl
theorem vrPresWctInit    : regFilePreserved [.x21, .x22, .x27] vrSymWctInit.res.st.regs = true := rfl
theorem vrPresWctCoord0  : regFilePreserved [.x5, .x6, .x7] vrSymWctCoord0.res.st.regs = true := rfl
theorem vrPresWctCoordSh : regFilePreserved [.x7] vrSymWctCoordSh.res.st.regs = true := rfl
theorem vrPresWctH0      : regFilePreserved [.x19] vrSymWctH0.res.st.regs = true := rfl
theorem vrPresWctH1      : regFilePreserved [.x19] vrSymWctH1.res.st.regs = true := rfl
theorem vrPresWctCoord1  : regFilePreserved [.x6, .x10, .x20, .x28] vrSymWctCoord1.res.st.regs = true := rfl
theorem vrPresWctCallP   : regFilePreserved [.x8, .x9, .x18] vrSymWctCallP.res.st.regs = true := rfl
theorem vrPresWctPost    : regFilePreserved [.x5, .x6, .x22, .x27] vrSymWctPost.res.st.regs = true := rfl
theorem vrPresFrPre      : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] vrSymFrPre.res.st.regs = true := rfl
theorem vrPresFrPost     : regFilePreserved [.x7, .x22, .x23, .x24, .x25] vrSymFrPost.res.st.regs = true := rfl
theorem vrPresHtH0       : regFilePreserved [.x5, .x19] vrSymHtH0.res.st.regs = true := rfl
theorem vrPresHtH1       : regFilePreserved [.x19] vrSymHtH1.res.st.regs = true := rfl
theorem vrPresHtAddr     : regFilePreserved [.x5, .x6, .x18, .x20] vrSymHtAddr.res.st.regs = true := rfl
theorem vrPresHtHdr      : regFilePreserved [.x5, .x6, .x7, .x28] vrSymHtHdr.res.st.regs = true := rfl
theorem vrPresHtBuf      : regFilePreserved [.x5, .x6, .x10, .x11, .x12] vrSymHtBuf.res.st.regs = true := rfl
theorem vrPresHtChk      : regFilePreserved [] vrSymHtChk.res.st.regs = true := rfl
theorem vrPresHtCallP    : regFilePreserved [.x8, .x9] vrSymHtCallP.res.st.regs = true := rfl
theorem vrPresHtPost     : regFilePreserved [.x5, .x22, .x23, .x24, .x25, .x26] vrSymHtPost.res.st.regs = true := rfl
theorem vrPresPk0        : regFilePreserved [.x5, .x6] vrSymPk0.res.st.regs = true := rfl
theorem vrPresPk1        : regFilePreserved [] vrSymPk1.res.st.regs = true := rfl
theorem vrPresOk         : regFilePreserved [.x5, .x10] vrSymOk.res.st.regs = true := rfl
theorem vrPresFail       : regFilePreserved [.x5, .x10] vrSymFail.res.st.regs = true := rfl

theorem vrMemNilHMsgChk    : vrSymHMsgChk.res.st.mem = [] := rfl
theorem vrMemNilHMsgPos    : vrSymHMsgPos.res.st.mem = [] := rfl
theorem vrMemNilWctInit    : vrSymWctInit.res.st.mem = [] := rfl
theorem vrMemNilWctCoord0  : vrSymWctCoord0.res.st.mem = [] := rfl
theorem vrMemNilWctCoordSh : vrSymWctCoordSh.res.st.mem = [] := rfl
theorem vrMemNilWctH0      : vrSymWctH0.res.st.mem = [] := rfl
theorem vrMemNilWctH1      : vrSymWctH1.res.st.mem = [] := rfl
theorem vrMemNilWctCoord1  : vrSymWctCoord1.res.st.mem = [] := rfl
theorem vrMemNilWctCallP   : vrSymWctCallP.res.st.mem = [] := rfl
theorem vrMemNilFrPost     : vrSymFrPost.res.st.mem = [] := rfl
theorem vrMemNilHtH0       : vrSymHtH0.res.st.mem = [] := rfl
theorem vrMemNilHtH1       : vrSymHtH1.res.st.mem = [] := rfl
theorem vrMemNilHtAddr     : vrSymHtAddr.res.st.mem = [] := rfl
theorem vrMemNilHtHdr      : vrSymHtHdr.res.st.mem = [] := rfl
theorem vrMemNilHtChk      : vrSymHtChk.res.st.mem = [] := rfl
theorem vrMemNilHtCallP    : vrSymHtCallP.res.st.mem = [] := rfl
theorem vrMemNilHtPost     : vrSymHtPost.res.st.mem = [] := rfl
theorem vrMemNilPk0        : vrSymPk0.res.st.mem = [] := rfl
theorem vrMemNilPk1        : vrSymPk1.res.st.mem = [] := rfl
theorem vrMemNilOk         : vrSymOk.res.st.mem = [] := rfl
theorem vrMemNilFail       : vrSymFail.res.st.mem = [] := rfl

theorem decode_lbu_x6_x5_0 : decodeInstruction 0x0002c303#32 = some (.base (.LBU .x6 .x5 0#12)) := rfl
theorem decode_lbu_x7_x5_1 : decodeInstruction 0x0012c383#32 = some (.base (.LBU .x7 .x5 1#12)) := rfl
theorem decode_lbu_x28_x5_2 : decodeInstruction 0x0022ce03#32 = some (.base (.LBU .x28 .x5 2#12)) := rfl
theorem decode_jal_ch      : decodeInstruction 0x6bc000ef#32 = some (.base (.JAL .x1 0x6bc#21)) := rfl
theorem decode_jal_bwc     : decodeInstruction 0x51c000ef#32 = some (.base (.JAL .x1 0x51c#21)) := rfl
theorem decode_jal_vwct    : decodeInstruction 0x0210006f#32 = some (.base (.JAL .x0 0x820#21)) := rfl
theorem decode_jal_wu      : decodeInstruction 0xd31ff0ef#32 = some (.base (.JAL .x1 0x1ffd30#21)) := rfl
theorem decode_jal_vt1     : decodeInstruction 0x9bdff0ef#32 = some (.base (.JAL .x1 0x1ff9bc#21)) := rfl
theorem decode_jal_wctDone : decodeInstruction 0xfccff06f#32 = some (.base (.JAL .x0 0x1ff7cc#21)) := rfl
theorem decode_jal_dw      : decodeInstruction 0x6d0000ef#32 = some (.base (.JAL .x1 0x6d0#21)) := rfl
theorem decode_jal_vt2     : decodeInstruction 0x75c000ef#32 = some (.base (.JAL .x1 0x75c#21)) := rfl

theorem top_fetch_eq (idx : Nat) (w : BitVec 32) (hw : verifyTopCode[idx]? = some w)
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx)) :
    fetch verifyImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_verifyTop idx w hw s hpc

theorem wct_fetch_eq (idx : Nat) (w : BitVec 32) (hw : verWctCode[idx]? = some w)
    (s : MachineState) (hpc : s.pc = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * idx)) :
    fetch verifyImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_verWct_verify idx w hw s hpc

theorem Steps.of_jal_zero_at {image : Image} {pc target : Word} {w : BitVec 32} {off : BitVec 21}
    (hcode : CodeAt image pc [w])
    (hdec : decodeInstruction w = some (.base (.JAL .x0 off)))
    (htgt : pc + signExtend21 off = target)
    (s : MachineState) (hpc : s.pc = pc) :
    Steps image s 1 1 (s.setPC target) := by
  have hf : fetch image s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch hcode s hpc, hdec]
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC target) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, hpc, htgt]
  exact Steps.step hf hs (Steps.refl _)

/-! ============================================================================
    SECTION 4: Halt / Reject Helper (`ver_fail`)
    ============================================================================ -/

theorem verFail_steps (s : MachineState) (hpc : s.pc = VR_PC_ver_fail) :
    ∃ t : MachineState,
      Steps verifyImage s 2 2 t ∧
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 1#64 := by
  have hsub : CodeAt verifyImage VR_PC_ver_fail vrBlkFail := by
    simpa [vrBlkFail, VR_PC_ver_fail] using CodeAt.sub codeAt_verifyTop 179 2 (by rw [verifyTopCode_len]; decide)
  have hst : Steps verifyImage s 2 2 _ := symRun_reloc vrSymFail vrIndepFail hsub s hpc trivial
  set t := vrSymFail.res.st.toState s (vrSymFail.res.pc.eval s + (VR_PC_ver_fail - 0x1000#64))
  have htpc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 181) := by
    simp only [t, SymState.toState_pc, vrSymFail.res, E.eval]
    exact bv_reloc_pc0 VR_PC_ver_fail 8#64
  have hecall : verifyTopCode[181]? = some 0x00000073#32 := rfl
  refine ⟨t, hst, ?_, ?_, ?_⟩
  · rw [top_fetch_eq 181 _ hecall t htpc, decode_ecall]
  · simp [t, vrSymFail.res, RegFile.get, E.eval]
  · simp [t, vrSymFail.res, RegFile.get, E.eval]

theorem verFail_simRun (s : MachineState) (hpc : s.pc = VR_PC_ver_fail) :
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

theorem wctUnrank_vf_sum (rank : Fin WCT_M) :
    (∑ i ∈ Finset.range WCT_LC, if hi : i < WCT_LC then (wctUnrank rank ⟨i, hi⟩).val else 0) = WCT_VC := by
  have h1 : (∑ i : Fin 4, (wctUnrank rank i).val) =
      ∑ i : Fin 4, if hi : i.val < 4 then (wctUnrank rank ⟨i.val, hi⟩).val else 0 :=
    Finset.sum_congr rfl fun i _ => by simp
  have h2 := Fin.sum_univ_eq_sum_range (fun i => if hi : i < 4 then (wctUnrank rank ⟨i, hi⟩).val else 0) 4
  have hsum := wctUnrank_sum rank
  unfold wctSum at hsum
  rw [h1, h2] at hsum
  change (∑ i ∈ Finset.range 4, if hi : i < 4 then (wctUnrank rank ⟨i, hi⟩).val else 0) = WCT_VC
  exact hsum

theorem verWct_step_pre (mAns : BitVec 256) (coords : WctCoords)
    (hcoords : ∀ j : Fin 5, (coords j).1 = (extractRawCoord mAns j).1 ∧ (coords j).2.val = (extractRawCoord mAns j).2.val)
    (pos j : Nat) (hjlt : j < WCT_K)
    (s : MachineState)
    (hpc : s.pc = VR_PC_ver_wct_new)
    (hs22 : s.getReg .x22 = BitVec.ofNat 64 j)
    (hs26 : s.getReg .x26 = BitVec.ofNat 64 pos)
    (hdig : DigValid mAns s)
    (hcnt : WctCntTableValid s) :
    let coord := coords ⟨j, hjlt⟩
    ∃ (kPre : Nat) (s7 : MachineState),
      kPre ≤ 490 ∧
      Steps verifyImage s kPre kPre s7 ∧
      s7.pc = VR_PC_ver_tree ∧
      s7.getReg .x1 = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 25) ∧
      s7.getReg .x8 = 1#64 ∧
      s7.getReg .x9 = BitVec.ofNat 64 j ∧
      s7.getReg .x18 = BitVec.ofNat 64 pos ∧
      s7.getReg .x19 = BitVec.ofNat 64 (wctHeight j) ∧
      s7.getReg .x20 = BitVec.ofNat 64 coord.1.val ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x28, .x29, .x30, .x31] s s7 ∧
      MemEqOutside wctUnrankMem s s7 ∧
      (∀ i : Fin 4, (s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (wctUnrank coord.2 i).val) := by
  have hsubC0 : CodeAt verifyImage VR_PC_ver_wct_new vrBlkWctCoord0 := by
    simpa [vrBlkWctCoord0] using
      CodeAt.sub codeAt_verWct_verify 0 8 (by rw [verWctCode_len]; decide)
  have hsubCSh : CodeAt verifyImage (VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 8)) vrBlkWctCoordSh :=
    CodeAt.sub codeAt_verWct_verify 8 1 (by rw [verWctCode_len]; decide)
  have hsubH0 : CodeAt verifyImage (VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 9)) vrBlkWctH0 :=
    CodeAt.sub codeAt_verWct_verify 9 2 (by rw [verWctCode_len]; decide)
  have hsubH1 : CodeAt verifyImage (VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 11)) vrBlkWctH1 :=
    CodeAt.sub codeAt_verWct_verify 11 1 (by rw [verWctCode_len]; decide)
  have hsubC1 : CodeAt verifyImage (VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 12)) vrBlkWctCoord1 :=
    CodeAt.sub codeAt_verWct_verify 12 8 (by rw [verWctCode_len]; decide)
  have hsubCP : CodeAt verifyImage (VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 21)) vrBlkWctCallP :=
    CodeAt.sub codeAt_verWct_verify 21 3 (by rw [verWctCode_len]; decide)
  have hjal_wu_code : verWctCode[20]? = some 0xd31ff0ef#32 := rfl
  have hjal_vt_code : verWctCode[24]? = some 0x9bdff0ef#32 := rfl
  have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
  have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
  have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
  have hdigAddr : 0x1248#64 + ((BitVec.ofNat 64 j >>> 1) <<< 3) =
      ADDR_DIG + BitVec.ofNat 64 (8 * (1 + j / 2)) := by
    rw [bv_ofNat_shr_small (by unfold WCT_K at hjlt; omega), bv_ofNat_shl,
        show (0x1248#64 : Word) = BitVec.ofNat 64 0x1248 by rfl,
        show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add, bv_ofNat_add]
    congr 1; omega
  have hoblC0 : vrSymWctCoord0.res.obligs s := by
    simp only [Result.obligs, vrSymWctCoord0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, hs22, hsh1, hsh3]
    rw [show (BitVec.ofNat 64 j >>> 1 <<< 3) + 0x1248#64 = 0x1248#64 + (BitVec.ofNat 64 j >>> 1 <<< 3) by
          rw [BitVec.add_comm], hdigAddr]
    rw [show ADDR_DIG = BitVec.ofNat 64 0x1240 by rfl, bv_ofNat_add]
    exact accessValid_of_nat _ 8
      (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; simp [MEMORY_BYTES]; unfold WCT_K at hjlt; omega)
      (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; omega)
  have hstC0 : Steps verifyImage s 8 8 _ := symRun_reloc vrSymWctCoord0 vrIndepWctCoord0 hsubC0 s hpc hoblC0
  set s1 := vrSymWctCoord0.res.st.toState s (vrSymWctCoord0.res.pc.eval s + (VR_PC_ver_wct_new - 0x1000#64))
  have hregs1 : RegsPreserved [.x5, .x6, .x7] s s1 := SymState.regsPreserved vrPresWctCoord0 s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilWctCoord0 s _
  have hs1_x7 : s1.getReg .x7 = mAns.extractLsb' (64 * (1 + j / 2)) 64 := by
    simp only [s1, SymState.toState_getReg, vrSymWctCoord0.res, RegFile.get, E.eval, BinOp.eval,
      hs22, hsh1, hsh3]
    rw [show (BitVec.ofNat 64 j >>> 1 <<< 3) + 0x1248#64 = 0x1248#64 + (BitVec.ofNat 64 j >>> 1 <<< 3) by
          rw [BitVec.add_comm], hdigAddr]
    exact hdig (1 + j / 2) (by unfold WCT_K at hjlt; omega)
  have hand1 : (BitVec.ofNat 64 j &&& 1#64) = BitVec.ofNat 64 (j % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
        show (1#64 : Word).toNat = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
        bv_ofNat_toNat_small (by omega)]
  have hStepCoordMid : ∃ (kSh : Nat) (s2 : MachineState),
      kSh ≤ 1 ∧
      Steps verifyImage s1 kSh kSh s2 ∧
      s2.pc = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 9) ∧
      s2.getReg .x7 = (if j % 2 = 0 then mAns.extractLsb' (64 * (1 + j / 2)) 64
                       else mAns.extractLsb' (64 * (1 + j / 2)) 64 >>> 32) ∧
      RegsPreserved [.x7] s1 s2 ∧
      (∀ a, s2.getMem a = s.getMem a) := by
    by_cases hmod : j % 2 = 0
    · have hpc1 : s1.pc = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 9) := by
        simp only [s1, SymState.toState_pc, vrSymWctCoord0.res, E.eval, CmpOp.eval, BinOp.eval,
          hs22, hand1, hmod, beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_pc0 VR_PC_ver_wct_new 0x24#64
      exact ⟨0, s1, by omega, Steps.refl _, hpc1, by simp [hmod, hs1_x7], RegsPreserved.refl _ _, hmem1⟩
    · have hmod1 : j % 2 = 1 := by omega
      have hpc1 : s1.pc = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 8) := by
        simp only [s1, SymState.toState_pc, vrSymWctCoord0.res, E.eval, CmpOp.eval, BinOp.eval,
          hs22, hand1, hmod1, show (BitVec.ofNat 64 1 == 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc0 VR_PC_ver_wct_new 0x20#64
      have hstSh : Steps verifyImage s1 1 1 _ := symRun_reloc vrSymWctCoordSh vrIndepWctCoordSh hsubCSh s1 hpc1 trivial
      set s2 := vrSymWctCoordSh.res.st.toState s1
        (vrSymWctCoordSh.res.pc.eval s1 + (VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
      refine ⟨1, s2, le_rfl, hstSh, ?_, ?_, SymState.regsPreserved vrPresWctCoordSh s1 _,
        fun a => (SymState.memEq_of_nil vrMemNilWctCoordSh s1 _ a).trans (hmem1 a)⟩
      · simp only [s2, SymState.toState_pc, vrSymWctCoordSh.res, E.eval]
        exact bv_reloc_pc VR_PC_ver_wct_new (BitVec.ofNat 64 (4 * 8)) 4#64
      · simp only [s2, SymState.toState_getReg, vrSymWctCoordSh.res, RegFile.get, E.eval, BinOp.eval,
          hs1_x7, hsh32, hmod, ↓reduceIte]
  obtain ⟨kSh, s2, hkSh, hstSh, hpc2, hs2_x7, hregs2, hmem2⟩ := hStepCoordMid
  have hs2_x22 : s2.getReg .x22 = BitVec.ofNat 64 j := by
    rw [hregs2 .x22 (by decide), hregs1 .x22 (by decide), hs22]
  have hstH0 : Steps verifyImage s2 2 2 _ := symRun_reloc vrSymWctH0 vrIndepWctH0 hsubH0 s2 hpc2 trivial
  set s2a := vrSymWctH0.res.st.toState s2
    (vrSymWctH0.res.pc.eval s2 + (VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
  have hregs2a : RegsPreserved [.x19] s2 s2a := SymState.regsPreserved vrPresWctH0 s2 _
  have hmem2a : ∀ a, s2a.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vrMemNilWctH0 s2 _ a).trans (hmem2 a)
  have hs2a_x7 : s2a.getReg .x7 = s2.getReg .x7 := hregs2a .x7 (by decide)
  have hStepHMid : ∃ (kH : Nat) (s2b : MachineState),
      kH ≤ 1 ∧
      Steps verifyImage s2a kH kH s2b ∧
      s2b.pc = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 12) ∧
      s2b.getReg .x19 = BitVec.ofNat 64 (wctHeight j) ∧
      RegsPreserved [.x19] s2a s2b ∧
      (∀ a, s2b.getMem a = s.getMem a) := by
    by_cases hj0 : j = 0
    · have hpc2a : s2a.pc = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 11) := by
        simp only [s2a, SymState.toState_pc, vrSymWctH0.res, E.eval, CmpOp.eval,
          hs2_x22, hj0, show (BitVec.ofNat 64 0 != 0#64) = false by decide,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ver_wct_new (BitVec.ofNat 64 (4 * 9)) 8#64
      have hstH1 : Steps verifyImage s2a 1 1 _ := symRun_reloc vrSymWctH1 vrIndepWctH1 hsubH1 s2a hpc2a trivial
      set s2b := vrSymWctH1.res.st.toState s2a
        (vrSymWctH1.res.pc.eval s2a + (VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
      refine ⟨1, s2b, le_rfl, hstH1, ?_, ?_, SymState.regsPreserved vrPresWctH1 s2a _,
        fun a => (SymState.memEq_of_nil vrMemNilWctH1 s2a _ a).trans (hmem2a a)⟩
      · simp only [s2b, SymState.toState_pc, vrSymWctH1.res, E.eval]
        exact bv_reloc_pc VR_PC_ver_wct_new (BitVec.ofNat 64 (4 * 11)) 4#64
      · simp [s2b, vrSymWctH1.res, RegFile.get, E.eval, hj0, wctHeight]
    · have hjne : (BitVec.ofNat 64 j != 0#64) = true := by
        have hlt : j < 2 ^ 64 := by unfold WCT_K at hjlt; omega
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this
        exact hj0 this
      have hpc2a : s2a.pc = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 12) := by
        simp only [s2a, SymState.toState_pc, vrSymWctH0.res, E.eval, CmpOp.eval,
          hs2_x22, hjne, ↓reduceIte]
        exact bv_reloc_pc VR_PC_ver_wct_new (BitVec.ofNat 64 (4 * 9)) 0xc#64
      refine ⟨0, s2a, by omega, Steps.refl _, hpc2a, ?_, RegsPreserved.refl _ _, hmem2a⟩
      simp [s2a, vrSymWctH0.res, RegFile.get, E.eval, hj0, wctHeight]
  obtain ⟨kH, s2b, hkH, hstH1, hpc2b, hs2b_x19, hregs2b, hmem2b⟩ := hStepHMid
  have hs2b_x7 : s2b.getReg .x7 = s2.getReg .x7 := (hregs2b .x7 (by decide)).trans hs2a_x7
  have hstC1 : Steps verifyImage s2b 8 8 _ := symRun_reloc vrSymWctCoord1 vrIndepWctCoord1 hsubC1 s2b hpc2b trivial
  set s3 := vrSymWctCoord1.res.st.toState s2b
    (vrSymWctCoord1.res.pc.eval s2b + (VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
  have hregs3 : RegsPreserved [.x6, .x10, .x20, .x28] s2b s3 := SymState.regsPreserved vrPresWctCoord1 s2b _
  have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vrMemNilWctCoord1 s2b _ a).trans (hmem2b a)
  have hpc3 : s3.pc = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 20) := by
    simp only [s3, SymState.toState_pc, vrSymWctCoord1.res, E.eval]
    exact bv_reloc_pc VR_PC_ver_wct_new (BitVec.ofNat 64 (4 * 12)) 0x20#64
  set jFin : Fin 5 := ⟨j, hjlt⟩
  set coord := coords jFin
  have hcj := hcoords jFin
  have hcoord_ext := wct_coord_extract mAns jFin
  have hh_mod : (BitVec.ofNat 64 (wctHeight j)).toNat % 64 = wctHeight j := by
    have : wctHeight j < 64 := by unfold wctHeight; split_ifs <;> omega
    rw [bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt this]
  have hs3_s3 : s3.getReg .x19 = BitVec.ofNat 64 (wctHeight j) :=
    (hregs3 .x19 (by decide)).trans hs2b_x19
  have hs3_s4 : s3.getReg .x20 = BitVec.ofNat 64 coord.1.val := by
    simp only [s3, SymState.toState_getReg, vrSymWctCoord1.res, RegFile.get, E.eval, BinOp.eval,
      hs2b_x7, hs2_x7, hs2b_x19, hh_mod]
    rw [congrArg Fin.val hcj.1]; exact hcoord_ext.1
  have hs3_a0 : s3.getReg .x10 = BitVec.ofNat 64 coord.2.val := by
    simp only [s3, SymState.toState_getReg, vrSymWctCoord1.res, RegFile.get, E.eval, BinOp.eval,
      hs2b_x7, hs2_x7, hs2b_x19, hh_mod]
    rw [hcj.2]
    simpa using hcoord_ext.2
  have hfJalWu : fetch verifyImage s3 = some (.base (.JAL .x1 0x1ffd30#21)) := by
    rw [wct_fetch_eq 20 _ hjal_wu_code s3 hpc3, decode_jal_wu]
  have hstJalWu := Steps.of_jal_ra hfJalWu
  set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x1ffd30#21)
  have hpc4 : s4.pc = VR_PC_wct_unrank := by
    change s3.pc + signExtend21 0x1ffd30#21 = _; rw [hpc3]; decide
  have hs4_ra : s4.getReg .x1 = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 21) := by
    dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc3]; decide
  have hcnt4 : WctCntTableValid s4 := fun m hm sum hs => by
    unfold MachineState.getHalfword; dsimp only [s4]
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]; exact hcnt m hm sum hs
  have hs4_a0 : s4.getReg .x10 = BitVec.ofNat 64 coord.2.val := by
    dsimp only [s4]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_a0]
  obtain ⟨kWu, s5, hkWu, hstWu, hpc5, hdig5, hregs5, hmem5⟩ :=
    wctUnrank_spec codeAt_wctUnrank_verify coord.2 s4 hpc4 hcnt4 hs4_a0
  have hpc5' : s5.pc = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 21) := by
    rw [hpc5, hs4_ra]; decide
  have hstCP : Steps verifyImage s5 3 3 _ := symRun_reloc vrSymWctCallP vrIndepWctCallP hsubCP s5 hpc5' trivial
  set s6 := vrSymWctCallP.res.st.toState s5
    (vrSymWctCallP.res.pc.eval s5 + (VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 21) - 0x1000#64))
  have hregs6 : RegsPreserved [.x8, .x9, .x18] s5 s6 := SymState.regsPreserved vrPresWctCallP s5 _
  have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil vrMemNilWctCallP s5 _
  have hpc6 : s6.pc = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 24) := by
    simp only [s6, SymState.toState_pc, vrSymWctCallP.res, E.eval]
    exact bv_reloc_pc VR_PC_ver_wct_new (BitVec.ofNat 64 (4 * 21)) 0xc#64
  have hfJalVt : fetch verifyImage s6 = some (.base (.JAL .x1 0x1ff9bc#21)) := by
    rw [wct_fetch_eq 24 _ hjal_vt_code s6 hpc6, decode_jal_vt1]
  have hstJalVt := Steps.of_jal_ra hfJalVt
  set s7 := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 0x1ff9bc#21)
  have hpc7 : s7.pc = VR_PC_ver_tree := by
    change s6.pc + signExtend21 0x1ff9bc#21 = _; rw [hpc6]; decide
  have hs7_ra : s7.getReg .x1 = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 25) := by
    dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc6]; decide
  have hregs_s_s4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x19, .x20, .x28] s s4 := by
    have h12 : RegsPreserved [.x5, .x6, .x7] s s2 :=
      hregs1.trans hregs2 (by decide) (by decide)
    have h12a : RegsPreserved [.x5, .x6, .x7, .x19] s s2a :=
      h12.trans hregs2a (by decide) (by decide)
    have h12b : RegsPreserved [.x5, .x6, .x7, .x19] s s2b :=
      h12a.trans hregs2b (by decide) (by decide)
    have h123 : RegsPreserved [.x5, .x6, .x7, .x10, .x19, .x20, .x28] s s3 :=
      h12b.trans hregs3 (by decide) (by decide)
    have h4 : RegsPreserved [.x1] s3 s4 :=
      (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    exact h123.trans h4 (by decide) (by decide)
  have hregs_s_s5 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x19, .x20, .x28, .x29, .x30, .x31] s s5 :=
    hregs_s_s4.trans hregs5 (by decide) (by decide)
  have hregs_s5_s7 : RegsPreserved [.x1, .x8, .x9, .x18] s5 s7 := by
    have h67 : RegsPreserved [.x1] s6 s7 :=
      (setReg_regsPreserved (by decide) s6 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    exact hregs6.trans h67 (by decide) (by decide)
  have hregs_s_s7 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x18, .x19, .x20, .x28, .x29, .x30, .x31] s s7 :=
    hregs_s_s5.trans hregs_s5_s7 (by decide) (by decide)
  have hmem_s_s7 : MemEqOutside wctUnrankMem s s7 := fun a ha => by
    dsimp only [s7]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6 a, hmem5 a ha]
    dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3 a]
  refine ⟨8 + kSh + 2 + kH + 8 + 1 + kWu + 3 + 1, s7, by omega,
    Steps.of_eq (((((((((hstC0.trans hstSh).trans hstH0).trans hstH1).trans hstC1).trans hstJalWu).trans hstWu).trans hstCP).trans hstJalVt))
      (by omega) (by omega),
    hpc7, hs7_ra, ?_, ?_, ?_, ?_, ?_, hregs_s_s7, hmem_s_s7, ?_⟩
  · dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp [s6, vrSymWctCallP.res, RegFile.get, E.eval]
  · dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp [s6, vrSymWctCallP.res, RegFile.get, E.eval, hregs_s_s5 .x22 (by decide), hs22]
  · dsimp only [s7]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp [s6, vrSymWctCallP.res, RegFile.get, E.eval, hregs_s_s5 .x26 (by decide), hs26]
  · rw [hregs_s5_s7 .x19 (by decide), hregs5 .x19 (by decide)]
    dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_s3]
  · rw [hregs_s5_s7 .x20 (by decide), hregs5 .x20 (by decide)]
    dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_s4]
  · intro i
    have hgb : s7.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) = s5.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val) := by
      unfold MachineState.getByte; dsimp only [s7]
      rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem6]
    rw [hgb, hdig5 i]

theorem wctSigBase_step (j : Nat) (hj : j < WCT_K) :
    wctSigBase j + WCT_LC + wctHeight j = wctSigBase (j + 1) := by
  unfold WCT_K at hj
  interval_cases j <;> decide

theorem wctSigBase_bound (j : Nat) (hj : j < WCT_K) :
    wctSigBase j + WCT_LC + wctHeight j ≤ TOTAL_NODES := by
  unfold WCT_K at hj
  interval_cases j <;> decide

theorem verifyWctLoop_succ (pos : Nat) (coords : WctCoords) (nodes : Fin TOTAL_NODES → Node)
    (rem' j : Nat) (hj : j = WCT_K - (rem' + 1)) (hj5 : j < 5) (roots : List Node)
    (child : Fin (2 ^ wctH ⟨j, hj5⟩)) (rank : Fin WCT_M)
    (hc : coords ⟨j, hj5⟩ = (child, rank)) :
    verifyWctLoop pos coords nodes (rem' + 1) roots =
      (do
        let rootJ ← verifyTreeM true j pos child.val (wctHeight j)
          (fun ci => if h : ci < WCT_LC then (wctUnrank rank ⟨ci, h⟩).val else 0)
          (sliceNodes nodes (wctSigBase j) WCT_LC)
          (sliceNodes nodes (wctSigBase j + WCT_LC) (wctHeight j))
        verifyWctLoop pos coords nodes rem' (rootJ :: roots)) := by
  subst hj
  conv_lhs => unfold verifyWctLoop
  dsimp only
  rw [hc]

theorem verWct_loop (s₀ : MachineState) (p : ParsedSig) (mAns : BitVec 256)
    (coords : WctCoords)
    (hcoords : ∀ j : Fin 5, (coords j).1 = (extractRawCoord mAns j).1 ∧ (coords j).2.val = (extractRawCoord mAns j).2.val)
    (pos : Nat)
    (_hpos : pos < 2 ^ 43)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k)) :
    ∀ (rem j : Nat) (roots : List Node) (s : MachineState),
      1 ≤ rem → j + rem = WCT_K → roots.length = j →
      s.pc = VR_PC_ver_wct_new →
      s.getReg .x2 = SP_INIT →
      s.getReg .x21 = BitVec.ofNat 64 (wctSigBase j) →
      s.getReg .x22 = BitVec.ofNat 64 j →
      s.getReg .x26 = BitVec.ofNat 64 pos →
      s.getReg .x27 = BitVec.ofNat 64 (hiMaskOf roots.reverse) →
      InputsIntact s₀ s →
      DigValid mAns s →
      WctCntTableValid s →
      (∀ k (hk : k < roots.reverse.length),
        s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 roots.reverse[k] ∧
        s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 roots.reverse[k]) →
      SimRun verifyImage s (verifyWctLoop pos coords p.nodes rem roots) (2500 * rem)
        (fun t treeRoots cost =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 70) ∧
          t.getReg .x2 = SP_INIT ∧
          t.getReg .x21 = BitVec.ofNat 64 66 ∧
          t.getReg .x26 = BitVec.ofNat 64 pos ∧
          t.getReg .x27 = BitVec.ofNat 64 (hiMaskOf treeRoots) ∧
          treeRoots.length = WCT_K ∧
          InputsIntact s₀ t ∧
          (∀ k (hk : k < treeRoots.length),
            t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 treeRoots[k] ∧
            t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 treeRoots[k]) ∧
          cost.steps ≤ 2500 * rem ∧
          cost.cycles ≤ 10600 * rem) := by
  have hsubPost : CodeAt verifyImage (VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 25)) vrBlkWctPost :=
    CodeAt.sub codeAt_verWct_verify 25 11 (by rw [verWctCode_len]; decide)
  have hsubDone : CodeAt verifyImage (VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 36)) [0xfccff06f#32] :=
    CodeAt.sub codeAt_verWct_verify 36 1 (by decide)
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro j roots s _ hjrem hlen hpc hsp hs21 hs22 hs26 hs27 hinp hdig hcnt hfroot
    have hjlt : j < WCT_K := by unfold WCT_K at *; omega
    have hj_eq : WCT_K - (rem' + 1) = j := by omega
    have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
    obtain ⟨kPre, s7, hkPre, hPreSteps, hpc7, hs7_ra, hs7_x8, hs7_x9, hs7_x18, hs7_x19, hs7_x20,
      hregs_s_s7, hmem_s_s7, hdig7_bytes⟩ :=
      verWct_step_pre mAns coords hcoords pos j hjlt s hpc hs22 hs26 hdig hcnt
    have hj5 : j < 5 := hjlt
    rcases hcoord : coords ⟨j, hj5⟩ with ⟨child, rank⟩
    rw [hcoord] at hs7_x20 hdig7_bytes
    have hinp7 : InputsIntact s₀ s7 :=
      hinp.of_memEqOutside hmem_s_s7 (fun rng hrng => by simp [wctUnrankMem] at hrng; subst hrng; decide)
    have hdig7 : DigValid mAns s7 :=
      hdig.of_memEqOutside hmem_s_s7 (fun rng hrng => by simp [wctUnrankMem] at hrng; subst hrng; omega)
    have hcnt7 : WctCntTableValid s7 :=
      wctCntValid_of_memEqOutside hcnt hmem_s_s7
        (fun rng hrng => by simp [wctUnrankMem] at hrng; subst hrng; decide)
        (fun rng hrng => by simp [wctUnrankMem] at hrng; subst hrng; omega)
    -- Call verTree_spec!
    set vf : Nat → Nat := fun ci => if h : ci < WCT_LC then (wctUnrank rank ⟨ci, h⟩).val else 0
    set chains := sliceNodes p.nodes (wctSigBase j) WCT_LC
    set auth := sliceNodes p.nodes (wctSigBase j + WCT_LC) (wctHeight j)
    have hchainsLen : chains.length = WCT_LC := by simp [chains, sliceNodes]
    have hauthLen : auth.length = wctHeight j := by simp [auth, sliceNodes]
    have hh_bounds : 1 ≤ wctHeight j ∧ wctHeight j ≤ 10 := by
      unfold wctHeight; split_ifs <;> omega
    have hsigBound : wctSigBase j + WCT_LC + wctHeight j ≤ TOTAL_NODES :=
      wctSigBase_bound j hjlt
    have hsumV : (∑ i ∈ Finset.range WCT_LC, vf i) = WCT_VC := wctUnrank_vf_sum rank
    have hchild_lt : child.val < 4096 :=
      calc child.val < 2 ^ wctHeight j := child.isLt
        _ ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hh_bounds.2
        _ < 4096 := by decide
    have hvt := verTree_spec true j pos (wctHeight j) child.val (wctSigBase j) vf chains auth
      (by unfold WCT_K at hjlt; omega) (fun h => Bool.noConfusion h) hh_bounds.1
      (lt_of_le_of_lt hh_bounds.2 (by decide)) hchild_lt
      (by simpa [leafL] using hchainsLen) hauthLen (by simpa [leafL] using hsigBound)
      (fun ci hci => by
        simp only [leafL, leafMaxStep, ite_true] at hci ⊢
        simp only [vf, hci, ↓reduceDIte]
        have := (wctUnrank rank ⟨ci, hci⟩).isLt
        unfold WCT_WC at *; omega)
      s7 hpc7 hs7_x8 hs7_x9 hs7_x18 hs7_x19 hs7_x20
      (by rw [hregs_s_s7 .x21 (by decide), hs21])
      (by rw [hregs_s_s7 .x2 (by decide), hsp]; exact sp_init_al)
      (by rw [hregs_s_s7 .x2 (by decide), hsp]; exact sp_init_lo)
      (by rw [hregs_s_s7 .x2 (by decide), hsp]; exact sp_init_hi)
      (fun ci hci => by
        simp only [leafL, ite_true] at hci
        rw [hdig7_bytes ⟨ci, hci⟩]; simp only [vf, hci, ↓reduceDIte])
      (fun i hi => by
        have hilt : i < WCT_LC := by rw [hchainsLen] at hi; exact hi
        have hklt : wctSigBase j + i < TOTAL_NODES := by have := hsigBound; omega
        convert hinp7.sigNodeAt hklt (hsig₀ ⟨wctSigBase j + i, hklt⟩) using 1
        simp [chains, sliceNodes, hklt])
      (fun i hi => by
        have hilt : i < wctHeight j := by rw [hauthLen] at hi; exact hi
        have hklt : wctSigBase j + WCT_LC + i < TOTAL_NODES := by have := hsigBound; omega
        rw [hchainsLen]
        convert hinp7.sigNodeAt hklt (hsig₀ ⟨wctSigBase j + WCT_LC + i, hklt⟩) using 1
        simp [auth, sliceNodes, hklt])
    -- 6. Unfold verifyWctLoop and bind verTree_spec with post-block + recursion
    rw [verifyWctLoop_succ pos coords p.nodes rem' j hj_eq.symm hj5 roots child rank hcoord]
    have hVtRun := SimRun.steps_then hPreSteps hvt
    let PwctTail : MachineState → List Node → ExecCost → Prop := fun t treeRoots cost =>
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 70) ∧
      t.getReg .x2 = SP_INIT ∧
      t.getReg .x21 = BitVec.ofNat 64 66 ∧
      t.getReg .x26 = BitVec.ofNat 64 pos ∧
      t.getReg .x27 = BitVec.ofNat 64 (hiMaskOf treeRoots) ∧
      treeRoots.length = WCT_K ∧
      InputsIntact s₀ t ∧
      (∀ k (hk : k < treeRoots.length),
        t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 treeRoots[k] ∧
        t.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 treeRoots[k]) ∧
      cost.steps ≤ 12 + 2500 * rem' ∧
      cost.cycles ≤ 12 + 10600 * rem'
    refine (SimRun.bind hVtRun (m₂ := 12 + 2500 * rem') (P₂ := fun _ _ _ => PwctTail)
      (fun s8 rootJ cVt ⟨cV,
        ⟨hpc8, hs8_14, hs8_15, hs8_16, hs8_21, hregs8, hmem8, hstV, hcyV, _, _⟩, _, _⟩ _ => by
      have hpc8' : s8.pc = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 25) := by
        rw [hpc8, hs7_ra]; decide
      have hs8_sp : s8.getReg .x2 = SP_INIT := by
        rw [hregs8 .x2 (by decide), hregs_s_s7 .x2 (by decide), hsp]
      have hs8_22 : s8.getReg .x22 = BitVec.ofNat 64 j := by
        rw [hregs8 .x22 (by decide), hregs_s_s7 .x22 (by decide), hs22]
      have hs8_26 : s8.getReg .x26 = BitVec.ofNat 64 pos := by
        rw [hregs8 .x26 (by decide), hregs_s_s7 .x26 (by decide), hs26]
      have hs8_27 : s8.getReg .x27 = BitVec.ofNat 64 (hiMaskOf roots.reverse) := by
        rw [hregs8 .x27 (by decide), hregs_s_s7 .x27 (by decide), hs27]
      have hsp7 : s7.getReg .x2 = SP_INIT := by rw [hregs_s_s7 .x2 (by decide), hsp]
      rw [hsp7] at hmem8
      have hvtMem_al : ∀ rng ∈ verTreeMem SP_INIT, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 :=
        verTreeMem_aligned sp_init_al (by rw [sp_init_toNat]; simp [MEMORY_BYTES])
      have hinp8 : InputsIntact s₀ s8 :=
        hinp7.of_memEqOutside hmem8 (fun rng hrng => by
          simp only [verTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl <;> ((try rw [sp_init_toNat]); simp [MEMORY_BYTES]))
      have hdig8 : DigValid mAns s8 :=
        hdig7.of_memEqOutside hmem8 (fun rng hrng => by
          simp only [verTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl <;> ((try rw [sp_init_toNat]); simp [MEMORY_BYTES]))
      have hcnt8 : WctCntTableValid s8 :=
        wctCntValid_of_memEqOutside hcnt7 hmem8 hvtMem_al (fun rng hrng => by
          simp only [verTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl | rfl <;> ((try rw [sp_init_toNat]); simp [MEMORY_BYTES]))
      have hfroot8 : ∀ k (hk : k < roots.reverse.length),
          s8.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 roots.reverse[k] ∧
          s8.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 roots.reverse[k] := by
        intro k hk
        have hkj : k < j := by simp [hlen] at hk; exact hk
        have hkeep : ∀ off < 80, s8.getMem (ADDR_FROOT + BitVec.ofNat 64 off) =
            s.getMem (ADDR_FROOT + BitVec.ofNat 64 off) := fun off hoff => by
          rw [hmem8, hmem_s_s7]
          · intro rng hrng; simp only [wctUnrankMem, List.mem_singleton] at hrng; subst hrng
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
            omega
          · intro rng hrng
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
            simp only [verTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl | rfl <;> ((try rw [sp_init_toNat]); simp [MEMORY_BYTES]; omega)
        rw [hkeep (16 * k) (by unfold WCT_K at hjlt; omega),
            hkeep (16 * k + 8) (by unfold WCT_K at hjlt; omega)]
        exact hfroot k hk
      -- 7. vrBlkWctPost (11 steps)
      have hfAddr0 : (BitVec.ofNat 64 j <<< 4) + 0x1700#64 = ADDR_FROOT + BitVec.ofNat 64 (16 * j) := by
        rw [bv_ofNat_shl, show (0x1700#64 : Word) = BitVec.ofNat 64 0x1700 by rfl,
            show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hfAddr8 : (BitVec.ofNat 64 j <<< 4) + 0x1708#64 = ADDR_FROOT + BitVec.ofNat 64 (16 * j + 8) := by
        rw [bv_ofNat_shl, show (0x1708#64 : Word) = BitVec.ofNat 64 0x1708 by rfl,
            show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have hoblPost : vrSymWctPost.res.obligs s8 := by
        simp only [Result.obligs, vrSymWctPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          BinOp.eval, hs8_22, hsh4, hfAddr0, hfAddr8]
        refine ⟨?_, ?_⟩
        · rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add]
          exact accessValid_of_nat _ 8
            (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; simp [MEMORY_BYTES]; unfold WCT_K at hjlt; omega)
            (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; omega)
        · rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add]
          exact accessValid_of_nat _ 8
            (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; simp [MEMORY_BYTES]; unfold WCT_K at hjlt; omega)
            (by rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; omega)
      have hstPost : Steps verifyImage s8 11 11 _ :=
        symRun_reloc vrSymWctPost vrIndepWctPost hsubPost s8 hpc8' hoblPost
      set s9 := vrSymWctPost.res.st.toState s8
        (vrSymWctPost.res.pc.eval s8 + (VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
      have hregs9 : RegsPreserved [.x5, .x6, .x22, .x27] s8 s9 := SymState.regsPreserved vrPresWctPost s8 _
      have hs9_sp : s9.getReg .x2 = SP_INIT := by rw [hregs9 .x2 (by decide), hs8_sp]
      have hs9_21 : s9.getReg .x21 = BitVec.ofNat 64 (wctSigBase (j + 1)) := by
        rw [hregs9 .x21 (by decide), hs8_21]
        simp only [leafL, ite_true]
        rw [wctSigBase_step j hjlt]
      have hs9_22 : s9.getReg .x22 = BitVec.ofNat 64 (j + 1) := by
        simp only [s9, SymState.toState_getReg, vrSymWctPost.res, RegFile.get, E.eval, BinOp.eval,
          hs8_22, bv_ofNat_add]
      have hs9_26 : s9.getReg .x26 = BitVec.ofNat 64 pos := by rw [hregs9 .x26 (by decide), hs8_26]
      have hs9_27 : s9.getReg .x27 = BitVec.ofNat 64 (hiMaskOf (rootJ :: roots).reverse) := by
        simp only [s9, SymState.toState_getReg, vrSymWctPost.res, RegFile.get, E.eval, BinOp.eval,
          hs8_27, hs8_16, hs8_22]
        have hmodj : (BitVec.ofNat 64 j).toNat % 64 = j := by
          rw [bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)]; unfold WCT_K at hjlt; omega
        rw [hmodj]
        have hhm_lt : hiMaskOf roots.reverse < 2 ^ j := by
          simpa [hlen] using hiMaskOf_lt_pow roots.reverse
        have hmul : nodeHiBit rootJ * 2 ^ j < 2 ^ 64 := by
          have hb : nodeHiBit rootJ ≤ 1 := by unfold nodeHiBit; split <;> decide
          have : 2 ^ j < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by unfold WCT_K at hjlt; omega)
          nlinarith
        rw [bv_or_shift_eq_add hhm_lt (by unfold WCT_K at hjlt; omega) hmul,
            List.reverse_cons, hiMaskOf_append_singleton, List.length_reverse, hlen]
      have hmem9_out : MemEqOutside [(0x1700, 0x1750)] s8 s9 := by
        intro a ha
        have h1 := ha (0x1700, 0x1750) (by simp)
        simp only [s9, SymState.toState_getMem, vrSymWctPost.res, memEval, Addr.eval, E.eval,
          BinOp.eval, hs8_22, hsh4, hfAddr0, hfAddr8]
        have hne0 : a ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j) := by
          intro h; rw [h, show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add,
            bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at h1
          unfold WCT_K at hjlt; omega
        have hne8 : a ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j + 8) := by
          intro h; rw [h, show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add,
            bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at h1
          unfold WCT_K at hjlt; omega
        simp [hne0, hne8]
      have hinp9 : InputsIntact s₀ s9 :=
        hinp8.of_memEqOutside hmem9_out (fun rng hrng => by simp at hrng; subst hrng; decide)
      have hdig9 : DigValid mAns s9 :=
        hdig8.of_memEqOutside hmem9_out (fun rng hrng => by simp at hrng; subst hrng; omega)
      have hcnt9 : WctCntTableValid s9 :=
        wctCntValid_of_memEqOutside hcnt8 hmem9_out
          (fun rng hrng => by simp at hrng; subst hrng; decide)
          (fun rng hrng => by simp at hrng; subst hrng; omega)
      have hfroot9 : ∀ k (hk : k < (rootJ :: roots).reverse.length),
          s9.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 (rootJ :: roots).reverse[k] ∧
          s9.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 (rootJ :: roots).reverse[k] := by
        intro k hk
        have hk1 : k < j + 1 := by simp [hlen] at hk; omega
        simp only [s9, SymState.toState_getMem, vrSymWctPost.res, memEval, Addr.eval, E.eval,
          BinOp.eval, hs8_22, hsh4, hfAddr0, hfAddr8, hs8_14, hs8_15]
        by_cases hkj : k = j
        · subst hkj
          have hne : ADDR_FROOT + BitVec.ofNat 64 (16 * k) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8) := by
            intro h; have := congrArg BitVec.toNat h
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this; omega
          simp only [hne, ↓reduceIte, List.reverse_cons]
          have hget : (roots.reverse ++ [rootJ])[k]'(by simp [hlen]) = rootJ := by
            rw [List.getElem_append_right (by simp [hlen])]; simp [hlen]
          rw [hget]; exact ⟨rfl, rfl⟩
        · have hne00 : ADDR_FROOT + BitVec.ofNat 64 (16 * k) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j) := by
            intro h; have := congrArg BitVec.toNat h
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this; omega
          have hne08 : ADDR_FROOT + BitVec.ofNat 64 (16 * k) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j + 8) := by
            intro h; have := congrArg BitVec.toNat h
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this; omega
          have hne80 : ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j) := by
            intro h; have := congrArg BitVec.toNat h
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this; omega
          have hne88 : ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8) ≠ ADDR_FROOT + BitVec.ofNat 64 (16 * j + 8) := by
            intro h; have := congrArg BitVec.toNat h
            rw [show ADDR_FROOT = BitVec.ofNat 64 0x1700 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega),
                bv_ofNat_toNat_small (by unfold WCT_K at hjlt; omega)] at this; omega
          simp only [hne00, hne08, hne80, hne88, ↓reduceIte, List.reverse_cons]
          have hget : (roots.reverse ++ [rootJ])[k]'(by simp [hlen]; omega) =
              roots.reverse[k]'(by simp [hlen]; omega) :=
            List.getElem_append_left (by simp [hlen]; omega)
          rw [hget]; exact hfroot8 k (by simp [hlen]; omega)
      have hslt : BitVec.slt (BitVec.ofNat 64 j + 1#64) 5#64 = decide (j + 1 < 5) := by
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
            show (5#64 : Word) = BitVec.ofNat 64 5 by rfl]
        exact bv_ofNat_slt_small (by unfold WCT_K at hjlt; omega) (by decide)
      cases rem' with
      | zero =>
        have hj4 : j + 1 = 5 := by unfold WCT_K at hjrem; omega
        have hpc9 : s9.pc = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 36) := by
          simp only [s9, SymState.toState_pc, vrSymWctPost.res, E.eval, CmpOp.eval, BinOp.eval,
            hs8_22, hslt, hj4, show ¬ (5 < 5) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc VR_PC_ver_wct_new (BitVec.ofNat 64 (4 * 25)) 0x2c#64
        have hstDone := Steps.of_jal_zero_at (target := 0x1000#64 + BitVec.ofNat 64 (4 * 70))
          hsubDone decode_jal_wctDone (by decide) s9 hpc9
        set s10 := s9.setPC (0x1000#64 + BitVec.ofNat 64 (4 * 70))
        have hinp10 : InputsIntact s₀ s10 := fun a ha => by
          dsimp only [s10]; rw [MachineState.getMem_setPC]; exact hinp9 a ha
        have hfroot10 : ∀ k (hk : k < (rootJ :: roots).reverse.length),
            s10.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 (rootJ :: roots).reverse[k] ∧
            s10.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 (rootJ :: roots).reverse[k] := by
          intro k hk; dsimp only [s10]; rw [MachineState.getMem_setPC, MachineState.getMem_setPC]
          exact hfroot9 k hk
        unfold verifyWctLoop
        refine (SimRun.of_steps_val (rootJ :: roots).reverse (hstPost.trans hstDone)).conseq (m₂ := 12 + 2500 * 0) (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨rfl,
          by dsimp only [s10]; rw [MachineState.getReg_setPC]; exact hs9_sp,
          by dsimp only [s10]; rw [MachineState.getReg_setPC, hs9_21, hj4]; rfl,
          by dsimp only [s10]; rw [MachineState.getReg_setPC]; exact hs9_26,
          by dsimp only [s10]; rw [MachineState.getReg_setPC]; exact hs9_27,
          by simp [hlen, WCT_K, hj4], hinp10, hfroot10,
          by simp, by simp⟩
      | succ rem'' =>
        have hlt5 : j + 1 < 5 := by unfold WCT_K at hjrem; omega
        have hpc9 : s9.pc = VR_PC_ver_wct_new := by
          simp only [s9, SymState.toState_pc, vrSymWctPost.res, E.eval, CmpOp.eval, BinOp.eval,
            hs8_22, hslt, hlt5, decide_true, ↓reduceIte, VR_PC_ver_wct_new]
          decide
        have hrec := ih (j + 1) (rootJ :: roots) s9 (by omega) (by omega) (by simp [hlen])
          hpc9 hs9_sp hs9_21 hs9_22 hs9_26 hs9_27 hinp9 hdig9 hcnt9 hfroot9
        refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 12 + 2500 * (rem'' + 1)) (by omega) ?_
        rintro t res c ⟨c', ⟨htpc, htsp, ht21, ht26, ht27, htlen, htinp, htfroot, hst', hcy'⟩, _, rfl⟩ _
        exact ⟨htpc, htsp, ht21, ht26, ht27, htlen, htinp, htfroot,
          by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega⟩)).conseq (m₂ := 2500 * (rem' + 1))
      (by
        simp only [leafL, ite_true]
        rw [hsumV]
        unfold verTreeMaxSteps WCT_LC WCT_VC
        simp only [ite_true]
        have := hh_bounds.2
        omega) ?_
    rintro t res cost ⟨s8, rootJ, c1, c2, ⟨cV, ⟨_, _, _, _, _, _, _, hstV, hcyV, _, _⟩, _, rfl⟩, _,
      ⟨htpc, htsp, ht21, ht26, ht27, htlen, htinp, htfroot, hst2, hcy2⟩, _, rfl⟩ _
    simp only [leafL, ite_true] at hstV hcyV
    rw [hsumV] at hstV hcyV
    unfold verTreeMaxSteps WCT_LC WCT_VC at hstV
    unfold verTreeMaxCycles WCT_LC WCT_VC at hcyV
    simp only [ite_true] at hstV hcyV
    have := hh_bounds.2
    refine ⟨htpc, htsp, ht21, ht26, ht27, htlen, htinp, htfroot, ?_, ?_⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add] at *; omega

/-! ============================================================================
    SECTION 6: Phase 4 — ForestRoot Hash (`0x112c..0x11dc`)
    ============================================================================ -/

theorem verForestRoot_spec (s₀ : MachineState) (pos : Nat) (treeRoots : List Node)
    (_hpos : pos < 2 ^ 43) (hlen : treeRoots.length = WCT_K)
    (s : MachineState)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 70))
    (hsp : s.getReg .x2 = SP_INIT)
    (hs21 : s.getReg .x21 = BitVec.ofNat 64 66)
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
        t.getReg .x21 = BitVec.ofNat 64 66 ∧
        t.getReg .x22 = 0#64 ∧
        t.getReg .x23 = nodeLo0 (ansNode frAns) ∧
        t.getReg .x24 = nodeLo1 (ansNode frAns) ∧
        t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (ansNode frAns)) ∧
        t.getReg .x26 = BitVec.ofNat 64 pos ∧
        InputsIntact s₀ t ∧
        cost = ⟨45, 304, 2, 1⟩) := by
  have hlen5 : treeRoots.length = 5 := hlen
  have hnone : ∀ m, 5 ≤ m → treeRoots[m]? = none := fun m hm => List.getElem?_eq_none (by omega)
  have hsubPre : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 70)) vrBlkFrPre :=
    CodeAt.sub codeAt_verifyTop 70 37 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 108)) vrBlkFrPost :=
    CodeAt.sub codeAt_verifyTop 108 7 (by rw [verifyTopCode_len]; decide)
  have hecall_code : verifyTopCode[107]? = some 0x00000073#32 := rfl
  have hstPre : Steps verifyImage s 37 37 _ := symRun_reloc vrSymFrPre vrIndepFrPre hsubPre s hpc trivial
  set sPre := vrSymFrPre.res.st.toState s
    (vrSymFrPre.res.pc.eval s + (0x1000#64 + BitVec.ofNat 64 (4 * 70) - 0x1000#64))
  have hregsPre : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s sPre :=
    SymState.regsPreserved vrPresFrPre s _
  have hpcPre : sPre.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 107) := by
    simp only [sPre, SymState.toState_pc, vrSymFrPre.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 70)) 0x94#64
  have hPre_x5 : sPre.getReg .x5 = 0#64 := by simp [sPre, vrSymFrPre.res, RegFile.get, E.eval]
  have hPre_x10 : sPre.getReg .x10 = ADDR_HBUF := by simp [sPre, vrSymFrPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hPre_x11 : sPre.getReg .x11 = BitVec.ofNat 64 (64 * 2) := by simp [sPre, vrSymFrPre.res, RegFile.get, E.eval]
  have hPre_x12 : sPre.getReg .x12 = ADDR_HOUT := by simp [sPre, vrSymFrPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfEcall : fetch verifyImage sPre = some (.base .ECALL) := by
    rw [top_fetch_eq 107 _ hecall_code sPre hpcPre, decode_ecall]
  have hvalid : hashArgumentsValid sPre = true :=
    hashArgumentsValid_of sPre ADDR_HBUF ADDR_HOUT 2 hPre_x10 hPre_x11 hPre_x12
      (by decide) (by decide) (by decide) (by decide) (by decide)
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
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 0 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 0 (by omega)).1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 0 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 0 (by omega)).2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 1 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 1 (by omega)).1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 1 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 1 (by omega)).2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 2 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 2 (by omega)).1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 2 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 2 (by omega)).2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 8) = 0x1040#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 3 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 3 (by omega)).1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 9) = 0x1048#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 3 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 3 (by omega)).2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 10) = 0x1050#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 4 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 4 (by omega)).1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 11) = 0x1058#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 4 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 4 (by omega)).2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 12) = 0x1060#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 5 (by decide)]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 13) = 0x1068#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 5 (by decide)]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 14) = 0x1070#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 6 (by decide)]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 15) = 0x1078#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 6 (by decide)]
  have hinpPre : InputsIntact s₀ sPre := by
    intro a ha
    have hne : ∀ k ∈ ([0x1000#64, 0x1008#64, 0x1010#64, 0x1018#64, 0x1020#64, 0x1028#64, 0x1030#64,
        0x1038#64, 0x1040#64, 0x1048#64, 0x1050#64, 0x1058#64, 0x1060#64, 0x1068#64, 0x1070#64, 0x1078#64] : List Word),
        a ≠ k := by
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
    vrSymFrPost.res.st.toState u (vrSymFrPost.res.pc.eval u + (0x1000#64 + BitVec.ofNat 64 (4 * 108) - 0x1000#64))
  have hAll := SimRun.then_steps hPreHash (k := 7) (cyc := 7) (f := postOut)
    (fun u ans _ ⟨_, ⟨hu, _⟩, _, _⟩ _ => by
      subst hu
      have hpcU : (writeHash sPre ans).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 108) := by
        rw [writeHash_pc, hpcPre, BitVec.add_assoc]; rfl
      exact symRun_reloc vrSymFrPost vrIndepFrPost hsubPost (writeHash sPre ans) hpcU trivial)
  refine hAll.conseq (m₂ := 45) (by omega) ?_
  rintro t frAns cost ⟨u, c1, ⟨c', ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words sPre frAns
  rw [hPre_x12] at hw
  have hregsPost : RegsPreserved [.x7, .x22, .x23, .x24, .x25] (writeHash sPre frAns) (postOut (writeHash sPre frAns)) :=
    SymState.regsPreserved vrPresFrPost _ _
  have hmemPost : ∀ a, (postOut (writeHash sPre frAns)).getMem a = (writeHash sPre frAns).getMem a :=
    SymState.memEq_of_nil vrMemNilFrPost _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [postOut, SymState.toState_pc, vrSymFrPost.res, E.eval, VR_PC_ver_ht_loop]; decide
  · rw [hregsPost .x2 (by decide), writeHash_getReg, hregsPre .x2 (by decide), hsp]
  · rw [hregsPost .x21 (by decide), writeHash_getReg, hregsPre .x21 (by decide), hs21]
  · simp [postOut, vrSymFrPost.res, RegFile.get, E.eval]
  · simp only [postOut, SymState.toState_getReg, vrSymFrPost.res, RegFile.get, E.eval]
    rw [show (0x1200#64 : Word) = ADDR_HOUT by rfl, hw.1, nodeLo0_ansNode]
  · simp only [postOut, SymState.toState_getReg, vrSymFrPost.res, RegFile.get, E.eval]
    rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by rfl, hw.2.1, nodeLo1_ansNode]
  · simp only [postOut, SymState.toState_getReg, vrSymFrPost.res, RegFile.get, E.eval, BinOp.eval]
    rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by rfl, hw.2.2.1, nodeHiBit_eq_and1]
  · rw [hregsPost .x26 (by decide), writeHash_getReg, hregsPre .x26 (by decide), hs26]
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

theorem htSigBase_step (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + htL l + htHeight l = htSigBase (l + 1) := by
  unfold D_LAYERS at hl
  interval_cases l <;> rfl

theorem htSigBase_bound (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + htL l + htHeight l ≤ TOTAL_NODES := by
  unfold D_LAYERS at hl
  interval_cases l <;> decide


end ShrincsGolfCandidate.Wct5.Machine.VerifyProof
