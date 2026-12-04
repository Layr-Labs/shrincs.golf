import ShrincsGolfCandidate.Wct5.Machine.UnpackEntry
import ShrincsGolfCandidate.Wct5.Machine.UnpackFields
import ShrincsGolfCandidate.Wct5.Machine.Helpers
import ShrincsGolfCandidate.Wct5.Machine.CodebookHelpers
import ShrincsGolfCandidate.Wct5.Machine.VerTree
import ShrincsGolfCandidate.Wct5.Security.FiniteTable

/-!
# RV64IM Verification Proof for `submission.run .verify`

Proves the master lockstep simulation theorem `verify_execSim` relating
`Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input)` to
`Scheme.verifyIdeal input`, and derives all six `Certificate` verification requirements:
- `verify_output`
- `verify_compressions`
- `verify_calls`
- `verify_cycles` (`≤ 687200`)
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

set_option maxRecDepth 2000
open ShrincsGolfCandidate.Wct5.Security.FiniteTable

/-! ============================================================================
    SECTION 1: Top-Level Code Slice, `CodeAt`, and Bitvector / Memory Helpers
    ============================================================================ -/

/-- The 182 top-level RV64IM instructions of `verifyImage` (`0x1000..0x12d4`). -/
def verifyTopCode : List (BitVec 32) := [
  0x74c0006f#32, 0xda828293#32, 0x0002b303#32, 0x01131313#32, 0x02435313#32, 0x02031313#32,
  0x00336313#32, 0x000013b7#32, 0x0063b023#32, 0x05003e03#32, 0x05803e83#32, 0x01c3b423#32,
  0x01d3b823#32, 0x03003e03#32, 0x01c3bc23#32, 0x03803e03#32, 0x03c3b023#32, 0x04003e03#32,
  0x03c3b423#32, 0x04803e03#32, 0x03c3b823#32, 0x0203bc23#32, 0x00000293#32, 0x00038513#32,
  0x04000593#32, 0x00001637#32, 0x24060613#32, 0x00000073#32, 0x630000ef#32, 0x1e050663#32,
  0x00063e03#32, 0x006e1d13#32, 0x015d5d13#32, 0x49c000ef#32, 0x00000b13#32, 0x00000a93#32,
  0x00000d93#32, 0x79c0006f#32, 0x24828293#32, 0x001b5313#32, 0x00331313#32, 0x006282b3#32,
  0x0002b383#32, 0x001b7313#32, 0x00030463#32, 0x0203d393#32, 0x1ff3fa13#32, 0x0093d513#32,
  0x00020e37#32, 0xfffe0e13#32, 0x01c57533#32, 0x4e4000ef#32, 0x00100413#32, 0x000b0493#32,
  0x000d0913#32, 0x00900993#32, 0x18c000ef#32, 0x000012b7#32, 0x70028293#32, 0x004b1313#32,
  0x006282b3#32, 0x00e2b023#32, 0x00f2b423#32, 0x01681333#32, 0x006dedb3#32, 0x001b0b13#32,
  0x00500293#32, 0xf85b44e3#32, 0x00001537#32, 0x6f050513#32, 0x60000293#32, 0x02ad9393#32,
  0x0072e2b3#32, 0x00553023#32, 0x01a53423#32, 0x06053023#32, 0x06053423#32, 0x06053823#32,
  0x06053c23#32, 0x00000293#32, 0x08000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32,
  0x00063b83#32, 0x00863c03#32, 0x01063c83#32, 0x001cfc93#32, 0x00000b13#32, 0x00800993#32,
  0x00300293#32, 0x005b5463#32, 0x00900993#32, 0x00100293#32, 0x013292b3#32, 0xfff28293#32,
  0x005d7a33#32, 0x013d5933#32, 0x000012b7#32, 0xdae28293#32, 0x001b1313#32, 0x01630333#32,
  0x006282b3#32, 0x0002c303#32, 0x0012c383#32, 0x0022ce03#32, 0x00839393#32, 0x010e1e13#32,
  0x00736333#32, 0x01c36333#32, 0x00400293#32, 0x008b1393#32, 0x0072e2b3#32, 0x00ca1393#32,
  0x0072e2b3#32, 0x01831393#32, 0x0072e2b3#32, 0x030c9393#32, 0x0072e2b3#32, 0x00001537#32,
  0x00553023#32, 0x01253423#32, 0x01753823#32, 0x01853c23#32, 0x02053023#32, 0x02053423#32,
  0x02053823#32, 0x02053c23#32, 0x00000293#32, 0x04000593#32, 0x00001637#32, 0x20060613#32,
  0x00000073#32, 0x6b0000ef#32, 0x04050463#32, 0x00000413#32, 0x000b0493#32, 0x73c000ef#32,
  0x00070b93#32, 0x00078c13#32, 0x00080c93#32, 0x00090d13#32, 0x001b0b13#32, 0x00500293#32,
  0xf25b42e3#32, 0x02003283#32, 0x02803303#32, 0x005b9a63#32, 0x006c1863#32, 0x00100293#32,
  0x00000513#32, 0x00000073#32, 0x00100293#32, 0x00100513#32, 0x00000073#32
]

private theorem verifyTopCode_len : verifyTopCode.length = 155 := rfl

set_option maxRecDepth 8000 in
private theorem verifyTopCode_take_eq :
    (verifyImage.code.drop (((0x1000#64 : Word).toNat - 0x1000) / 4)).take verifyTopCode.length =
      verifyTopCode := by
  change (verifyCode.drop 0).take 155 = verifyTopCode
  rfl

theorem codeAt_verifyTop : CodeAt verifyImage 0x1000#64 verifyTopCode :=
  CodeAt.of_take (by decide) (by decide) (by rw [verifyTopCode_len]; decide) verifyTopCode_take_eq

/-- The 37 RV64IM instructions of `ver_wct_new` in `verifyImage` (`0x18bc..0x194c`). -/
def verWctCode : List (BitVec 32) := [
  0x000012b7#32, 0x24828293#32, 0x001b5313#32, 0x00331313#32, 0x006282b3#32, 0x0002b383#32,
  0x001b7313#32, 0x00030463#32, 0x0203d393#32, 0x00900993#32, 0x000b1463#32, 0x00a00993#32,
  0x00100313#32, 0x01331333#32, 0xfff30313#32, 0x0063fa33#32, 0x0133d533#32, 0x00008e37#32,
  0xfffe0e13#32, 0x01c57533#32, 0xd31ff0ef#32, 0x00100413#32, 0x000b0493#32, 0x000d0913#32,
  0x9ddff0ef#32, 0x000012b7#32, 0x70028293#32, 0x004b1313#32, 0x006282b3#32, 0x00e2b023#32,
  0x00f2b423#32, 0x01681333#32, 0x006dedb3#32, 0x001b0b13#32, 0x00500293#32, 0xf65b4ae3#32,
  0x851ff06f#32
]

private theorem verWctCode_len : verWctCode.length = 37 := rfl

set_option maxRecDepth 8000 in
private theorem verWctCode_take_eq :
    (verifyImage.code.drop ((VR_PC_ver_wct_new.toNat - 0x1000) / 4)).take verWctCode.length =
      verWctCode := by
  change (verifyCode.drop 524).take 37 = verWctCode
  rfl

theorem codeAt_verWct_verify : CodeAt verifyImage VR_PC_ver_wct_new verWctCode :=
  CodeAt.of_take (by decide) (by decide) (by rw [verWctCode_len]; decide) verWctCode_take_eq

private def SP_INIT : Word := BitVec.ofNat 64 MEMORY_BYTES

private theorem sp_init_toNat : SP_INIT.toNat = MEMORY_BYTES := by decide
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

private theorem bv_zeroExtend32_toNat (x : BitVec 32) : (x.zeroExtend 64).toNat = x.toNat := by
  change (BitVec.setWidth 64 x).toNat = x.toNat
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans x.isLt (by decide))]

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

private theorem nodeHiBit_eq_and1 (a : BitVec 256) :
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

private theorem testBit_toNat_eq_getLsbD {n : Nat} (v : BitVec n) (i : Nat) :
    v.toNat.testBit i = v.getLsbD i := rfl

private theorem getLsbD_mask64 (k i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hi]

private theorem pack_wireHMsg_w0 (w : Word) (ctrFts : BitVec 28)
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

private theorem hmsg_pos_extract (ans : BitVec 256) :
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

private theorem wct_coord_extract (ans : BitVec 256) (j : Fin 5) :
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

private theorem pack_forestRoot_w0 (roots : List Node) (hlen : roots.length = WCT_K) :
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

private theorem bv_combine_u24 (c : BitVec 24) :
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

private theorem pack_wireHWots_w0 (l leaf ctrL : Nat) (curRoot : Node)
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

private theorem nodeLo_eq_iff (nd : Node) (pk : PublicKey) :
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

private theorem InputsIntact.getWord32 {s₀ s : MachineState} (h : InputsIntact s₀ s)
    (a : Word) (ha : a.toNat < 0x1000) : s.getWord32 a = s₀.getWord32 a := by
  unfold MachineState.getWord32
  rw [h (alignToDword a) (by rw [alignToDword_toNat]; omega)]

private theorem InputsIntact.sigNodeAt {s₀ s : MachineState} (h : InputsIntact s₀ s)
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

private theorem wctCntValid_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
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
    change sig.extractLsb' 0 64 = (sig.extractLsb' 0 128).extractLsb' 0 64
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, Nat.zero_add, show i < 128 by omega, decide_true, Bool.true_and]
  · have ha : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * 1) = BitVec.ofNat 64 (LAYOUT_SIG + 8) := by decide
    rw [ha] at hm1; rw [hm1]
    change sig.extractLsb' 64 64 = (sig.extractLsb' 0 128).extractLsb' 64 64
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, Nat.zero_add, show 64+i < 128 by omega, decide_true, Bool.true_and]

private theorem public_node_at (s : MachineState) (sig : Bytes S_BYTES) (p : ParsedSig)
    (hbytes : ∀ i < S_BYTES, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + i)) = sig.extractLsb' (8 * i) 8)
    (hdec : decodeSig sig = some p) (k : Fin TOTAL_NODES) :
    SigNodeAt s k.val (p.nodes k) := by
  have hbase_al : (BitVec.ofNat 64 LAYOUT_SIG).toNat % 8 = 0 := by decide
  have hbytes' : ∀ i < S_BYTES, s.getByte (BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i) =
      sig.extractLsb' (8 * i) 8 := by
    intro i hi
    have hadd : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i = BitVec.ofNat 64 (LAYOUT_SIG + i) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
    rw [hadd]; exact hbytes i hi
  have hn : p.nodes k = mkNode (sig.extractLsb' (8 * (OFF_NODES + 16 * k.val)) 128)
      (sig.getLsbD (8 * OFF_HI + k.val)) := by
    unfold decodeSig at hdec
    injection hdec with hp
    subst hp
    change BitVec.cons _ (sig.extractLsb' (128 + 128 * k.val) 128) =
      BitVec.cons _ (sig.extractLsb' (8 * (OFF_NODES + 16 * k.val)) 128)
    rw [show 128 + 128*k.val = 8*(OFF_NODES+16*k.val) by unfold OFF_NODES; omega]
    rfl
  rw [hn]
  have hk := k.isLt
  have hlo0 : s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * k.val)) =
      sig.extractLsb' (8 * (OFF_NODES + 16 * k.val)) 64 := by
    have hm := getMem_of_getByte s (BitVec.ofNat 64 LAYOUT_SIG) sig hbase_al
      (by simp [LAYOUT_SIG, S_BYTES]) hbytes' (2 + 2 * k.val)
      (by simp [TOTAL_NODES, S_BYTES] at *; omega)
    have ha : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * (2 + 2 * k.val)) =
        BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * k.val) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, LAYOUT_SIG, OFF_NODES]; omega
    rw [ha] at hm
    simpa [OFF_NODES, show 64 * (2 + 2 * k.val) = 8 * (16 + 16 * k.val) by omega] using hm
  have hlo1 : s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * k.val + 8)) =
      sig.extractLsb' (8 * (OFF_NODES + 16 * k.val) + 64) 64 := by
    have hm := getMem_of_getByte s (BitVec.ofNat 64 LAYOUT_SIG) sig hbase_al
      (by simp [LAYOUT_SIG, S_BYTES]) hbytes' (2 + 2 * k.val + 1)
      (by simp [TOTAL_NODES, S_BYTES] at *; omega)
    have ha : BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 (8 * (2 + 2 * k.val + 1)) =
        BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * k.val + 8) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, LAYOUT_SIG, OFF_NODES]; omega
    rw [ha] at hm
    simpa [OFF_NODES, show 64 * (2 + 2 * k.val + 1) = 8 * (16 + 16 * k.val) + 64 by omega] using hm
  refine ⟨?_, ?_, ?_⟩
  · rw [hlo0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeLo0, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      Nat.zero_add, hi, decide_true, Bool.true_and, show i < 128 by omega, ↓reduceIte]
  · rw [hlo1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [nodeLo1, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      hi, decide_true, Bool.true_and, show 64 + i < 128 by omega, ↓reduceIte, Nat.add_assoc]
  · rw [nodeHi_mkNode]
    have hb := hbytes (OFF_HI + k.val / 8) (by simp [OFF_HI, TOTAL_NODES, S_BYTES] at *; omega)
    rw [show LAYOUT_SIG + (OFF_HI + k.val / 8) = LAYOUT_SIG + OFF_HI + k.val / 8 by omega] at hb
    rw [hb, BitVec.getLsbD_extractLsb']
    have hlt8 : k.val % 8 < 8 := Nat.mod_lt _ (by decide)
    simp [hlt8, show 8 * (OFF_HI + k.val / 8) + k.val % 8 = 8 * OFF_HI + k.val by omega]

/-! ============================================================================
    SECTION 3: Symbolic Basic Blocks of `verifyTopCode`
    ============================================================================ -/

private def vrBlkHMsg0      : List (BitVec 32) := (verifyTopCode.drop 1).take 26
private def vrBlkHMsgChk    : List (BitVec 32) := (verifyTopCode.drop 29).take 1
private def vrBlkHMsgPos    : List (BitVec 32) := (verifyTopCode.drop 30).take 3
private def vrBlkWctInit    : List (BitVec 32) := (verifyTopCode.drop 34).take 3
private def vrBlkWctCoord0  : List (BitVec 32) := (verWctCode.drop 0).take 8
private def vrBlkWctCoordSh : List (BitVec 32) := (verWctCode.drop 8).take 1
private def vrBlkWctH0      : List (BitVec 32) := (verWctCode.drop 9).take 2
private def vrBlkWctH1      : List (BitVec 32) := (verWctCode.drop 11).take 1
private def vrBlkWctCoord1  : List (BitVec 32) := (verWctCode.drop 12).take 8
private def vrBlkWctCallP   : List (BitVec 32) := (verWctCode.drop 21).take 3
private def vrBlkWctPost    : List (BitVec 32) := (verWctCode.drop 25).take 11
private def vrBlkFrPre      : List (BitVec 32) := (verifyTopCode.drop 68).take 15
private def vrBlkFrPost     : List (BitVec 32) := (verifyTopCode.drop 84).take 5
private def vrBlkHtH0       : List (BitVec 32) := (verifyTopCode.drop 89).take 3
private def vrBlkHtH1       : List (BitVec 32) := (verifyTopCode.drop 92).take 1
private def vrBlkHtAddr     : List (BitVec 32) := (verifyTopCode.drop 93).take 10
private def vrBlkHtHdr      : List (BitVec 32) := (verifyTopCode.drop 106).take 13
private def vrBlkHtBuf      : List (BitVec 32) := (verifyTopCode.drop 119).take 13
private def vrBlkHtChk      : List (BitVec 32) := (verifyTopCode.drop 134).take 1
private def vrBlkHtCallP    : List (BitVec 32) := (verifyTopCode.drop 135).take 2
private def vrBlkHtPost     : List (BitVec 32) := (verifyTopCode.drop 138).take 7
private def vrBlkPk0        : List (BitVec 32) := (verifyTopCode.drop 145).take 3
private def vrBlkPk1        : List (BitVec 32) := (verifyTopCode.drop 148).take 1
private def vrBlkOk         : List (BitVec 32) := (verifyTopCode.drop 149).take 2
private def vrBlkFail       : List (BitVec 32) := (verifyTopCode.drop 152).take 2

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

private theorem vrIndepHMsg0      : allPcIndep vrBlkHMsg0      = true := rfl
private theorem vrIndepHMsgChk    : allPcIndep vrBlkHMsgChk    = true := rfl
private theorem vrIndepHMsgPos    : allPcIndep vrBlkHMsgPos    = true := rfl
private theorem vrIndepWctInit    : allPcIndep vrBlkWctInit    = true := rfl
private theorem vrIndepWctCoord0  : allPcIndep vrBlkWctCoord0  = true := rfl
private theorem vrIndepWctCoordSh : allPcIndep vrBlkWctCoordSh = true := rfl
private theorem vrIndepWctH0      : allPcIndep vrBlkWctH0      = true := rfl
private theorem vrIndepWctH1      : allPcIndep vrBlkWctH1      = true := rfl
private theorem vrIndepWctCoord1  : allPcIndep vrBlkWctCoord1  = true := rfl
private theorem vrIndepWctCallP   : allPcIndep vrBlkWctCallP   = true := rfl
private theorem vrIndepWctPost    : allPcIndep vrBlkWctPost    = true := rfl
private theorem vrIndepFrPre      : allPcIndep vrBlkFrPre      = true := rfl
private theorem vrIndepFrPost     : allPcIndep vrBlkFrPost     = true := rfl
private theorem vrIndepHtH0       : allPcIndep vrBlkHtH0       = true := rfl
private theorem vrIndepHtH1       : allPcIndep vrBlkHtH1       = true := rfl
private theorem vrIndepHtAddr     : allPcIndep vrBlkHtAddr     = true := rfl
private theorem vrIndepHtHdr      : allPcIndep vrBlkHtHdr      = true := rfl
private theorem vrIndepHtBuf      : allPcIndep vrBlkHtBuf      = true := rfl
private theorem vrIndepHtChk      : allPcIndep vrBlkHtChk      = true := rfl
private theorem vrIndepHtCallP    : allPcIndep vrBlkHtCallP    = true := rfl
private theorem vrIndepHtPost     : allPcIndep vrBlkHtPost     = true := rfl
private theorem vrIndepPk0        : allPcIndep vrBlkPk0        = true := rfl
private theorem vrIndepPk1        : allPcIndep vrBlkPk1        = true := rfl
private theorem vrIndepOk         : allPcIndep vrBlkOk         = true := rfl
private theorem vrIndepFail       : allPcIndep vrBlkFail       = true := rfl

private theorem vrPresHMsg0      : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] vrSymHMsg0.res.st.regs = true := rfl
private theorem vrPresHMsgChk    : regFilePreserved [] vrSymHMsgChk.res.st.regs = true := rfl
private theorem vrPresHMsgPos    : regFilePreserved [.x26, .x28] vrSymHMsgPos.res.st.regs = true := rfl
private theorem vrPresWctInit    : regFilePreserved [.x21, .x22, .x27] vrSymWctInit.res.st.regs = true := rfl
private theorem vrPresWctCoord0  : regFilePreserved [.x5, .x6, .x7] vrSymWctCoord0.res.st.regs = true := rfl
private theorem vrPresWctCoordSh : regFilePreserved [.x7] vrSymWctCoordSh.res.st.regs = true := rfl
private theorem vrPresWctH0      : regFilePreserved [.x19] vrSymWctH0.res.st.regs = true := rfl
private theorem vrPresWctH1      : regFilePreserved [.x19] vrSymWctH1.res.st.regs = true := rfl
private theorem vrPresWctCoord1  : regFilePreserved [.x6, .x10, .x20, .x28] vrSymWctCoord1.res.st.regs = true := rfl
private theorem vrPresWctCallP   : regFilePreserved [.x8, .x9, .x18] vrSymWctCallP.res.st.regs = true := rfl
private theorem vrPresWctPost    : regFilePreserved [.x5, .x6, .x22, .x27] vrSymWctPost.res.st.regs = true := rfl
private theorem vrPresFrPre      : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] vrSymFrPre.res.st.regs = true := rfl
private theorem vrPresFrPost     : regFilePreserved [.x7, .x22, .x23, .x24, .x25] vrSymFrPost.res.st.regs = true := rfl
private theorem vrPresHtH0       : regFilePreserved [.x5, .x19] vrSymHtH0.res.st.regs = true := rfl
private theorem vrPresHtH1       : regFilePreserved [.x19] vrSymHtH1.res.st.regs = true := rfl
private theorem vrPresHtAddr     : regFilePreserved [.x5, .x6, .x18, .x20] vrSymHtAddr.res.st.regs = true := rfl
private theorem vrPresHtHdr      : regFilePreserved [.x5, .x6, .x7, .x28] vrSymHtHdr.res.st.regs = true := rfl
private theorem vrPresHtBuf      : regFilePreserved [.x5, .x6, .x10, .x11, .x12] vrSymHtBuf.res.st.regs = true := rfl
private theorem vrPresHtChk      : regFilePreserved [] vrSymHtChk.res.st.regs = true := rfl
private theorem vrPresHtCallP    : regFilePreserved [.x8, .x9] vrSymHtCallP.res.st.regs = true := rfl
private theorem vrPresHtPost     : regFilePreserved [.x5, .x22, .x23, .x24, .x25, .x26] vrSymHtPost.res.st.regs = true := rfl
private theorem vrPresPk0        : regFilePreserved [.x5, .x6] vrSymPk0.res.st.regs = true := rfl
private theorem vrPresPk1        : regFilePreserved [] vrSymPk1.res.st.regs = true := rfl
private theorem vrPresOk         : regFilePreserved [.x5, .x10] vrSymOk.res.st.regs = true := rfl
private theorem vrPresFail       : regFilePreserved [.x5, .x10] vrSymFail.res.st.regs = true := rfl

private theorem vrMemNilHMsgChk    : vrSymHMsgChk.res.st.mem = [] := rfl
private theorem vrMemNilHMsgPos    : vrSymHMsgPos.res.st.mem = [] := rfl
private theorem vrMemNilWctInit    : vrSymWctInit.res.st.mem = [] := rfl
private theorem vrMemNilWctCoord0  : vrSymWctCoord0.res.st.mem = [] := rfl
private theorem vrMemNilWctCoordSh : vrSymWctCoordSh.res.st.mem = [] := rfl
private theorem vrMemNilWctH0      : vrSymWctH0.res.st.mem = [] := rfl
private theorem vrMemNilWctH1      : vrSymWctH1.res.st.mem = [] := rfl
private theorem vrMemNilWctCoord1  : vrSymWctCoord1.res.st.mem = [] := rfl
private theorem vrMemNilWctCallP   : vrSymWctCallP.res.st.mem = [] := rfl
private theorem vrMemNilFrPost     : vrSymFrPost.res.st.mem = [] := rfl
private theorem vrMemNilHtH0       : vrSymHtH0.res.st.mem = [] := rfl
private theorem vrMemNilHtH1       : vrSymHtH1.res.st.mem = [] := rfl
private theorem vrMemNilHtAddr     : vrSymHtAddr.res.st.mem = [] := rfl
private theorem vrMemNilHtHdr      : vrSymHtHdr.res.st.mem = [] := rfl
private theorem vrMemNilHtChk      : vrSymHtChk.res.st.mem = [] := rfl
private theorem vrMemNilHtCallP    : vrSymHtCallP.res.st.mem = [] := rfl
private theorem vrMemNilHtPost     : vrSymHtPost.res.st.mem = [] := rfl
private theorem vrMemNilPk0        : vrSymPk0.res.st.mem = [] := rfl
private theorem vrMemNilPk1        : vrSymPk1.res.st.mem = [] := rfl
private theorem vrMemNilOk         : vrSymOk.res.st.mem = [] := rfl
private theorem vrMemNilFail       : vrSymFail.res.st.mem = [] := rfl

private theorem decode_lbu_x6_x5_0 : decodeInstruction 0x0002c303#32 = some (.base (.LBU .x6 .x5 0#12)) := rfl
private theorem decode_lbu_x7_x5_1 : decodeInstruction 0x0012c383#32 = some (.base (.LBU .x7 .x5 1#12)) := rfl
private theorem decode_lbu_x28_x5_2 : decodeInstruction 0x0022ce03#32 = some (.base (.LBU .x28 .x5 2#12)) := rfl
private theorem decode_jal_ch      : decodeInstruction 0x630000ef#32 = some (.base (.JAL .x1 0x630#21)) := rfl
private theorem decode_jal_bwc     : decodeInstruction 0x49c000ef#32 = some (.base (.JAL .x1 0x49c#21)) := rfl
private theorem decode_jal_vwct    : decodeInstruction 0x79c0006f#32 = some (.base (.JAL .x0 0x79c#21)) := rfl
private theorem decode_jal_wu      : decodeInstruction 0xd31ff0ef#32 = some (.base (.JAL .x1 0x1ffd30#21)) := rfl
private theorem decode_jal_vt1     : decodeInstruction 0x9ddff0ef#32 = some (.base (.JAL .x1 0x1ff9dc#21)) := rfl
private theorem decode_jal_wctDone : decodeInstruction 0x851ff06f#32 = some (.base (.JAL .x0 0x1ff850#21)) := rfl
private theorem decode_jal_dw      : decodeInstruction 0x6b0000ef#32 = some (.base (.JAL .x1 0x6b0#21)) := rfl
private theorem decode_jal_vt2     : decodeInstruction 0x73c000ef#32 = some (.base (.JAL .x1 0x73c#21)) := rfl

private theorem top_fetch_eq (idx : Nat) (w : BitVec 32) (hw : verifyTopCode[idx]? = some w)
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx)) :
    fetch verifyImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_verifyTop idx w hw s hpc

private theorem wct_fetch_eq (idx : Nat) (w : BitVec 32) (hw : verWctCode[idx]? = some w)
    (s : MachineState) (hpc : s.pc = VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * idx)) :
    fetch verifyImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_verWct_verify idx w hw s hpc

private theorem Steps.of_jal_zero_at {image : Image} {pc target : Word} {w : BitVec 32} {off : BitVec 21}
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

private theorem verFail_steps (s : MachineState) (hpc : s.pc = VR_PC_ver_fail) :
    ∃ t : MachineState,
      Steps verifyImage s 2 2 t ∧
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      t.getReg .x10 = 1#64 := by
  have hsub : CodeAt verifyImage VR_PC_ver_fail vrBlkFail := by
    simpa [vrBlkFail, VR_PC_ver_fail] using CodeAt.sub codeAt_verifyTop 152 2 (by rw [verifyTopCode_len]; decide)
  have hst : Steps verifyImage s 2 2 _ := symRun_reloc vrSymFail vrIndepFail hsub s hpc trivial
  set t := vrSymFail.res.st.toState s (vrSymFail.res.pc.eval s + (VR_PC_ver_fail - 0x1000#64))
  have htpc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 154) := by
    simp only [t, SymState.toState_pc, vrSymFail.res, E.eval]
    exact bv_reloc_pc0 VR_PC_ver_fail 8#64
  have hecall : verifyTopCode[154]? = some 0x00000073#32 := rfl
  refine ⟨t, hst, ?_, ?_, ?_⟩
  · rw [top_fetch_eq 154 _ hecall t htpc, decode_ecall]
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

private theorem wctUnrank_vf_sum (rank : Fin WCT_M) :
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

private theorem verWct_step_pre (mAns : BitVec 256) (coords : WctCoords)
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
  have hjal_vt_code : verWctCode[24]? = some 0x9ddff0ef#32 := rfl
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
  have hfJalVt : fetch verifyImage s6 = some (.base (.JAL .x1 0x1ff9dc#21)) := by
    rw [wct_fetch_eq 24 _ hjal_vt_code s6 hpc6, decode_jal_vt1]
  have hstJalVt := Steps.of_jal_ra hfJalVt
  set s7 := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 0x1ff9dc#21)
  have hpc7 : s7.pc = VR_PC_ver_tree := by
    change s6.pc + signExtend21 0x1ff9dc#21 = _; rw [hpc6]; decide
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

private theorem wctSigBase_step (j : Nat) (hj : j < WCT_K) :
    wctSigBase j + WCT_LC + wctHeight j = wctSigBase (j + 1) := by
  unfold WCT_K at hj
  interval_cases j <;> decide

private theorem wctSigBase_bound (j : Nat) (hj : j < WCT_K) :
    wctSigBase j + WCT_LC + wctHeight j ≤ TOTAL_NODES := by
  unfold WCT_K at hj
  interval_cases j <;> decide

private theorem verifyWctLoop_succ (pos : Nat) (coords : WctCoords) (nodes : Fin TOTAL_NODES → Node)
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

private theorem verWct_loop (s₀ : MachineState) (p : ParsedSig) (mAns : BitVec 256)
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
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 68) ∧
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
  have hsubDone : CodeAt verifyImage (VR_PC_ver_wct_new + BitVec.ofNat 64 (4 * 36)) [0x851ff06f#32] :=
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
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 68) ∧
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
        have hstDone := Steps.of_jal_zero_at (target := 0x1000#64 + BitVec.ofNat 64 (4 * 68))
          hsubDone decode_jal_wctDone (by decide) s9 hpc9
        set s10 := s9.setPC (0x1000#64 + BitVec.ofNat 64 (4 * 68))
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

private theorem verForestRoot_spec (s₀ : MachineState) (pos : Nat) (treeRoots : List Node)
    (_hpos : pos < 2 ^ 43) (hlen : treeRoots.length = WCT_K)
    (s : MachineState)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 68))
    (hsp : s.getReg .x2 = SP_INIT)
    (hs21 : s.getReg .x21 = BitVec.ofNat 64 66)
    (hs26 : s.getReg .x26 = BitVec.ofNat 64 pos)
    (hs27 : s.getReg .x27 = BitVec.ofNat 64 (hiMaskOf treeRoots))
    (hinp : InputsIntact s₀ s)
    (hfroot : ∀ k (hk : k < treeRoots.length),
      s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 treeRoots[k] ∧
      s.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 treeRoots[k]) :
    SimRun verifyImage s (hQuery (wireForestRoot pos treeRoots)) 22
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
        cost = ⟨21, 280, 2, 1⟩) := by
  have hlen5 : treeRoots.length = 5 := hlen
  have hnone : ∀ m, 5 ≤ m → treeRoots[m]? = none := fun m hm => List.getElem?_eq_none (by omega)
  have hsubPre : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 68)) vrBlkFrPre :=
    CodeAt.sub codeAt_verifyTop 68 15 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 84)) vrBlkFrPost :=
    CodeAt.sub codeAt_verifyTop 84 5 (by rw [verifyTopCode_len]; decide)
  have hecall_code : verifyTopCode[83]? = some 0x00000073#32 := rfl
  have hstPre : Steps verifyImage s 15 15 _ := symRun_reloc vrSymFrPre vrIndepFrPre hsubPre s hpc trivial
  set sPre := vrSymFrPre.res.st.toState s
    (vrSymFrPre.res.pc.eval s + (0x1000#64 + BitVec.ofNat 64 (4 * 68) - 0x1000#64))
  have hregsPre : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s sPre :=
    SymState.regsPreserved vrPresFrPre s _
  have hpcPre : sPre.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 83) := by
    simp only [sPre, SymState.toState_pc, vrSymFrPre.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 68)) 0x3c#64
  have hPre_x5 : sPre.getReg .x5 = 0#64 := by simp [sPre, vrSymFrPre.res, RegFile.get, E.eval]
  have hPre_x10 : sPre.getReg .x10 = 0x16F0#64 := by simp [sPre, vrSymFrPre.res, RegFile.get, E.eval, BinOp.eval]
  have hPre_x11 : sPre.getReg .x11 = BitVec.ofNat 64 (64 * 2) := by simp [sPre, vrSymFrPre.res, RegFile.get, E.eval]
  have hPre_x12 : sPre.getReg .x12 = ADDR_HOUT := by simp [sPre, vrSymFrPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfEcall : fetch verifyImage sPre = some (.base .ECALL) := by
    rw [top_fetch_eq 83 _ hecall_code sPre hpcPre, decode_ecall]
  have hvalid : hashArgumentsValid sPre = true :=
    hashArgumentsValid_of sPre 0x16F0#64 ADDR_HOUT 2 hPre_x10 hPre_x11 hPre_x12
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput sPre = wireForestRoot pos treeRoots := by
    rw [hashInput_eq_mkQuery sPre 0x16F0#64 2 (by decide) hPre_x10 hPre_x11 (by decide) (by decide)]
    unfold wireForestRoot wireCircuit
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
                  j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                       rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0x16f0#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, hs27, ↓reduceIte]
      exact pack_forestRoot_w0 treeRoots hlen
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x16f8#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, hs26, ↓reduceIte]
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x1700#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 0 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 0 (by omega)).1
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x1708#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 0 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 0 (by omega)).2
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 4) = 0x1710#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 1 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 1 (by omega)).1
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 5) = 0x1718#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 1 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 1 (by omega)).2
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 6) = 0x1720#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 2 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 2 (by omega)).1
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 7) = 0x1728#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 2 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 2 (by omega)).2
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 8) = 0x1730#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 3 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 3 (by omega)).1
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 9) = 0x1738#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 3 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 3 (by omega)).2
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 10) = 0x1740#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 4 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 4 (by omega)).1
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 11) = 0x1748#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod,
        ↓reduceIte, nodesPayloadWord, List.getElem?_eq_getElem (by omega : 4 < treeRoots.length)]
      simpa [ADDR_FROOT] using (hfroot 4 (by omega)).2
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 12) = 0x1750#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 5 (by decide)]
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 13) = 0x1758#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 5 (by decide)]
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 14) = 0x1760#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 6 (by decide)]
    · rw [show (0x16F0#64 : Word) + BitVec.ofNat 64 (8 * 15) = 0x1768#64 by decide]
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceDiv,
        ↓reduceIte, nodesPayloadWord, hnone 6 (by decide)]
  have hinpPre : InputsIntact s₀ sPre := by
    intro a ha
    have hne : ∀ k ∈ ([0x16f0#64, 0x16f8#64, 0x1750#64, 0x1758#64, 0x1760#64, 0x1768#64] : List Word),
        a ≠ k := by
      intro k hk heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq] at ha; simp at ha)
    have hmemEq : sPre.getMem a = s.getMem a := by
      simp only [sPre, SymState.toState_getMem, vrSymFrPre.res, memEval, Addr.eval, E.eval]
      simp [hne 0x16f0#64 (by simp), hne 0x16f8#64 (by simp), hne 0x1750#64 (by simp),
            hne 0x1758#64 (by simp), hne 0x1760#64 (by simp), hne 0x1768#64 (by simp)]
    rw [hmemEq, hinp a ha]
  have hPreHash := SimRun.steps_then hstPre (SimRun.of_hash hfEcall hPre_x5 hvalid hquery)
  let postOut (u : MachineState) : MachineState :=
    vrSymFrPost.res.st.toState u (vrSymFrPost.res.pc.eval u + (0x1000#64 + BitVec.ofNat 64 (4 * 84) - 0x1000#64))
  have hAll := SimRun.then_steps hPreHash (k := 5) (cyc := 5) (f := postOut)
    (fun u ans _ ⟨_, ⟨hu, _⟩, _, _⟩ _ => by
      subst hu
      have hpcU : (writeHash sPre ans).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 84) := by
        rw [writeHash_pc, hpcPre, BitVec.add_assoc]; rfl
      have hU12 : (writeHash sPre ans).getReg .x12 = ADDR_HOUT := by rw [writeHash_getReg, hPre_x12]
      exact symRun_reloc vrSymFrPost vrIndepFrPost hsubPost (writeHash sPre ans) hpcU (by
        simp [Result.obligs, vrSymFrPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hU12, ADDR_HOUT]; decide))
  refine hAll.conseq (m₂ := 22) (by omega) ?_
  rintro t frAns cost ⟨u, c1, ⟨c', ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words sPre frAns
  rw [hPre_x12] at hw
  have hregsPost : RegsPreserved [.x7, .x22, .x23, .x24, .x25] (writeHash sPre frAns) (postOut (writeHash sPre frAns)) :=
    SymState.regsPreserved vrPresFrPost _ _
  have hmemPost : ∀ a, (postOut (writeHash sPre frAns)).getMem a = (writeHash sPre frAns).getMem a :=
    SymState.memEq_of_nil vrMemNilFrPost _ _
  have hF12 : (writeHash sPre frAns).getReg .x12 = 0x1200#64 := by rw [writeHash_getReg, hPre_x12]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [postOut, SymState.toState_pc, vrSymFrPost.res, E.eval, VR_PC_ver_ht_loop]; decide
  · rw [hregsPost .x2 (by decide), writeHash_getReg, hregsPre .x2 (by decide), hsp]
  · rw [hregsPost .x21 (by decide), writeHash_getReg, hregsPre .x21 (by decide), hs21]
  · simp [postOut, vrSymFrPost.res, RegFile.get, E.eval]
  · simp only [postOut, SymState.toState_getReg, vrSymFrPost.res, RegFile.get, E.eval, BinOp.eval, hF12, BitVec.add_zero, BitVec.reduceAdd]
    rw [show (0x1200#64 : Word) = ADDR_HOUT by rfl, hw.1, nodeLo0_ansNode]
  · simp only [postOut, SymState.toState_getReg, vrSymFrPost.res, RegFile.get, E.eval, BinOp.eval, hF12, BitVec.add_zero, BitVec.reduceAdd]
    rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by rfl, hw.2.1, nodeLo1_ansNode]
  · simp only [postOut, SymState.toState_getReg, vrSymFrPost.res, RegFile.get, E.eval, BinOp.eval, hF12, BitVec.add_zero, BitVec.reduceAdd]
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

private theorem htSigBase_step (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + htL l + htHeight l = htSigBase (l + 1) := by
  unfold D_LAYERS at hl
  interval_cases l <;> rfl

private theorem htSigBase_bound (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + htL l + htHeight l ≤ TOTAL_NODES := by
  unfold D_LAYERS at hl
  interval_cases l <;> decide

private theorem verHt_loop (s₀ : MachineState) (p : ParsedSig)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k))
    (hctr₀ : ∀ (l : Fin D_LAYERS) (b : Nat), b < 3 →
      s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l.val + b)) =
        (p.ctrsHt l).extractLsb' (8 * b) 8) :
    ∀ (rem l remPos : Nat) (curRoot : Node) (s : MachineState),
      1 ≤ rem → l + rem = D_LAYERS → remPos < 2 ^ 43 →
      s.pc = VR_PC_ver_ht_loop →
      s.getReg .x2 = SP_INIT →
      s.getReg .x21 = BitVec.ofNat 64 (htSigBase l) →
      s.getReg .x22 = BitVec.ofNat 64 l →
      s.getReg .x23 = nodeLo0 curRoot →
      s.getReg .x24 = nodeLo1 curRoot →
      s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot) →
      s.getReg .x26 = BitVec.ofNat 64 remPos →
      InputsIntact s₀ s →
      SimRun verifyImage s (verifyHtLoop p.nodes p.ctrsHt rem remPos curRoot) (11820 * rem)
        (fun t res cost =>
          InputsIntact s₀ t ∧
          cost.steps ≤ 11820 * rem ∧
          cost.cycles ≤ 82900 * rem ∧
          match res with
          | none => t.pc = VR_PC_ver_fail
          | some topRoot =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 145) ∧
              t.getReg .x23 = nodeLo0 topRoot ∧
              t.getReg .x24 = nodeLo1 topRoot ∧
              t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit topRoot)) := by
  have hsubH0 : CodeAt verifyImage VR_PC_ver_ht_loop vrBlkHtH0 := by
    simpa [vrBlkHtH0, VR_PC_ver_ht_loop] using CodeAt.sub codeAt_verifyTop 89 3 (by rw [verifyTopCode_len]; decide)
  have hsubH1 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 92)) vrBlkHtH1 :=
    CodeAt.sub codeAt_verifyTop 92 1 (by rw [verifyTopCode_len]; decide)
  have hsubAddr : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 93)) vrBlkHtAddr :=
    CodeAt.sub codeAt_verifyTop 93 10 (by rw [verifyTopCode_len]; decide)
  have hsubHdr : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 106)) vrBlkHtHdr :=
    CodeAt.sub codeAt_verifyTop 106 13 (by rw [verifyTopCode_len]; decide)
  have hsubBuf : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 119)) vrBlkHtBuf :=
    CodeAt.sub codeAt_verifyTop 119 13 (by rw [verifyTopCode_len]; decide)
  have hsubChk : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 134)) vrBlkHtChk :=
    CodeAt.sub codeAt_verifyTop 134 1 (by rw [verifyTopCode_len]; decide)
  have hsubCP : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 135)) vrBlkHtCallP :=
    CodeAt.sub codeAt_verifyTop 135 2 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 138)) vrBlkHtPost :=
    CodeAt.sub codeAt_verifyTop 138 7 (by rw [verifyTopCode_len]; decide)
  have hlbu0_code : verifyTopCode[103]? = some 0x0002c303#32 := rfl
  have hlbu1_code : verifyTopCode[104]? = some 0x0012c383#32 := rfl
  have hlbu2_code : verifyTopCode[105]? = some 0x0022ce03#32 := rfl
  have hecall_code : verifyTopCode[132]? = some 0x00000073#32 := rfl
  have hjal_dw_code : verifyTopCode[133]? = some 0x6b0000ef#32 := rfl
  have hjal_vt_code : verifyTopCode[137]? = some 0x73c000ef#32 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro l remPos curRoot s _ hlrem hremPos hpc hsp hs21 hs22 hs23 hs24 hs25 hs26 hinp
    have hllt : l < D_LAYERS := by unfold D_LAYERS at *; omega
    have hl_eq : D_LAYERS - (rem' + 1) = l := by omega
    set hl := htHeight l
    have hhl_rng : hl = 8 ∨ hl = 9 := by unfold hl htHeight; split_ifs <;> simp
    have hhl_mod64 : (BitVec.ofNat 64 hl).toNat % 64 = hl := by
      rw [bv_ofNat_toNat_small (by omega)]; omega
    -- 1. Set s3 = hl (3 or 4 steps)
    have hstH0 : Steps verifyImage s 3 3 _ := symRun_reloc vrSymHtH0 vrIndepHtH0 hsubH0 s hpc trivial
    set s1 := vrSymHtH0.res.st.toState s (vrSymHtH0.res.pc.eval s + (VR_PC_ver_ht_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x19] s s1 := SymState.regsPreserved vrPresHtH0 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtH0 s _
    have hslt2 : BitVec.slt (BitVec.ofNat 64 l) 3#64 = decide (l < 3) :=
      bv_ofNat_slt_small (by unfold D_LAYERS at hllt; omega) (by decide)
    have hStepH : ∃ (kH : Nat) (s2 : MachineState),
        kH ≤ 1 ∧ Steps verifyImage s1 kH kH s2 ∧
        s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 93) ∧
        s2.getReg .x19 = BitVec.ofNat 64 hl ∧
        RegsPreserved [.x5, .x19] s s2 ∧
        (∀ a, s2.getMem a = s.getMem a) := by
      by_cases hl2 : l < 3
      · have hhl9 : hl = 9 := by simp [hl, htHeight, hl2]
        have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 92) := by
          simp only [s1, SymState.toState_pc, vrSymHtH0.res, E.eval, CmpOp.eval, hs22, hslt2, hl2,
            decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc0 VR_PC_ver_ht_loop 0xc#64
        have hstH1 : Steps verifyImage s1 1 1 _ := symRun_reloc vrSymHtH1 vrIndepHtH1 hsubH1 s1 hpc1 trivial
        set s2 := vrSymHtH1.res.st.toState s1
          (vrSymHtH1.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 92) - 0x1000#64))
        refine ⟨1, s2, le_rfl, hstH1, ?_, ?_,
          hregs1.trans (SymState.regsPreserved vrPresHtH1 s1 _) (fun _ h => h) (by decide),
          fun a => (SymState.memEq_of_nil vrMemNilHtH1 s1 _ a).trans (hmem1 a)⟩
        · simp only [s2, SymState.toState_pc, vrSymHtH1.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 92)) 4#64
        · rw [hhl9]; simp [s2, vrSymHtH1.res, RegFile.get, E.eval]
      · have hhl8 : hl = 8 := by simp [hl, htHeight, hl2]
        have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 93) := by
          simp only [s1, SymState.toState_pc, vrSymHtH0.res, E.eval, CmpOp.eval, hs22, hslt2, hl2,
            decide_false, Bool.not_false, ↓reduceIte]
          exact bv_reloc_pc0 VR_PC_ver_ht_loop 0x10#64
        refine ⟨0, s1, by omega, Steps.refl _, hpc1, ?_, hregs1, hmem1⟩
        rw [hhl8]; simp [s1, vrSymHtH0.res, RegFile.get, E.eval]
    obtain ⟨kH, s2, hkH, hstH1, hpc2, hs2_19, hregs_s_s2, hmem2⟩ := hStepH
    -- 2. vrBlkHtAddr (10 steps): s4 = leaf, s2 = tree, x5 = 0xDAE + 3*l
    have hstAddr : Steps verifyImage s2 10 10 _ := symRun_reloc vrSymHtAddr vrIndepHtAddr hsubAddr s2 hpc2 trivial
    set s3 := vrSymHtAddr.res.st.toState s2
      (vrSymHtAddr.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 93) - 0x1000#64))
    have hregs3 : RegsPreserved [.x5, .x6, .x18, .x20] s2 s3 := SymState.regsPreserved vrPresHtAddr s2 _
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil vrMemNilHtAddr s2 _ a).trans (hmem2 a)
    have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 103) := by
      simp only [s3, SymState.toState_pc, vrSymHtAddr.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 93)) 0x28#64
    set leaf := remPos % 2 ^ hl
    set tree := remPos / 2 ^ hl
    have hs2_22 : s2.getReg .x22 = BitVec.ofNat 64 l := by rw [hregs_s_s2 .x22 (by decide), hs22]
    have hs2_26 : s2.getReg .x26 = BitVec.ofNat 64 remPos := by rw [hregs_s_s2 .x26 (by decide), hs26]
    have hs3_s4 : s3.getReg .x20 = BitVec.ofNat 64 leaf := by
      simp only [s3, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval,
        hs2_19, hs2_26, hhl_mod64]
      exact bv_and_two_pow_sub_one hremPos (by omega)
    have hs3_s2 : s3.getReg .x18 = BitVec.ofNat 64 tree := by
      simp only [s3, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval,
        hs2_19, hs2_26, hhl_mod64]
      exact bv_ofNat_shr (lt_trans hremPos (by decide))
    have hs3_x5 : s3.getReg .x5 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l) := by
      have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
      simp only [s3, SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval,
        hs2_22, hsh1]
      rw [bv_ofNat_shl, bv_ofNat_add, show (0xdae#64 : Word) = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT) by decide,
          bv_ofNat_add]
      congr 1; omega
    -- 3. Three LBU steps for 3-byte ctrL
    set lFin : Fin D_LAYERS := ⟨l, hllt⟩
    have ha0 : s3.getReg .x5 + signExtend12 0#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 0) := by
      rw [hs3_x5]; simp [signExtend12]
    have ha1 : s3.getReg .x5 + signExtend12 1#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 1) := by
      rw [hs3_x5, show signExtend12 1#12 = BitVec.ofNat 64 1 by decide, bv_ofNat_add]
    have ha2 : s3.getReg .x5 + signExtend12 2#12 = BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 2) := by
      rw [hs3_x5, show signExtend12 2#12 = BitVec.ofNat 64 2 by decide, bv_ofNat_add]
    have hval_b : ∀ b < 3, accessValid (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + b)) 1 = true := fun b hb =>
      accessValid_of_nat _ 1
        (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at hllt ⊢; omega)]
            simp [LAYOUT_SIG, OFF_CTR_HT, MEMORY_BYTES, D_LAYERS] at hllt ⊢; omega) (by omega)
    have hflbu0 : fetch verifyImage s3 = some (.base (.LBU .x6 .x5 0#12)) := by
      rw [top_fetch_eq 103 _ hlbu0_code s3 hpc3, decode_lbu_x6_x5_0]
    have hstLbu0 := Steps.of_lbu hflbu0 (by rw [ha0]; exact hval_b 0 (by decide))
    set s4 := (s3.setReg .x6 ((s3.getByte (s3.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s3.pc + 4#64)
    have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 104) := by
      change s3.pc + 4#64 = _; rw [hpc3, BitVec.add_assoc]; rfl
    have hs4_x5 : s4.getReg .x5 = s3.getReg .x5 := by
      dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    have hflbu1 : fetch verifyImage s4 = some (.base (.LBU .x7 .x5 1#12)) := by
      rw [top_fetch_eq 104 _ hlbu1_code s4 hpc4, decode_lbu_x7_x5_1]
    have hstLbu1 := Steps.of_lbu hflbu1 (by rw [hs4_x5, ha1]; exact hval_b 1 (by decide))
    set s5 := (s4.setReg .x7 ((s4.getByte (s4.getReg .x5 + signExtend12 1#12)).zeroExtend 64)).setPC (s4.pc + 4#64)
    have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 105) := by
      change s4.pc + 4#64 = _; rw [hpc4, BitVec.add_assoc]; rfl
    have hs5_x5 : s5.getReg .x5 = s3.getReg .x5 := by
      dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs4_x5]
    have hflbu2 : fetch verifyImage s5 = some (.base (.LBU .x28 .x5 2#12)) := by
      rw [top_fetch_eq 105 _ hlbu2_code s5 hpc5, decode_lbu_x28_x5_2]
    have hstLbu2 := Steps.of_lbu hflbu2 (by rw [hs5_x5, ha2]; exact hval_b 2 (by decide))
    set s6 := (s5.setReg .x28 ((s5.getByte (s5.getReg .x5 + signExtend12 2#12)).zeroExtend 64)).setPC (s5.pc + 4#64)
    have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 106) := by
      change s5.pc + 4#64 = _; rw [hpc5, BitVec.add_assoc]; rfl
    have hmem6 : ∀ a, s6.getMem a = s.getMem a := fun a => by
      dsimp only [s6, s5, s4]
      simp only [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3 a]
    have hbyte_ctr : ∀ b < 3, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + b)) =
        (p.ctrsHt lFin).extractLsb' (8 * b) 8 := fun b hb => by
      rw [hinp.getByte _ (by rw [bv_ofNat_toNat_small (by simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at hllt ⊢; omega)]
                             simp [LAYOUT_SIG, OFF_CTR_HT, D_LAYERS] at hllt ⊢; omega)]
      exact hctr₀ lFin b hb
    have hs6_x6 : s6.getReg .x6 = ((p.ctrsHt lFin).extractLsb' 0 8).zeroExtend 64 := by
      dsimp only [s6, s5, s4]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), ha0]
      have hg : s3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 0)) =
          s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 0)) := by
        unfold MachineState.getByte; rw [hmem3]
      rw [hg, hbyte_ctr 0 (by decide)]
    have hs6_x7 : s6.getReg .x7 = ((p.ctrsHt lFin).extractLsb' 8 8).zeroExtend 64 := by
      dsimp only [s6, s5]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs4_x5, ha1]
      have hg : s4.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 1)) =
          s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 1)) := by
        unfold MachineState.getByte; dsimp only [s4]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]
      rw [hg, hbyte_ctr 1 (by decide)]
    have hs6_x28 : s6.getReg .x28 = ((p.ctrsHt lFin).extractLsb' 16 8).zeroExtend 64 := by
      dsimp only [s6]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs5_x5, ha2]
      have hg : s5.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 2)) =
          s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l + 2)) := by
        unfold MachineState.getByte; dsimp only [s5, s4]
        simp only [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]
      rw [hg, hbyte_ctr 2 (by decide)]
    have hregs_s3_s6 : RegsPreserved [.x6, .x7, .x28] s3 s6 := by
      have r4 : RegsPreserved [.x6] s3 s4 :=
        (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have r5 : RegsPreserved [.x7] s4 s5 :=
        (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have r6 : RegsPreserved [.x28] s5 s6 :=
        (setReg_regsPreserved (by decide) s5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have r45 : RegsPreserved [.x6, .x7] s3 s5 := r4.trans r5 (by decide) (by decide)
      exact r45.trans r6 (by decide) (by decide)
    have hregs_s_s6 : RegsPreserved [.x5, .x6, .x7, .x18, .x19, .x20, .x28] s s6 := by
      have r23 : RegsPreserved [.x5, .x6, .x18, .x19, .x20] s s3 := hregs_s_s2.trans hregs3 (by decide) (by decide)
      exact r23.trans hregs_s3_s6 (by decide) (by decide)
    -- 4. vrBlkHtHdr (13 steps) + vrBlkHtBuf (14 steps)
    have hstHdr : Steps verifyImage s6 13 13 _ := symRun_reloc vrSymHtHdr vrIndepHtHdr hsubHdr s6 hpc6 trivial
    set s7 := vrSymHtHdr.res.st.toState s6
      (vrSymHtHdr.res.pc.eval s6 + (0x1000#64 + BitVec.ofNat 64 (4 * 106) - 0x1000#64))
    have hregs7 : RegsPreserved [.x5, .x6, .x7, .x28] s6 s7 := SymState.regsPreserved vrPresHtHdr s6 _
    have hmem7 : ∀ a, s7.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil vrMemNilHtHdr s6 _ a).trans (hmem6 a)
    have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 119) := by
      simp only [s7, SymState.toState_pc, vrSymHtHdr.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 106)) 0x34#64
    have hs7_x5 : s7.getReg .x5 = BitVec.ofNat 64 (
        TAG_H_WOTS + (l % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 +
        ((p.ctrsHt lFin).toNat % 2 ^ 24) * 2 ^ 24 + nodeHiBit curRoot * 2 ^ 48) := by
      have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
      have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
      have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
      have hsh24 : (24#64 : Word).toNat % 64 = 24 := rfl
      have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
      have hs6_22 : s6.getReg .x22 = BitVec.ofNat 64 l := by rw [hregs_s_s6 .x22 (by decide), hs22]
      have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 leaf := by rw [hregs_s3_s6 .x20 (by decide), hs3_s4]
      have hs6_25 : s6.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot) := by rw [hregs_s_s6 .x25 (by decide), hs25]
      simp only [s7, SymState.toState_getReg, vrSymHtHdr.res, RegFile.get, E.eval, BinOp.eval,
        hs6_x6, hs6_x7, hs6_x28, hs6_22, hs6_20, hs6_25, hsh8, hsh12, hsh16, hsh24, hsh48]
      rw [bv_combine_u24 (p.ctrsHt lFin)]
      have hleaf_lt : leaf < 4096 := by
        have h1 : remPos % 2 ^ hl < 2 ^ hl := Nat.mod_lt _ (Nat.two_pow_pos hl)
        dsimp only [leaf]
        rcases hhl_rng with h | h <;> (rw [h] at h1 ⊢; omega)
      exact pack_wireHWots_w0 l leaf (p.ctrsHt lFin).toNat curRoot
        (by unfold D_LAYERS at hllt; omega) hleaf_lt (p.ctrsHt lFin).isLt
    have hstBuf : Steps verifyImage s7 13 13 _ := symRun_reloc vrSymHtBuf vrIndepHtBuf hsubBuf s7 hpc7 trivial
    set s8 := vrSymHtBuf.res.st.toState s7
      (vrSymHtBuf.res.pc.eval s7 + (0x1000#64 + BitVec.ofNat 64 (4 * 119) - 0x1000#64))
    have hregs8 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s7 s8 := SymState.regsPreserved vrPresHtBuf s7 _
    have hpc8 : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 132) := by
      simp only [s8, SymState.toState_pc, vrSymHtBuf.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 119)) 0x34#64
    have hregs_s_s8 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x18, .x19, .x20, .x28] s s8 := by
      have r67 : RegsPreserved [.x5, .x6, .x7, .x18, .x19, .x20, .x28] s s7 :=
        hregs_s_s6.trans hregs7 (by decide) (by decide)
      exact r67.trans hregs8 (by decide) (by decide)
    have hs7_18 : s7.getReg .x18 = BitVec.ofNat 64 tree := by
      rw [hregs7 .x18 (by decide), hregs_s3_s6 .x18 (by decide), hs3_s2]
    have hs7_23 : s7.getReg .x23 = nodeLo0 curRoot := by
      rw [hregs7 .x23 (by decide), hregs_s_s6 .x23 (by decide), hs23]
    have hs7_24 : s7.getReg .x24 = nodeLo1 curRoot := by
      rw [hregs7 .x24 (by decide), hregs_s_s6 .x24 (by decide), hs24]
    have hs8_x5 : s8.getReg .x5 = 0#64 := by simp [s8, vrSymHtBuf.res, RegFile.get, E.eval]
    have hs8_x10 : s8.getReg .x10 = ADDR_HBUF := by simp [s8, vrSymHtBuf.res, RegFile.get, E.eval, ADDR_HBUF]
    have hs8_x11 : s8.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s8, vrSymHtBuf.res, RegFile.get, E.eval]
    have hs8_x12 : s8.getReg .x12 = ADDR_HOUT := by simp [s8, vrSymHtBuf.res, RegFile.get, E.eval, ADDR_HOUT]
    have hfEcall : fetch verifyImage s8 = some (.base .ECALL) := by
      rw [top_fetch_eq 132 _ hecall_code s8 hpc8, decode_ecall]
    have hvalid : hashArgumentsValid s8 = true :=
      hashArgumentsValid_of s8 ADDR_HBUF ADDR_HOUT 1 hs8_x10 hs8_x11 hs8_x12
        le_rfl (by decide) (by decide) (by decide) (by decide)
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
          BitVec.reduceEq, Nat.reduceEqDiff, hs7_23, ↓reduceIte]
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, hs7_24, ↓reduceIte]
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
        simp only [s8, SymState.toState_getMem, vrSymHtBuf.res, memEval, Addr.eval, E.eval,
          BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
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
      rw [hm, hmem7 a, hinp a ha]
    have hPreSteps : Steps verifyImage s (3 + kH + 10 + 1 + 1 + 1 + 13 + 13) (3 + kH + 10 + 1 + 1 + 1 + 13 + 13) s8 :=
      Steps.of_eq (((((((hstH0.trans hstH1).trans hstAddr).trans hstLbu0).trans hstLbu1).trans hstLbu2).trans hstHdr).trans hstBuf)
        (by omega) (by omega)
    have hPreHash := SimRun.steps_then hPreSteps (SimRun.of_hash hfEcall hs8_x5 hvalid hquery)
    -- 5. Unfold verifyHtLoop and bind hQuery (wireHWots ...) with decode_wots + ver_tree + loop!
    unfold verifyHtLoop
    simp only [hl_eq]
    let Pht2 : MachineState → Option Node → ExecCost → Prop := fun t res c =>
      InputsIntact s₀ t ∧
      c.steps ≤ 11775 + 11820 * rem' ∧
      c.cycles ≤ 82725 + 82900 * rem' ∧
      match res with
      | none => t.pc = VR_PC_ver_fail
      | some topRoot =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 145) ∧
          t.getReg .x23 = nodeLo0 topRoot ∧
          t.getReg .x24 = nodeLo1 topRoot ∧
          t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit topRoot)
    refine (SimRun.bind hPreHash (m₂ := 11775 + 11820 * rem') (P₂ := fun _ _ _ => Pht2)
      (fun sHash wAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
      subst hsHash_eq
      have hpcH : (writeHash s8 wAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 133) := by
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
      -- jal ra, vdecode_wots_l (1 step)
      have hfJalDw : fetch verifyImage (writeHash s8 wAns) = some (.base (.JAL .x1 0x6b0#21)) := by
        rw [top_fetch_eq 133 _ hjal_dw_code _ hpcH, decode_jal_dw]
      have hstJalDw := Steps.of_jal_ra hfJalDw
      set s9 := ((writeHash s8 wAns).setReg .x1 ((writeHash s8 wAns).pc + 4#64)).setPC
        ((writeHash s8 wAns).pc + signExtend21 0x6b0#21)
      have hpc9 : s9.pc = VR_PC_vdecode_wots_l := by
        change (writeHash s8 wAns).pc + signExtend21 0x6b0#21 = _; rw [hpcH]; decide
      have hs9_ra : s9.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 134) := by
        dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpcH]; decide
      have hs9_22 : s9.getReg .x22 = BitVec.ofNat 64 l := by
        dsimp only [s9]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          writeHash_getReg, hregs_s_s8 .x22 (by decide), hs22]
      obtain ⟨kDw, cDw, s10, hkDw, hcDw, hstDw, hpc10, hdwPost, hregs10, hmem10⟩ :=
        decodeWotsL_verify_spec l hllt wAns s9 hpc9 hs9_22
          (by dsimp only [s9]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hwWords.1)
          (by dsimp only [s9]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hwWords.2.1)
      have hpc10' : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 134) := by
        rw [hpc10, hs9_ra]; decide
      -- vrBlkHtChk (1 step): beq a0, x0, +72 -> ver_fail
      have hstChk : Steps verifyImage s10 1 1 _ := symRun_reloc vrSymHtChk vrIndepHtChk hsubChk s10 hpc10' trivial
      set s11 := vrSymHtChk.res.st.toState s10
        (vrSymHtChk.res.pc.eval s10 + (0x1000#64 + BitVec.ofNat 64 (4 * 134) - 0x1000#64))
      have hregs11 : RegsPreserved [] s10 s11 := SymState.regsPreserved vrPresHtChk s10 _
      have hmem11 : ∀ a, s11.getMem a = s10.getMem a := SymState.memEq_of_nil vrMemNilHtChk s10 _
      have hinp11 : InputsIntact s₀ s11 := by
        have hinp9 : InputsIntact s₀ s9 := fun a ha => by
          dsimp only [s9]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hinpH a ha
        have hinp10 : InputsIntact s₀ s10 :=
          hinp9.of_memEqOutside hmem10 (fun rng hrng => by simp [decodeWotsMem] at hrng; subst hrng; decide)
        exact fun a ha => (hmem11 a).trans (hinp10 a ha)
      have hDwAll : Steps verifyImage (writeHash s8 wAns) (1 + kDw + 1) (1 + cDw + 1) s11 :=
        Steps.of_eq ((hstJalDw.trans hstDw).trans hstChk) (by omega) (by omega)
      cases hdw : decodeWots l wAns with
      | none =>
        rw [hdw] at hdwPost
        have hpc11 : s11.pc = VR_PC_ver_fail := by
          simp only [s11, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, hdwPost,
            beq_self_eq_true, ↓reduceIte, VR_PC_ver_fail]
          decide
        refine (SimRun.of_steps_val (none : Option Node) hDwAll).conseq
          (m₂ := 11775 + 11820 * rem') (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hinp11, by simp; omega, by simp; omega, hpc11⟩
      | some vHt =>
        rw [hdw] at hdwPost
        obtain ⟨hs10_a0, hdig10⟩ := hdwPost
        have hpc11 : s11.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 135) := by
          simp only [s11, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, hs10_a0,
            show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 134)) 4#64
        -- vrBlkHtCallP (2 steps) + jal ra, ver_tree_l (1 step)
        have hstCP : Steps verifyImage s11 2 2 _ := symRun_reloc vrSymHtCallP vrIndepHtCallP hsubCP s11 hpc11 trivial
        set s12 := vrSymHtCallP.res.st.toState s11
          (vrSymHtCallP.res.pc.eval s11 + (0x1000#64 + BitVec.ofNat 64 (4 * 135) - 0x1000#64))
        have hregs12 : RegsPreserved [.x8, .x9] s11 s12 := SymState.regsPreserved vrPresHtCallP s11 _
        have hmem12 : ∀ a, s12.getMem a = s11.getMem a := SymState.memEq_of_nil vrMemNilHtCallP s11 _
        have hpc12 : s12.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 137) := by
          simp only [s12, SymState.toState_pc, vrSymHtCallP.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 135)) 8#64
        have hfJalVt : fetch verifyImage s12 = some (.base (.JAL .x1 0x73c#21)) := by
          rw [top_fetch_eq 137 _ hjal_vt_code s12 hpc12, decode_jal_vt2]
        have hstJalVt := Steps.of_jal_ra hfJalVt
        set s13 := (s12.setReg .x1 (s12.pc + 4#64)).setPC (s12.pc + signExtend21 0x73c#21)
        have hpc13 : s13.pc = VR_PC_ver_tree_l := by
          change s12.pc + signExtend21 0x73c#21 = _; rw [hpc12]; decide
        have hs13_ra : s13.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 138) := by
          dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc12]; decide
        have hregs_s8_s11 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30, .x31] s8 s11 := by
          have r9b : RegsPreserved [.x1] (writeHash s8 wAns) s9 :=
            (setReg_regsPreserved (by decide) _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          have r9 : RegsPreserved [.x1] s8 s9 :=
            (writeHash_regsPreserved [] s8 wAns).trans r9b (by simp) (fun _ h => h)
          have r10 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30, .x31] s8 s10 :=
            r9.trans hregs10 (by decide) (by decide)
          exact r10.trans hregs11 (fun _ h => h) (by simp)
        have hregs_s11_s13 : RegsPreserved [.x1, .x8, .x9] s11 s13 := by
          have r13 : RegsPreserved [.x1] s12 s13 :=
            (setReg_regsPreserved (by decide) s12 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          exact hregs12.trans r13 (by decide) (by decide)
        have hregs_s8_s13 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x28, .x29, .x30, .x31] s8 s13 :=
          hregs_s8_s11.trans hregs_s11_s13 (by decide) (by decide)
        have hinp13 : InputsIntact s₀ s13 := fun a ha => by
          dsimp only [s13]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem12 a, hinp11 a ha]
        have hPrepSteps : Steps verifyImage (writeHash s8 wAns) (1 + kDw + 1 + 2 + 1) (1 + cDw + 1 + 2 + 1) s13 :=
          Steps.of_eq ((hDwAll.trans hstCP).trans hstJalVt) (by omega) (by omega)
        -- Call verTreeL_spec!
        set vf : Nat → Nat := htVf vHt
        set chains := sliceNodes p.nodes (htSigBase l) (htL l)
        set auth := sliceNodes p.nodes (htSigBase l + htL l) hl
        have hchainsLen : chains.length = leafL false l := by simp [chains, sliceNodes, leafL]
        have hauthLen : auth.length = hl := by simp [auth, sliceNodes]
        have hvalidW : wotsValid l vHt := ((decodeWots_some_iff l wAns vHt).mp hdw).2
        have hsumV : (∑ i ∈ Finset.range (leafL false l), vf i) = htV l := by
          simpa [leafL, vf] using htVf_sum hvalidW
        have hleaf_lt : leaf < 4096 := by
          have h1 : remPos % 2 ^ hl < 2 ^ hl := Nat.mod_lt _ (Nat.two_pow_pos hl)
          dsimp only [leaf]
          rcases hhl_rng with h | h <;> (rw [h] at h1 ⊢; omega)
        have hsigBound : htSigBase l + leafL false l + hl ≤ TOTAL_NODES := by
          simpa [leafL] using htSigBase_bound l hllt
        have hvt := verTreeL_spec l tree hl leaf (htSigBase l) vf chains auth
          (by unfold D_LAYERS at hllt; omega) (by omega) (by omega) hleaf_lt
          hchainsLen hauthLen hsigBound
          (fun ci hci => by
            simp only [leafL] at hci ⊢
            simpa [vf, leafMaxStep] using htVf_le hvalidW ci hci)
          s13 hpc13
          (by dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
              simp [s12, vrSymHtCallP.res, RegFile.get, E.eval])
          (by dsimp only [s13]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
              simp [s12, vrSymHtCallP.res, RegFile.get, E.eval, hregs_s8_s11 .x22 (by decide),
                hregs_s_s8 .x22 (by decide), hs22])
          (by rw [hregs_s8_s13 .x18 (by decide), hregs8 .x18 (by decide), hs7_18])
          (by rw [hregs_s8_s13 .x19 (by decide), hregs8 .x19 (by decide), hregs7 .x19 (by decide),
                  hregs_s3_s6 .x19 (by decide), hregs3 .x19 (by decide), hs2_19])
          (by rw [hregs_s8_s13 .x20 (by decide), hregs8 .x20 (by decide), hregs7 .x20 (by decide),
                  hregs_s3_s6 .x20 (by decide), hs3_s4])
          (by rw [hregs_s8_s13 .x21 (by decide), hregs_s_s8 .x21 (by decide), hs21])
          (by rw [hregs_s8_s13 .x2 (by decide), hregs_s_s8 .x2 (by decide), hsp]; exact sp_init_al)
          (by rw [hregs_s8_s13 .x2 (by decide), hregs_s_s8 .x2 (by decide), hsp]; exact sp_init_lo)
          (by rw [hregs_s8_s13 .x2 (by decide), hregs_s_s8 .x2 (by decide), hsp]; exact sp_init_hi)
          (fun ci hci => by
            simp only [leafL, Bool.false_eq_true, ↓reduceIte] at hci
            have hci21 : ci < 21 := by unfold htL at hci; split_ifs at hci <;> omega
            have hgb : s13.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s10.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
              unfold MachineState.getByte; dsimp only [s13]
              rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem12, hmem11]
            rw [hgb, hdig10 ⟨ci, hci21⟩ hci]; simp [vf, htVf, hci21])
          (fun i hi => by
            have hilt : i < htL l := by
              rw [hchainsLen] at hi
              simpa [leafL, Bool.false_eq_true, ↓reduceIte] using hi
            have hklt : htSigBase l + i < TOTAL_NODES := by
              have := htSigBase_bound l hllt; omega
            convert hinp13.sigNodeAt hklt (hsig₀ ⟨htSigBase l + i, hklt⟩) using 1
            simp [chains, sliceNodes, hklt])
          (fun i hi => by
            have hilt : i < hl := by omega
            have hklt : htSigBase l + htL l + i < TOTAL_NODES := by
              have := htSigBase_bound l hllt; omega
            rw [hchainsLen]
            simp only [leafL, Bool.false_eq_true, ↓reduceIte]
            convert hinp13.sigNodeAt hklt (hsig₀ ⟨htSigBase l + htL l + i, hklt⟩) using 1
            simp [auth, sliceNodes, hklt])
        have hVtRun := SimRun.steps_then hPrepSteps hvt
        let PhtTail : MachineState → Option Node → ExecCost → Prop := fun t res c =>
          InputsIntact s₀ t ∧
          c.steps ≤ 7 + 11820 * rem' ∧
          c.cycles ≤ 7 + 82900 * rem' ∧
          match res with
          | none => t.pc = VR_PC_ver_fail
          | some topRoot =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 145) ∧
              t.getReg .x23 = nodeLo0 topRoot ∧
              t.getReg .x24 = nodeLo1 topRoot ∧
              t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit topRoot)
        refine (SimRun.bind hVtRun (m₂ := 7 + 11820 * rem') (P₂ := fun _ _ _ => PhtTail)
          (fun s14 nextRoot cVt ⟨cV,
            ⟨hpc14, hs14_14, hs14_15, hs14_16, hs14_21, hregs14, hmem14, hstV, hcyV, _, _⟩, _, _⟩ _ => by
          have hpc14' : s14.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 138) := by
            rw [hpc14, hs13_ra]; decide
          have hs13_sp : s13.getReg .x2 = SP_INIT := by
            rw [hregs_s8_s13 .x2 (by decide), hregs_s_s8 .x2 (by decide), hsp]
          rw [hs13_sp] at hmem14
          have hinp14 : InputsIntact s₀ s14 :=
            hinp13.of_memEqOutside hmem14 (fun rng hrng => by
              simp only [verTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl | rfl <;> ((try rw [sp_init_toNat]); decide))
          -- vrBlkHtPost (7 steps)
          have hstPost : Steps verifyImage s14 7 7 _ :=
            symRun_reloc vrSymHtPost vrIndepHtPost hsubPost s14 hpc14' trivial
          set s15 := vrSymHtPost.res.st.toState s14
            (vrSymHtPost.res.pc.eval s14 + (0x1000#64 + BitVec.ofNat 64 (4 * 138) - 0x1000#64))
          have hregs15 : RegsPreserved [.x5, .x22, .x23, .x24, .x25, .x26] s14 s15 :=
            SymState.regsPreserved vrPresHtPost s14 _
          have hmem15 : ∀ a, s15.getMem a = s14.getMem a := SymState.memEq_of_nil vrMemNilHtPost s14 _
          have hinp15 : InputsIntact s₀ s15 := fun a ha => (hmem15 a).trans (hinp14 a ha)
          have hs14_22 : s14.getReg .x22 = BitVec.ofNat 64 l := by
            rw [hregs14 .x22 (by decide), hregs_s8_s13 .x22 (by decide), hregs_s_s8 .x22 (by decide), hs22]
          have hs14_18 : s14.getReg .x18 = BitVec.ofNat 64 tree := by
            rw [hregs14 .x18 (by decide), hregs_s8_s13 .x18 (by decide), hregs8 .x18 (by decide), hs7_18]
          have hs15_23 : s15.getReg .x23 = nodeLo0 nextRoot := by
            simp [s15, vrSymHtPost.res, RegFile.get, E.eval, hs14_14]
          have hs15_24 : s15.getReg .x24 = nodeLo1 nextRoot := by
            simp [s15, vrSymHtPost.res, RegFile.get, E.eval, hs14_15]
          have hs15_25 : s15.getReg .x25 = BitVec.ofNat 64 (nodeHiBit nextRoot) := by
            simp [s15, vrSymHtPost.res, RegFile.get, E.eval, hs14_16]
          have hslt : BitVec.slt (BitVec.ofNat 64 l + 1#64) 5#64 = decide (l + 1 < 5) := by
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
                show (5#64 : Word) = BitVec.ofNat 64 5 by rfl]
            exact bv_ofNat_slt_small (by unfold D_LAYERS at hllt; omega) (by decide)
          cases rem' with
          | zero =>
            have hl5 : l + 1 = 5 := by unfold D_LAYERS at hlrem; omega
            have hpc15 : s15.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 145) := by
              simp only [s15, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                hs14_22, hslt, hl5, show ¬ (5 < 5) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 138)) 0x1c#64
            unfold verifyHtLoop
            refine (SimRun.of_steps_val (some nextRoot) hstPost).conseq (m₂ := 7 + 11820 * 0) (by omega) ?_
            rintro t res c ⟨rfl, rfl, rfl⟩ _
            exact ⟨hinp15, by simp, by simp, hpc15, hs15_23, hs15_24, hs15_25⟩
          | succ rem'' =>
            have hlt5 : l + 1 < 5 := by unfold D_LAYERS at hlrem; omega
            have hpc15 : s15.pc = VR_PC_ver_ht_loop := by
              simp only [s15, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                hs14_22, hslt, hlt5, decide_true, ↓reduceIte, VR_PC_ver_ht_loop]
              decide
            have htree_lt : tree < 2 ^ 43 := lt_of_le_of_lt (Nat.div_le_self remPos _) hremPos
            have hrec := ih (l + 1) tree nextRoot s15 (by omega) (by omega) htree_lt hpc15
              (by rw [hregs15 .x2 (by decide), hregs14 .x2 (by decide), hs13_sp])
              (by rw [hregs15 .x21 (by decide), hs14_21]
                  simp only [leafL, Bool.false_eq_true, ↓reduceIte]
                  change BitVec.ofNat 64 (htSigBase l + htL l + htHeight l) = BitVec.ofNat 64 (htSigBase (l + 1))
                  rw [htSigBase_step l hllt])
              (by simp only [s15, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval,
                    hs14_22, bv_ofNat_add])
              hs15_23 hs15_24 hs15_25
              (by simp [s15, vrSymHtPost.res, RegFile.get, E.eval, hs14_18])
              hinp15
            refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 7 + 11820 * (rem'' + 1)) le_rfl ?_
            rintro t res c ⟨c', ⟨htinp, hst', hcy', hmatch⟩, _, rfl⟩ _
            exact ⟨htinp, by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
          (m₂ := 11775 + 11820 * rem') (by
            have hV_le : htV l ≤ 508 := by unfold htV; split_ifs <;> omega
            rw [hsumV]; unfold verTreeMaxSteps; simp only [Bool.false_eq_true, ↓reduceIte]
            rcases hhl_rng with h | h <;> (rw [h]; omega)) ?_
        rintro t res c ⟨s14, nextRoot, cVt, cTail, ⟨cV, ⟨_, _, _, _, _, _, _, hstV, hcyV, _, _⟩, _, rfl⟩, _,
          ⟨htinp, hstT, hcyT, hmatch⟩, _, rfl⟩ _
        have hV_le : htV l ≤ 508 := by unfold htV; split_ifs <;> omega
        rw [hsumV] at hstV hcyV
        unfold verTreeMaxSteps at hstV
        unfold verTreeMaxCycles at hcyV
        simp only [Bool.false_eq_true, ↓reduceIte] at hstV hcyV
        refine ⟨htinp, ?_, ?_, hmatch⟩
        · simp only [ExecCost.add] at *; rcases hhl_rng with h | h <;> (rw [h] at hstV; omega)
        · simp only [ExecCost.add] at *; rcases hhl_rng with h | h <;> (rw [h] at hcyV; omega))).conseq
      (m₂ := 11820 * (rem' + 1)) (by omega) ?_
    rintro t res cost ⟨sHash, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
      ⟨htinp, hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨htinp, ?_, ?_, hmatch⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES] at *; omega

/-! ============================================================================
    SECTION 8: Master Lockstep Simulation (`verify_execSim`) & Certificate Theorems
    ============================================================================ -/

/-- Phase 6 (`0x12b0..0x12d4`): final PK check (or immediate fail when `htRes = none`). -/
private theorem verify_phase6_pk (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (htRes : Option Node) (s14 : MachineState)
    (hinp14 : InputsIntact s₀ s14)
    (hmatch14 : match htRes with
      | none => s14.pc = VR_PC_ver_fail
      | some topRoot =>
          s14.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 145) ∧
          s14.getReg .x23 = nodeLo0 topRoot ∧
          s14.getReg .x24 = nodeLo1 topRoot ∧
          s14.getReg .x25 = BitVec.ofNat 64 (nodeHiBit topRoot)) :
    SimRun verifyImage s14
      (match htRes with
       | none => pure none
       | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none) 6
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles ≤ 6) := by
  have hsubPk0 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 145)) vrBlkPk0 :=
    CodeAt.sub codeAt_verifyTop 145 3 (by rw [verifyTopCode_len]; decide)
  have hsubPk1 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 148)) vrBlkPk1 :=
    CodeAt.sub codeAt_verifyTop 148 1 (by rw [verifyTopCode_len]; decide)
  have hsubOk : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 149)) vrBlkOk :=
    CodeAt.sub codeAt_verifyTop 149 2 (by rw [verifyTopCode_len]; decide)
  have hecallOk_code : verifyTopCode[151]? = some 0x00000073#32 := rfl
  cases htRes with
  | none =>
    refine (verFail_simRun s14 hmatch14).conseq (m₂ := 6) (by omega) ?_
    rintro t res c ⟨rfl, hf, hx5, hx10, rfl⟩ _
    exact ⟨hf, hx5, by simp [hx10], by simp⟩
  | some topRoot =>
    obtain ⟨hpc14, hs14_23, hs14_24, _⟩ := hmatch14
    have hstPk0 : Steps verifyImage s14 3 3 _ :=
      symRun_reloc vrSymPk0 vrIndepPk0 hsubPk0 s14 hpc14 trivial
    set s15 := vrSymPk0.res.st.toState s14
      (vrSymPk0.res.pc.eval s14 + (0x1000#64 + BitVec.ofNat 64 (4 * 145) - 0x1000#64))
    have hregs15 : RegsPreserved [.x5, .x6] s14 s15 := SymState.regsPreserved vrPresPk0 s14 _
    have hpk0 : s14.getMem 0x20#64 = pk.extractLsb' 0 64 := by
      rw [hinp14 0x20#64 (by decide)]
      simpa [LAYOUT_PK] using hpk₀ 0 (by decide)
    have hpk1 : s14.getMem 0x28#64 = pk.extractLsb' 64 64 := by
      rw [hinp14 0x28#64 (by decide)]
      simpa [LAYOUT_PK] using hpk₀ 1 (by decide)
    have hs15_x6 : s15.getReg .x6 = pk.extractLsb' 64 64 := by
      simp only [s15, SymState.toState_getReg, vrSymPk0.res, RegFile.get, E.eval, hpk1]
    have hs15_24 : s15.getReg .x24 = nodeLo1 topRoot := by
      rw [hregs15 .x24 (by decide), hs14_24]
    by_cases hlo0 : nodeLo0 topRoot = pk.extractLsb' 0 64
    · have hpc15 : s15.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 148) := by
        simp only [s15, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval,
          hs14_23, hpk0, hlo0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 145)) 0xc#64
      have hstPk1 : Steps verifyImage s15 1 1 _ :=
        symRun_reloc vrSymPk1 vrIndepPk1 hsubPk1 s15 hpc15 trivial
      set s16 := vrSymPk1.res.st.toState s15
        (vrSymPk1.res.pc.eval s15 + (0x1000#64 + BitVec.ofNat 64 (4 * 148) - 0x1000#64))
      by_cases hlo1 : nodeLo1 topRoot = pk.extractLsb' 64 64
      · have hpk_eq : nodeLo topRoot = pk := (nodeLo_eq_iff topRoot pk).mpr ⟨hlo0, hlo1⟩
        simp only [hpk_eq, ↓reduceIte]
        have hpc16 : s16.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 149) := by
          simp only [s16, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval,
            hs15_24, hs15_x6, hlo1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 148)) 4#64
        have hstOk : Steps verifyImage s16 2 2 _ :=
          symRun_reloc vrSymOk vrIndepOk hsubOk s16 hpc16 trivial
        set s17 := vrSymOk.res.st.toState s16
          (vrSymOk.res.pc.eval s16 + (0x1000#64 + BitVec.ofNat 64 (4 * 149) - 0x1000#64))
        have hpc17 : s17.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 151) := by
          simp only [s17, SymState.toState_pc, vrSymOk.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 149)) 8#64
        have hOkSteps : Steps verifyImage s14 6 6 s17 :=
          Steps.of_eq ((hstPk0.trans hstPk1).trans hstOk) rfl rfl
        refine (SimRun.of_steps_val (some ()) hOkSteps).conseq le_rfl ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨by rw [top_fetch_eq 151 _ hecallOk_code s17 hpc17, decode_ecall],
          by simp [s17, vrSymOk.res, RegFile.get, E.eval],
          by simp [s17, vrSymOk.res, RegFile.get, E.eval], by simp⟩
      · have hpk_ne : nodeLo topRoot ≠ pk := fun h => hlo1 ((nodeLo_eq_iff topRoot pk).mp h).2
        simp only [hpk_ne, ↓reduceIte]
        have hpc16 : s16.pc = VR_PC_ver_fail := by
          simp only [s16, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval,
            hs15_24, hs15_x6, bne_iff_ne.mpr hlo1, ↓reduceIte, VR_PC_ver_fail]
          decide
        have hP01 : Steps verifyImage s14 4 4 s16 := Steps.of_eq (hstPk0.trans hstPk1) rfl rfl
        refine (SimRun.steps_then hP01 (verFail_simRun s16 hpc16)).conseq (m₂ := 6) le_rfl ?_
        rintro t res c ⟨c', ⟨rfl, hf, hx5, hx10, rfl⟩, _, rfl⟩ _
        exact ⟨hf, hx5, by simp [hx10], by simp [ExecCost.add]⟩
    · have hpk_ne : nodeLo topRoot ≠ pk := fun h => hlo0 ((nodeLo_eq_iff topRoot pk).mp h).1
      simp only [hpk_ne, ↓reduceIte]
      have hpc15 : s15.pc = VR_PC_ver_fail := by
        simp only [s15, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval,
          hs14_23, hpk0, bne_iff_ne.mpr hlo0, ↓reduceIte, VR_PC_ver_fail]
        decide
      refine (SimRun.steps_then hstPk0 (verFail_simRun s15 hpc15)).conseq (m₂ := 6) (by omega) ?_
      rintro t res c ⟨c', ⟨rfl, hf, hx5, hx10, rfl⟩, _, rfl⟩ _
      exact ⟨hf, hx5, by simp [hx10], by simp [ExecCost.add]⟩

/-- Phases 4 + 5 + 6 combined: `wireForestRoot` -> `verifyHtLoop` -> final PK check. -/
private theorem verify_tail_fr_to_pk (s₀ : MachineState) (pk : PublicKey) (p : ParsedSig)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k))
    (hctr₀ : ∀ (l : Fin D_LAYERS) (b : Nat), b < 3 →
      s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l.val + b)) =
        (p.ctrsHt l).extractLsb' (8 * b) 8)
    (pos : Nat) (hpos : pos < 2 ^ 43)
    (treeRoots : List Node) (hlenTR : treeRoots.length = WCT_K)
    (s12 : MachineState)
    (hpc12 : s12.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 68))
    (hsp12 : s12.getReg .x2 = SP_INIT)
    (hs12_21 : s12.getReg .x21 = BitVec.ofNat 64 66)
    (hs12_26 : s12.getReg .x26 = BitVec.ofNat 64 pos)
    (hs12_27 : s12.getReg .x27 = BitVec.ofNat 64 (hiMaskOf treeRoots))
    (hinp12 : InputsIntact s₀ s12)
    (hfroot12 : ∀ k (hk : k < treeRoots.length),
      s12.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k)) = nodeLo0 treeRoots[k] ∧
      s12.getMem (ADDR_FROOT + BitVec.ofNat 64 (16 * k + 8)) = nodeLo1 treeRoots[k]) :
    SimRun verifyImage s12
      (do
        let frAns ← hQuery (wireForestRoot pos treeRoots)
        let htRes ← verifyHtLoop p.nodes p.ctrsHt D_LAYERS pos (ansNode frAns)
        match htRes with
        | none => pure none
        | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none)
      59151
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles ≤ 414810) := by
  have hFrRun := verForestRoot_spec s₀ pos treeRoots hpos hlenTR s12 hpc12
    hsp12 hs12_21 hs12_26 hs12_27 hinp12 hfroot12
  let Ppk : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
    fetch verifyImage t = some (.base .ECALL) ∧
    t.getReg .x5 = 1#64 ∧
    (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
    cost.cycles ≤ 6
  let PhtPk : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
    fetch verifyImage t = some (.base .ECALL) ∧
    t.getReg .x5 = 1#64 ∧
    (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
    cost.cycles ≤ 414506
  refine (SimRun.bind hFrRun (m₂ := 59106) (P₂ := fun _ _ _ => PhtPk)
    (fun s13 frAns cFr ⟨hpc13, hsp13, hs13_21, hs13_22, hs13_23, hs13_24, hs13_25, hs13_26, hinp13, _⟩ _ => by
      have hHtRun := verHt_loop s₀ p hsig₀ hctr₀ D_LAYERS 0 pos (ansNode frAns) s13
        (by decide) rfl hpos hpc13 hsp13
        (by simpa [htSigBase] using hs13_21) hs13_22 hs13_23 hs13_24 hs13_25 hs13_26 hinp13
      refine (SimRun.bind hHtRun (m₂ := 6) (P₂ := fun _ _ _ => Ppk)
        (fun s14 htRes _ ⟨hinp14, _, _, hmatch14⟩ _ =>
          verify_phase6_pk s₀ pk hpk₀ htRes s14 hinp14 hmatch14)).conseq (m₂ := 59106)
        (by unfold D_LAYERS; omega) ?_
      rintro t idealOut c ⟨s14, htRes, cHt, cPk, ⟨_, _, hcyHt, _⟩, _, ⟨hf, hx5, hout, hcyPk⟩, _, rfl⟩ _
      refine ⟨hf, hx5, hout, ?_⟩
      simp only [ExecCost.add, D_LAYERS] at hcyHt ⊢; omega)).conseq (m₂ := 59151) (by omega) ?_
  rintro t idealOut cost ⟨s13, frAns, cFr, cRest, ⟨_, _, _, _, _, _, _, _, _, hcFr⟩, _,
    ⟨hf, hx5, hout, hcyR⟩, _, rfl⟩ _
  rw [hcFr]
  refine ⟨hf, hx5, hout, ?_⟩
  simp only [ExecCost.add]; omega

/-- Phase 2 post-`H_msg` (`0x1070..0x109c`): `check_hmsg` + `pos` + `build_wct_cnt` + `wctInit`. -/
private theorem verify_phase2_bwc (s₀ : MachineState) (pk : PublicKey) (p : ParsedSig) (mAns : BitVec 256)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k))
    (hctr₀ : ∀ (l : Fin D_LAYERS) (b : Nat), b < 3 →
      s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l.val + b)) =
        (p.ctrsHt l).extractLsb' (8 * b) 8)
    (sH : MachineState)
    (hpcH : sH.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 28))
    (hspH : sH.getReg .x2 = SP_INIT)
    (hx12H : sH.getReg .x12 = 0x1240#64)
    (hdigH : DigValid mAns sH)
    (hinpH : InputsIntact s₀ sH) :
    SimRun verifyImage sH
      (match decodeHMsg mAns with
       | none => pure none
       | some (posBv, coords) => do
           let treeRoots ← verifyWctLoop posBv.toNat coords p.nodes WCT_K []
           let frAns ← hQuery (wireForestRoot posBv.toNat treeRoots)
           let htRes ← verifyHtLoop p.nodes p.ctrsHt D_LAYERS posBv.toNat (ansNode frAns)
           match htRes with
           | none => pure none
           | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none)
      125000
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles ≤ 522000) := by
  have hjalCh_code : verifyTopCode[28]? = some 0x630000ef#32 := rfl
  have hsubChk : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 29)) vrBlkHMsgChk :=
    CodeAt.sub codeAt_verifyTop 29 1 (by rw [verifyTopCode_len]; decide)
  have hsubPos : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 30)) vrBlkHMsgPos :=
    CodeAt.sub codeAt_verifyTop 30 3 (by rw [verifyTopCode_len]; decide)
  have hjalBwc_code : verifyTopCode[33]? = some 0x49c000ef#32 := rfl
  have hsubWctInit : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 34)) vrBlkWctInit :=
    CodeAt.sub codeAt_verifyTop 34 3 (by rw [verifyTopCode_len]; decide)
  have hsubVwct : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 37)) [0x79c0006f#32] :=
    CodeAt.sub codeAt_verifyTop 37 1 (by rw [verifyTopCode_len]; decide)
  -- 1. jal ra, check_hmsg (1 step) + check_hmsg (≤ 27 steps)
  have hfJalCh : fetch verifyImage sH = some (.base (.JAL .x1 0x630#21)) := by
    rw [top_fetch_eq 28 _ hjalCh_code sH hpcH, decode_jal_ch]
  have hstJalCh := Steps.of_jal_ra hfJalCh
  set sC0 := (sH.setReg .x1 (sH.pc + 4#64)).setPC (sH.pc + signExtend21 0x630#21)
  have hpcC0 : sC0.pc = VR_PC_check_hmsg := by
    change sH.pc + signExtend21 0x630#21 = _; rw [hpcH]; decide
  have hsC0_ra : sC0.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 29) := by
    dsimp only [sC0]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpcH]; decide
  have hmemC0 : ∀ a, sC0.getMem a = sH.getMem a := fun a => by
    dsimp only [sC0]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨kCh, sC1, hkCh, hstCh, hpcC1, hsC1_a0, hregsCh, hmemCh⟩ :=
    checkHMsg_spec codeAt_checkHMsg_verify mAns sC0 hpcC0
      (by rw [hmemC0]; simpa [ADDR_DIG] using hdigH 0 (by decide))
      (by rw [hmemC0]; simpa [ADDR_DIG] using hdigH 1 (by decide))
      (by rw [hmemC0]; simpa [ADDR_DIG] using hdigH 2 (by decide))
      (by rw [hmemC0]; simpa [ADDR_DIG] using hdigH 3 (by decide))
  have hpcC1' : sC1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 29) := by
    rw [hpcC1, hsC0_ra]; decide
  have hmemH_sC1 : ∀ a, sC1.getMem a = sH.getMem a := fun a => (hmemCh a).trans (hmemC0 a)
  -- 2. vrBlkHMsgChk (1 step): beq a0, x0, ver_fail
  have hstChk : Steps verifyImage sC1 1 1 _ :=
    symRun_reloc vrSymHMsgChk vrIndepHMsgChk hsubChk sC1 hpcC1' trivial
  set s7 := vrSymHMsgChk.res.st.toState sC1
    (vrSymHMsgChk.res.pc.eval sC1 + (0x1000#64 + BitVec.ofNat 64 (4 * 29) - 0x1000#64))
  have hregs7 : RegsPreserved [] sC1 s7 := SymState.regsPreserved vrPresHMsgChk sC1 _
  have hmem7 : ∀ a, s7.getMem a = sH.getMem a := fun a =>
    (SymState.memEq_of_nil vrMemNilHMsgChk sC1 _ a).trans (hmemH_sC1 a)
  have hChkAll : Steps verifyImage sH (1 + kCh + 1) (1 + kCh + 1) s7 :=
    Steps.of_eq ((hstJalCh.trans hstCh).trans hstChk) (by omega) (by omega)
  cases hdm : decodeHMsg mAns with
  | none =>
    rw [hdm] at hsC1_a0
    have hsC1_a0' : sC1.getReg .x10 = 0#64 := by simpa using hsC1_a0
    have hpc7 : s7.pc = VR_PC_ver_fail := by
      simp only [s7, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0',
        beq_self_eq_true, ↓reduceIte, VR_PC_ver_fail]
      decide
    refine (SimRun.steps_then hChkAll (verFail_simRun s7 hpc7)).conseq (m₂ := 125000) (by omega) ?_
    rintro t res c ⟨c', ⟨rfl, hf, hx5, hx10, rfl⟩, _, rfl⟩ _
    exact ⟨hf, hx5, by simp [hx10], by simp [ExecCost.add]; omega⟩
  | some d =>
    rw [hdm] at hsC1_a0
    have hsC1_a0' : sC1.getReg .x10 = 1#64 := by simpa using hsC1_a0
    rcases d with ⟨posBv, coords⟩
    have hdm_props : posBv = mAns.extractLsb' 15 43 ∧
        ∀ j : Fin 5, (coords j).1 = (extractRawCoord mAns j).1 ∧
          (coords j).2.val = (extractRawCoord mAns j).2.val := by
      unfold decodeHMsg at hdm
      split_ifs at hdm with h
      · injection hdm with hd
        have h1 : posBv = mAns.extractLsb' 15 43 := (Prod.mk.inj hd).1.symm
        have h2 : coords = fun j => ((extractRawCoord mAns j).1, ⟨(extractRawCoord mAns j).2.val, h.2 j⟩) :=
          (Prod.mk.inj hd).2.symm
        refine ⟨h1, fun j => ?_⟩
        rw [h2]; exact ⟨rfl, rfl⟩
    obtain ⟨hpos_eq, hcoords⟩ := hdm_props
    have hpos_lt : posBv.toNat < 2 ^ 43 := posBv.isLt
    have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 30) := by
      simp only [s7, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0',
        show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 29)) 4#64
    -- 3. vrBlkHMsgPos (3 steps): s10 = (w0 <<< 6) >>> 21 = pos
    have hs7_x12 : s7.getReg .x12 = 0x1240#64 := by
      rw [hregs7 .x12 (by simp), hregsCh .x12 (by decide)]
      dsimp only [sC0]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx12H]
    have hoblPos : vrSymHMsgPos.res.obligs s7 := by
      simp [Result.obligs, vrSymHMsgPos.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs7_x12]
      decide
    have hstPos : Steps verifyImage s7 3 3 _ :=
      symRun_reloc vrSymHMsgPos vrIndepHMsgPos hsubPos s7 hpc7 hoblPos
    set s8 := vrSymHMsgPos.res.st.toState s7
      (vrSymHMsgPos.res.pc.eval s7 + (0x1000#64 + BitVec.ofNat 64 (4 * 30) - 0x1000#64))
    have hregs8 : RegsPreserved [.x26, .x28] s7 s8 := SymState.regsPreserved vrPresHMsgPos s7 _
    have hmem8 : ∀ a, s8.getMem a = sH.getMem a := fun a =>
      (SymState.memEq_of_nil vrMemNilHMsgPos s7 _ a).trans (hmem7 a)
    have hpc8 : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 33) := by
      simp only [s8, SymState.toState_pc, vrSymHMsgPos.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 30)) 0xc#64
    have hs7_m0 : s7.getMem 0x1240#64 = mAns.extractLsb' 0 64 := by
      rw [hmem7]; simpa [ADDR_DIG] using hdigH 0 (by decide)
    have hs8_s10 : s8.getReg .x26 = BitVec.ofNat 64 posBv.toNat := by
      have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
      have hsh21 : (21#64 : Word).toNat % 64 = 21 := rfl
      simp only [s8, SymState.toState_getReg, vrSymHMsgPos.res, RegFile.get, E.eval, BinOp.eval,
        BitVec.add_zero, hs7_x12, hs7_m0, hsh6, hsh21]
      rw [hpos_eq]; exact hmsg_pos_extract mAns
    -- 4. jal ra, build_wct_cnt (1 step) + build_wct_cnt (≤ 52500 steps)
    have hfJalBwc : fetch verifyImage s8 = some (.base (.JAL .x1 0x49c#21)) := by
      rw [top_fetch_eq 33 _ hjalBwc_code s8 hpc8, decode_jal_bwc]
    have hstJalBwc := Steps.of_jal_ra hfJalBwc
    set s9 := (s8.setReg .x1 (s8.pc + 4#64)).setPC (s8.pc + signExtend21 0x49c#21)
    have hpc9 : s9.pc = VR_PC_build_wct_cnt := by
      change s8.pc + signExtend21 0x49c#21 = _; rw [hpc8]; decide
    have hs9_ra : s9.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 34) := by
      dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc8]; decide
    obtain ⟨kBwc, s10, hkBwc, hstBwc, hpc10, hcnt10, hregs10, hmem10⟩ :=
      buildWctCnt_spec codeAt_buildWctCnt_verify s9 hpc9
    have hpc10' : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 34) := by
      rw [hpc10, hs9_ra]; decide
    -- 5. vrBlkWctInit (3 steps) + jal zero, ver_wct_new (1 step)
    have hstWI : Steps verifyImage s10 3 3 _ :=
      symRun_reloc vrSymWctInit vrIndepWctInit hsubWctInit s10 hpc10' trivial
    set s11 := vrSymWctInit.res.st.toState s10
      (vrSymWctInit.res.pc.eval s10 + (0x1000#64 + BitVec.ofNat 64 (4 * 34) - 0x1000#64))
    have hregs11 : RegsPreserved [.x21, .x22, .x27] s10 s11 := SymState.regsPreserved vrPresWctInit s10 _
    have hmem11 : ∀ a, s11.getMem a = s10.getMem a := SymState.memEq_of_nil vrMemNilWctInit s10 _
    have hpc11_pre : s11.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 37) := by
      simp only [s11, SymState.toState_pc, vrSymWctInit.res, E.eval]; decide
    have hstVwct := Steps.of_jal_zero_at (target := VR_PC_ver_wct_new)
      hsubVwct decode_jal_vwct (by decide) s11 hpc11_pre
    set s11' := s11.setPC VR_PC_ver_wct_new
    have hpc11 : s11'.pc = VR_PC_ver_wct_new := rfl
    have hsp11 : s11'.getReg .x2 = SP_INIT := by
      dsimp only [s11']; rw [MachineState.getReg_setPC, hregs11 .x2 (by decide), hregs10 .x2 (by decide)]
      dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
        hregs8 .x2 (by decide), hregs7 .x2 (by simp), hregsCh .x2 (by decide)]
      dsimp only [sC0]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hspH]
    have hs11_26 : s11'.getReg .x26 = BitVec.ofNat 64 posBv.toNat := by
      dsimp only [s11']; rw [MachineState.getReg_setPC, hregs11 .x26 (by decide), hregs10 .x26 (by decide)]
      dsimp only [s9]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs8_s10]
    have hmemH_s11 : MemEqOutside buildWctCntMem sH s11' := fun a ha => by
      dsimp only [s11']; rw [MachineState.getMem_setPC, hmem11 a, hmem10 a ha]
      dsimp only [s9]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem8 a]
    have hinp11 : InputsIntact s₀ s11' :=
      hinpH.of_memEqOutside hmemH_s11 (fun rng hrng => by simp [buildWctCntMem] at hrng; subst hrng; decide)
    have hdig11 : DigValid mAns s11' :=
      hdigH.of_memEqOutside hmemH_s11 (fun rng hrng => by simp [buildWctCntMem] at hrng; subst hrng; omega)
    have hcnt11 : WctCntTableValid s11' := fun m hm sum hs => by
      unfold MachineState.getHalfword; dsimp only [s11']; rw [MachineState.getMem_setPC, hmem11]; exact hcnt10 m hm sum hs
    have hBwcSteps : Steps verifyImage sH (1 + kCh + 1 + 3 + 1 + kBwc + 3 + 1) (1 + kCh + 1 + 3 + 1 + kBwc + 3 + 1) s11' :=
      Steps.of_eq (((((hChkAll.trans hstPos).trans hstJalBwc).trans hstBwc).trans hstWI).trans hstVwct) (by omega) (by omega)
    have hWctRun := SimRun.steps_then hBwcSteps
      (verWct_loop s₀ p mAns coords hcoords posBv.toNat hpos_lt hsig₀ WCT_K 0 [] s11' (by decide) rfl rfl hpc11
        hsp11
        (by dsimp only [s11']; rw [MachineState.getReg_setPC]; simp [s11, vrSymWctInit.res, RegFile.get, E.eval, wctSigBase])
        (by dsimp only [s11']; rw [MachineState.getReg_setPC]; simp [s11, vrSymWctInit.res, RegFile.get, E.eval])
        hs11_26
        (by dsimp only [s11']; rw [MachineState.getReg_setPC]; simp [s11, vrSymWctInit.res, RegFile.get, E.eval, hiMaskOf])
        hinp11 hdig11 hcnt11 (fun k hk => by simp at hk))
    let PfrEnd : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
      cost.cycles ≤ 414810
    refine (SimRun.bind hWctRun (m₂ := 59151) (P₂ := fun _ _ _ => PfrEnd)
      (fun s12 treeRoots _ ⟨_, ⟨hpc12, hsp12, hs12_21, hs12_26, hs12_27, hlenTR, hinp12, hfroot12, _, _⟩, _, _⟩ _ =>
        verify_tail_fr_to_pk s₀ pk p hpk₀ hsig₀ hctr₀ posBv.toNat hpos_lt treeRoots hlenTR s12
          hpc12 hsp12 hs12_21 hs12_26 hs12_27 hinp12 hfroot12)).conseq (m₂ := 125000)
      (by unfold WCT_K; omega) ?_
    rintro t idealOut c ⟨s12, treeRoots, cWct, cRest,
      ⟨cW, ⟨_, _, _, _, _, _, _, _, _, hcyW⟩, _, rfl⟩, _,
      ⟨hf, hx5, hout, hcyR⟩, _, rfl⟩ _
    refine ⟨hf, hx5, hout, ?_⟩
    simp only [ExecCost.add, WCT_K] at hcyW ⊢; omega

/-- Master `SimRun` parameterized over an abstract initial state `s₀` (keeps `initialState` out of kernel). -/
private theorem verify_simRun_aux (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES)
    (s₀ : MachineState)
    (hpc₀ : s₀.pc = 0x1004#64)
    (hbase₀ : s₀.getReg .x5 = 0x1000#64)
    (hsp₀ : s₀.getReg .x2 = SP_INIT)
    (hnodes₀ : ∀ p, decodeSig sig = some p → ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k))
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64)
    (hctrFts₀ : ∀ p, decodeSig sig = some p →
      (s₀.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_FTS_ALIGN))).extractLsb' 19 28 = p.ctrFts)
    (hsigR₀ : ∀ p, decodeSig sig = some p →
      s₀.getMem (BitVec.ofNat 64 LAYOUT_SIG) = p.r.extractLsb' 0 64 ∧
      s₀.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = p.r.extractLsb' 64 64)
    (hctrHt₀ : ∀ p, decodeSig sig = some p → ∀ (l : Fin D_LAYERS) (b : Nat), b < 3 →
      s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR_HT + 3 * l.val + b)) =
        (p.ctrsHt l).extractLsb' (8 * b) 8) :
    SimRun verifyImage s₀ (verifyIdeal (msg, pk, sig)) 125100
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles + 89 ≤ C_LIMIT) := by
  have hsubHM0 : CodeAt verifyImage 0x1004#64 vrBlkHMsg0 := by
    simpa [vrBlkHMsg0] using CodeAt.sub codeAt_verifyTop 1 26 (by rw [verifyTopCode_len]; decide)
  have hecallHM_code : verifyTopCode[27]? = some 0x00000073#32 := rfl
  unfold verifyIdeal; dsimp only
  cases hdec : decodeSig sig with
  | none => unfold decodeSig at hdec; simp at hdec
  | some p =>
    -- Phase 1 (27 steps): load 28b ctr_fts at 0xDB8, write HBUF[0..64), setup H_msg ecall
    have hoblHM0 : vrSymHMsg0.res.obligs s₀ := by
      simp [Result.obligs, vrSymHMsg0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hbase₀] <;> decide
    have hstHM0 : Steps verifyImage s₀ 26 26 _ :=
      symRun_reloc vrSymHMsg0 vrIndepHMsg0 hsubHM0 s₀ hpc₀ hoblHM0
    set s6 := vrSymHMsg0.res.st.toState s₀ (vrSymHMsg0.res.pc.eval s₀ + (0x1004#64 - 0x1000#64))
    have hregs6 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29] s₀ s6 :=
      SymState.regsPreserved vrPresHMsg0 s₀ _
    have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 27) := by
      simp only [s6, SymState.toState_pc, vrSymHMsg0.res, E.eval]
      rfl
    have hsp6 : s6.getReg .x2 = SP_INIT := by rw [hregs6 .x2 (by decide), hsp₀]
    have hs6_x5 : s6.getReg .x5 = 0#64 := by simp [s6, vrSymHMsg0.res, RegFile.get, E.eval, hbase₀]
    have hs6_x10 : s6.getReg .x10 = ADDR_HBUF := by simp [s6, vrSymHMsg0.res, RegFile.get, E.eval, hbase₀, ADDR_HBUF]
    have hs6_x11 : s6.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s6, vrSymHMsg0.res, RegFile.get, E.eval, hbase₀]
    have hs6_x12 : s6.getReg .x12 = ADDR_DIG := by simp [s6, vrSymHMsg0.res, RegFile.get, E.eval, hbase₀, ADDR_DIG]
    have hfEcallHM : fetch verifyImage s6 = some (.base .ECALL) := by
      rw [top_fetch_eq 27 _ hecallHM_code s6 hpc6]; rfl
    have hvalidHM : hashArgumentsValid s6 = true :=
      hashArgumentsValid_of s6 ADDR_HBUF ADDR_DIG 1 hs6_x10 hs6_x11 hs6_x12
        (by decide) (by decide) (by decide) (by decide) (by decide)
    have hqueryHM : hashInput s6 = wireHMsg p.ctrFts.toNat p.r msg := by
      rw [hashInput_eq_mkQuery s6 ADDR_HBUF 1 (by decide) hs6_x10 hs6_x11 (by decide) (by decide)]
      unfold wireHMsg
      apply mkQuery_congr; intro j hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      have hr := hsigR₀ p hdec
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
        have hsh17 : (17#64 : Word).toNat % 64 = 17 := rfl
        have hsh36 : (36#64 : Word).toNat % 64 = 36 := rfl
        have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀, BinOp.eval,
          BitVec.reduceEq, hsh17, hsh36, hsh32, ↓reduceIte]
        exact pack_wireHMsg_w0 (s₀.getMem 0xda8#64) p.ctrFts (by
          simpa [LAYOUT_SIG, OFF_CTR_FTS_ALIGN] using hctrFts₀ p hdec)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀,
          BitVec.reduceEq, ↓reduceIte]
        simpa [LAYOUT_SIG] using hr.1
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀,
          BitVec.reduceEq, ↓reduceIte]
        simpa [LAYOUT_SIG] using hr.2
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀,
          BitVec.reduceEq, ↓reduceIte]
        simpa [LAYOUT_MSG] using hmsg₀ 0 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀,
          BitVec.reduceEq, ↓reduceIte]
        simpa [LAYOUT_MSG] using hmsg₀ 1 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀,
          BitVec.reduceEq, ↓reduceIte]
        simpa [LAYOUT_MSG] using hmsg₀ 2 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀,
          BitVec.reduceEq, ↓reduceIte]
        simpa [LAYOUT_MSG] using hmsg₀ 3 (by decide)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀,
          Nat.reduceEqDiff, ↓reduceIte]; rfl
    have hinp6 : InputsIntact s₀ s6 := by
      intro a ha
      have hne : ∀ k ∈ ([0x1000#64, 0x1008#64, 0x1010#64, 0x1018#64, 0x1020#64, 0x1028#64,
          0x1030#64, 0x1038#64] : List Word), a ≠ k := by
        intro k hk heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq] at ha; simp at ha)
      simp only [s6, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, hbase₀]
      simp [hne 0x1000#64 (by simp), hne 0x1008#64 (by simp), hne 0x1010#64 (by simp),
            hne 0x1018#64 (by simp), hne 0x1020#64 (by simp), hne 0x1028#64 (by simp),
            hne 0x1030#64 (by simp), hne 0x1038#64 (by simp)]
    have hHMsgRun := SimRun.steps_then hstHM0 (SimRun.of_hash hfEcallHM hs6_x5 hvalidHM hqueryHM)
    have hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k) :=
      hnodes₀ p hdec
    let Ptail : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
      cost.cycles ≤ 522000
    refine (SimRun.bind hHMsgRun (m₂ := 125000) (P₂ := fun _ _ _ => Ptail)
      (fun sHash mAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
      have hpcH : sHash.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 28) := by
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
      exact verify_phase2_bwc s₀ pk p mAns hpk₀ hsig₀ (hctrHt₀ p hdec) sHash hpcH hspH (by rw [hsHash_eq, writeHash_getReg, hs6_x12]; rfl) hdigH hinpH)).conseq
      (m₂ := 125100) (by omega) ?_
    rintro t idealOut cost ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
      ⟨hf, hx5, hout, hcy2⟩, _, rfl⟩ _
    refine ⟨hf, hx5, hout, ?_⟩
    simp only [ExecCost.add, blocks_wireHMsg, ORACLE_QUERY_RISCV_CYCLES, C_LIMIT] at hcy2 ⊢
    omega

/-- Entry adapter from the public 140-bit counter field to the verifier's three legacy memory words. -/
private theorem verify_simRun (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    SimRun verifyImage (initialState submission .verify (msg, pk, sig)) (verifyIdeal (msg, pk, sig)) 125158
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles + 1 ≤ C_LIMIT) := by
  let s := initialState submission .verify (msg, pk, sig)
  have hs : CodeAt verifyImage 0x1000#64 [0x74c0006f#32] := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hc : CodeAt verifyImage 0x174c#64 Unpack.unpackCode := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have he : CodeAt verifyImage 0x182c#64 [0xfd8ff06f#32] := CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hw := UnpackEntry.run hs hc he s (initialState_verify_pc msg pk sig)
  have hb : ∀ i < S_BYTES, s.getByte (BitVec.ofNat 64 (LAYOUT_SIG+i)) = sig.extractLsb' (8*i) 8 :=
    initialState_verify_sigBytes msg pk sig
  have hba : ∀ i < S_BYTES, s.getByte (BitVec.ofNat 64 LAYOUT_SIG + BitVec.ofNat 64 i) = sig.extractLsb' (8*i) 8 :=
    fun i hi => by rw [bv_ofNat_add]; exact hb i hi
  let a := s.getMem 0xda8#64
  let m := s.getMem 0xdb0#64
  let n := s.getMem 0xdb8#64
  have ha : a = sig.extractLsb' 27328 64 := getMem_of_getByte s (BitVec.ofNat 64 LAYOUT_SIG) sig (by decide) (by decide) hba 427 (by decide)
  have hm : m = sig.extractLsb' 27392 64 := getMem_of_getByte s (BitVec.ofNat 64 LAYOUT_SIG) sig (by decide) (by decide) hba 428 (by decide)
  have hn : n.extractLsb' 0 32 = sig.extractLsb' 27456 32 := by
    have hh := getWord32_of_getByte s (BitVec.ofNat 64 LAYOUT_SIG) sig (by decide) (by decide) hba 858 (by decide)
    exact hh
  have hinner := verify_simRun_aux msg pk sig (UnpackEntry.post s) (UnpackEntry.pc s)
    (UnpackEntry.base s) ((UnpackEntry.sp s).trans (initialState_verify_sp msg pk sig))
    (fun p hd k => UnpackEntry.node_preserved s k _ (public_node_at s sig p hb hd k))
    (fun k hk => (UnpackEntry.below s _ (by unfold LAYOUT_PK; omega)).trans (initialState_verify_pk msg pk sig k hk))
    (fun k hk => (UnpackEntry.below s _ (by unfold LAYOUT_MSG; omega)).trans (initialState_verify_msg msg pk sig k hk))
    (fun p hd => by
      change ((UnpackEntry.post s).getMem 0xda8#64).extractLsb' 19 28 = _
      rw [UnpackEntry.mem]
      exact UnpackFields.ctrFts sig a m n ha hm hn p hd)
    (fun p hd => by
      obtain ⟨h0,h1⟩ := initialState_verify_sig_r msg pk sig hd
      exact ⟨(UnpackEntry.below s _ (by decide)).trans h0, (UnpackEntry.below s _ (by decide)).trans h1⟩)
    (fun p hd l j hj => by
      have h := UnpackFields.ctrHt sig a m n ha hm hn p hd l j hj
      change Fin 5 at l
      fin_cases l <;> interval_cases j <;>
        simp only [MachineState.getByte, UnpackEntry.mem] <;> exact h)
  refine (SimRun.steps_then hw hinner).conseq (m₂ := 125158) (by decide) ?_
  rintro t idealOut cost ⟨c, ⟨hf, hx, hout, hcy⟩, _, rfl⟩ _
  exact ⟨hf, hx, hout, by simp only [ExecCost.add]; omega⟩

/-- Master exact lockstep simulation theorem for `verifyImage` under `CYCLE_LIMIT` fuel. -/
theorem verify_execSim (input : Input submission.sizes .verify) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some () else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles ≤ C_LIMIT)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input))
      (verifyIdeal input) := by
  rcases input with ⟨msg, pk, sig⟩
  refine (verify_simRun msg pk sig).halt (by decide : 125158 + 1 ≤ CYCLE_LIMIT) ?_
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

theorem verify_cycles : submission.VerificationCycles 687200 := by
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
