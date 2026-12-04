import ShrincsGolfCandidate.Bgs4.Machine.VerifyPadding
import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
import ShrincsGolfCandidate.Bgs4.Machine.SigMem
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.VerTree
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable

/-!
# RV64IM Verification Proof for `submission.run .verify` (`Bgs4_S1_H37_b0_2998`)

Top-level lockstep simulation (`verify_execSim`) relating
`Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input)` to
`Scheme.verifyIdeal input`, and deriving all `Certificate` verification requirements:
- `verify_output`
- `verify_compressions`
- `verify_calls`
- `verify_cycles` (`≤ 599600`)
- `verify_compressionLimit`
- `verify_termination` (`< CYCLE_LIMIT`)
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerifyProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.SigMem
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.VerTree
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable

set_option maxRecDepth 2000

/-! ============================================================================
    SECTION 1: Top-Level Code Slice, `CodeAt`, Bitvector & Wire Helpers
    ============================================================================ -/

/-- The 321 top-level RV64IM instructions of `verifyImage` (`0x1000..0x1500`). -/
def verifyTopCode : List (BitVec 32) := [
  0x4b9000ef#32, 0x664000ef#32, 0x40d000ef#32, 0x00001337#32, 0x000012b7#32, 0x35028293#32,
  0x0002b383#32, 0x02039393#32, 0x0033e393#32, 0x00733023#32, 0x05003383#32, 0x05803e03#32,
  0x00733423#32, 0x01c33823#32, 0x03003383#32, 0x00733c23#32, 0x03803383#32, 0x02733023#32,
  0x04003383#32, 0x02733423#32, 0x04803383#32, 0x02733823#32, 0x02033c23#32, 0x00000293#32,
  0x00030513#32, 0x04000593#32, 0x00001637#32, 0x24060613#32, 0x00000073#32, 0x714000ef#32,
  0x46050863#32, 0x7a0000ef#32, 0x000012b7#32, 0x24028293#32, 0x0002b303#32, 0x01b35213#32,
  0x0082bd83#32, 0x00700413#32, 0x00000a13#32, 0x000012b7#32, 0x33028293#32, 0x00141313#32,
  0x006282b3#32, 0x0002d503#32, 0x65c000ef#32, 0x00040e63#32, 0xfff40293#32, 0x00600313#32,
  0x026282b3#32, 0x005dd933#32, 0x03f97913#32, 0x00c0006f#32, 0x030dd913#32, 0x03f97913#32,
  0x00600313#32, 0x026402b3#32, 0x005dd9b3#32, 0x03f9f993#32, 0x03091493#32, 0x009264b3#32,
  0x006a0513#32, 0x105000ef#32, 0x000012b7#32, 0x32028293#32, 0x0062c303#32, 0x000012b7#32,
  0x30028293#32, 0x0062c683#32, 0x40d30633#32, 0x30000513#32, 0x00c41393#32, 0x00756533#32,
  0x01099393#32, 0x00756533#32, 0x00600393#32, 0x01c39393#32, 0x00756533#32, 0x00048593#32,
  0x041000ef#32, 0x00001337#32, 0x40000293#32, 0x00c41393#32, 0x0072e2b3#32, 0x01099393#32,
  0x0072e2b3#32, 0x02881393#32, 0x0072e2b3#32, 0x00933423#32, 0x00e33823#32, 0x00f33c23#32,
  0x02033823#32, 0x02033c23#32, 0x00700393#32, 0x00740c63#32, 0x03733023#32, 0x03833423#32,
  0x029c9393#32, 0x0072e2b3#32, 0x00c0006f#32, 0x02033023#32, 0x02033423#32, 0x00533023#32,
  0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32,
  0x00001337#32, 0x20030313#32, 0x00033703#32, 0x00833783#32, 0x01033803#32, 0x00187813#32,
  0x00000a93#32, 0x00098b13#32, 0x00500293#32, 0x41528d33#32, 0x30000513#32, 0x00c41393#32,
  0x00756533#32, 0x010b1393#32, 0x00756533#32, 0x01cd1393#32, 0x00756533#32, 0x00048593#32,
  0x00000613#32, 0x000012b7#32, 0x32028293#32, 0x01a282b3#32, 0x0002c683#32, 0x76c000ef#32,
  0x00070b93#32, 0x00078c13#32, 0x00080c93#32, 0x01aa0533#32, 0x7d8000ef#32, 0x000012b7#32,
  0x32028293#32, 0x01a282b3#32, 0x0002c303#32, 0x000012b7#32, 0x30028293#32, 0x01a282b3#32,
  0x0002c683#32, 0x40d30633#32, 0x30000513#32, 0x00c41393#32, 0x00756533#32, 0x001b4393#32,
  0x01039393#32, 0x00756533#32, 0x01cd1393#32, 0x00756533#32, 0x00048593#32, 0x70c000ef#32,
  0x00001337#32, 0x001b7293#32, 0x02029063#32, 0x01733823#32, 0x01833c23#32, 0x02e33023#32,
  0x02f33423#32, 0x00181f13#32, 0x01ecef33#32, 0x01c0006f#32, 0x00e33823#32, 0x00f33c23#32,
  0x03733023#32, 0x03833423#32, 0x001c9f13#32, 0x01e86f33#32, 0x001b5b13#32, 0x50000293#32,
  0x00c41393#32, 0x0072e2b3#32, 0x010b1393#32, 0x0072e2b3#32, 0x01cd1393#32, 0x0072e2b3#32,
  0x028f1f13#32, 0x01e2e2b3#32, 0x00533023#32, 0x00933423#32, 0x02033823#32, 0x02033c23#32,
  0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32,
  0x00063703#32, 0x00863783#32, 0x01063803#32, 0x00187813#32, 0x001a8a93#32, 0x00600293#32,
  0xea5acce3#32, 0x00070b93#32, 0x00078c13#32, 0x00080c93#32, 0x007a0a13#32, 0xfff40413#32,
  0xd60456e3#32, 0x00000413#32, 0x00090993#32, 0x008a0533#32, 0x6b8000ef#32, 0x00001337#32,
  0x0019f293#32, 0x02029063#32, 0x01733823#32, 0x01833c23#32, 0x02e33023#32, 0x02f33423#32,
  0x00181f13#32, 0x01ecef33#32, 0x01c0006f#32, 0x00e33823#32, 0x00f33c23#32, 0x03733023#32,
  0x03833423#32, 0x001c9f13#32, 0x01e86f33#32, 0x0019d993#32, 0x60000293#32, 0x01099393#32,
  0x0072e2b3#32, 0x01c41393#32, 0x0072e2b3#32, 0x028f1f13#32, 0x01e2e2b3#32, 0x00533023#32,
  0x00433423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00001537#32, 0x04000593#32,
  0x00001637#32, 0x20060613#32, 0x00000073#32, 0x00063b83#32, 0x00863c03#32, 0x01063c83#32,
  0x001cfc93#32, 0x00140413#32, 0x00600293#32, 0xf4544ce3#32, 0x00000193#32, 0x03e00a93#32,
  0x00719293#32, 0x00003337#32, 0xc0030313#32, 0x00628d33#32, 0x000d3983#32, 0x00100313#32,
  0x01331333#32, 0xfff30313#32, 0x00627a33#32, 0x01325933#32, 0x000012b7#32, 0x35028293#32,
  0x00118313#32, 0x00331313#32, 0x006282b3#32, 0x0002b383#32, 0x00001337#32, 0x00400293#32,
  0x00819e13#32, 0x01c2e2b3#32, 0x00ca1e13#32, 0x01c2e2b3#32, 0x01839e13#32, 0x01c2e2b3#32,
  0x030c9e13#32, 0x01c2e2b3#32, 0x00533023#32, 0x01233423#32, 0x01733823#32, 0x01833c23#32,
  0x02033023#32, 0x02033423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00001537#32,
  0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32, 0x00018513#32, 0x440000ef#32,
  0x04050863#32, 0x00018493#32, 0x008d3c03#32, 0x010d3c83#32, 0xfffc8c93#32, 0x580000ef#32,
  0x00070b93#32, 0x00078c13#32, 0x00080c93#32, 0x00090213#32, 0x00118193#32, 0x00400293#32,
  0xf251c4e3#32, 0x02003283#32, 0x005b9c63#32, 0x02803283#32, 0x005c1863#32, 0x00100293#32,
  0x00000513#32, 0x00000073#32, 0x00100293#32, 0x00100513#32, 0x00000073#32
]

private theorem verifyTopCode_len : verifyTopCode.length = 317 := rfl

set_option maxRecDepth 8000 in
private theorem verifyTopCode_take_eq :
    (verifyImage.code.drop (((0x1000#64 : Word).toNat - 0x1000) / 4)).take verifyTopCode.length =
      verifyTopCode := by
  change (verifyCode.drop 0).take 317 = verifyTopCode
  rfl

theorem codeAt_verifyTop : CodeAt verifyImage 0x1000#64 verifyTopCode :=
  CodeAt.of_take (by decide) (by decide) (by rw [verifyTopCode_len]; decide) verifyTopCode_take_eq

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

private theorem bv_ofNat_sge_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    (!BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = decide (b ≤ a) := by
  rw [bv_ofNat_slt_small ha hb]
  by_cases h : b ≤ a
  · simp [h]
  · simp [h]; omega

private theorem testBit_toNat_eq_getLsbD {n : Nat} (v : BitVec n) (i : Nat) :
    v.toNat.testBit i = v.getLsbD i := rfl

private theorem getLsbD_mask64 (k i : Nat) (hi : i < 64) :
    (BitVec.ofNat 64 (2 ^ k - 1)).getLsbD i = decide (i < k) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [hi]

private theorem nodeHiBit_lt2 (nd : Node) : nodeHiBit nd < 2 := by
  unfold nodeHiBit; split <;> decide

private theorem hiMaskOf_singleton (a : Node) : hiMaskOf [a] = nodeHiBit a := by
  simp [hiMaskOf]

private theorem hiMaskOf_pair (a b : Node) :
    hiMaskOf [a, b] = nodeHiBit a + nodeHiBit b * 2 := by
  simp [hiMaskOf, Nat.mul_comm]

private theorem memEval_eq_of_notin {s : MachineState} {ws : SymMem} {a : Word}
    (h : ∀ p ∈ ws, a ≠ p.1.eval s) : memEval s ws a = s.getMem a := by
  induction ws with
  | nil => rfl
  | cons p rest ih =>
    simp only [memEval]
    have hne : a ≠ p.1.eval s := h p List.mem_cons_self
    simp only [hne, ↓reduceIte]
    exact ih (fun q hq => h q (List.mem_cons_of_mem p hq))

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

private theorem bv_and_two_pow_sub_one {remPos hl : Nat} (hrem : remPos < 2 ^ 37) (hhl : hl ≤ 16) :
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

private theorem pack_wireHMsg_w0 (ctrFts : BitVec 26) :
    ((ctrFts.zeroExtend 64 <<< 32) ||| 3#64) =
      BitVec.ofNat 64 (TAG_H_MSG + (ctrFts.toNat % 2 ^ 32) * 2 ^ 32) := by
  have hlt26 : ctrFts.toNat < 2 ^ 26 := ctrFts.isLt
  have hlt32 : ctrFts.toNat < 2 ^ 32 := lt_trans hlt26 (by decide)
  have hze : ctrFts.zeroExtend 64 = BitVec.ofNat 64 ctrFts.toNat := by
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 ctrFts).toNat = (BitVec.ofNat 64 ctrFts.toNat).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hmul : ctrFts.toNat * 2 ^ 32 < 2 ^ 64 := by
    calc ctrFts.toNat * 2 ^ 32 ≤ (2 ^ 26 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hlt26)
      _ < 2 ^ 64 := by norm_num
  rw [hze, BitVec.or_comm, show (3#64 : Word) = BitVec.ofNat 64 3 by rfl]
  rw [bv_or_shift_eq_add (by decide : 3 < 2 ^ 32) (by decide) hmul, Nat.mod_eq_of_lt hlt32]
  unfold TAG_H_MSG; rfl

private theorem pack_bgsWord1 (pos owner : Nat) (hpos : pos < 2 ^ 37) (hown : owner < 64) :
    (BitVec.ofNat 64 pos ||| (BitVec.ofNat 64 owner <<< 48)) =
      BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
  have hmul : owner * 2 ^ 48 < 2 ^ 64 := by
    calc owner * 2 ^ 48 ≤ 63 * 2 ^ 48 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add (lt_trans hpos (by decide)) (by decide) hmul]
  unfold bgsWord1
  rw [Nat.mod_eq_of_lt (lt_trans hpos (by decide)), Nat.mod_eq_of_lt (lt_trans hown (by decide))]
  simp

private theorem pos_eq_bgsWord1 (pos : Nat) (hpos : pos < 2 ^ 37) :
    BitVec.ofNat 64 pos = BitVec.ofNat 64 (bgsWord1 pos 0 0) := by
  unfold bgsWord1; rw [Nat.mod_eq_of_lt (lt_trans hpos (by decide))]; simp

private theorem pack_bgsGuard_w0 (layer idx1 j : Nat)
    (hl : layer < 16) (hi1 : idx1 < 4096) (hj : j < 32) :
    (((768#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 idx1 <<< 16)) |||
      (BitVec.ofNat 64 j <<< 28)) =
      packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer idx1 j 0 0 := by
  rw [show (768#64 : Word) = BitVec.ofNat 64 (KIND_BGS_GUARD * 2 ^ 8) by rfl]
  rw [bv_or_shift_eq_add (by decide : KIND_BGS_GUARD * 2 ^ 8 < 2 ^ 12) (by decide) (by omega)]
  have h12 : KIND_BGS_GUARD * 2 ^ 8 + layer * 2 ^ 12 < 2 ^ 16 := by
    unfold KIND_BGS_GUARD; omega
  rw [bv_or_shift_eq_add h12 (by decide) (by omega)]
  have h16 : KIND_BGS_GUARD * 2 ^ 8 + layer * 2 ^ 12 + idx1 * 2 ^ 16 < 2 ^ 28 := by
    unfold KIND_BGS_GUARD; omega
  have hj28 : j * 2 ^ 28 < 2 ^ 64 := by
    calc j * 2 ^ 28 ≤ 31 * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add h16 (by decide) hj28]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 by rfl, show KIND_BGS_GUARD % 16 = KIND_BGS_GUARD by rfl,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj]
  simp

private theorem pack_bgsLeaf_w0_none (layer leaf : Nat) (gEnd : Node)
    (hl : layer < 16) (hlf : leaf < 4096) :
    (((1024#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 leaf <<< 16)) |||
      (BitVec.ofNat 64 (nodeHiBit gEnd) <<< 40)) =
      packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer leaf 0 0 (hiMaskOf [gEnd]) := by
  have hb := nodeHiBit_lt2 gEnd
  rw [show (1024#64 : Word) = BitVec.ofNat 64 (KIND_BGS_LEAF * 2 ^ 8) by rfl]
  rw [bv_or_shift_eq_add (by decide : KIND_BGS_LEAF * 2 ^ 8 < 2 ^ 12) (by decide) (by omega)]
  have h12 : KIND_BGS_LEAF * 2 ^ 8 + layer * 2 ^ 12 < 2 ^ 16 := by
    unfold KIND_BGS_LEAF; omega
  rw [bv_or_shift_eq_add h12 (by decide) (by omega)]
  have h16 : KIND_BGS_LEAF * 2 ^ 8 + layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 40 := by
    unfold KIND_BGS_LEAF; omega
  have h40 : nodeHiBit gEnd * 2 ^ 40 < 2 ^ 64 := by
    calc nodeHiBit gEnd * 2 ^ 40 ≤ 1 * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add h16 (by decide) h40]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 by rfl, show KIND_BGS_LEAF % 16 = KIND_BGS_LEAF by rfl,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, hiMaskOf_singleton,
      Nat.mod_eq_of_lt (by omega : nodeHiBit gEnd < 2 ^ 24)]
  simp

private theorem pack_bgsLeaf_w0_some (layer leaf : Nat) (gEnd childRoot : Node)
    (hl : layer < 16) (hlf : leaf < 4096) :
    ((((1024#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 leaf <<< 16)) |||
      (BitVec.ofNat 64 (nodeHiBit gEnd) <<< 40)) ||| (BitVec.ofNat 64 (nodeHiBit childRoot) <<< 41)) =
      packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer leaf 0 0 (hiMaskOf [gEnd, childRoot]) := by
  have hb0 := nodeHiBit_lt2 gEnd
  have hb1 := nodeHiBit_lt2 childRoot
  rw [show (1024#64 : Word) = BitVec.ofNat 64 (KIND_BGS_LEAF * 2 ^ 8) by rfl]
  rw [bv_or_shift_eq_add (by decide : KIND_BGS_LEAF * 2 ^ 8 < 2 ^ 12) (by decide) (by omega)]
  have h12 : KIND_BGS_LEAF * 2 ^ 8 + layer * 2 ^ 12 < 2 ^ 16 := by
    unfold KIND_BGS_LEAF; omega
  rw [bv_or_shift_eq_add h12 (by decide) (by omega)]
  have h16 : KIND_BGS_LEAF * 2 ^ 8 + layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 40 := by
    unfold KIND_BGS_LEAF; omega
  have h40 : nodeHiBit gEnd * 2 ^ 40 < 2 ^ 64 := by
    calc nodeHiBit gEnd * 2 ^ 40 ≤ 1 * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add h16 (by decide) h40]
  have h40b : KIND_BGS_LEAF * 2 ^ 8 + layer * 2 ^ 12 + leaf * 2 ^ 16 + nodeHiBit gEnd * 2 ^ 40 < 2 ^ 41 := by
    unfold KIND_BGS_LEAF; omega
  have h41 : nodeHiBit childRoot * 2 ^ 41 < 2 ^ 64 := by
    calc nodeHiBit childRoot * 2 ^ 41 ≤ 1 * 2 ^ 41 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add h40b (by decide) h41]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 by rfl, show KIND_BGS_LEAF % 16 = KIND_BGS_LEAF by rfl,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, hiMaskOf_pair,
      Nat.mod_eq_of_lt (by omega : nodeHiBit gEnd + nodeHiBit childRoot * 2 < 2 ^ 24)]
  have hmul : (nodeHiBit gEnd + nodeHiBit childRoot * 2) * 2 ^ 40 =
      nodeHiBit gEnd * 2 ^ 40 + nodeHiBit childRoot * 2 ^ 41 := by
    rw [Nat.add_mul, Nat.mul_assoc]; rfl
  rw [hmul]; simp [Nat.add_assoc]

private theorem pack_hiPair (a b : Node) :
    (BitVec.ofNat 64 (nodeHiBit a) ||| (BitVec.ofNat 64 (nodeHiBit b) <<< 1)) =
      BitVec.ofNat 64 (hiMaskOf [a, b]) := by
  have ha := nodeHiBit_lt2 a
  have hb := nodeHiBit_lt2 b
  rw [bv_or_shift_eq_add ha (by decide) (by omega), hiMaskOf_pair]; rfl

private theorem pack_bgsNode_w0 (layer parent j : Nat) (left right : Node)
    (hl : layer < 16) (hp : parent < 4096) (hj : j < 32) :
    ((((1280#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 parent <<< 16)) |||
      (BitVec.ofNat 64 j <<< 28)) ||| (BitVec.ofNat 64 (hiMaskOf [left, right]) <<< 40)) =
      packHdr0 TAG_CIRCUIT KIND_BGS_NODE layer parent j 0 (hiMaskOf [left, right]) := by
  have hm : hiMaskOf [left, right] < 4 := by
    rw [hiMaskOf_pair]; have := nodeHiBit_lt2 left; have := nodeHiBit_lt2 right; omega
  rw [show (1280#64 : Word) = BitVec.ofNat 64 (KIND_BGS_NODE * 2 ^ 8) by rfl]
  rw [bv_or_shift_eq_add (by decide : KIND_BGS_NODE * 2 ^ 8 < 2 ^ 12) (by decide) (by omega)]
  have h12 : KIND_BGS_NODE * 2 ^ 8 + layer * 2 ^ 12 < 2 ^ 16 := by
    unfold KIND_BGS_NODE; omega
  rw [bv_or_shift_eq_add h12 (by decide) (by omega)]
  have h16 : KIND_BGS_NODE * 2 ^ 8 + layer * 2 ^ 12 + parent * 2 ^ 16 < 2 ^ 28 := by
    unfold KIND_BGS_NODE; omega
  have hj28 : j * 2 ^ 28 < 2 ^ 64 := by
    calc j * 2 ^ 28 ≤ 31 * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add h16 (by decide) hj28]
  have h28 : KIND_BGS_NODE * 2 ^ 8 + layer * 2 ^ 12 + parent * 2 ^ 16 + j * 2 ^ 28 < 2 ^ 40 := by
    unfold KIND_BGS_NODE; omega
  have h40 : hiMaskOf [left, right] * 2 ^ 40 < 2 ^ 64 := by
    calc hiMaskOf [left, right] * 2 ^ 40 ≤ 3 * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add h28 (by decide) h40]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 by rfl, show KIND_BGS_NODE % 16 = KIND_BGS_NODE by rfl,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hj,
      Nat.mod_eq_of_lt (by omega : hiMaskOf [left, right] < 2 ^ 24)]
  simp

private theorem pack_bgsMerkle_w0 (parent h : Nat) (left right : Node)
    (hp : parent < 4096) (hh : h < 32) :
    (((1536#64 ||| (BitVec.ofNat 64 parent <<< 16)) ||| (BitVec.ofNat 64 h <<< 28)) |||
      (BitVec.ofNat 64 (hiMaskOf [left, right]) <<< 40)) =
      packHdr0 TAG_CIRCUIT KIND_BGS_MERKLE 0 parent h 0 (hiMaskOf [left, right]) := by
  have hm : hiMaskOf [left, right] < 4 := by
    rw [hiMaskOf_pair]; have := nodeHiBit_lt2 left; have := nodeHiBit_lt2 right; omega
  rw [show (1536#64 : Word) = BitVec.ofNat 64 (KIND_BGS_MERKLE * 2 ^ 8) by rfl]
  rw [bv_or_shift_eq_add (by decide : KIND_BGS_MERKLE * 2 ^ 8 < 2 ^ 16) (by decide) (by omega)]
  have h16 : KIND_BGS_MERKLE * 2 ^ 8 + parent * 2 ^ 16 < 2 ^ 28 := by
    unfold KIND_BGS_MERKLE; omega
  have hh28 : h * 2 ^ 28 < 2 ^ 64 := by
    calc h * 2 ^ 28 ≤ 31 * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add h16 (by decide) hh28]
  have h28 : KIND_BGS_MERKLE * 2 ^ 8 + parent * 2 ^ 16 + h * 2 ^ 28 < 2 ^ 40 := by
    unfold KIND_BGS_MERKLE; omega
  have h40 : hiMaskOf [left, right] * 2 ^ 40 < 2 ^ 64 := by
    calc hiMaskOf [left, right] * 2 ^ 40 ≤ 3 * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add h28 (by decide) h40]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 by rfl, show KIND_BGS_MERKLE % 16 = KIND_BGS_MERKLE by rfl,
      show 0 % 16 = 0 by rfl, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hh,
      Nat.mod_eq_of_lt (by omega : hiMaskOf [left, right] < 2 ^ 24)]
  simp

private theorem pack_wireHWots_w0 (l leaf ctrL : Nat) (curRoot : Node)
    (hl : l < 16) (hlf : leaf < 4096) (hc : ctrL < 2 ^ 24) :
    ((((4#64 ||| (BitVec.ofNat 64 l <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
        (BitVec.ofNat 64 ctrL <<< 24)) ||| (BitVec.ofNat 64 (nodeHiBit curRoot) <<< 48)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (l % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 +
        (ctrL % 2 ^ 24) * 2 ^ 24 + nodeHiBit curRoot * 2 ^ 48) := by
  have hb := nodeHiBit_lt2 curRoot
  rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl]
  rw [bv_or_shift_eq_add (by decide : 4 < 2 ^ 8) (by decide) (by omega)]
  have ha2 : 4 + l * 2 ^ 8 < 2 ^ 12 := by omega
  rw [bv_or_shift_eq_add ha2 (by decide) (by omega)]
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

private theorem bv_ofNat_xor_64 {n : Nat} (hn : n < 64) :
    (BitVec.ofNat 64 n ^^^ 1#64) = BitVec.ofNat 64 (n ^^^ 1) := by
  have hlt : n ^^^ 1 < 64 := Nat.xor_lt_two_pow (n := 6) hn (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_small (by omega),
      show (1#64 : Word).toNat = 1 by rfl, bv_ofNat_toNat_small (by omega)]

private theorem bv_sub_ofNat_small {a b : Nat} (hba : b ≤ a) (ha : a < 256) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  rw [← bv_ofNat_sub hba (by omega)]

private theorem bgsCap_le_5 {j : Nat} (hj : j < 6) : bgsCap j ≤ 5 := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem chainWireM_bgsGuard_eq (pos layer owner j nodeIdx start steps : Nat) (nd : Node) :
    chainWireM KIND_BGS_GUARD layer (bgsWord1 pos 0 owner) nodeIdx j start steps nd =
      bgsGuardChainM pos layer owner j nodeIdx start steps nd := by
  induction steps generalizing start nd with
  | zero => simp [chainWireM, bgsGuardChainM]
  | succ steps ih =>
    simp only [chainWireM, bgsGuardChainM, hQuery, wireBgsGuard, wireCircuit, nodesPayloadWord]
    congr 1; funext ans
    exact ih (start + 1) (ansNode ans)

/-! ### Memory Invariant Predicates (`InputsIntact`, `DigValid`, `HbufOutMem`) -/

/-- All memory words below `0x1000` (inputs `pk`, `msg`, `sig`) are unchanged from `s₀`. -/
private def InputsIntact (s₀ s : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x1000 → s.getMem a = s₀.getMem a

private theorem InputsIntact.refl (s₀ : MachineState) : InputsIntact s₀ s₀ := fun _ _ => rfl

private theorem InputsIntact.of_memEqOutside {ranges : List (Nat × Nat)} {s₀ s t : MachineState}
    (h1 : InputsIntact s₀ s) (h2 : MemEqOutside ranges s t)
    (hlo : ∀ rng ∈ ranges, 0x1000 ≤ rng.1) : InputsIntact s₀ t :=
  fun a ha => (h2 a fun rng hrng => Or.inl (lt_of_lt_of_le ha (hlo rng hrng))).trans (h1 a ha)

private theorem InputsIntact.getByte {s₀ s : MachineState} (h : InputsIntact s₀ s)
    (a : Word) (ha : a.toNat < 0x1000) : s.getByte a = s₀.getByte a := by
  unfold MachineState.getByte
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
  have clearInput := pad_false_of_decode hdec
  unfold decodeSig at hdec
  simp only [clearInput, Bool.false_eq_true, ↓reduceIte] at hdec
  injection hdec with hp; subst hp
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
    simp only [BitVec.getLsbD_extractLsb', hi, Nat.zero_add, show 64 + i < 128 by omega, decide_true, Bool.true_and]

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
    have clearInput := pad_false_of_decode hdec
    unfold decodeSig at hdec
    simp only [clearInput, Bool.false_eq_true, ↓reduceIte] at hdec
    injection hdec with hp
    subst hp
    change mkNode (sig.extractLsb' (128 + 128 * k.val) 128) (sig.getLsbD (23552 + k.val)) =
      mkNode (sig.extractLsb' (8 * (OFF_NODES + 16 * k.val)) 128) (sig.getLsbD (8 * OFF_HI + k.val))
    rw [show 128 + 128 * k.val = 8 * (OFF_NODES + 16 * k.val) by unfold OFF_NODES; omega,
        show 23552 + k.val = 8 * OFF_HI + k.val by unfold OFF_HI; omega]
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

private def vrBlkHMsg0      : List (BitVec 32) := (verifyTopCode.drop 3).take 25
private def vrBlkHMsgChk    : List (BitVec 32) := (verifyTopCode.drop 30).take 1
private def vrBlkBgsInit    : List (BitVec 32) := (verifyTopCode.drop 32).take 7
private def vrBlkVblRank    : List (BitVec 32) := (verifyTopCode.drop 39).take 5
private def vrBlkVblBranch  : List (BitVec 32) := (verifyTopCode.drop 45).take 1
private def vrBlkVblOwnNorm : List (BitVec 32) := (verifyTopCode.drop 46).take 6
private def vrBlkVblOwnTop  : List (BitVec 32) := (verifyTopCode.drop 52).take 2
private def vrBlkVblRdLf    : List (BitVec 32) := (verifyTopCode.drop 54).take 7
private def vrBlkVblChLf    : List (BitVec 32) := (verifyTopCode.drop 62).take 16
private def vrBlkVblLfPre   : List (BitVec 32) := (verifyTopCode.drop 79).take 15
private def vrBlkVblLfChild : List (BitVec 32) := (verifyTopCode.drop 94).take 5
private def vrBlkVblLfBot   : List (BitVec 32) := (verifyTopCode.drop 99).take 2
private def vrBlkVblLfGo    : List (BitVec 32) := (verifyTopCode.drop 101).take 6
private def vrBlkVblLfPost  : List (BitVec 32) := (verifyTopCode.drop 108).take 8
private def vrBlkVbcCurCh   : List (BitVec 32) := (verifyTopCode.drop 116).take 14
private def vrBlkVbcRdSib   : List (BitVec 32) := (verifyTopCode.drop 132).take 4
private def vrBlkVbcSibCh0  : List (BitVec 32) := (verifyTopCode.drop 137).take 3
private def vrBlkVbcSibCh1  : List (BitVec 32) := (verifyTopCode.drop 141).take 3
private def vrBlkVbcSibCh2  : List (BitVec 32) := (verifyTopCode.drop 145).take 10
private def vrBlkVbcBranch  : List (BitVec 32) := (verifyTopCode.drop 156).take 3
private def vrBlkVbcLeft    : List (BitVec 32) := (verifyTopCode.drop 159).take 7
private def vrBlkVbcRight   : List (BitVec 32) := (verifyTopCode.drop 166).take 6
private def vrBlkVbcGo      : List (BitVec 32) := (verifyTopCode.drop 172).take 19
private def vrBlkVbcPost    : List (BitVec 32) := (verifyTopCode.drop 192).take 7
private def vrBlkVblPost    : List (BitVec 32) := (verifyTopCode.drop 199).take 6
private def vrBlkUInit      : List (BitVec 32) := (verifyTopCode.drop 205).take 2
private def vrBlkURead      : List (BitVec 32) := (verifyTopCode.drop 207).take 1
private def vrBlkUBranch    : List (BitVec 32) := (verifyTopCode.drop 209).take 3
private def vrBlkULeft      : List (BitVec 32) := (verifyTopCode.drop 212).take 7
private def vrBlkURight     : List (BitVec 32) := (verifyTopCode.drop 219).take 6
private def vrBlkUGo        : List (BitVec 32) := (verifyTopCode.drop 225).take 17
private def vrBlkUPost      : List (BitVec 32) := (verifyTopCode.drop 243).take 7
private def vrBlkHtInit     : List (BitVec 32) := (verifyTopCode.drop 250).take 2
private def vrBlkHtAddr     : List (BitVec 32) := (verifyTopCode.drop 252).take 16
private def vrBlkHtHdr      : List (BitVec 32) := (verifyTopCode.drop 268).take 23
private def vrBlkHtCallDw   : List (BitVec 32) := (verifyTopCode.drop 292).take 1
private def vrBlkHtChk      : List (BitVec 32) := (verifyTopCode.drop 294).take 1
private def vrBlkHtCallVt   : List (BitVec 32) := (verifyTopCode.drop 295).take 4
private def vrBlkHtPost     : List (BitVec 32) := (verifyTopCode.drop 300).take 7
private def vrBlkPk0        : List (BitVec 32) := (verifyTopCode.drop 307).take 2
private def vrBlkPk1        : List (BitVec 32) := (verifyTopCode.drop 309).take 2
private def vrBlkOk         : List (BitVec 32) := (verifyTopCode.drop 311).take 2
private def vrBlkFail       : List (BitVec 32) := (verifyTopCode.drop 314).take 2

shrincs_block vrSymHMsg0      := symRun {} vrBlkHMsg0      0x1000#64 32
shrincs_block vrSymHMsgChk    := symRun {} vrBlkHMsgChk    0x1000#64 8
shrincs_block vrSymBgsInit    := symRun {} vrBlkBgsInit    0x1000#64 12
shrincs_block vrSymVblRank    := symRun {} vrBlkVblRank    0x1000#64 10
shrincs_block vrSymVblBranch  := symRun {} vrBlkVblBranch  0x1000#64 8
shrincs_block vrSymVblOwnNorm := symRun {} vrBlkVblOwnNorm 0x1000#64 10
shrincs_block vrSymVblOwnTop  := symRun {} vrBlkVblOwnTop  0x1000#64 8
shrincs_block vrSymVblRdLf    := symRun {} vrBlkVblRdLf    0x1000#64 12
shrincs_block vrSymVblChLf    := symRun {} vrBlkVblChLf    0x1000#64 22
shrincs_block vrSymVblLfPre   := symRun {} vrBlkVblLfPre   0x1000#64 20
shrincs_block vrSymVblLfChild := symRun {} vrBlkVblLfChild 0x1000#64 10
shrincs_block vrSymVblLfBot   := symRun {} vrBlkVblLfBot   0x1000#64 8
shrincs_block vrSymVblLfGo    := symRun {} vrBlkVblLfGo    0x1000#64 12
shrincs_block vrSymVblLfPost  := symRun {} vrBlkVblLfPost  0x1000#64 14
shrincs_block vrSymVbcCurCh   := symRun {} vrBlkVbcCurCh   0x1000#64 20
shrincs_block vrSymVbcRdSib   := symRun {} vrBlkVbcRdSib   0x1000#64 10
shrincs_block vrSymVbcSibCh0  := symRun {} vrBlkVbcSibCh0  0x1000#64 8
shrincs_block vrSymVbcSibCh1  := symRun {} vrBlkVbcSibCh1  0x1000#64 8
shrincs_block vrSymVbcSibCh2  := symRun {} vrBlkVbcSibCh2  0x1000#64 16
shrincs_block vrSymVbcBranch  := symRun {} vrBlkVbcBranch  0x1000#64 8
shrincs_block vrSymVbcLeft    := symRun {} vrBlkVbcLeft    0x1000#64 12
shrincs_block vrSymVbcRight   := symRun {} vrBlkVbcRight   0x1000#64 12
shrincs_block vrSymVbcGo      := symRun {} vrBlkVbcGo      0x1000#64 24
shrincs_block vrSymVbcPost    := symRun {} vrBlkVbcPost    0x1000#64 14
shrincs_block vrSymVblPost    := symRun {} vrBlkVblPost    0x1000#64 12
shrincs_block vrSymUInit      := symRun {} vrBlkUInit      0x1000#64 8
shrincs_block vrSymURead      := symRun {} vrBlkURead      0x1000#64 8
shrincs_block vrSymUBranch    := symRun {} vrBlkUBranch    0x1000#64 8
shrincs_block vrSymULeft      := symRun {} vrBlkULeft      0x1000#64 12
shrincs_block vrSymURight     := symRun {} vrBlkURight     0x1000#64 12
shrincs_block vrSymUGo        := symRun {} vrBlkUGo        0x1000#64 22
shrincs_block vrSymUPost      := symRun {} vrBlkUPost      0x1000#64 14
shrincs_block vrSymHtInit     := symRun {} vrBlkHtInit     0x1000#64 8
shrincs_block vrSymHtAddr     := symRun {} vrBlkHtAddr     0x1000#64 22
shrincs_block vrSymHtHdr      := symRun {} vrBlkHtHdr      0x1000#64 28
shrincs_block vrSymHtCallDw   := symRun {} vrBlkHtCallDw   0x1000#64 8
shrincs_block vrSymHtChk      := symRun {} vrBlkHtChk      0x1000#64 8
shrincs_block vrSymHtCallVt   := symRun {} vrBlkHtCallVt   0x1000#64 10
shrincs_block vrSymHtPost     := symRun {} vrBlkHtPost     0x1000#64 12
shrincs_block vrSymPk0        := symRun {} vrBlkPk0        0x1000#64 8
shrincs_block vrSymPk1        := symRun {} vrBlkPk1        0x1000#64 8
shrincs_block vrSymOk         := symRun {} vrBlkOk         0x1000#64 8
shrincs_block vrSymFail       := symRun {} vrBlkFail       0x1000#64 8

private theorem vrIndepHMsg0      : allPcIndep vrBlkHMsg0      = true := rfl
private theorem vrIndepHMsgChk    : allPcIndep vrBlkHMsgChk    = true := rfl
private theorem vrIndepBgsInit    : allPcIndep vrBlkBgsInit    = true := rfl
private theorem vrIndepVblRank    : allPcIndep vrBlkVblRank    = true := rfl
private theorem vrIndepVblBranch  : allPcIndep vrBlkVblBranch  = true := rfl
private theorem vrIndepVblOwnNorm : allPcIndep vrBlkVblOwnNorm = true := rfl
private theorem vrIndepVblOwnTop  : allPcIndep vrBlkVblOwnTop  = true := rfl
private theorem vrIndepVblRdLf    : allPcIndep vrBlkVblRdLf    = true := rfl
private theorem vrIndepVblChLf    : allPcIndep vrBlkVblChLf    = true := rfl
private theorem vrIndepVblLfPre   : allPcIndep vrBlkVblLfPre   = true := rfl
private theorem vrIndepVblLfChild : allPcIndep vrBlkVblLfChild = true := rfl
private theorem vrIndepVblLfBot   : allPcIndep vrBlkVblLfBot   = true := rfl
private theorem vrIndepVblLfGo    : allPcIndep vrBlkVblLfGo    = true := rfl
private theorem vrIndepVblLfPost  : allPcIndep vrBlkVblLfPost  = true := rfl
private theorem vrIndepVbcCurCh   : allPcIndep vrBlkVbcCurCh   = true := rfl
private theorem vrIndepVbcRdSib   : allPcIndep vrBlkVbcRdSib   = true := rfl
private theorem vrIndepVbcSibCh0  : allPcIndep vrBlkVbcSibCh0  = true := rfl
private theorem vrIndepVbcSibCh1  : allPcIndep vrBlkVbcSibCh1  = true := rfl
private theorem vrIndepVbcSibCh2  : allPcIndep vrBlkVbcSibCh2  = true := rfl
private theorem vrIndepVbcBranch  : allPcIndep vrBlkVbcBranch  = true := rfl
private theorem vrIndepVbcLeft    : allPcIndep vrBlkVbcLeft    = true := rfl
private theorem vrIndepVbcRight   : allPcIndep vrBlkVbcRight   = true := rfl
private theorem vrIndepVbcGo      : allPcIndep vrBlkVbcGo      = true := rfl
private theorem vrIndepVbcPost    : allPcIndep vrBlkVbcPost    = true := rfl
private theorem vrIndepVblPost    : allPcIndep vrBlkVblPost    = true := rfl
private theorem vrIndepUInit      : allPcIndep vrBlkUInit      = true := rfl
private theorem vrIndepURead      : allPcIndep vrBlkURead      = true := rfl
private theorem vrIndepUBranch    : allPcIndep vrBlkUBranch    = true := rfl
private theorem vrIndepULeft      : allPcIndep vrBlkULeft      = true := rfl
private theorem vrIndepURight     : allPcIndep vrBlkURight     = true := rfl
private theorem vrIndepUGo        : allPcIndep vrBlkUGo        = true := rfl
private theorem vrIndepUPost      : allPcIndep vrBlkUPost      = true := rfl
private theorem vrIndepHtInit     : allPcIndep vrBlkHtInit     = true := rfl
private theorem vrIndepHtAddr     : allPcIndep vrBlkHtAddr     = true := rfl
private theorem vrIndepHtHdr      : allPcIndep vrBlkHtHdr      = true := rfl
private theorem vrIndepHtCallDw   : allPcIndep vrBlkHtCallDw   = true := rfl
private theorem vrIndepHtChk      : allPcIndep vrBlkHtChk      = true := rfl
private theorem vrIndepHtCallVt   : allPcIndep vrBlkHtCallVt   = true := rfl
private theorem vrIndepHtPost     : allPcIndep vrBlkHtPost     = true := rfl
private theorem vrIndepPk0        : allPcIndep vrBlkPk0        = true := rfl
private theorem vrIndepPk1        : allPcIndep vrBlkPk1        = true := rfl
private theorem vrIndepOk         : allPcIndep vrBlkOk         = true := rfl
private theorem vrIndepFail       : allPcIndep vrBlkFail       = true := rfl

private theorem vrPresHMsg0      : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] vrSymHMsg0.res.st.regs = true := rfl
private theorem vrPresHMsgChk    : regFilePreserved [] vrSymHMsgChk.res.st.regs = true := rfl
private theorem vrPresBgsInit    : regFilePreserved [.x4, .x5, .x6, .x8, .x20, .x27] vrSymBgsInit.res.st.regs = true := rfl
private theorem vrPresVblRank    : regFilePreserved [.x5, .x6, .x10] vrSymVblRank.res.st.regs = true := rfl
private theorem vrPresVblBranch  : regFilePreserved [] vrSymVblBranch.res.st.regs = true := rfl
private theorem vrPresVblOwnNorm : regFilePreserved [.x5, .x6, .x18] vrSymVblOwnNorm.res.st.regs = true := rfl
private theorem vrPresVblOwnTop  : regFilePreserved [.x18] vrSymVblOwnTop.res.st.regs = true := rfl
private theorem vrPresVblRdLf    : regFilePreserved [.x5, .x6, .x9, .x10, .x19] vrSymVblRdLf.res.st.regs = true := rfl
private theorem vrPresVblChLf    : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13] vrSymVblChLf.res.st.regs = true := rfl
private theorem vrPresVblLfPre   : regFilePreserved [.x5, .x6, .x7] vrSymVblLfPre.res.st.regs = true := rfl
private theorem vrPresVblLfChild : regFilePreserved [.x5, .x7] vrSymVblLfChild.res.st.regs = true := rfl
private theorem vrPresVblLfBot   : regFilePreserved [] vrSymVblLfBot.res.st.regs = true := rfl
private theorem vrPresVblLfGo    : regFilePreserved [.x5, .x10, .x11, .x12] vrSymVblLfGo.res.st.regs = true := rfl
private theorem vrPresVblLfPost  : regFilePreserved [.x6, .x14, .x15, .x16, .x21, .x22] vrSymVblLfPost.res.st.regs = true := rfl
private theorem vrPresVbcCurCh   : regFilePreserved [.x5, .x7, .x10, .x11, .x12, .x26] vrSymVbcCurCh.res.st.regs = true := rfl
private theorem vrPresVbcRdSib   : regFilePreserved [.x10, .x23, .x24, .x25] vrSymVbcRdSib.res.st.regs = true := rfl
private theorem vrPresVbcSibCh0  : regFilePreserved [.x5] vrSymVbcSibCh0.res.st.regs = true := rfl
private theorem vrPresVbcSibCh1  : regFilePreserved [.x5] vrSymVbcSibCh1.res.st.regs = true := rfl
private theorem vrPresVbcSibCh2  : regFilePreserved [.x7, .x10, .x11, .x12] vrSymVbcSibCh2.res.st.regs = true := rfl
private theorem vrPresVbcBranch  : regFilePreserved [.x5, .x6] vrSymVbcBranch.res.st.regs = true := rfl
private theorem vrPresVbcLeft    : regFilePreserved [.x30] vrSymVbcLeft.res.st.regs = true := rfl
private theorem vrPresVbcRight   : regFilePreserved [.x30] vrSymVbcRight.res.st.regs = true := rfl
private theorem vrPresVbcGo      : regFilePreserved [.x5, .x7, .x10, .x11, .x12, .x22, .x30] vrSymVbcGo.res.st.regs = true := rfl
private theorem vrPresVbcPost    : regFilePreserved [.x5, .x6, .x14, .x15, .x16, .x21] vrSymVbcPost.res.st.regs = true := rfl
private theorem vrPresVblPost    : regFilePreserved [.x8, .x20, .x23, .x24, .x25] vrSymVblPost.res.st.regs = true := rfl
private theorem vrPresUInit      : regFilePreserved [.x8, .x19] vrSymUInit.res.st.regs = true := rfl
private theorem vrPresURead      : regFilePreserved [.x10] vrSymURead.res.st.regs = true := rfl
private theorem vrPresUBranch    : regFilePreserved [.x5, .x6] vrSymUBranch.res.st.regs = true := rfl
private theorem vrPresULeft      : regFilePreserved [.x30] vrSymULeft.res.st.regs = true := rfl
private theorem vrPresURight     : regFilePreserved [.x30] vrSymURight.res.st.regs = true := rfl
private theorem vrPresUGo        : regFilePreserved [.x5, .x7, .x10, .x11, .x12, .x19, .x30] vrSymUGo.res.st.regs = true := rfl
private theorem vrPresUPost      : regFilePreserved [.x5, .x6, .x8, .x23, .x24, .x25] vrSymUPost.res.st.regs = true := rfl
private theorem vrPresHtInit     : regFilePreserved [.x3, .x21] vrSymHtInit.res.st.regs = true := rfl
private theorem vrPresHtAddr     : regFilePreserved [.x5, .x6, .x7, .x18, .x19, .x20, .x26] vrSymHtAddr.res.st.regs = true := rfl
private theorem vrPresHtHdr      : regFilePreserved [.x5, .x6, .x10, .x11, .x12, .x28] vrSymHtHdr.res.st.regs = true := rfl
private theorem vrPresHtCallDw   : regFilePreserved [.x10] vrSymHtCallDw.res.st.regs = true := rfl
private theorem vrPresHtChk      : regFilePreserved [] vrSymHtChk.res.st.regs = true := rfl
private theorem vrPresHtCallVt   : regFilePreserved [.x9, .x24, .x25] vrSymHtCallVt.res.st.regs = true := rfl
private theorem vrPresHtPost     : regFilePreserved [.x3, .x4, .x5, .x23, .x24, .x25] vrSymHtPost.res.st.regs = true := rfl
private theorem vrPresPk0        : regFilePreserved [.x5] vrSymPk0.res.st.regs = true := rfl
private theorem vrPresPk1        : regFilePreserved [.x5] vrSymPk1.res.st.regs = true := rfl
private theorem vrPresOk         : regFilePreserved [.x5, .x10] vrSymOk.res.st.regs = true := rfl
private theorem vrPresFail       : regFilePreserved [.x5, .x10] vrSymFail.res.st.regs = true := rfl

private theorem vrMemNilHMsgChk    : vrSymHMsgChk.res.st.mem = [] := rfl
private theorem vrMemNilBgsInit    : vrSymBgsInit.res.st.mem = [] := rfl
private theorem vrMemNilVblRank    : vrSymVblRank.res.st.mem = [] := rfl
private theorem vrMemNilVblBranch  : vrSymVblBranch.res.st.mem = [] := rfl
private theorem vrMemNilVblOwnNorm : vrSymVblOwnNorm.res.st.mem = [] := rfl
private theorem vrMemNilVblOwnTop  : vrSymVblOwnTop.res.st.mem = [] := rfl
private theorem vrMemNilVblRdLf    : vrSymVblRdLf.res.st.mem = [] := rfl
private theorem vrMemNilVblChLf    : vrSymVblChLf.res.st.mem = [] := rfl
private theorem vrMemNilVblLfPost  : vrSymVblLfPost.res.st.mem = [] := rfl
private theorem vrMemNilVbcCurCh   : vrSymVbcCurCh.res.st.mem = [] := rfl
private theorem vrMemNilVbcRdSib   : vrSymVbcRdSib.res.st.mem = [] := rfl
private theorem vrMemNilVbcSibCh0  : vrSymVbcSibCh0.res.st.mem = [] := rfl
private theorem vrMemNilVbcSibCh1  : vrSymVbcSibCh1.res.st.mem = [] := rfl
private theorem vrMemNilVbcSibCh2  : vrSymVbcSibCh2.res.st.mem = [] := rfl
private theorem vrMemNilVbcBranch  : vrSymVbcBranch.res.st.mem = [] := rfl
private theorem vrMemNilVbcPost    : vrSymVbcPost.res.st.mem = [] := rfl
private theorem vrMemNilVblPost    : vrSymVblPost.res.st.mem = [] := rfl
private theorem vrMemNilUInit      : vrSymUInit.res.st.mem = [] := rfl
private theorem vrMemNilURead      : vrSymURead.res.st.mem = [] := rfl
private theorem vrMemNilUBranch    : vrSymUBranch.res.st.mem = [] := rfl
private theorem vrMemNilUPost      : vrSymUPost.res.st.mem = [] := rfl
private theorem vrMemNilHtInit     : vrSymHtInit.res.st.mem = [] := rfl
private theorem vrMemNilHtAddr     : vrSymHtAddr.res.st.mem = [] := rfl
private theorem vrMemNilHtCallDw   : vrSymHtCallDw.res.st.mem = [] := rfl
private theorem vrMemNilHtChk      : vrSymHtChk.res.st.mem = [] := rfl
private theorem vrMemNilHtCallVt   : vrSymHtCallVt.res.st.mem = [] := rfl
private theorem vrMemNilHtPost     : vrSymHtPost.res.st.mem = [] := rfl
private theorem vrMemNilPk0        : vrSymPk0.res.st.mem = [] := rfl
private theorem vrMemNilPk1        : vrSymPk1.res.st.mem = [] := rfl
private theorem vrMemNilOk         : vrSymOk.res.st.mem = [] := rfl
private theorem vrMemNilFail       : vrSymFail.res.st.mem = [] := rfl

private theorem decode_lbu_x13_x5_0 : decodeInstruction 0x0002c683#32 = some (.base (.LBU .x13 .x5 0#12)) := rfl
private def vrBlkVblRank0 : List (BitVec 32) := (verifyTopCode.drop 39).take 4
shrincs_block vrSymVblRank0 := symRun {} vrBlkVblRank0 0x1000#64 8
private theorem vrIndepVblRank0 : allPcIndep vrBlkVblRank0 = true := rfl
private theorem vrPresVblRank0 : regFilePreserved [.x5, .x6] vrSymVblRank0.res.st.regs = true := rfl
private theorem vrMemNilVblRank0 : vrSymVblRank0.res.st.mem = [] := rfl
private theorem decode_lhu_x10_x5_0 : decodeInstruction 0x0002d503#32 = some (.base (.LHU .x10 .x5 0#12)) := rfl
private theorem decode_lbu_x6_x5_0  : decodeInstruction 0x0002c303#32 = some (.base (.LBU .x6 .x5 0#12)) := rfl
private theorem decode_jal_init_tables : decodeInstruction 0x4b9000ef#32 = some (.base (.JAL .x1 0xcb8#21)) := rfl
private theorem decode_jal_bgs_build_dp : decodeInstruction 0x664000ef#32 = some (.base (.JAL .x1 0x664#21)) := rfl
private theorem decode_jal_unpack_ctrs : decodeInstruction 0x40d000ef#32 = some (.base (.JAL .x1 0xc0c#21)) := rfl
private theorem decode_jal_bgs_chk : decodeInstruction 0x714000ef#32 = some (.base (.JAL .x1 0x714#21)) := rfl
private theorem decode_jal_bgs_er : decodeInstruction 0x7a0000ef#32 = some (.base (.JAL .x1 0x7a0#21)) := rfl
private theorem decode_jal_bgs_ur : decodeInstruction 0x65c000ef#32 = some (.base (.JAL .x1 0x65c#21)) := rfl
private theorem decode_jal_rsn_61 : decodeInstruction 0x105000ef#32 = some (.base (.JAL .x1 0x904#21)) := rfl
private theorem decode_jal_rc_78 : decodeInstruction 0x041000ef#32 = some (.base (.JAL .x1 0x840#21)) := rfl
private theorem decode_jal_rc_131 : decodeInstruction 0x76c000ef#32 = some (.base (.JAL .x1 0x76c#21)) := rfl
private theorem decode_jal_rsn_136 : decodeInstruction 0x7d8000ef#32 = some (.base (.JAL .x1 0x7d8#21)) := rfl
private theorem decode_jal_rc_155 : decodeInstruction 0x70c000ef#32 = some (.base (.JAL .x1 0x70c#21)) := rfl
private theorem decode_jal_rsn_210 : decodeInstruction 0x6b8000ef#32 = some (.base (.JAL .x1 0x6b8#21)) := rfl
private theorem decode_jal_dw : decodeInstruction 0x440000ef#32 = some (.base (.JAL .x1 0x440#21)) := rfl
private theorem decode_jal_hvt : decodeInstruction 0x580000ef#32 = some (.base (.JAL .x1 0x580#21)) := rfl

private theorem top_fetch_eq (idx : Nat) (w : BitVec 32) (hw : verifyTopCode[idx]? = some w)
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx)) :
    fetch verifyImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_verifyTop idx w hw s hpc

private theorem hbufMemEq_of_write8 {s s' : MachineState}
    (h : ∀ a : Word,
      (a ≠ 0x1000#64 ∧ a ≠ 0x1008#64 ∧ a ≠ 0x1010#64 ∧ a ≠ 0x1018#64 ∧
       a ≠ 0x1020#64 ∧ a ≠ 0x1028#64 ∧ a ≠ 0x1030#64 ∧ a ≠ 0x1038#64) →
      s'.getMem a = s.getMem a) :
    MemEqOutside [(0x1000, 0x1040)] s s' := by
  intro a ha
  apply h a
  have h1 := ha (0x1000, 0x1040) List.mem_cons_self
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro heq; rw [heq] at h1; revert h1; decide)

private theorem memEqOutside_mono {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₁ s t) (hsub : ∀ rng ∈ r₁, rng ∈ r₂) : MemEqOutside r₂ s t :=
  fun a ha => h a (fun rng hr => ha rng (hsub rng hr))

private theorem writeHash_hout_words (s : MachineState) (mAns : BitVec 256)
    (hs12 : s.getReg .x12 = ADDR_HOUT) :
    (writeHash s mAns).getMem 4608#64 = nodeLo0 (ansNode mAns) ∧
    (writeHash s mAns).getMem 4616#64 = nodeLo1 (ansNode mAns) ∧
    (writeHash s mAns).getMem 4624#64 = mAns.extractLsb' 128 64 ∧
    (writeHash s mAns).getMem 4632#64 = mAns.extractLsb' 192 64 := by
  have hw := writeHash_getMem_words s mAns
  rw [hs12, show (ADDR_HOUT : Word) = 4608#64 by decide,
      show (4608#64 : Word) + 8#64 = 4616#64 by decide,
      show (4608#64 : Word) + 16#64 = 4624#64 by decide,
      show (4608#64 : Word) + 24#64 = 4632#64 by decide] at hw
  refine ⟨hw.1.trans (nodeLo0_ansNode mAns).symm, hw.2.1.trans (nodeLo1_ansNode mAns).symm,
    hw.2.2.1, hw.2.2.2⟩

private theorem writeHash_memEqOutside_hout (s : MachineState) (mAns : BitVec 256)
    (hs12 : s.getReg .x12 = ADDR_HOUT) :
    MemEqOutside [(0x1200, 0x1220)] s (writeHash s mAns) := by
  apply writeHash_memEqOutside s mAns
  intro k hk addr haddr
  rw [hs12]
  have ha := haddr (0x1200, 0x1220) List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> intro heq <;> rw [heq] at ha <;> revert ha <;> decide

private theorem runChain_cost_le (n : Nat) :
    let c : ExecCost := if n = 0 then ⟨2, 2, 0, 0⟩ else ⟨14 + 18 * n, 14 + 147 * n, n, n⟩
    c.steps ≤ 14 + 18 * n ∧ c.cycles ≤ 14 + 147 * n := by
  cases n <;> simp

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
    simpa [vrBlkFail, VR_PC_ver_fail] using CodeAt.sub codeAt_verifyTop 314 2 (by rw [verifyTopCode_len]; decide)
  have hst : Steps verifyImage s 2 2 _ := symRun_reloc vrSymFail vrIndepFail hsub s hpc trivial
  set t := vrSymFail.res.st.toState s (vrSymFail.res.pc.eval s + (VR_PC_ver_fail - 0x1000#64))
  have htpc : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 316) := by
    simp only [t, SymState.toState_pc, vrSymFail.res, E.eval]
    exact bv_reloc_pc0 VR_PC_ver_fail 8#64
  have hecall : verifyTopCode[316]? = some 0x00000073#32 := rfl
  refine ⟨t, hst, ?_, ?_, ?_⟩
  · rw [top_fetch_eq 316 _ hecall t htpc, decode_ecall]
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
    SECTION 5: Phase 3 — `u`-Merkle Auth Loop (`ver_u_loop`)
    ============================================================================ -/

private theorem verU_loop_simRun (pos : Nat) (hpos : pos < 2 ^ 37) (uAuth : List Node)
    (hlen : uAuth.length = BGS_U) :
    ∀ (rem h idx : Nat) (cur : Node) (s : MachineState),
      rem + h = BGS_U →
      idx < 2 ^ rem →
      s.pc = (if rem = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 250) else VR_PC_ver_u_loop) →
      s.getReg .x4 = BitVec.ofNat 64 pos →
      s.getReg .x8 = BitVec.ofNat 64 h →
      s.getReg .x19 = BitVec.ofNat 64 idx →
      s.getReg .x20 = BitVec.ofNat 64 BGS_OTREE_SIG_BASE →
      s.getReg .x23 = nodeLo0 cur →
      s.getReg .x24 = nodeLo1 cur →
      s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit cur) →
      (∀ i < BGS_U, SigNodeAt s (BGS_OTREE_SIG_BASE + i) (uAuth.getD i 0)) →
      SimRun verifyImage s
        (bgsVerifyMerkleM pos h idx (uAuth.drop h) cur)
        (54 * rem)
        (fun t res c =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 250) ∧
          t.getReg .x23 = nodeLo0 res ∧
          t.getReg .x24 = nodeLo1 res ∧
          t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x14, .x15, .x16, .x19, .x23, .x24, .x25, .x30] s t ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
          c.steps ≤ 54 * rem ∧
          c.cycles ≤ 200 * rem) := by
  have hsubRead : CodeAt verifyImage VR_PC_ver_u_loop vrBlkURead := by
    simpa [vrBlkURead, VR_PC_ver_u_loop] using
      CodeAt.sub codeAt_verifyTop 207 1 (by rw [verifyTopCode_len]; decide)
  have hsubBr : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 209)) vrBlkUBranch :=
    CodeAt.sub codeAt_verifyTop 209 3 (by rw [verifyTopCode_len]; decide)
  have hsubL : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 212)) vrBlkULeft :=
    CodeAt.sub codeAt_verifyTop 212 7 (by rw [verifyTopCode_len]; decide)
  have hsubR : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 219)) vrBlkURight :=
    CodeAt.sub codeAt_verifyTop 219 6 (by rw [verifyTopCode_len]; decide)
  have hsubGo : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 225)) vrBlkUGo :=
    CodeAt.sub codeAt_verifyTop 225 17 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 243)) vrBlkUPost :=
    CodeAt.sub codeAt_verifyTop 243 7 (by rw [verifyTopCode_len]; decide)
  have hjal_rsn : verifyTopCode[208]? = some 0x6b8000ef#32 := rfl
  have hdec_rsn : decodeInstruction 0x6b8000ef#32 = some (.base (.JAL .x1 0x6b8#21)) := decode_jal_rsn_210
  have hecall_u : verifyTopCode[242]? = some 0x00000073#32 := rfl
  have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
  have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
  have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
  have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
  intro rem
  induction rem with
  | zero =>
    intro h idx cur s hsum _ hpc _ _ _ _ hx23 hx24 hx25 _
    have hh : h = BGS_U := by omega
    have hdrop : uAuth.drop h = [] := by rw [List.drop_eq_nil_iff]; omega
    simp only [↓reduceIte] at hpc
    rw [hdrop, bgsVerifyMerkleM]
    refine (SimRun.of_steps_val cur (Steps.refl s)).conseq (by omega) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, hx23, hx24, hx25, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp, by simp⟩
  | succ rem ih =>
    intro h idx cur s hsum hidx hpc hx4 hx8 hx19 hx20 hx23 hx24 hx25 hsig
    have hhlt : h < BGS_U := by unfold BGS_U at hsum ⊢; omega
    have hpow_le : 2 ^ (rem + 1) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold BGS_U at hsum; omega)
    have hidx64 : idx < 64 := lt_of_lt_of_le (lt_of_lt_of_le hidx hpow_le) (by decide)
    have hlen_gt : h < uAuth.length := by rw [hlen]; exact hhlt
    set sib := uAuth.getD h 0
    have hdrop : uAuth.drop h = sib :: uAuth.drop (h + 1) := by
      rw [List.drop_eq_getElem_cons hlen_gt]
      simp [sib, List.getElem?_eq_getElem hlen_gt]
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hpc
    -- 1. vrBlkURead (1 step): a0 = BGS_OTREE_SIG_BASE + h
    have hstRd : Steps verifyImage s 1 1 _ :=
      symRun_reloc vrSymURead vrIndepURead hsubRead s hpc trivial
    set s1 := vrSymURead.res.st.toState s (vrSymURead.res.pc.eval s + (VR_PC_ver_u_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved vrPresURead s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilURead s _
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 208) := by
      simp only [s1, SymState.toState_pc, vrSymURead.res, E.eval]
      exact bv_reloc_pc0 VR_PC_ver_u_loop 4#64
    have hs1_a0 : s1.getReg .x10 = BitVec.ofNat 64 (BGS_OTREE_SIG_BASE + h) := by
      simp only [s1, SymState.toState_getReg, vrSymURead.res, RegFile.get, E.eval, BinOp.eval,
        hx20, hx8]
      exact bv_ofNat_add BGS_OTREE_SIG_BASE h
    -- 2. jal ra, read_sig_node (1 step) + readSigNode_spec_at (13 steps)
    have hfJal : fetch verifyImage s1 = some (.base (.JAL .x1 0x6b8#21)) := by
      rw [top_fetch_eq 208 _ hjal_rsn s1 hpc1, hdec_rsn]
    have hstJal := Steps.of_jal_ra hfJal
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x6b8#21)
    have hpc2 : s2.pc = VR_PC_read_sig_node := by
      change s1.pc + signExtend21 0x6b8#21 = _; rw [hpc1]; decide
    have hs2_ra : s2.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 209) := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide
    have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 (BGS_OTREE_SIG_BASE + h) := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_a0]
    have hsig2 : SigNodeAt s2 (BGS_OTREE_SIG_BASE + h) sib := by
      have hm := hsig h hhlt
      exact ⟨by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]; exact hm.1,
             by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]; exact hm.2.1,
             by unfold MachineState.getByte; dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]; exact hm.2.2⟩
    have hidxBound : BGS_OTREE_SIG_BASE + h < TOTAL_NODES := by
      dsimp only [BGS_OTREE_SIG_BASE, BGS_U, TOTAL_NODES] at hhlt ⊢; omega
    obtain ⟨s3, hstRsn, hpc3, hs3_14, hs3_15, hs3_16, hregs3, hmem3⟩ :=
      readSigNode_spec_at codeAt_readSigNode_verify (BGS_OTREE_SIG_BASE + h) hidxBound sib s2 hpc2 hs2_a0 hsig2
    have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 209) := by rw [hpc3, hs2_ra]; decide
    have hregs_s_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16] s s3 := by
      have r2 : RegsPreserved [.x1] s1 s2 :=
        (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ hh => hh) (by simp)
      have r12 : RegsPreserved [.x1, .x10] s s2 := hregs1.trans r2 (by decide) (by decide)
      exact r12.trans hregs3 (by decide) (by decide)
    have hmem_s_s3 : ∀ a, s3.getMem a = s.getMem a := fun a => by
      rw [hmem3 a]; dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]
    -- 3. vrBlkUBranch (3 steps)
    have hstBr : Steps verifyImage s3 3 3 _ :=
      symRun_reloc vrSymUBranch vrIndepUBranch hsubBr s3 hpc3' trivial
    set s4 := vrSymUBranch.res.st.toState s3
      (vrSymUBranch.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 209) - 0x1000#64))
    have hregs4 : RegsPreserved [.x5, .x6] s3 s4 := SymState.regsPreserved vrPresUBranch s3 _
    have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
      (SymState.memEq_of_nil vrMemNilUBranch s3 _ a).trans (hmem_s_s3 a)
    have hregs_s_s4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16] s s4 :=
      hregs_s_s3.trans hregs4 (by decide) (by decide)
    have hs4_x6 : s4.getReg .x6 = 0x1000#64 := by
      simp [s4, vrSymUBranch.res, RegFile.get, E.eval]
    have hs4_x14 : s4.getReg .x14 = nodeLo0 sib := by rw [hregs4 .x14 (by decide), hs3_14]
    have hs4_x15 : s4.getReg .x15 = nodeLo1 sib := by rw [hregs4 .x15 (by decide), hs3_15]
    have hs4_x16 : s4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib) := by rw [hregs4 .x16 (by decide), hs3_16]
    have hs4_x19 : s4.getReg .x19 = BitVec.ofNat 64 idx := by rw [hregs_s_s4 .x19 (by decide), hx19]
    have hs4_x23 : s4.getReg .x23 = nodeLo0 cur := by rw [hregs_s_s4 .x23 (by decide), hx23]
    have hs4_x24 : s4.getReg .x24 = nodeLo1 cur := by rw [hregs_s_s4 .x24 (by decide), hx24]
    have hs4_x25 : s4.getReg .x25 = BitVec.ofNat 64 (nodeHiBit cur) := by rw [hregs_s_s4 .x25 (by decide), hx25]
    have hand1 : (BitVec.ofNat 64 idx &&& 1#64) = BitVec.ofNat 64 (idx % 2) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega),
          show (1#64 : Word).toNat = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
          bv_ofNat_toNat_small (by omega)]
    have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 idx := by rw [hregs_s_s3 .x19 (by decide), hx19]
    -- 4. Unify vrBlkULeft (7 steps) and vrBlkURight (6 steps)
    let left := if idx % 2 = 0 then cur else sib
    let right := if idx % 2 = 0 then sib else cur
    have hStepMid : ∃ (kMid : Nat) (s5 : MachineState),
        kMid ≤ 7 ∧
        Steps verifyImage s4 kMid kMid s5 ∧
        s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 225) ∧
        RegsPreserved [.x30] s4 s5 ∧
        MemEqOutside [(0x1000, 0x1040)] s4 s5 ∧
        s5.getReg .x30 = BitVec.ofNat 64 (hiMaskOf [left, right]) ∧
        s5.getReg .x6 = 0x1000#64 ∧
        s5.getMem 0x1010#64 = nodeLo0 left ∧
        s5.getMem 0x1018#64 = nodeLo1 left ∧
        s5.getMem 0x1020#64 = nodeLo0 right ∧
        s5.getMem 0x1028#64 = nodeLo1 right := by
      by_cases hev : idx % 2 = 0
      · have hleft : left = cur := by simp [left, hev]
        have hright : right = sib := by simp [right, hev]
        have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 212) := by
          simp only [s4, SymState.toState_pc, vrSymUBranch.res, E.eval, CmpOp.eval, BinOp.eval,
            hs3_19, hand1, hev, show (BitVec.ofNat 64 0 != 0#64) = false by decide,
            Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 209)) 0xc#64
        have hoblL : vrSymULeft.res.obligs s4 := by
          simp only [Result.obligs, vrSymULeft.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            hs4_x6]
          decide
        have hstL : Steps verifyImage s4 7 7 _ := symRun_reloc vrSymULeft vrIndepULeft hsubL s4 hpc4 hoblL
        set s5 := vrSymULeft.res.st.toState s4
          (vrSymULeft.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 212) - 0x1000#64))
        have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 225) := by
          simp only [s5, SymState.toState_pc, vrSymULeft.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 212)) 0x34#64
        have hmem5_out : MemEqOutside [(0x1000, 0x1040)] s4 s5 := by
          apply hbufMemEq_of_write8; intro a hne
          simp only [s5, SymState.toState_getMem, vrSymULeft.res, memEval, Addr.eval, E.eval, hs4_x6]
          simp [hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1]
        refine ⟨7, s5, le_rfl, hstL, hpc5, SymState.regsPreserved vrPresULeft s4 _, hmem5_out, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [s5, SymState.toState_getReg, vrSymULeft.res, RegFile.get, E.eval, BinOp.eval,
            hs4_x25, hs4_x16, hsh1, hleft, hright]
          exact pack_hiPair cur sib
        · exact (SymState.regsPreserved vrPresULeft s4 _) .x6 (by decide) |>.trans hs4_x6
        · simp [s5, vrSymULeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x23, hleft]
        · simp [s5, vrSymULeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x24, hleft]
        · simp [s5, vrSymULeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x14, hright]
        · simp [s5, vrSymULeft.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x15, hright]
      · have hmod1 : idx % 2 = 1 := by omega
        have hleft : left = sib := by simp [left, hmod1]
        have hright : right = cur := by simp [right, hmod1]
        have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 219) := by
          simp only [s4, SymState.toState_pc, vrSymUBranch.res, E.eval, CmpOp.eval, BinOp.eval,
            hs3_19, hand1, hmod1, show (BitVec.ofNat 64 1 != 0#64) = true by decide, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 209)) 0x28#64
        have hoblR : vrSymURight.res.obligs s4 := by
          simp only [Result.obligs, vrSymURight.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            hs4_x6]
          decide
        have hstR : Steps verifyImage s4 6 6 _ := symRun_reloc vrSymURight vrIndepURight hsubR s4 hpc4 hoblR
        set s5 := vrSymURight.res.st.toState s4
          (vrSymURight.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 219) - 0x1000#64))
        have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 225) := by
          simp only [s5, SymState.toState_pc, vrSymURight.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 219)) 0x18#64
        have hmem5_out : MemEqOutside [(0x1000, 0x1040)] s4 s5 := by
          apply hbufMemEq_of_write8; intro a hne
          simp only [s5, SymState.toState_getMem, vrSymURight.res, memEval, Addr.eval, E.eval, hs4_x6]
          simp [hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1]
        refine ⟨6, s5, by omega, hstR, hpc5, SymState.regsPreserved vrPresURight s4 _, hmem5_out, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [s5, SymState.toState_getReg, vrSymURight.res, RegFile.get, E.eval, BinOp.eval,
            hs4_x25, hs4_x16, hsh1, hleft, hright]
          exact pack_hiPair sib cur
        · exact (SymState.regsPreserved vrPresURight s4 _) .x6 (by decide) |>.trans hs4_x6
        · simp [s5, vrSymURight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x14, hleft]
        · simp [s5, vrSymURight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x15, hleft]
        · simp [s5, vrSymURight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x23, hright]
        · simp [s5, vrSymURight.res, memEval, Addr.eval, E.eval, hs4_x6, hs4_x24, hright]
    obtain ⟨kMid, s5, hkMid, hstMid, hpc5, hregs5, hmem5_out, hs5_30, hs5_6, hs5_m10, hs5_m18, hs5_m20, hs5_m28⟩ := hStepMid
    have hregs_s_s5 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16, .x30] s s5 :=
      hregs_s_s4.trans hregs5 (by decide) (by decide)
    have hs5_4 : s5.getReg .x4 = BitVec.ofNat 64 pos := by rw [hregs_s_s5 .x4 (by decide), hx4]
    have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 h := by rw [hregs_s_s5 .x8 (by decide), hx8]
    have hs5_19 : s5.getReg .x19 = BitVec.ofNat 64 idx := by rw [hregs_s_s5 .x19 (by decide), hx19]
    -- 5. vrBlkUGo (17 steps)
    have hoblGo : vrSymUGo.res.obligs s5 := by
      simp only [Result.obligs, vrSymUGo.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs5_6]
      decide
    have hstGo : Steps verifyImage s5 17 17 _ := symRun_reloc vrSymUGo vrIndepUGo hsubGo s5 hpc5 hoblGo
    set s6 := vrSymUGo.res.st.toState s5
      (vrSymUGo.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 225) - 0x1000#64))
    have hregs6 : RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x19, .x30] s5 s6 :=
      SymState.regsPreserved vrPresUGo s5 _
    have hregs_s_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x19, .x30] s s6 :=
      hregs_s_s5.trans hregs6 (by decide) (by decide)
    have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 242) := by
      simp only [s6, SymState.toState_pc, vrSymUGo.res, E.eval]
      exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 225)) 0x44#64
    have hmem6_out : MemEqOutside [(0x1000, 0x1040)] s s6 := by
      have hm56 : MemEqOutside [(0x1000, 0x1040)] s5 s6 := by
        apply hbufMemEq_of_write8; intro a hne
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval, hs5_6]
        simp [hne.1, hne.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2]
      have hm_s4 : MemEqOutside [(0x1000, 0x1040)] s s4 := fun a _ => hmem4 a
      exact (hm_s4.trans hmem5_out).trans hm56
    have hs6_5 : s6.getReg .x5 = 0#64 := by simp [s6, vrSymUGo.res, RegFile.get, E.eval]
    have hs6_10 : s6.getReg .x10 = ADDR_HBUF := by simp [s6, vrSymUGo.res, RegFile.get, E.eval]; rfl
    have hs6_11 : s6.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s6, vrSymUGo.res, RegFile.get, E.eval]
    have hs6_12 : s6.getReg .x12 = ADDR_HOUT := by simp [s6, vrSymUGo.res, RegFile.get, E.eval]; rfl
    have hvalid : hashArgumentsValid s6 = true :=
      hashArgumentsValid_of s6 ADDR_HBUF ADDR_HOUT 1 hs6_10 hs6_11 hs6_12
        (by decide) (by decide) (by decide) (by decide) (by decide)
    have hidx2_lt : idx / 2 < 4096 := by omega
    have hquery : hashInput s6 = wireBgsMerkle pos 0 h (idx / 2) left right := by
      rw [hashInput_eq_mkQuery s6 ADDR_HBUF 1 (by decide) hs6_10 hs6_11 (by decide) (by decide)]
      unfold wireBgsMerkle wireCircuit
      apply mkQuery_congr; intro j hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hs5_6, hs5_19, hs5_8, hs5_30, hsh1, hsh16, hsh28, hsh40, bv_ofNat_shr_small (by omega : idx < 0x10000000),
          ↓reduceIte]
        exact pack_bgsMerkle_w0 (idx / 2) h left right hidx2_lt (by unfold BGS_U at hsum; omega)
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval,
          hs5_6, hs5_4, Nat.reduceEqDiff, ↓reduceIte]
        exact pos_eq_bgsWord1 pos hpos
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval,
          hs5_6, Nat.reduceEqDiff, ↓reduceIte, hs5_m10]
        rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval,
          hs5_6, Nat.reduceEqDiff, ↓reduceIte, hs5_m18]
        rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval,
          hs5_6, Nat.reduceEqDiff, ↓reduceIte, hs5_m20]
        rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval,
          hs5_6, Nat.reduceEqDiff, ↓reduceIte, hs5_m28]
        rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval,
          hs5_6, Nat.reduceEqDiff, ↓reduceIte]
        rfl
      · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
        simp only [s6, SymState.toState_getMem, vrSymUGo.res, memEval, Addr.eval, E.eval,
          hs5_6, Nat.reduceEqDiff, ↓reduceIte]
        rfl
    have hfEcall : fetch verifyImage s6 = some (.base .ECALL) := by
      rw [top_fetch_eq 242 _ hecall_u s6 hpc6, decode_ecall]
    have hPreSteps : Steps verifyImage s (1 + (1 + 13) + 3 + kMid + 17) (1 + (1 + 13) + 3 + kMid + 17) s6 :=
      ((((hstRd.trans (hstJal.trans hstRsn)).trans hstBr).trans hstMid).trans hstGo)
    have hHashRun := SimRun.steps_then hPreSteps (SimRun.of_hash hfEcall hs6_5 hvalid hquery)
    -- 6. Compose with vrBlkUPost + IH
    rw [hdrop, bgsVerifyMerkleM]
    dsimp only [left, right] at hHashRun
    let PU : MachineState → Node → ExecCost → Prop := fun t res c =>
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 250) ∧
      t.getReg .x23 = nodeLo0 res ∧
      t.getReg .x24 = nodeLo1 res ∧
      t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x14, .x15, .x16, .x19, .x23, .x24, .x25, .x30] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
      c.steps ≤ 9 + 54 * rem ∧
      c.cycles ≤ 9 + 200 * rem
    refine (SimRun.bind hHashRun (m₂ := 9 + 54 * rem) (P₂ := fun _ _ _ => PU)
      (fun sHash mAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
        have hpcH : sHash.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 243) := by
          rw [hsHash_eq, writeHash_pc, hpc6, BitVec.add_assoc]; rfl
        have hx12 : sHash.getReg .x12 = ADDR_HOUT := by rw [hsHash_eq, writeHash_getReg, hs6_12]
        have hoblPost : vrSymUPost.res.obligs sHash := by
          simp [Result.obligs, vrSymUPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx12, ADDR_HOUT]
          decide
        have hstPost : Steps verifyImage sHash 7 7 _ :=
          symRun_reloc vrSymUPost vrIndepUPost hsubPost sHash hpcH hoblPost
        set s7 := vrSymUPost.res.st.toState sHash
          (vrSymUPost.res.pc.eval sHash + (0x1000#64 + BitVec.ofNat 64 (4 * 243) - 0x1000#64))
        have hregs7 : RegsPreserved [.x5, .x6, .x8, .x23, .x24, .x25] sHash s7 :=
          SymState.regsPreserved vrPresUPost sHash _
        have hmem7 : ∀ a, s7.getMem a = sHash.getMem a := SymState.memEq_of_nil vrMemNilUPost sHash _
        have hwWords := writeHash_hout_words s6 mAns hs6_12
        have hs7_23 : s7.getReg .x23 = nodeLo0 (ansNode mAns) := by
          simp only [s7, SymState.toState_getReg, vrSymUPost.res, RegFile.get, E.eval, BinOp.eval, hx12]
          rw [hsHash_eq]; exact hwWords.1
        have hs7_24 : s7.getReg .x24 = nodeLo1 (ansNode mAns) := by
          simp only [s7, SymState.toState_getReg, vrSymUPost.res, RegFile.get, E.eval, BinOp.eval, hx12]
          rw [hsHash_eq]; exact hwWords.2.1
        have hs7_25 : s7.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (ansNode mAns)) := by
          simp only [s7, SymState.toState_getReg, vrSymUPost.res, RegFile.get, E.eval, BinOp.eval, hx12]
          rw [hsHash_eq, show ADDR_HOUT + 16#64 = (0x1210#64 : Word) from rfl, hwWords.2.2.1]; exact nodeHiBit_eq_and1 mAns
        have hregs_s6_s7 : RegsPreserved [.x5, .x6, .x8, .x23, .x24, .x25] s6 s7 :=
          (writeHash_regsPreserved [] s6 mAns).trans (hsHash_eq ▸ hregs7) (by simp) (by simp)
        have hregs_s_s7 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x14, .x15, .x16, .x19, .x23, .x24, .x25, .x30] s s7 :=
          hregs_s_s6.trans hregs_s6_s7 (by decide) (by decide)
        have hmem_s6_sHash : MemEqOutside [(0x1200, 0x1220)] s6 sHash := by
          rw [hsHash_eq]; exact writeHash_memEqOutside_hout s6 mAns hs6_12
        have hmem_s_s7 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s s7 := by
          have hm1 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s s6 :=
            memEqOutside_mono hmem6_out (by simp)
          have hm2 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s6 sHash :=
            memEqOutside_mono hmem_s6_sHash (by simp)
          exact (hm1.trans hm2).trans (fun a _ => hmem7 a)
        have hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 h := by rw [hregs6 .x8 (by decide), hs5_8]
        have hsHash_8 : sHash.getReg .x8 = BitVec.ofNat 64 h := by rw [hsHash_eq, writeHash_getReg, hs6_8]
        have hslt : BitVec.slt (BitVec.ofNat 64 h + 1#64) 6#64 = decide (h + 1 < 6) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
              show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
          exact bv_ofNat_slt_small (by unfold BGS_U at hsum; omega) (by decide)
        have hpc7 : s7.pc = if rem = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 250) else VR_PC_ver_u_loop := by
          simp only [s7, SymState.toState_pc, vrSymUPost.res, E.eval, CmpOp.eval, BinOp.eval,
            hsHash_8, hslt]
          by_cases hrem0 : rem = 0
          · have h6 : ¬ (h + 1 < 6) := by unfold BGS_U at hsum; omega
            simp only [hrem0, ↓reduceIte, h6, decide_false, Bool.false_eq_true]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 243)) 0x1c#64
          · have hlt6 : h + 1 < 6 := by unfold BGS_U at hsum; omega
            simp only [hrem0, ↓reduceIte, hlt6, decide_true, VR_PC_ver_u_loop]
            decide
        have hsig7 : ∀ i < BGS_U, SigNodeAt s7 (BGS_OTREE_SIG_BASE + i) (uAuth.getD i 0) := by
          intro i hi
          have hm := hsig i hi
          have hidx_lt : BGS_OTREE_SIG_BASE + i < TOTAL_NODES := by
            dsimp only [BGS_OTREE_SIG_BASE, BGS_U, TOTAL_NODES] at hi ⊢; omega
          have hdisj : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), 0x1000 ≤ rng.1 := by
            intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> decide
          exact InputsIntact.sigNodeAt
            (InputsIntact.of_memEqOutside (InputsIntact.refl s) hmem_s_s7 hdisj) hidx_lt hm
        have hs6_19 : s6.getReg .x19 = BitVec.ofNat 64 (idx / 2) := by
          simp only [s6, SymState.toState_getReg, vrSymUGo.res, RegFile.get, E.eval, BinOp.eval,
            hs5_19, hsh1]
          exact bv_ofNat_shr_small (by omega)
        have hs7_19 : s7.getReg .x19 = BitVec.ofNat 64 (idx / 2) := by
          rw [hregs7 .x19 (by decide), hsHash_eq, writeHash_getReg, hs6_19]
        have hs7_4 : s7.getReg .x4 = BitVec.ofNat 64 pos := by
          rw [hregs_s_s7 .x4 (by decide), hx4]
        have hs7_8 : s7.getReg .x8 = BitVec.ofNat 64 (h + 1) := by
          simp only [s7, SymState.toState_getReg, vrSymUPost.res, RegFile.get, E.eval, BinOp.eval,
            hsHash_8]
          exact bv_ofNat_add h 1
        have hs7_20 : s7.getReg .x20 = BitVec.ofNat 64 BGS_OTREE_SIG_BASE := by
          rw [hregs_s_s7 .x20 (by decide), hx20]
        have hidx2_rem : idx / 2 < 2 ^ rem :=
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← pow_succ]; exact hidx)
        have hrec := ih (h + 1) (idx / 2) (ansNode mAns) s7
          (by omega) hidx2_rem hpc7 hs7_4 hs7_8 hs7_19 hs7_20 hs7_23 hs7_24 hs7_25 hsig7
        refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 9 + 54 * rem) (by omega) ?_
        rintro t res c ⟨cPost, ⟨htpc, ht23, ht24, ht25, hrt, hmt, hst, hcy⟩, _, rfl⟩ _
        refine ⟨htpc, ht23, ht24, ht25, hregs_s_s7.trans hrt (fun _ h => h) (fun _ h => h),
          hmem_s_s7.trans hmt, ?_, ?_⟩
        · simp only [ExecCost.add]; omega
        · simp only [ExecCost.add]; omega)).conseq (m₂ := 54 * (rem + 1)) (by omega) ?_
    rintro t res c ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
      ⟨htpc, ht23, ht24, ht25, hrt, hmt, hst, hcy⟩, _, rfl⟩ _
    refine ⟨htpc, ht23, ht24, ht25, hrt, hmt, ?_, ?_⟩
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add, blocks_wireBgsMerkle, ORACLE_QUERY_RISCV_CYCLES]; omega

/-! ============================================================================
    SECTION 6: BGS Owner Climb Loop (`ver_bgs_climb`)
    ============================================================================ -/

private theorem bv_sub_nat_lt64 {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 63) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  exact bv_ofNat_sub hba (by omega)

private theorem verBgsClimb_simRun (pos layer owner sigBase : Nat) (cw : BgsDigits) (sigLayer : List Node)
    (_hpos : pos < 2 ^ 37) (hl : layer < BGS_R) (_hown : owner < BGS_T)
    (hsigBound : sigBase + (BGS_L + 1) ≤ TOTAL_NODES)
    (hcw : ∀ j : Fin 7, (cw j).val ≤ bgsCap j.val) :
    ∀ (rem h0 idx : Nat) (cur : Node) (s : MachineState),
      rem + h0 = BGS_L →
      idx < 2 ^ rem →
      s.pc = (if rem = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 199) else VR_PC_ver_bgs_climb) →
      s.getReg .x4 = BitVec.ofNat 64 pos →
      s.getReg .x8 = BitVec.ofNat 64 layer →
      s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) →
      s.getReg .x20 = BitVec.ofNat 64 sigBase →
      s.getReg .x21 = BitVec.ofNat 64 h0 →
      s.getReg .x22 = BitVec.ofNat 64 idx →
      s.getReg .x14 = nodeLo0 cur →
      s.getReg .x15 = nodeLo1 cur →
      s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit cur) →
      (∀ j < 7, SigNodeAt s (sigBase + j) (sigLayer.getD j 0)) →
      (∀ j < 7, s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j)) →
      (∀ j : Fin 7, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val) →
      SimRun verifyImage s
        (bgsVerifyOwnerClimbM pos layer owner cw sigLayer rem h0 idx cur)
        (330 * rem)
        (fun t res c =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 199) ∧
          t.getReg .x14 = nodeLo0 res ∧
          t.getReg .x15 = nodeLo1 res ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s t ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
          c.steps ≤ 330 * rem ∧
          c.cycles ≤ 2000 * rem) := by
  have hsubCurCh : CodeAt verifyImage VR_PC_ver_bgs_climb vrBlkVbcCurCh := by
    simpa [vrBlkVbcCurCh, VR_PC_ver_bgs_climb] using
      CodeAt.sub codeAt_verifyTop 116 14 (by rw [verifyTopCode_len]; decide)
  have hsubRdSib : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 132)) vrBlkVbcRdSib :=
    CodeAt.sub codeAt_verifyTop 132 4 (by rw [verifyTopCode_len]; decide)
  have hsubSibCh0 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 137)) vrBlkVbcSibCh0 :=
    CodeAt.sub codeAt_verifyTop 137 3 (by rw [verifyTopCode_len]; decide)
  have hsubSibCh1 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 141)) vrBlkVbcSibCh1 :=
    CodeAt.sub codeAt_verifyTop 141 3 (by rw [verifyTopCode_len]; decide)
  have hsubSibCh2 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 145)) vrBlkVbcSibCh2 :=
    CodeAt.sub codeAt_verifyTop 145 10 (by rw [verifyTopCode_len]; decide)
  have hlbu_ccap_130 : verifyTopCode[130]? = some 0x0002c683#32 := rfl
  have hlbu_ccap_140 : verifyTopCode[140]? = some 0x0002c303#32 := rfl
  have hlbu_dig_144  : verifyTopCode[144]? = some 0x0002c683#32 := rfl
  have hsubBr : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 156)) vrBlkVbcBranch :=
    CodeAt.sub codeAt_verifyTop 156 3 (by rw [verifyTopCode_len]; decide)
  have hsubL : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 159)) vrBlkVbcLeft :=
    CodeAt.sub codeAt_verifyTop 159 7 (by rw [verifyTopCode_len]; decide)
  have hsubR : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 166)) vrBlkVbcRight :=
    CodeAt.sub codeAt_verifyTop 166 6 (by rw [verifyTopCode_len]; decide)
  have hsubGo : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 172)) vrBlkVbcGo :=
    CodeAt.sub codeAt_verifyTop 172 19 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 192)) vrBlkVbcPost :=
    CodeAt.sub codeAt_verifyTop 192 7 (by rw [verifyTopCode_len]; decide)
  have hjal_rc131 : verifyTopCode[131]? = some 0x76c000ef#32 := rfl
  have hjal_rsn136 : verifyTopCode[136]? = some 0x7d8000ef#32 := rfl
  have hjal_rc155 : verifyTopCode[155]? = some 0x70c000ef#32 := rfl
  have hecall_node : verifyTopCode[191]? = some 0x00000073#32 := rfl
  have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
  have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
  have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
  have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
  have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
  have hl16 : layer < 16 := by unfold BGS_R at hl; omega
  intro rem
  induction rem with
  | zero =>
    intro h0 idx cur s _ _ hpc _ _ _ _ _ _ hx14 hx15 hx16 _ _ _
    simp only [↓reduceIte] at hpc
    rw [bgsVerifyOwnerClimbM]
    refine (SimRun.of_steps_val cur (Steps.refl s)).conseq (by omega) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, hx14, hx15, hx16, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp, by simp⟩
  | succ rem ih =>
    intro h0 idx cur s hsum hidx hpc hx4 hx8 hx9 hx20 hx21 hx22 hx14 hx15 hx16 hsig hccap hdig
    have hh0_lt : h0 < 6 := by unfold BGS_L at hsum; omega
    have hpow_le : 2 ^ rem ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by unfold BGS_L at hsum; omega)
    have hidx64 : idx < 64 := lt_of_lt_of_le hidx (by omega)
    have hidx_xor64 : idx ^^^ 1 < 64 := Nat.xor_lt_two_pow (n := 6) hidx64 (by decide)
    let j : Nat := 5 - h0
    have hj_lt6 : j < 6 := by omega
    have hj_lt7 : j < 7 := by omega
    let cap : Nat := bgsCap j
    have hcap_le5 : cap ≤ 5 := bgsCap_le_5 hj_lt6
    let e : Nat := (cw ⟨j, hj_lt7⟩).val
    have he_le : e ≤ cap := hcw ⟨j, hj_lt7⟩
    have hj_def : BGS_L - 1 - h0 = j := by unfold BGS_L; rfl
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hpc
    have hj_sub_sub : 5#64 - BitVec.ofNat 64 h0 = BitVec.ofNat 64 j :=
      bv_sub_nat_lt64 (by omega) (by decide)
    -- 1. vrBlkVbcCurCh (14 steps) + lbu a3, 0(t0) (1 step)
    have hstCurCh0 : Steps verifyImage s 14 14 _ :=
      symRun_reloc vrSymVbcCurCh vrIndepVbcCurCh hsubCurCh s hpc trivial
    set s1a := vrSymVbcCurCh.res.st.toState s
      (vrSymVbcCurCh.res.pc.eval s + (VR_PC_ver_bgs_climb - 0x1000#64))
    have hregs1a : RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x26] s s1a :=
      SymState.regsPreserved vrPresVbcCurCh s _
    have hmem1a : ∀ a, s1a.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilVbcCurCh s _
    have hpc1a : s1a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 130) := by
      simp only [s1a, SymState.toState_pc, vrSymVbcCurCh.res, E.eval]
      exact bv_reloc_pc0 VR_PC_ver_bgs_climb 0x38#64
    have hs1a_26 : s1a.getReg .x26 = BitVec.ofNat 64 j := by
      simp only [s1a, SymState.toState_getReg, vrSymVbcCurCh.res, RegFile.get, E.eval, BinOp.eval, hx21]
      exact hj_sub_sub
    have hs1a_10 : s1a.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer idx j 0 0 := by
      simp only [s1a, SymState.toState_getReg, vrSymVbcCurCh.res, RegFile.get, E.eval, BinOp.eval,
        hx8, hx22, hx21, hsh12, hsh16, hsh28]
      rw [hj_sub_sub]
      exact pack_bgsGuard_w0 layer idx j hl16 (by omega) (by omega)
    have hs1a_11 : s1a.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
      simp only [s1a, SymState.toState_getReg, vrSymVbcCurCh.res, RegFile.get, E.eval, hx9]
    have hs1a_12 : s1a.getReg .x12 = BitVec.ofNat 64 0 := by
      simp [s1a, vrSymVbcCurCh.res, RegFile.get, E.eval]
    have hs1a_5 : s1a.getReg .x5 = ADDR_CCAP + BitVec.ofNat 64 j := by
      simp only [s1a, SymState.toState_getReg, vrSymVbcCurCh.res, RegFile.get, E.eval, BinOp.eval, hx21]
      rw [hj_sub_sub, BitVec.add_comm]; rfl
    have hflbu1 : fetch verifyImage s1a = some (.base (.LBU .x13 .x5 0#12)) := by
      rw [top_fetch_eq 130 _ hlbu_ccap_130 s1a hpc1a, decode_lbu_x13_x5_0]
    have haddr1 : s1a.getReg .x5 + signExtend12 0#12 = ADDR_CCAP + BitVec.ofNat 64 j := by
      rw [hs1a_5]; simp [signExtend12]
    have hval1 : accessValid (s1a.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [haddr1, show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add]
      exact accessValid_of_nat _ 1
        (by rw [bv_ofNat_toNat_small (n := 0x1320 + j) (by omega)]; unfold MEMORY_BYTES; omega)
        (Nat.mod_one _)
    have hstLbu1 := Steps.of_lbu hflbu1 hval1
    set s1 := (s1a.setReg .x13 ((s1a.getByte (s1a.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s1a.pc + 4#64)
    have hstCurCh : Steps verifyImage s 15 15 s1 :=
      Steps.of_eq (hstCurCh0.trans hstLbu1) rfl rfl
    have hregs1 : RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x13, .x26] s s1 := by
      have rLbu : RegsPreserved [.x13] s1a s1 :=
        (setReg_regsPreserved (clob := [.x13]) (by decide) s1a _).trans
          (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      exact hregs1a.trans rLbu (by decide) (by decide)
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
      dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1a a]
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 131) := by
      change s1a.pc + 4#64 = _; rw [hpc1a, BitVec.add_assoc]; rfl
    have hs1_26 : s1.getReg .x26 = BitVec.ofNat 64 j := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1a_26]
    have hs1_10 : s1.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer idx j 0 0 := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1a_10]
    have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1a_11]
    have hs1_12 : s1.getReg .x12 = BitVec.ofNat 64 0 := by
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1a_12]
    have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 cap := by
      dsimp only [s1]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr1]
      have hgb : s1a.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = s.getByte (ADDR_CCAP + BitVec.ofNat 64 j) := by
        unfold MachineState.getByte; rw [hmem1a]
      rw [hgb, hccap j hj_lt7]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend8_toNat, bv_ofNat_toNat_of_lt (by omega : cap < 2 ^ 64),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 8)]
    -- 2. jal ra, run_chain (1 step) + runChain_spec (gCur)
    have hfJalRc1 : fetch verifyImage s1 = some (.base (.JAL .x1 0x76c#21)) := by
      rw [top_fetch_eq 131 _ hjal_rc131 s1 hpc1, decode_jal_rc_131]
    have hstJalRc1 := Steps.of_jal_ra hfJalRc1
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x76c#21)
    have hpc2 : s2.pc = VR_PC_run_chain := by
      change s1.pc + signExtend21 0x76c#21 = _; rw [hpc1]; decide
    have hs2_ra : s2.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 132) := by
      dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide
    have hregs_s_s2 : RegsPreserved [.x1, .x5, .x7, .x10, .x11, .x12, .x13, .x26] s s2 := by
      have r2 : RegsPreserved [.x1] s1 s2 :=
        (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      exact hregs1.trans r2 (by decide) (by decide)
    have hrc1 := runChain_spec codeAt_runChain_verify KIND_BGS_GUARD layer (bgsWord1 pos 0 owner) idx j 0 cap cur
      (by decide) hl16 (by omega) (by omega) (by omega) s2 hpc2
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_10])
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_11])
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_12])
      (by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_13])
      (by rw [hregs_s_s2 .x14 (by decide), hx14])
      (by rw [hregs_s_s2 .x15 (by decide), hx15])
      (by rw [hregs_s_s2 .x16 (by decide), hx16])
    rw [chainWireM_bgsGuard_eq] at hrc1
    have hrc1Run := SimRun.steps_then (hstCurCh.trans hstJalRc1) hrc1
    rw [bgsVerifyOwnerClimbM]
    simp only [hj_def, hj_lt7, ↓reduceDIte]
    let PC : MachineState → Node → ExecCost → Prop := fun t res c =>
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 199) ∧
      t.getReg .x14 = nodeLo0 res ∧
      t.getReg .x15 = nodeLo1 res ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
      c.steps ≤ 190 + 330 * rem ∧
      c.cycles ≤ 1100 + 2000 * rem
    refine (SimRun.bind hrc1Run (m₂ := 190 + 330 * rem) (P₂ := fun _ _ _ => PC)
      (fun s3 gCur _ ⟨cRc1, ⟨hpc3, hs3_14, hs3_15, hs3_16, hregs3, hmem3, _⟩, _, _⟩ _ => by
        have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 132) := by
          rw [hpc3, hs2_ra]; decide
        have hregs_s_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x26, .x28, .x29, .x30, .x31] s s3 :=
          hregs_s_s2.trans hregs3 (by decide) (by decide)
        have hmem_s_s3 : MemEqOutside runChainMem s s3 := by
          have hm_s2 : MemEqOutside runChainMem s s2 := fun a _ => by
            dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]
          exact hm_s2.trans hmem3
        have hs3_26 : s3.getReg .x26 = BitVec.ofNat 64 j := by
          rw [hregs3 .x26 (by decide)]
          dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_26]
        have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 sigBase := by rw [hregs_s_s3 .x20 (by decide), hx20]
        -- 3. vrBlkVbcRdSib (4 steps): save gCur to s7..s9, set a0 = sigBase + j
        have hstRdSib : Steps verifyImage s3 4 4 _ :=
          symRun_reloc vrSymVbcRdSib vrIndepVbcRdSib hsubRdSib s3 hpc3' trivial
        set s4 := vrSymVbcRdSib.res.st.toState s3
          (vrSymVbcRdSib.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 132) - 0x1000#64))
        have hregs4 : RegsPreserved [.x10, .x23, .x24, .x25] s3 s4 := SymState.regsPreserved vrPresVbcRdSib s3 _
        have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil vrMemNilVbcRdSib s3 _
        have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 136) := by
          simp only [s4, SymState.toState_pc, vrSymVbcRdSib.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 132)) 0x10#64
        have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 (sigBase + j) := by
          simp only [s4, SymState.toState_getReg, vrSymVbcRdSib.res, RegFile.get, E.eval, BinOp.eval,
            hs3_20, hs3_26]
          exact bv_ofNat_add sigBase j
        have hs4_23 : s4.getReg .x23 = nodeLo0 gCur := by
          simp [s4, vrSymVbcRdSib.res, RegFile.get, E.eval, hs3_14]
        have hs4_24 : s4.getReg .x24 = nodeLo1 gCur := by
          simp [s4, vrSymVbcRdSib.res, RegFile.get, E.eval, hs3_15]
        have hs4_25 : s4.getReg .x25 = BitVec.ofNat 64 (nodeHiBit gCur) := by
          simp [s4, vrSymVbcRdSib.res, RegFile.get, E.eval, hs3_16]
        -- 4. jal ra, read_sig_node (1 step) + readSigNode_spec_at (13 steps)
        have hfJalRsn : fetch verifyImage s4 = some (.base (.JAL .x1 0x7d8#21)) := by
          rw [top_fetch_eq 136 _ hjal_rsn136 s4 hpc4, decode_jal_rsn_136]
        have hstJalRsn := Steps.of_jal_ra hfJalRsn
        set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 0x7d8#21)
        have hpc5 : s5.pc = VR_PC_read_sig_node := by
          change s4.pc + signExtend21 0x7d8#21 = _; rw [hpc4]; decide
        have hs5_ra : s5.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 137) := by
          dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc4]; decide
        have hsig_s4 : ∀ k < 7, SigNodeAt s4 (sigBase + k) (sigLayer.getD k 0) := by
          intro k hk
          have hm := hsig k hk
          have hklt : sigBase + k < TOTAL_NODES := by unfold BGS_L at hsigBound; omega
          have hdisj : ∀ rng ∈ runChainMem, 0x1000 ≤ rng.1 := by
            intro rng hrng; simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> decide
          have hmem_s_s4 : MemEqOutside runChainMem s s4 := hmem_s_s3.trans (fun a _ => hmem4 a)
          exact InputsIntact.sigNodeAt (InputsIntact.of_memEqOutside (InputsIntact.refl s) hmem_s_s4 hdisj) hklt hm
        have hsig5 : SigNodeAt s5 (sigBase + j) (sigLayer.getD j 0) := by
          have hm := hsig_s4 j hj_lt7
          exact ⟨by dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm.1,
                 by dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm.2.1,
                 by unfold MachineState.getByte; dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm.2.2⟩
        obtain ⟨s6, hstRsn, hpc6, hs6_14, hs6_15, hs6_16, hregs6, hmem6⟩ :=
          readSigNode_spec_at codeAt_readSigNode_verify (sigBase + j)
            (by unfold BGS_L at hsigBound; omega) (sigLayer.getD j 0) s5 hpc5
            (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs4_10])
            hsig5
        have hpc6' : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 137) := by rw [hpc6, hs5_ra]; decide
        have hregs_s_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s s6 := by
          have r5 : RegsPreserved [.x1] s4 s5 :=
            (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          have r45 : RegsPreserved [.x1, .x10, .x23, .x24, .x25] s3 s5 := hregs4.trans r5 (by decide) (by decide)
          have r36 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16, .x23, .x24, .x25] s3 s6 :=
            r45.trans hregs6 (by decide) (by decide)
          exact hregs_s_s3.trans r36 (by decide) (by decide)
        have hmem_s_s6 : MemEqOutside runChainMem s s6 := by
          have hm45 : ∀ a, s5.getMem a = s3.getMem a := fun a => by
            dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem4 a]
          exact hmem_s_s3.trans (fun a _ => (hmem6 a).trans (hm45 a))
        -- 5. vrBlkVbcSibCh0 (3) + lbu t1,0(t0) (1) + vrBlkVbcSibCh1 (3) + lbu a3,0(t0) (1) + vrBlkVbcSibCh2 (10)
        have hccap6 : s6.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 cap := by
          have := hmem_s_s6.getByte (fun rng hrng => by
            simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> decide) (ADDR_CCAP + BitVec.ofNat 64 j)
            (fun rng hrng => by
              rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
                  bv_ofNat_toNat_small (n := 0x1320 + j) (by omega)]
              simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> omega)
          rw [this]; exact hccap j hj_lt7
        have hdig6 : (s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j)).toNat = e := by
          have := hmem_s_s6.getByte (fun rng hrng => by
            simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl <;> decide) (ADDR_DIGITS + BitVec.ofNat 64 j)
            (fun rng hrng => by
              rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
                  bv_ofNat_toNat_small (n := 0x1300 + j) (by omega)]
              simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> omega)
          rw [this]; exact hdig ⟨j, hj_lt7⟩
        have hs6_26 : s6.getReg .x26 = BitVec.ofNat 64 j := by
          rw [hregs6 .x26 (by decide)]
          dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hregs4 .x26 (by decide), hs3_26]
        have hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs_s_s6 .x8 (by decide), hx8]
        have hs6_9 : s6.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hregs_s_s6 .x9 (by decide), hx9]
        have hs6_22 : s6.getReg .x22 = BitVec.ofNat 64 idx := by rw [hregs_s_s6 .x22 (by decide), hx22]
        have hstSibCh0 : Steps verifyImage s6 3 3 _ :=
          symRun_reloc vrSymVbcSibCh0 vrIndepVbcSibCh0 hsubSibCh0 s6 hpc6' trivial
        set s7a := vrSymVbcSibCh0.res.st.toState s6
          (vrSymVbcSibCh0.res.pc.eval s6 + (0x1000#64 + BitVec.ofNat 64 (4 * 137) - 0x1000#64))
        have hpc7a : s7a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 140) := by
          simp only [s7a, SymState.toState_pc, vrSymVbcSibCh0.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 137)) 0xc#64
        have hs7a_5 : s7a.getReg .x5 = ADDR_CCAP + BitVec.ofNat 64 j := by
          simp only [s7a, SymState.toState_getReg, vrSymVbcSibCh0.res, RegFile.get, E.eval, BinOp.eval, hs6_26]
          rw [BitVec.add_comm]; rfl
        have hflbu2 : fetch verifyImage s7a = some (.base (.LBU .x6 .x5 0#12)) := by
          rw [top_fetch_eq 140 _ hlbu_ccap_140 s7a hpc7a, decode_lbu_x6_x5_0]
        have haddr2 : s7a.getReg .x5 + signExtend12 0#12 = ADDR_CCAP + BitVec.ofNat 64 j := by
          rw [hs7a_5]; simp [signExtend12]
        have hval2 : accessValid (s7a.getReg .x5 + signExtend12 0#12) 1 = true := by
          rw [haddr2, show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add]
          exact accessValid_of_nat _ 1
            (by rw [bv_ofNat_toNat_small (n := 0x1320 + j) (by omega)]; unfold MEMORY_BYTES; omega)
            (Nat.mod_one _)
        have hstLbu2 := Steps.of_lbu hflbu2 hval2
        set s7b := (s7a.setReg .x6 ((s7a.getByte (s7a.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s7a.pc + 4#64)
        have hpc7b : s7b.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 141) := by
          change s7a.pc + 4#64 = _; rw [hpc7a, BitVec.add_assoc]; rfl
        have hmem7a : ∀ a, s7a.getMem a = s6.getMem a := SymState.memEq_of_nil vrMemNilVbcSibCh0 s6 _
        have hmem7b : ∀ a, s7b.getMem a = s6.getMem a := fun a => by
          dsimp only [s7b]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7a]
        have hs7b_6 : s7b.getReg .x6 = BitVec.ofNat 64 cap := by
          dsimp only [s7b]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr2]
          have hgb : s7a.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = s6.getByte (ADDR_CCAP + BitVec.ofNat 64 j) := by
            unfold MachineState.getByte; rw [hmem7a]
          rw [hgb, hccap6]
          apply BitVec.eq_of_toNat_eq
          rw [bv_zeroExtend8_toNat, bv_ofNat_toNat_of_lt (by omega : cap < 2 ^ 64),
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cap < 2 ^ 8)]
        have hregs7a : RegsPreserved [.x5] s6 s7a := SymState.regsPreserved vrPresVbcSibCh0 s6 _
        have hregs7b : RegsPreserved [.x5, .x6] s6 s7b := by
          have rL2 : RegsPreserved [.x6] s7a s7b :=
            (setReg_regsPreserved (clob := [.x6]) (by decide) s7a _).trans
              (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          exact hregs7a.trans rL2 (by decide) (by decide)
        have hs7b_26 : s7b.getReg .x26 = BitVec.ofNat 64 j := by rw [hregs7b .x26 (by decide), hs6_26]
        have hstSibCh1 : Steps verifyImage s7b 3 3 _ :=
          symRun_reloc vrSymVbcSibCh1 vrIndepVbcSibCh1 hsubSibCh1 s7b hpc7b trivial
        set s7c := vrSymVbcSibCh1.res.st.toState s7b
          (vrSymVbcSibCh1.res.pc.eval s7b + (0x1000#64 + BitVec.ofNat 64 (4 * 141) - 0x1000#64))
        have hpc7c : s7c.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 144) := by
          simp only [s7c, SymState.toState_pc, vrSymVbcSibCh1.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 141)) 0xc#64
        have hs7c_5 : s7c.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 j := by
          simp only [s7c, SymState.toState_getReg, vrSymVbcSibCh1.res, RegFile.get, E.eval, BinOp.eval, hs7b_26]
          rw [BitVec.add_comm]; rfl
        have hflbu3 : fetch verifyImage s7c = some (.base (.LBU .x13 .x5 0#12)) := by
          rw [top_fetch_eq 144 _ hlbu_dig_144 s7c hpc7c, decode_lbu_x13_x5_0]
        have haddr3 : s7c.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 j := by
          rw [hs7c_5]; simp [signExtend12]
        have hval3 : accessValid (s7c.getReg .x5 + signExtend12 0#12) 1 = true := by
          rw [haddr3, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add]
          exact accessValid_of_nat _ 1
            (by rw [bv_ofNat_toNat_small (n := 0x1300 + j) (by omega)]; unfold MEMORY_BYTES; omega)
            (Nat.mod_one _)
        have hstLbu3 := Steps.of_lbu hflbu3 hval3
        set s7d := (s7c.setReg .x13 ((s7c.getByte (s7c.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s7c.pc + 4#64)
        have hpc7d : s7d.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 145) := by
          change s7c.pc + 4#64 = _; rw [hpc7c, BitVec.add_assoc]; rfl
        have hmem7c : ∀ a, s7c.getMem a = s6.getMem a := fun a =>
          (SymState.memEq_of_nil vrMemNilVbcSibCh1 s7b _ a).trans (hmem7b a)
        have hmem7d : ∀ a, s7d.getMem a = s6.getMem a := fun a => by
          dsimp only [s7d]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7c]
        have hs7d_13 : s7d.getReg .x13 = BitVec.ofNat 64 e := by
          dsimp only [s7d]
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr3]
          have hgb : s7c.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) = s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) := by
            unfold MachineState.getByte; rw [hmem7c]
          rw [hgb]
          apply BitVec.eq_of_toNat_eq
          rw [bv_zeroExtend8_toNat, hdig6, bv_ofNat_toNat_of_lt (by omega : e < 2 ^ 64)]
        have hregs7c : RegsPreserved [.x5] s7b s7c := SymState.regsPreserved vrPresVbcSibCh1 s7b _
        have hregs7d : RegsPreserved [.x5, .x6, .x13] s6 s7d := by
          have rbc : RegsPreserved [.x5, .x6] s6 s7c := hregs7b.trans hregs7c (by decide) (by decide)
          have rL3 : RegsPreserved [.x13] s7c s7d :=
            (setReg_regsPreserved (clob := [.x13]) (by decide) s7c _).trans
              (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          exact rbc.trans rL3 (by decide) (by decide)
        have hs7d_6 : s7d.getReg .x6 = BitVec.ofNat 64 cap := by
          dsimp only [s7d]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hregs7c .x6 (by decide), hs7b_6]
        have hs7d_8 : s7d.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs7d .x8 (by decide), hs6_8]
        have hs7d_9 : s7d.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hregs7d .x9 (by decide), hs6_9]
        have hs7d_22 : s7d.getReg .x22 = BitVec.ofNat 64 idx := by rw [hregs7d .x22 (by decide), hs6_22]
        have hs7d_26 : s7d.getReg .x26 = BitVec.ofNat 64 j := by rw [hregs7d .x26 (by decide), hs6_26]
        have hstSibCh2 : Steps verifyImage s7d 10 10 _ :=
          symRun_reloc vrSymVbcSibCh2 vrIndepVbcSibCh2 hsubSibCh2 s7d hpc7d trivial
        set s7 := vrSymVbcSibCh2.res.st.toState s7d
          (vrSymVbcSibCh2.res.pc.eval s7d + (0x1000#64 + BitVec.ofNat 64 (4 * 145) - 0x1000#64))
        have hstSibCh : Steps verifyImage s6 18 18 s7 :=
          Steps.of_eq ((((hstSibCh0.trans hstLbu2).trans hstSibCh1).trans hstLbu3).trans hstSibCh2) rfl rfl
        have hregs7 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13] s6 s7 :=
          hregs7d.trans (SymState.regsPreserved vrPresVbcSibCh2 s7d _) (by decide) (by decide)
        have hmem7 : ∀ a, s7.getMem a = s6.getMem a := fun a =>
          (SymState.memEq_of_nil vrMemNilVbcSibCh2 s7d _ a).trans (hmem7d a)
        have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 155) := by
          simp only [s7, SymState.toState_pc, vrSymVbcSibCh2.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 145)) 0x28#64
        have hs7_13 : s7.getReg .x13 = BitVec.ofNat 64 e := by
          rw [(SymState.regsPreserved vrPresVbcSibCh2 s7d _) .x13 (by decide), hs7d_13]
        have hs7_12 : s7.getReg .x12 = BitVec.ofNat 64 (cap - e) := by
          simp only [s7, SymState.toState_getReg, vrSymVbcSibCh2.res, RegFile.get, E.eval, BinOp.eval,
            hs7d_6, hs7d_13]
          exact bv_sub_nat_lt64 he_le (by omega)
        have hs7_10 : s7.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer (idx ^^^ 1) j 0 0 := by
          simp only [s7, SymState.toState_getReg, vrSymVbcSibCh2.res, RegFile.get, E.eval, BinOp.eval,
            hs7d_8, hs7d_22, hs7d_26, hsh12, hsh16, hsh28]
          rw [bv_ofNat_xor_64 hidx64]
          exact pack_bgsGuard_w0 layer (idx ^^^ 1) j hl16 (by omega) (by omega)
        have hs7_11 : s7.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
          simp only [s7, SymState.toState_getReg, vrSymVbcSibCh2.res, RegFile.get, E.eval, hs7d_9]
        -- 6. jal ra, run_chain (1 step) + runChain_spec (gSib)
        have hfJalRc2 : fetch verifyImage s7 = some (.base (.JAL .x1 0x70c#21)) := by
          rw [top_fetch_eq 155 _ hjal_rc155 s7 hpc7, decode_jal_rc_155]
        have hstJalRc2 := Steps.of_jal_ra hfJalRc2
        set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 0x70c#21)
        have hpc8 : s8.pc = VR_PC_run_chain := by
          change s7.pc + signExtend21 0x70c#21 = _; rw [hpc7]; decide
        have hs8_ra : s8.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 156) := by
          dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc7]; decide
        have hregs_s6_s8 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13] s6 s8 := by
          have r8 : RegsPreserved [.x1] s7 s8 :=
            (setReg_regsPreserved (by decide) s7 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          exact hregs7.trans r8 (by decide) (by decide)
        have hregs_s4_s8 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16] s4 s8 := by
          have r5 : RegsPreserved [.x1] s4 s5 :=
            (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          have r46 : RegsPreserved [.x1, .x5, .x6, .x7, .x14, .x15, .x16] s4 s6 :=
            r5.trans hregs6 (by decide) (by decide)
          exact r46.trans hregs_s6_s8 (by decide) (by decide)
        have hrc2 := runChain_spec codeAt_runChain_verify KIND_BGS_GUARD layer (bgsWord1 pos 0 owner) (idx ^^^ 1) j (cap - e) e (sigLayer.getD j 0)
          (by decide) hl16 (by omega) (by omega) (by omega) s8 hpc8
          (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs7_10])
          (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs7_11])
          (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs7_12])
          (by dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs7_13])
          (by rw [hregs_s6_s8 .x14 (by decide), hs6_14])
          (by rw [hregs_s6_s8 .x15 (by decide), hs6_15])
          (by rw [hregs_s6_s8 .x16 (by decide), hs6_16])
        rw [chainWireM_bgsGuard_eq] at hrc2
        have hPreRc2 : Steps verifyImage s3 (4 + (1 + 13) + 18 + 1) (4 + (1 + 13) + 18 + 1) s8 :=
          (((hstRdSib.trans (hstJalRsn.trans hstRsn)).trans hstSibCh).trans hstJalRc2)
        have hrc2Run := SimRun.steps_then hPreRc2 hrc2
        let PN : MachineState → Node → ExecCost → Prop := fun t res c =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 199) ∧
          t.getReg .x14 = nodeLo0 res ∧
          t.getReg .x15 = nodeLo1 res ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s t ∧
          MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
          c.steps ≤ 45 + 330 * rem ∧
          c.cycles ≤ 250 + 2000 * rem
        refine (SimRun.bind hrc2Run (m₂ := 45 + 330 * rem) (P₂ := fun _ _ _ => PN)
          (fun s9 gSib _ ⟨cRc2, ⟨hpc9, hs9_14, hs9_15, hs9_16, hregs9, hmem9, _⟩, _, _⟩ _ => by
            have hpc9' : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 156) := by rw [hpc9, hs8_ra]; decide
            have hregs_s4_s9 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] s4 s9 :=
              hregs_s4_s8.trans hregs9 (by decide) (by decide)
            have hregs_s_s9 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s s9 := by
              have r34 : RegsPreserved [.x10, .x23, .x24, .x25] s3 s4 := hregs4
              have r_s_s4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s s4 :=
                hregs_s_s3.trans r34 (by decide) (by decide)
              exact r_s_s4.trans hregs_s4_s9 (by decide) (by decide)
            have hmem_s_s9 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s s9 := by
              have hm68 : MemEqOutside runChainMem s6 s8 := fun a _ => by
                dsimp only [s8]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7 a]
              have hm_s8 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s s8 := hmem_s_s6.trans hm68
              exact hm_s8.trans hmem9
            have hs9_22 : s9.getReg .x22 = BitVec.ofNat 64 idx := by rw [hregs_s_s9 .x22 (by decide), hx22]
            have hs9_23 : s9.getReg .x23 = nodeLo0 gCur := by rw [hregs_s4_s9 .x23 (by decide), hs4_23]
            have hs9_24 : s9.getReg .x24 = nodeLo1 gCur := by rw [hregs_s4_s9 .x24 (by decide), hs4_24]
            have hs9_25 : s9.getReg .x25 = BitVec.ofNat 64 (nodeHiBit gCur) := by rw [hregs_s4_s9 .x25 (by decide), hs4_25]
            -- 7. vrBlkVbcBranch (3 steps)
            have hstBr : Steps verifyImage s9 3 3 _ :=
              symRun_reloc vrSymVbcBranch vrIndepVbcBranch hsubBr s9 hpc9' trivial
            set s10 := vrSymVbcBranch.res.st.toState s9
              (vrSymVbcBranch.res.pc.eval s9 + (0x1000#64 + BitVec.ofNat 64 (4 * 156) - 0x1000#64))
            have hregs10 : RegsPreserved [.x5, .x6] s9 s10 := SymState.regsPreserved vrPresVbcBranch s9 _
            have hmem10 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil vrMemNilVbcBranch s9 _
            have hregs_s_s10 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s s10 :=
              hregs_s_s9.trans hregs10 (by decide) (by decide)
            have hs10_6 : s10.getReg .x6 = 0x1000#64 := by simp [s10, vrSymVbcBranch.res, RegFile.get, E.eval]
            have hs10_14 : s10.getReg .x14 = nodeLo0 gSib := by rw [hregs10 .x14 (by decide), hs9_14]
            have hs10_15 : s10.getReg .x15 = nodeLo1 gSib := by rw [hregs10 .x15 (by decide), hs9_15]
            have hs10_16 : s10.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gSib) := by rw [hregs10 .x16 (by decide), hs9_16]
            have hs10_23 : s10.getReg .x23 = nodeLo0 gCur := by rw [hregs10 .x23 (by decide), hs9_23]
            have hs10_24 : s10.getReg .x24 = nodeLo1 gCur := by rw [hregs10 .x24 (by decide), hs9_24]
            have hs10_25 : s10.getReg .x25 = BitVec.ofNat 64 (nodeHiBit gCur) := by rw [hregs10 .x25 (by decide), hs9_25]
            have hand1 : (BitVec.ofNat 64 idx &&& 1#64) = BitVec.ofNat 64 (idx % 2) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega),
                  show (1#64 : Word).toNat = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
                  bv_ofNat_toNat_small (by omega)]
            -- 8. Unify vrBlkVbcLeft (7 steps) and vrBlkVbcRight (6 steps)
            let left := if idx % 2 = 0 then gCur else gSib
            let right := if idx % 2 = 0 then gSib else gCur
            have hStepMid : ∃ (kMid : Nat) (s11 : MachineState),
                kMid ≤ 7 ∧
                Steps verifyImage s10 kMid kMid s11 ∧
                s11.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 172) ∧
                RegsPreserved [.x30] s10 s11 ∧
                MemEqOutside [(0x1000, 0x1040)] s10 s11 ∧
                s11.getReg .x30 = BitVec.ofNat 64 (hiMaskOf [left, right]) ∧
                s11.getReg .x6 = 0x1000#64 ∧
                s11.getMem 0x1010#64 = nodeLo0 left ∧
                s11.getMem 0x1018#64 = nodeLo1 left ∧
                s11.getMem 0x1020#64 = nodeLo0 right ∧
                s11.getMem 0x1028#64 = nodeLo1 right := by
              by_cases hev : idx % 2 = 0
              · have hleft : left = gCur := by simp [left, hev]
                have hright : right = gSib := by simp [right, hev]
                have hpc10 : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 159) := by
                  simp only [s10, SymState.toState_pc, vrSymVbcBranch.res, E.eval, CmpOp.eval, BinOp.eval,
                    hs9_22, hand1, hev, show (BitVec.ofNat 64 0 != 0#64) = false by decide,
                    Bool.false_eq_true, ↓reduceIte]
                  exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 156)) 0xc#64
                have hoblL : vrSymVbcLeft.res.obligs s10 := by
                  simp only [Result.obligs, vrSymVbcLeft.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs10_6]
                  decide
                have hstL : Steps verifyImage s10 7 7 _ :=
                  symRun_reloc vrSymVbcLeft vrIndepVbcLeft hsubL s10 hpc10 hoblL
                set s11 := vrSymVbcLeft.res.st.toState s10
                  (vrSymVbcLeft.res.pc.eval s10 + (0x1000#64 + BitVec.ofNat 64 (4 * 159) - 0x1000#64))
                have hpc11 : s11.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 172) := by
                  simp only [s11, SymState.toState_pc, vrSymVbcLeft.res, E.eval]
                  exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 159)) 0x34#64
                have hmem11_out : MemEqOutside [(0x1000, 0x1040)] s10 s11 := by
                  apply hbufMemEq_of_write8; intro a hne
                  simp only [s11, SymState.toState_getMem, vrSymVbcLeft.res, memEval, Addr.eval, E.eval, hs10_6]
                  simp [hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1]
                refine ⟨7, s11, le_rfl, hstL, hpc11, SymState.regsPreserved vrPresVbcLeft s10 _, hmem11_out, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp only [s11, SymState.toState_getReg, vrSymVbcLeft.res, RegFile.get, E.eval, BinOp.eval,
                    hs10_25, hs10_16, hsh1, hleft, hright]
                  exact pack_hiPair gCur gSib
                · exact (SymState.regsPreserved vrPresVbcLeft s10 _) .x6 (by decide) |>.trans hs10_6
                · simp [s11, vrSymVbcLeft.res, memEval, Addr.eval, E.eval, hs10_6, hs10_23, hleft]
                · simp [s11, vrSymVbcLeft.res, memEval, Addr.eval, E.eval, hs10_6, hs10_24, hleft]
                · simp [s11, vrSymVbcLeft.res, memEval, Addr.eval, E.eval, hs10_6, hs10_14, hright]
                · simp [s11, vrSymVbcLeft.res, memEval, Addr.eval, E.eval, hs10_6, hs10_15, hright]
              · have hmod1 : idx % 2 = 1 := by omega
                have hleft : left = gSib := by simp [left, hmod1]
                have hright : right = gCur := by simp [right, hmod1]
                have hpc10 : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 166) := by
                  simp only [s10, SymState.toState_pc, vrSymVbcBranch.res, E.eval, CmpOp.eval, BinOp.eval,
                    hs9_22, hand1, hmod1, show (BitVec.ofNat 64 1 != 0#64) = true by decide, ↓reduceIte]
                  exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 156)) 0x28#64
                have hoblR : vrSymVbcRight.res.obligs s10 := by
                  simp only [Result.obligs, vrSymVbcRight.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs10_6]
                  decide
                have hstR : Steps verifyImage s10 6 6 _ :=
                  symRun_reloc vrSymVbcRight vrIndepVbcRight hsubR s10 hpc10 hoblR
                set s11 := vrSymVbcRight.res.st.toState s10
                  (vrSymVbcRight.res.pc.eval s10 + (0x1000#64 + BitVec.ofNat 64 (4 * 166) - 0x1000#64))
                have hpc11 : s11.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 172) := by
                  simp only [s11, SymState.toState_pc, vrSymVbcRight.res, E.eval]
                  exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 166)) 0x18#64
                have hmem11_out : MemEqOutside [(0x1000, 0x1040)] s10 s11 := by
                  apply hbufMemEq_of_write8; intro a hne
                  simp only [s11, SymState.toState_getMem, vrSymVbcRight.res, memEval, Addr.eval, E.eval, hs10_6]
                  simp [hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1]
                refine ⟨6, s11, by omega, hstR, hpc11, SymState.regsPreserved vrPresVbcRight s10 _, hmem11_out, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp only [s11, SymState.toState_getReg, vrSymVbcRight.res, RegFile.get, E.eval, BinOp.eval,
                    hs10_25, hs10_16, hsh1, hleft, hright]
                  exact pack_hiPair gSib gCur
                · exact (SymState.regsPreserved vrPresVbcRight s10 _) .x6 (by decide) |>.trans hs10_6
                · simp [s11, vrSymVbcRight.res, memEval, Addr.eval, E.eval, hs10_6, hs10_14, hleft]
                · simp [s11, vrSymVbcRight.res, memEval, Addr.eval, E.eval, hs10_6, hs10_15, hleft]
                · simp [s11, vrSymVbcRight.res, memEval, Addr.eval, E.eval, hs10_6, hs10_23, hright]
                · simp [s11, vrSymVbcRight.res, memEval, Addr.eval, E.eval, hs10_6, hs10_24, hright]
            obtain ⟨kMid, s11, hkMid, hstMid, hpc11, hregs11, hmem11_out, hs11_30, hs11_6, hs11_m10, hs11_m18, hs11_m20, hs11_m28⟩ := hStepMid
            have hregs_s_s11 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s s11 :=
              hregs_s_s10.trans hregs11 (by decide) (by decide)
            have hs11_8 : s11.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs_s_s11 .x8 (by decide), hx8]
            have hs11_9 : s11.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hregs_s_s11 .x9 (by decide), hx9]
            have hs11_21 : s11.getReg .x21 = BitVec.ofNat 64 h0 := by rw [hregs_s_s11 .x21 (by decide), hx21]
            have hs11_22 : s11.getReg .x22 = BitVec.ofNat 64 idx := by rw [hregs_s_s11 .x22 (by decide), hx22]
            have hs11_26 : s11.getReg .x26 = BitVec.ofNat 64 j := by
              rw [hregs11 .x26 (by decide), hregs10 .x26 (by decide), hregs9 .x26 (by decide)]
              dsimp only [s8]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                hregs7 .x26 (by decide), hs6_26]
            -- 9. vrBlkVbcGo (19 steps)
            have hoblGo : vrSymVbcGo.res.obligs s11 := by
              simp only [Result.obligs, vrSymVbcGo.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs11_6]
              decide
            have hstGo : Steps verifyImage s11 19 19 _ :=
              symRun_reloc vrSymVbcGo vrIndepVbcGo hsubGo s11 hpc11 hoblGo
            set s12 := vrSymVbcGo.res.st.toState s11
              (vrSymVbcGo.res.pc.eval s11 + (0x1000#64 + BitVec.ofNat 64 (4 * 172) - 0x1000#64))
            have hregs12 : RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x22, .x30] s11 s12 :=
              SymState.regsPreserved vrPresVbcGo s11 _
            have hregs_s_s12 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s s12 :=
              hregs_s_s11.trans hregs12 (by decide) (by decide)
            have hpc12 : s12.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 191) := by
              simp only [s12, SymState.toState_pc, vrSymVbcGo.res, E.eval]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 172)) 0x4c#64
            have hmem_s_s12 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s s12 := by
              have hm9_10 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s9 s10 := fun a _ => hmem10 a
              have hm10_11 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s10 s11 :=
                memEqOutside_mono hmem11_out (by simp)
              have hm11_12 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s11 s12 := by
                refine memEqOutside_mono (r₁ := [(0x1000, 0x1040)]) ?_ (by simp)
                apply hbufMemEq_of_write8; intro a hne
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval, hs11_6]
                simp [hne.1, hne.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2]
              exact ((hmem_s_s9.trans hm9_10).trans hm10_11).trans hm11_12
            have hs12_5 : s12.getReg .x5 = 0#64 := by simp [s12, vrSymVbcGo.res, RegFile.get, E.eval]
            have hs12_10 : s12.getReg .x10 = ADDR_HBUF := by simp [s12, vrSymVbcGo.res, RegFile.get, E.eval]; rfl
            have hs12_11 : s12.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s12, vrSymVbcGo.res, RegFile.get, E.eval]
            have hs12_12 : s12.getReg .x12 = ADDR_HOUT := by simp [s12, vrSymVbcGo.res, RegFile.get, E.eval]; rfl
            have hvalid : hashArgumentsValid s12 = true :=
              hashArgumentsValid_of s12 ADDR_HBUF ADDR_HOUT 1 hs12_10 hs12_11 hs12_12
                (by decide) (by decide) (by decide) (by decide) (by decide)
            have hquery : hashInput s12 = wireBgsNode pos 0 layer owner j (idx / 2) left right := by
              rw [hashInput_eq_mkQuery s12 ADDR_HBUF 1 (by decide) hs12_10 hs12_11 (by decide) (by decide)]
              unfold wireBgsNode wireCircuit
              apply mkQuery_congr; intro q hq
              have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
              rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval, BinOp.eval,
                  hs11_6, hs11_8, hs11_22, hs11_26, hs11_30, hsh1, hsh12, hsh16, hsh28, hsh40,
                  bv_ofNat_shr_small (by omega : idx < 0x10000000), ↓reduceIte]
                exact pack_bgsNode_w0 layer (idx / 2) j left right hl16 (by omega) (by omega)
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval,
                  hs11_6, hs11_9, Nat.reduceEqDiff, ↓reduceIte]
                rfl
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval,
                  hs11_6, Nat.reduceEqDiff, ↓reduceIte, hs11_m10]
                rfl
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval,
                  hs11_6, Nat.reduceEqDiff, ↓reduceIte, hs11_m18]
                rfl
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval,
                  hs11_6, Nat.reduceEqDiff, ↓reduceIte, hs11_m20]
                rfl
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval,
                  hs11_6, Nat.reduceEqDiff, ↓reduceIte, hs11_m28]
                rfl
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval,
                  hs11_6, Nat.reduceEqDiff, ↓reduceIte]
                rfl
              · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
                simp only [s12, SymState.toState_getMem, vrSymVbcGo.res, memEval, Addr.eval, E.eval,
                  hs11_6, Nat.reduceEqDiff, ↓reduceIte]
                rfl
            have hfEcall : fetch verifyImage s12 = some (.base .ECALL) := by
              rw [top_fetch_eq 191 _ hecall_node s12 hpc12, decode_ecall]
            have hPreEcall : Steps verifyImage s9 (3 + kMid + 19) (3 + kMid + 19) s12 :=
              (hstBr.trans hstMid).trans hstGo
            have hNodeRun := SimRun.steps_then hPreEcall (SimRun.of_hash hfEcall hs12_5 hvalid hquery)
            -- 10. Compose with vrBlkVbcPost + IH
            let PPost : MachineState → Node → ExecCost → Prop := fun t res c =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 199) ∧
              t.getReg .x14 = nodeLo0 res ∧
              t.getReg .x15 = nodeLo1 res ∧
              t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res) ∧
              RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s t ∧
              MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
              c.steps ≤ 9 + 330 * rem ∧
              c.cycles ≤ 9 + 2000 * rem
            refine (SimRun.bind hNodeRun (m₂ := 9 + 330 * rem) (P₂ := fun _ _ _ => PPost)
              (fun sHash mAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
                have hpcH : sHash.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 192) := by
                  rw [hsHash_eq, writeHash_pc, hpc12, BitVec.add_assoc]; rfl
                have hx12 : sHash.getReg .x12 = ADDR_HOUT := by rw [hsHash_eq, writeHash_getReg, hs12_12]
                have hoblPost : vrSymVbcPost.res.obligs sHash := by
                  simp [Result.obligs, vrSymVbcPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx12, ADDR_HOUT]
                  decide
                have hstPost : Steps verifyImage sHash 7 7 _ :=
                  symRun_reloc vrSymVbcPost vrIndepVbcPost hsubPost sHash hpcH hoblPost
                set s13 := vrSymVbcPost.res.st.toState sHash
                  (vrSymVbcPost.res.pc.eval sHash + (0x1000#64 + BitVec.ofNat 64 (4 * 192) - 0x1000#64))
                have hregs13 : RegsPreserved [.x5, .x6, .x14, .x15, .x16, .x21] sHash s13 :=
                  SymState.regsPreserved vrPresVbcPost sHash _
                have hmem13 : ∀ a, s13.getMem a = sHash.getMem a := SymState.memEq_of_nil vrMemNilVbcPost sHash _
                have hwWords := writeHash_hout_words s12 mAns hs12_12
                have hs13_14 : s13.getReg .x14 = nodeLo0 (ansNode mAns) := by
                  simp only [s13, SymState.toState_getReg, vrSymVbcPost.res, RegFile.get, E.eval, BinOp.eval, hx12]
                  rw [hsHash_eq]; exact hwWords.1
                have hs13_15 : s13.getReg .x15 = nodeLo1 (ansNode mAns) := by
                  simp only [s13, SymState.toState_getReg, vrSymVbcPost.res, RegFile.get, E.eval, BinOp.eval, hx12]
                  rw [hsHash_eq]; exact hwWords.2.1
                have hs13_16 : s13.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode mAns)) := by
                  simp only [s13, SymState.toState_getReg, vrSymVbcPost.res, RegFile.get, E.eval, BinOp.eval, hx12]
                  rw [hsHash_eq, show ADDR_HOUT + 16#64 = (0x1210#64 : Word) from rfl, hwWords.2.2.1]; exact nodeHiBit_eq_and1 mAns
                have hregs_s12_s13 : RegsPreserved [.x5, .x6, .x14, .x15, .x16, .x21] s12 s13 :=
                  (writeHash_regsPreserved [] s12 mAns).trans (hsHash_eq ▸ hregs13) (by simp) (by simp)
                have hregs_s_s13 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s s13 :=
                  hregs_s_s12.trans hregs_s12_s13 (by decide) (by decide)
                have hmem_s12_sHash : MemEqOutside [(0x1200, 0x1220)] s12 sHash := by
                  rw [hsHash_eq]; exact writeHash_memEqOutside_hout s12 mAns hs12_12
                have hmem_s_s13 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s s13 := by
                  have hm2 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s12 sHash :=
                    memEqOutside_mono hmem_s12_sHash (by simp)
                  exact (hmem_s_s12.trans hm2).trans (fun a _ => hmem13 a)
                have hs12_21 : s12.getReg .x21 = BitVec.ofNat 64 h0 := by rw [hregs12 .x21 (by decide), hs11_21]
                have hsHash_21 : sHash.getReg .x21 = BitVec.ofNat 64 h0 := by rw [hsHash_eq, writeHash_getReg, hs12_21]
                have hslt : BitVec.slt (BitVec.ofNat 64 h0 + 1#64) 6#64 = decide (h0 + 1 < 6) := by
                  rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
                      show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
                  exact bv_ofNat_slt_small (by omega) (by decide)
                have hpc13 : s13.pc = if rem = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 199) else VR_PC_ver_bgs_climb := by
                  simp only [s13, SymState.toState_pc, vrSymVbcPost.res, E.eval, CmpOp.eval, BinOp.eval,
                    hsHash_21, hslt]
                  by_cases hrem0 : rem = 0
                  · have h6 : ¬ (h0 + 1 < 6) := by unfold BGS_L at hsum; omega
                    simp only [hrem0, ↓reduceIte, h6]
                    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 192)) 0x1c#64
                  · have hlt6 : h0 + 1 < 6 := by unfold BGS_L at hsum; omega
                    simp only [hrem0, ↓reduceIte, hlt6, VR_PC_ver_bgs_climb]
                    decide
                have hdisj13 : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), 0x1000 ≤ rng.1 := by
                  intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl <;> decide
                have hsig13 : ∀ k < 7, SigNodeAt s13 (sigBase + k) (sigLayer.getD k 0) := by
                  intro k hk
                  have hklt : sigBase + k < TOTAL_NODES := by unfold BGS_L at hsigBound; omega
                  exact InputsIntact.sigNodeAt
                    (InputsIntact.of_memEqOutside (InputsIntact.refl s) hmem_s_s13 hdisj13) hklt (hsig k hk)
                have hccap13 : ∀ k < 7, s13.getByte (ADDR_CCAP + BitVec.ofNat 64 k) = BitVec.ofNat 8 (bgsCap k) := by
                  intro k hk
                  have heq := hmem_s_s13.getByte (fun rng hrng => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl <;> decide) (ADDR_CCAP + BitVec.ofNat 64 k)
                    (fun rng hrng => by
                      rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl <;> omega)
                  rw [heq]; exact hccap k hk
                have hdig13 : ∀ k : Fin 7, (s13.getByte (ADDR_DIGITS + BitVec.ofNat 64 k.val)).toNat = (cw k).val := by
                  intro k
                  have heq := hmem_s_s13.getByte (fun rng hrng => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                    rcases hrng with rfl | rfl <;> decide) (ADDR_DIGITS + BitVec.ofNat 64 k.val)
                    (fun rng hrng => by
                      rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
                      rcases hrng with rfl | rfl <;> omega)
                  rw [heq]; exact hdig k
                have hs12_22 : s12.getReg .x22 = BitVec.ofNat 64 (idx / 2) := by
                  simp only [s12, SymState.toState_getReg, vrSymVbcGo.res, RegFile.get, E.eval, BinOp.eval,
                    hs11_22, hsh1]
                  exact bv_ofNat_shr_small (by omega)
                have hs13_22 : s13.getReg .x22 = BitVec.ofNat 64 (idx / 2) := by
                  rw [hregs13 .x22 (by decide), hsHash_eq, writeHash_getReg, hs12_22]
                have hidx2_rem : idx / 2 < 2 ^ rem :=
                  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← pow_succ]; exact hidx)
                have hrec := ih (h0 + 1) (idx / 2) (ansNode mAns) s13 (by omega) hidx2_rem hpc13
                  (by rw [hregs_s_s13 .x4 (by decide), hx4])
                  (by rw [hregs_s_s13 .x8 (by decide), hx8])
                  (by rw [hregs_s_s13 .x9 (by decide), hx9])
                  (by rw [hregs_s_s13 .x20 (by decide), hx20])
                  (by simp only [s13, SymState.toState_getReg, vrSymVbcPost.res, RegFile.get, E.eval, BinOp.eval, hsHash_21]
                      exact bv_ofNat_add h0 1)
                  hs13_22 hs13_14 hs13_15 hs13_16 hsig13 hccap13 hdig13
                refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 9 + 330 * rem) (by omega) ?_
                rintro t res c ⟨cPost, ⟨htpc, ht14, ht15, ht16, hrt, hmt, hst, hcy⟩, _, rfl⟩ _
                refine ⟨htpc, ht14, ht15, ht16, hregs_s_s13.trans hrt (fun _ h => h) (fun _ h => h),
                  hmem_s_s13.trans hmt, ?_, ?_⟩
                · simp only [ExecCost.add]; omega
                · simp only [ExecCost.add]; omega)).conseq (m₂ := 45 + 330 * rem) (by omega) ?_
            rintro t res c ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
              ⟨htpc, ht14, ht15, ht16, hrt, hmt, hst, hcy⟩, _, rfl⟩ _
            refine ⟨htpc, ht14, ht15, ht16, hrt, hmt, ?_, ?_⟩
            · simp only [ExecCost.add]; omega
            · simp only [ExecCost.add, blocks_wireBgsNode, ORACLE_QUERY_RISCV_CYCLES]; omega)).conseq
          (m₂ := 190 + 330 * rem) (by omega) ?_
        rintro t res c ⟨s9, gSib, c1, c2, ⟨cR2, ⟨_, _, _, _, _, _, hcostR2⟩, _, rfl⟩, _,
          ⟨htpc, ht14, ht15, ht16, hrt, hmt, hst, hcy⟩, _, rfl⟩ _
        have ⟨hstR2, hcyR2⟩ := hcostR2 ▸ runChain_cost_le e
        refine ⟨htpc, ht14, ht15, ht16, hrt, hmt, ?_, ?_⟩
        · simp only [ExecCost.add]; omega
        · simp only [ExecCost.add]; omega)).conseq (m₂ := 330 * (rem + 1)) (by omega) ?_
    rintro t res c ⟨s3, gCur, c1, c2, ⟨cR1, ⟨_, _, _, _, _, _, hcostR1⟩, _, rfl⟩, _,
      ⟨htpc, ht14, ht15, ht16, hrt, hmt, hst, hcy⟩, _, rfl⟩ _
    have ⟨hstR1, hcyR1⟩ := hcostR1 ▸ runChain_cost_le cap
    refine ⟨htpc, ht14, ht15, ht16, hrt, hmt, ?_, ?_⟩
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add]; omega

/-! ============================================================================
    SECTION 7: Phase 2 — BGS Layers Loop (`ver_bgs_layer`) & Full FTS (`bgsVerifyFtsM`)
    ============================================================================ -/

private theorem sliceNodes_len (nodes : Fin TOTAL_NODES → Node) (start len : Nat) :
    (sliceNodes nodes start len).length = len := by
  simp [sliceNodes]

private theorem sliceNodes_getD (nodes : Fin TOTAL_NODES → Node) (start len j : Nat)
    (hj : j < len) (hbound : start + len ≤ TOTAL_NODES) :
    (sliceNodes nodes start len).getD j 0 = nodes ⟨start + j, by omega⟩ := by
  unfold sliceNodes
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  simp [show start + j < TOTAL_NODES by omega]

private theorem sliceNodes_getElem (nodes : Fin TOTAL_NODES → Node) (start len : Nat)
    (hbound : start + len ≤ TOTAL_NODES) (j : Nat) (hj : j < (sliceNodes nodes start len).length) :
    (sliceNodes nodes start len)[j] = nodes ⟨start + j, by rw [sliceNodes_len] at hj; omega⟩ := by
  have hj' : j < len := by rw [sliceNodes_len] at hj; exact hj
  simp [sliceNodes, show start + j < TOTAL_NODES by omega]

private theorem hMsgW0_shr27 (ans : BitVec 256) :
    hMsgW0 ans >>> 27 = BitVec.ofNat 64 (extractPos ans).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat]
  by_cases hi37 : i < 37
  · have hlt64 : 27 + i < 64 := by omega
    simp only [hMsgW0, extractPos, BitVec.getLsbD_extractLsb', hlt64, decide_true, Bool.true_and, hi]
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
    simp [hi37]
  · have hnot : ¬ (27 + i < 64) := by omega
    have hlt : (ans.extractLsb' 27 37).toNat < 2 ^ 37 := BitVec.isLt _
    simp only [hMsgW0, BitVec.getLsbD_extractLsb', hnot, decide_false, Bool.false_and, hi, extractPos]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem hMsgW1_extract6 (ans : BitVec 256) (off : Nat) (hoff : off + 6 ≤ 64) :
    ((hMsgW1 ans >>> off) &&& 63#64) = BitVec.ofNat 64 (ans.extractLsb' (64 + off) 6).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h63 : (63#64 : Word).getLsbD i = decide (i < 6) := getLsbD_mask64 6 i hi
  simp only [hMsgW1, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, h63, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and]
  by_cases hi6 : i < 6
  · rw [BitVec.getLsbD_extractLsb']
    simp only [hi6, show off + i < 64 by omega, decide_true, Bool.true_and, Bool.and_true,
      show 64 + (off + i) = 64 + off + i by omega]
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
    simp [hi6]
  · have hlt : (ans.extractLsb' (64 + off) 6).toNat < 2 ^ 6 := BitVec.isLt _
    simp only [hi6, decide_false, Bool.and_false]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem decodeHMsg_fields {ans : BitVec 256} {gd : GoodDigest} (hdec : decodeHMsg ans = some gd) :
    gd.pos = extractPos ans ∧
    gd.uIdx = extractUIdx ans ∧
    gd.leaves = extractLeaf ans ∧
    gd.ranks = extractRank ans := by
  unfold decodeHMsg at hdec
  split_ifs at hdec
  injection hdec with hg
  rw [← hg]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem getByte_ld_bu6_ccap (s : MachineState) :
    UnOp.eval (.ld .bu 6) (s.getMem 0x1320#64) = (s.getByte (ADDR_CCAP + 6#64)).zeroExtend 64 := rfl

private theorem getByte_ld_bu6_dig (s : MachineState) :
    UnOp.eval (.ld .bu 6) (s.getMem 0x1300#64) = (s.getByte (ADDR_DIGITS + 6#64)).zeroExtend 64 := rfl

private theorem mul_nat_6_ofNat (n : Nat) (hn : n < 16) :
    BitVec.ofNat 64 n * 6#64 = BitVec.ofNat 64 (6 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, bv_ofNat_toNat_small (by omega), show (6#64 : Word).toNat = 6 by rfl,
      bv_ofNat_toNat_small (n := 6 * n) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

private theorem vr_shl40_hiMask_singleton (g : Node) :
    BitVec.ofNat 64 (nodeHiBit g) <<< 40 = BitVec.ofNat 64 (hiMaskOf [g]) <<< 40 := by
  rw [hiMaskOf_singleton]

private def RanksAt (ans : BitVec 256) (s : MachineState) : Prop :=
  ∀ idx : Fin BGS_R, (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (extractRank ans idx).val

private def verBgsLayerClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
   .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

private def verBgsLayerMem : List (Nat × Nat) := [(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1308)]

private theorem verBgsLayer_preserve_aux {s t : MachineState} {ans : BitVec 256} {s₀ : MachineState}
    (hmem : MemEqOutside verBgsLayerMem s t)
    (hin : InputsIntact s₀ s) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s)
    (hranks : RanksAt ans s) :
    InputsIntact s₀ t ∧ CCapTableAt t ∧ BgsDpTableAt t ∧ RanksAt ans t := by
  have hlo : ∀ rng ∈ verBgsLayerMem, 0x1000 ≤ rng.1 := by
    intro rng hrng; simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl <;> decide
  have hal : ∀ rng ∈ verBgsLayerMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
    intro rng hrng; simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl <;> decide
  refine ⟨InputsIntact.of_memEqOutside hin hmem hlo, ?_, ?_, ?_⟩
  · intro j hj
    have := hmem.getByte hal (ADDR_CCAP + BitVec.ofNat 64 j) (fun rng hrng => by
      rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (n := 0x1320 + j) (by omega)]
      simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> omega)
    rw [this]; exact hccap j hj
  · intro m hm rem hrem
    unfold BGS_E at hrem
    have h1 := hmem.getHalfword hal (ADDR_DP + BitVec.ofNat 64 (32 * m + 2 * rem)) (fun rng hrng => by
      rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (n := 0x1400 + (32 * m + 2 * rem)) (by omega)]
      simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> omega)
    rw [h1]; exact hdp m hm rem hrem
  · intro idx
    have h1 := hmem.getHalfword hal (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val)) (fun rng hrng => by
      have hi : idx.val < 8 := idx.isLt
      rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (n := 0x1330 + 2 * idx.val) (by omega)]
      simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> omega)
    rw [h1]; exact hranks idx

private theorem verBgsLayer_pre_simRun (ans : BitVec 256) (gd : GoodDigest) (hdec : decodeHMsg ans = some gd)
    (nodes : Fin TOTAL_NODES → Node) (layer : Nat) (hl : layer < BGS_R)
    (s : MachineState)
    (hpc : s.pc = VR_PC_ver_bgs_layer)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer))
    (hx27 : s.getReg .x27 = hMsgW1 ans)
    (hnodes : ∀ k : Fin TOTAL_NODES, SigNodeAt s k.val (nodes k))
    (hccap : CCapTableAt s) (hdp : BgsDpTableAt s) (hranks : RanksAt ans s) :
    let owner := if layer = 0 then gd.uIdx.val else if hlt : layer - 1 < BGS_R then (gd.leaves ⟨layer - 1, hlt⟩).val else 0
    let leaf := (gd.leaves ⟨layer, hl⟩).val
    let cw := bgsUnrank (gd.ranks ⟨layer, hl⟩)
    let sigLayer := sliceNodes nodes (bgsLayerSigBase layer) (BGS_L + 1)
    SimRun verifyImage s
      (bgsGuardChainM gd.pos.toNat layer owner BGS_L leaf
        (bgsCap BGS_L - (cw ⟨6, by decide⟩).val) (cw ⟨6, by decide⟩).val (sigLayer.getD BGS_L 0))
      770
      (fun s6 gEnd c =>
        s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 79) ∧
        s6.getReg .x9 = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) ∧
        s6.getReg .x14 = nodeLo0 gEnd ∧
        s6.getReg .x15 = nodeLo1 gEnd ∧
        s6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gEnd) ∧
        s6.getReg .x18 = BitVec.ofNat 64 owner ∧
        s6.getReg .x19 = BitVec.ofNat 64 leaf ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x18, .x19, .x28, .x29, .x30, .x31] s s6 ∧
        MemEqOutside verBgsLayerMem s s6 ∧
        (∀ j : Fin 7, (s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val) ∧
        c.steps ≤ 770 ∧
        c.cycles ≤ 1350) := by
  intro owner leaf cw sigLayer
  have ⟨hf_pos, hf_u, hf_lf, hf_rk⟩ := decodeHMsg_fields hdec
  have hl8 : layer < 8 := hl
  have hl16 : layer < 16 := by omega
  have hpos37 : gd.pos.toNat < 2 ^ 37 := gd.pos.isLt
  have hleaf_lt : leaf < BGS_T := (gd.leaves ⟨layer, hl⟩).isLt
  have hleaf_4096 : leaf < 4096 := lt_trans hleaf_lt (by decide)
  have hown_lt : owner < BGS_T := by
    dsimp only [owner]
    split_ifs with h0 h1
    · exact lt_of_lt_of_le gd.uIdx.isLt (by decide : BGS_O ≤ BGS_T)
    · exact (gd.leaves ⟨layer - 1, h1⟩).isLt
    · omega
  have hsigBound : bgsLayerSigBase layer + (BGS_L + 1) ≤ TOTAL_NODES := by
    unfold bgsLayerSigBase BGS_R BGS_L TOTAL_NODES at *; omega
  have hsig_slice : ∀ j < 7, SigNodeAt s (bgsLayerSigBase layer + j) (sigLayer.getD j 0) := by
    intro j hj
    dsimp only [sigLayer]
    rw [sliceNodes_getD nodes _ _ j (by unfold BGS_L; omega) hsigBound]
    exact hnodes ⟨bgsLayerSigBase layer + j, by unfold BGS_L at hsigBound; omega⟩
  have hsubRank0 : CodeAt verifyImage VR_PC_ver_bgs_layer vrBlkVblRank0 := by
    simpa [vrBlkVblRank0, VR_PC_ver_bgs_layer] using
      CodeAt.sub codeAt_verifyTop 39 4 (by rw [verifyTopCode_len]; decide)
  have hsubBr : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 45)) vrBlkVblBranch :=
    CodeAt.sub codeAt_verifyTop 45 1 (by rw [verifyTopCode_len]; decide)
  have hsubOwnNorm : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 46)) vrBlkVblOwnNorm :=
    CodeAt.sub codeAt_verifyTop 46 6 (by rw [verifyTopCode_len]; decide)
  have hsubOwnTop : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 52)) vrBlkVblOwnTop :=
    CodeAt.sub codeAt_verifyTop 52 2 (by rw [verifyTopCode_len]; decide)
  have hsubRdLf : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 54)) vrBlkVblRdLf :=
    CodeAt.sub codeAt_verifyTop 54 7 (by rw [verifyTopCode_len]; decide)
  have hsubChLf : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 62)) vrBlkVblChLf :=
    CodeAt.sub codeAt_verifyTop 62 16 (by rw [verifyTopCode_len]; decide)
  have hlhu_rank : verifyTopCode[43]? = some 0x0002d503#32 := rfl
  have hjal_ur   : verifyTopCode[44]? = some 0x65c000ef#32 := rfl
  have hjal_rsn  : verifyTopCode[61]? = some 0x105000ef#32 := rfl
  have hjal_rc   : verifyTopCode[78]? = some 0x041000ef#32 := rfl
  -- 1. vrBlkVblRank0 (4 steps) + lhu a0, 0(t0) (1 step)
  have hstRank0 : Steps verifyImage s 4 4 _ :=
    symRun_reloc vrSymVblRank0 vrIndepVblRank0 hsubRank0 s hpc trivial
  set s1a := vrSymVblRank0.res.st.toState s (vrSymVblRank0.res.pc.eval s + (VR_PC_ver_bgs_layer - 0x1000#64))
  have hregs1a : RegsPreserved [.x5, .x6] s s1a := SymState.regsPreserved vrPresVblRank0 s _
  have hmem1a : ∀ a, s1a.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilVblRank0 s _
  have hpc1a : s1a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 43) := by
    simp only [s1a, SymState.toState_pc, vrSymVblRank0.res, E.eval]
    exact bv_reloc_pc0 VR_PC_ver_bgs_layer 0x10#64
  have hs1a_5 : s1a.getReg .x5 = ADDR_RANKS + BitVec.ofNat 64 (2 * layer) := by
    simp only [s1a, SymState.toState_getReg, vrSymVblRank0.res, RegFile.get, E.eval, BinOp.eval, hx8]
    rw [show (1#64 : Word).toNat % 64 = 1 by rfl, bv_ofNat_shl, show 2 ^ 1 = 2 by rfl, Nat.mul_comm]
    apply BitVec.eq_of_toNat_eq
    simp only [ADDR_RANKS, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hflhu : fetch verifyImage s1a = some (.base (.LHU .x10 .x5 0#12)) := by
    rw [top_fetch_eq 43 _ hlhu_rank s1a hpc1a, decode_lhu_x10_x5_0]
  have haddr_lhu : s1a.getReg .x5 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * layer) := by
    rw [hs1a_5]; simp [signExtend12]
  have hval_lhu : accessValid (s1a.getReg .x5 + signExtend12 0#12) 2 = true := by
    rw [haddr_lhu, show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add]
    exact accessValid_of_nat _ 2
      (by rw [bv_ofNat_toNat_small (n := 0x1330 + 2 * layer) (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_small (n := 0x1330 + 2 * layer) (by omega)]; omega)
  have hstLhu := Steps.of_lhu hflhu hval_lhu
  set s1 := (s1a.setReg .x10 ((s1a.getHalfword (s1a.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s1a.pc + 4#64)
  have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 44) := by
    change s1a.pc + 4#64 = _; rw [hpc1a, BitVec.add_assoc]; rfl
  have hregs1 : RegsPreserved [.x5, .x6, .x10] s s1 := by
    have rLhu : RegsPreserved [.x10] s1a s1 :=
      (setReg_regsPreserved (clob := [.x10]) (by decide) s1a _).trans
        (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    exact hregs1a.trans rLhu (by decide) (by decide)
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1a a]
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (gd.ranks ⟨layer, hl⟩).val := by
    dsimp only [s1]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr_lhu]
    have hhw : s1a.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * layer)) =
        s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * layer)) := by
      unfold MachineState.getHalfword; rw [hmem1a]
    rw [hhw]; have hrk := hranks ⟨layer, hl⟩; rw [← hf_rk] at hrk
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * layer)))).toNat =
      (BitVec.ofNat 64 (gd.ranks ⟨layer, hl⟩).val).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrk]
  -- 2. jal ra, bgs_unrank (1 step) + bgsUnrank_spec (≤ 500)
  have hfJalUr : fetch verifyImage s1 = some (.base (.JAL .x1 0x65c#21)) := by
    rw [top_fetch_eq 44 _ hjal_ur s1 hpc1, decode_jal_bgs_ur]
  have hstJalUr := Steps.of_jal_ra hfJalUr
  set s2a := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x65c#21)
  have hpc2a : s2a.pc = VR_PC_bgs_unrank := by change s1.pc + signExtend21 0x65c#21 = _; rw [hpc1]; decide
  have hs2a_ra : s2a.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 45) := by
    dsimp only [s2a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide
  have hregs12a : RegsPreserved [.x1, .x5, .x6, .x10] s s2a := by
    have r2a : RegsPreserved [.x1] s1 s2a :=
      (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    exact hregs1.trans r2a (by decide) (by decide)
  have hmem2a : ∀ a, s2a.getMem a = s.getMem a := fun a => by
    dsimp only [s2a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]
  have hdp2a : BgsDpTableAt s2a := fun m hm rem hrem => by
    have hdp0 := hdp m hm rem hrem
    unfold MachineState.getHalfword at hdp0 ⊢
    rw [hmem2a]; exact hdp0
  obtain ⟨kUr, cUr, s2, hkUr, hcUr, hstUr, hpc2, hdig2, hregsUr, hmemUr⟩ :=
    bgsUnrank_spec codeAt_bgsUnrank_verify (gd.ranks ⟨layer, hl⟩) s2a hpc2a
      (by dsimp only [s2a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_10])
      hdp2a
  have hpc2' : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 45) := by rw [hpc2, hs2a_ra]; decide
  have hregs_s_s2 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s s2 := by
    have hur' : RegsPreserved bgsUnrankClob s2a s2 := hregsUr
    exact hregs12a.trans hur' (by decide) (by decide)
  have hmem_s_s2 : MemEqOutside bgsUnrankMem s s2 := fun a ha => (hmemUr a ha).trans (hmem2a a)
  have hs2_8  : s2.getReg .x8  = BitVec.ofNat 64 layer := by rw [hregs_s_s2 .x8  (by decide), hx8]
  have hs2_27 : s2.getReg .x27 = hMsgW1 ans := by rw [hregs_s_s2 .x27 (by decide), hx27]
  -- 3. vrBlkVblBranch + unify vrBlkVblOwnNorm (6) and vrBlkVblOwnTop (2)
  have hstBr : Steps verifyImage s2 1 1 _ := symRun_reloc vrSymVblBranch vrIndepVblBranch hsubBr s2 hpc2' trivial
  set s2b := vrSymVblBranch.res.st.toState s2 (vrSymVblBranch.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 45) - 0x1000#64))
  have hregs2b : RegsPreserved ([] : List Reg) s2 s2b := SymState.regsPreserved vrPresVblBranch s2 _
  have hmem2b : ∀ a, s2b.getMem a = s2.getMem a := SymState.memEq_of_nil vrMemNilVblBranch s2 _
  have hs2b_27 : s2b.getReg .x27 = hMsgW1 ans := by rw [hregs2b .x27 (by decide), hs2_27]
  have hStepOwn : ∃ (kOwn cOwn : Nat) (s3a : MachineState),
      kOwn ≤ 6 ∧ cOwn ≤ 9 ∧
      Steps verifyImage s2b kOwn cOwn s3a ∧
      s3a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 54) ∧
      RegsPreserved [.x5, .x6, .x18] s2b s3a ∧
      (∀ a, s3a.getMem a = s2b.getMem a) ∧
      s3a.getReg .x18 = BitVec.ofNat 64 owner := by
    by_cases hl0 : layer = 0
    · have hown0 : owner = gd.uIdx.val := by simp [owner, hl0]
      have hpc2b : s2b.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 52) := by
        simp only [s2b, SymState.toState_pc, vrSymVblBranch.res, E.eval, CmpOp.eval, hs2_8, hl0]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 45)) 0x1c#64
      have hstTop : Steps verifyImage s2b 2 2 _ :=
        symRun_reloc vrSymVblOwnTop vrIndepVblOwnTop hsubOwnTop s2b hpc2b trivial
      set s3a := vrSymVblOwnTop.res.st.toState s2b (vrSymVblOwnTop.res.pc.eval s2b + (0x1000#64 + BitVec.ofNat 64 (4 * 52) - 0x1000#64))
      refine ⟨2, 2, s3a, by omega, by omega, hstTop, ?_,
        (SymState.regsPreserved vrPresVblOwnTop s2b _).trans (RegsPreserved.refl ([] : List Reg) _) (by decide) (by simp),
        SymState.memEq_of_nil vrMemNilVblOwnTop s2b _, ?_⟩
      · simp only [s3a, SymState.toState_pc, vrSymVblOwnTop.res, E.eval]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 52)) 8#64
      · simp only [s3a, SymState.toState_getReg, vrSymVblOwnTop.res, RegFile.get, E.eval, BinOp.eval, hs2b_27]
        rw [show (48#64 : Word).toNat % 64 = 48 by rfl, hMsgW1_extract6 ans 48 (by omega), hown0, hf_u]
        rfl
    · have hl1 : layer - 1 < BGS_R := by omega
      have hown1 : owner = (gd.leaves ⟨layer - 1, hl1⟩).val := by simp [owner, hl0, hl1]
      have hs2_8_ne : (BitVec.ofNat 64 layer == 0#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have h1 := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_small (by omega)] at h1
        exact hl0 h1
      have hpc2b : s2b.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 46) := by
        simp only [s2b, SymState.toState_pc, vrSymVblBranch.res, E.eval, CmpOp.eval, hs2_8, hs2_8_ne]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 45)) 4#64
      have hstNorm : Steps verifyImage s2b 6 9 _ :=
        Steps.of_eq (symRun_reloc vrSymVblOwnNorm vrIndepVblOwnNorm hsubOwnNorm s2b hpc2b trivial) (by decide) (by decide)
      set s3a := vrSymVblOwnNorm.res.st.toState s2b (vrSymVblOwnNorm.res.pc.eval s2b + (0x1000#64 + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
      have hs2b_8 : s2b.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs2b .x8 (by decide), hs2_8]
      refine ⟨6, 9, s3a, by omega, by omega, hstNorm, ?_, SymState.regsPreserved vrPresVblOwnNorm s2b _,
        SymState.memEq_of_nil vrMemNilVblOwnNorm s2b _, ?_⟩
      · simp only [s3a, SymState.toState_pc, vrSymVblOwnNorm.res, E.eval]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 46)) 0x20#64
      · simp only [s3a, SymState.toState_getReg, vrSymVblOwnNorm.res, RegFile.get, E.eval, BinOp.eval,
          hs2b_8, hs2b_27]
        have hsub1 : BitVec.ofNat 64 layer + 18446744073709551615#64 = BitVec.ofNat 64 (layer - 1) := by
          rw [show (18446744073709551615#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg]
          exact bv_sub_nat_lt64 (by omega) (by omega)
        rw [hsub1, mul_nat_6_ofNat (layer - 1) (by omega),
            bv_ofNat_toNat_small (by omega : 6 * (layer - 1) < 0x10000000),
            Nat.mod_eq_of_lt (by omega : 6 * (layer - 1) < 64),
            hMsgW1_extract6 ans (6 * (layer - 1)) (by omega), hown1, hf_lf]
        rfl
  obtain ⟨kOwn, cOwn, s3a, hkOwn, hcOwn, hstOwn, hpc3a, hregs3a, hmem3a, hs3a_18⟩ := hStepOwn
  -- 4. vrBlkVblRdLf (7 steps, 10 cycles) + jal rsn (1 step) + readSigNode (13 steps)
  have hregs_s_s2b : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s s2b :=
    hregs_s_s2.trans hregs2b (by decide) (by decide)
  have hregs_s_s3a : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x18, .x28, .x29, .x30, .x31] s s3a :=
    hregs_s_s2b.trans hregs3a (by decide) (by decide)
  have hs3a_4  : s3a.getReg .x4  = BitVec.ofNat 64 gd.pos.toNat := by rw [hregs_s_s3a .x4  (by decide), hx4]
  have hs3a_8  : s3a.getReg .x8  = BitVec.ofNat 64 layer := by rw [hregs_s_s3a .x8  (by decide), hx8]
  have hs3a_20 : s3a.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer) := by rw [hregs_s_s3a .x20 (by decide), hx20]
  have hs3a_27 : s3a.getReg .x27 = hMsgW1 ans := by rw [hregs_s_s3a .x27 (by decide), hx27]
  have hstRdLf : Steps verifyImage s3a 7 10 _ :=
    Steps.of_eq (symRun_reloc vrSymVblRdLf vrIndepVblRdLf hsubRdLf s3a hpc3a trivial) (by decide) (by decide)
  set s3 := vrSymVblRdLf.res.st.toState s3a (vrSymVblRdLf.res.pc.eval s3a + (0x1000#64 + BitVec.ofNat 64 (4 * 54) - 0x1000#64))
  have hregs3 : RegsPreserved [.x5, .x6, .x9, .x10, .x19] s3a s3 := SymState.regsPreserved vrPresVblRdLf s3a _
  have hmem3 : ∀ a, s3.getMem a = s3a.getMem a := SymState.memEq_of_nil vrMemNilVblRdLf s3a _
  have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 61) := by
    simp only [s3, SymState.toState_pc, vrSymVblRdLf.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 54)) 0x1c#64
  have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) := by
    simp only [s3, SymState.toState_getReg, vrSymVblRdLf.res, RegFile.get, E.eval, BinOp.eval, hs3a_4, hs3a_18]
    rw [show (48#64 : Word).toNat % 64 = 48 by rfl]
    exact pack_bgsWord1 gd.pos.toNat owner hpos37 hown_lt
  have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 leaf := by
    simp only [s3, SymState.toState_getReg, vrSymVblRdLf.res, RegFile.get, E.eval, BinOp.eval, hs3a_8, hs3a_27]
    dsimp only [leaf]
    rw [mul_nat_6_ofNat layer (by omega), bv_ofNat_toNat_small (by omega : 6 * layer < 0x10000000),
        Nat.mod_eq_of_lt (by omega : 6 * layer < 64), hMsgW1_extract6 ans (6 * layer) (by omega), hf_lf]
    rfl
  have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 (bgsLayerSigBase layer + BGS_L) := by
    simp only [s3, SymState.toState_getReg, vrSymVblRdLf.res, RegFile.get, E.eval, BinOp.eval, hs3a_20]
    rw [show (6#64 : Word) = BitVec.ofNat 64 BGS_L by rfl]
    exact bv_ofNat_add _ _
  have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 owner := by rw [hregs3 .x18 (by decide), hs3a_18]
  have hregs_s_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x18, .x19, .x28, .x29, .x30, .x31] s s3 :=
    hregs_s_s3a.trans hregs3 (by decide) (by decide)
  have hmem_s_s3 : MemEqOutside bgsUnrankMem s s3 := fun a ha => by
    rw [hmem3 a, hmem3a a, hmem2b a]; exact hmem_s_s2 a ha
  -- jal read_sig_node
  have hfJalRsn : fetch verifyImage s3 = some (.base (.JAL .x1 0x904#21)) := by
    rw [top_fetch_eq 61 _ hjal_rsn s3 hpc3, decode_jal_rsn_61]
  have hstJalRsn := Steps.of_jal_ra hfJalRsn
  set s4a := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x904#21)
  have hpc4a : s4a.pc = VR_PC_read_sig_node := by change s3.pc + signExtend21 0x904#21 = _; rw [hpc3]; decide
  have hs4a_ra : s4a.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 62) := by
    dsimp only [s4a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc3]; decide
  have hsig4a : SigNodeAt s4a (bgsLayerSigBase layer + BGS_L) (sigLayer.getD BGS_L 0) := by
    have hm := hsig_slice BGS_L (by unfold BGS_L; decide)
    have hdisj : ∀ rng ∈ bgsUnrankMem, 0x1000 ≤ rng.1 := by
      intro rng hrng; simp only [bgsUnrankMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      subst hrng; decide
    have hm3 : SigNodeAt s3 (bgsLayerSigBase layer + BGS_L) (sigLayer.getD BGS_L 0) := by
      have hklt : bgsLayerSigBase layer + BGS_L < TOTAL_NODES := by unfold BGS_L at *; omega
      exact InputsIntact.sigNodeAt (InputsIntact.of_memEqOutside (InputsIntact.refl s) hmem_s_s3 hdisj) hklt hm
    exact ⟨by dsimp only [s4a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm3.1,
           by dsimp only [s4a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm3.2.1,
           by unfold MachineState.getByte; dsimp only [s4a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hm3.2.2⟩
  obtain ⟨s4, hstRsn, hpc4, hs4_14, hs4_15, hs4_16, hregs4, hmem4⟩ :=
    readSigNode_spec_at codeAt_readSigNode_verify (bgsLayerSigBase layer + BGS_L)
      (by unfold BGS_L at *; omega) (sigLayer.getD BGS_L 0) s4a hpc4a
      (by dsimp only [s4a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_10])
      hsig4a
  have hpc4' : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 62) := by rw [hpc4, hs4a_ra]; decide
  have r34aa : RegsPreserved [.x1] s3 (s3.setReg .x1 (s3.pc + 4#64)) := setReg_regsPreserved (by decide) s3 _
  have r34a : RegsPreserved [.x1] s3 s4a :=
    r34aa.trans (setPC_regsPreserved ([] : List Reg) _ _) (fun _ h => h) (by simp)
  have r34 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16] s3 s4 :=
    r34a.trans hregs4 (by decide) (by decide)
  have hregs_s_s4 : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x18, .x19, .x28, .x29, .x30, .x31] s s4 :=
    hregs_s_s3.trans r34 (by decide) (by decide)
  have hmem_s_s4 : MemEqOutside bgsUnrankMem s s4 := fun a ha => by
    rw [hmem4 a]; dsimp only [s4a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmem_s_s3 a ha
  -- 5. vrBlkVblChLf (16 steps) + jal run_chain + runChain_spec (gEnd)
  have hs4_8  : s4.getReg .x8  = BitVec.ofNat 64 layer := by rw [hregs_s_s4 .x8  (by decide), hx8]
  have hs4_9  : s4.getReg .x9  = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) := by rw [r34 .x9  (by decide), hs3_9]
  have hs4_19 : s4.getReg .x19 = BitVec.ofNat 64 leaf := by rw [r34 .x19 (by decide), hs3_19]
  have hoblChLf : vrSymVblChLf.res.obligs s4 := by
    simp only [Result.obligs, vrSymVblChLf.res, Oblig.all]
  have hstChLf : Steps verifyImage s4 16 16 _ := symRun_reloc vrSymVblChLf vrIndepVblChLf hsubChLf s4 hpc4' hoblChLf
  set s5a := vrSymVblChLf.res.st.toState s4 (vrSymVblChLf.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 62) - 0x1000#64))
  have hregs5a : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13] s4 s5a := SymState.regsPreserved vrPresVblChLf s4 _
  have hmem5a : ∀ a, s5a.getMem a = s4.getMem a := SymState.memEq_of_nil vrMemNilVblChLf s4 _
  have hpc5a : s5a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 78) := by
    simp only [s5a, SymState.toState_pc, vrSymVblChLf.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 62)) 0x40#64
  have hcap6_eq : bgsCap BGS_L = 5 := rfl
  have he6_le : (cw ⟨6, by decide⟩).val ≤ 5 := by
    have := bgsUnrank_cap (gd.ranks ⟨layer, hl⟩) ⟨6, by decide⟩
    rw [show bgsCap 6 = 5 by decide] at this
    exact this
  have hccap6_s4 : s4.getByte (ADDR_CCAP + 6#64) = BitVec.ofNat 8 5 := by
    have heq := hmem_s_s4 (alignToDword (ADDR_CCAP + 6#64)) (fun rng hrng => by
      simp only [bgsUnrankMem, List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
      rw [show alignToDword (ADDR_CCAP + 6#64) = 0x1320#64 by decide]; decide)
    have hgb : s4.getByte (ADDR_CCAP + 6#64) = s.getByte (ADDR_CCAP + 6#64) := by
      unfold MachineState.getByte; rw [heq]
    rw [hgb]; exact hccap 6 (by decide)
  have hmem_s2_s4 : ∀ a, s4.getMem a = s2.getMem a := fun a => by
    rw [hmem4 a]; dsimp only [s4a]
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3 a, hmem3a a, hmem2b a]
  have hdig6_s4 : (s4.getByte (ADDR_DIGITS + 6#64)).toNat = (cw ⟨6, by decide⟩).val := by
    have hgb : s4.getByte (ADDR_DIGITS + 6#64) =
        s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 (⟨6, by decide⟩ : Fin 7).val) := by
      unfold MachineState.getByte
      rw [show (ADDR_DIGITS + 6#64 : Word) = ADDR_DIGITS + BitVec.ofNat 64 (⟨6, by decide⟩ : Fin 7).val by decide,
          hmem_s2_s4]
    rw [hgb]; exact hdig2 ⟨6, by decide⟩
  have hs5a_13 : s5a.getReg .x13 = BitVec.ofNat 64 (cw ⟨6, by decide⟩).val := by
    simp only [s5a, SymState.toState_getReg, vrSymVblChLf.res, RegFile.get, E.eval,
      getByte_ld_bu6_dig]
    apply BitVec.eq_of_toNat_eq
    rw [bv_zeroExtend8_toNat, hdig6_s4, bv_ofNat_toNat_small (by omega)]
  have hs5a_12 : s5a.getReg .x12 = BitVec.ofNat 64 (bgsCap BGS_L - (cw ⟨6, by decide⟩).val) := by
    simp only [s5a, SymState.toState_getReg, vrSymVblChLf.res, RegFile.get, E.eval, BinOp.eval,
      getByte_ld_bu6_ccap, getByte_ld_bu6_dig, hccap6_s4, hcap6_eq]
    have ht1 : (BitVec.ofNat 8 5).zeroExtend 64 = BitVec.ofNat 64 5 := by decide
    have ha3 : (s4.getByte (ADDR_DIGITS + 6#64)).zeroExtend 64 = BitVec.ofNat 64 (cw ⟨6, by decide⟩).val := by
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend8_toNat, hdig6_s4, bv_ofNat_toNat_small (by omega)]
    rw [ht1, ha3]
    exact bv_sub_nat_lt64 he6_le (by decide)
  have hs5a_10 : s5a.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer leaf BGS_L 0 0 := by
    simp only [s5a, SymState.toState_getReg, vrSymVblChLf.res, RegFile.get, E.eval, BinOp.eval,
      hs4_8, hs4_19]
    rw [show (12#64 : Word).toNat % 64 = 12 by rfl, show (16#64 : Word).toNat % 64 = 16 by rfl,
        show (1610612736#64 : Word) = BitVec.ofNat 64 BGS_L <<< 28 by decide]
    exact pack_bgsGuard_w0 layer leaf BGS_L hl16 hleaf_4096 (by decide)
  have hs5a_11 : s5a.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) := by
    simp only [s5a, SymState.toState_getReg, vrSymVblChLf.res, RegFile.get, E.eval, hs4_9]
  -- jal run_chain
  have hfJalRc : fetch verifyImage s5a = some (.base (.JAL .x1 0x840#21)) := by
    rw [top_fetch_eq 78 _ hjal_rc s5a hpc5a, decode_jal_rc_78]
  have hstJalRc := Steps.of_jal_ra hfJalRc
  set s5 := (s5a.setReg .x1 (s5a.pc + 4#64)).setPC (s5a.pc + signExtend21 0x840#21)
  have hpc5 : s5.pc = VR_PC_run_chain := by change s5a.pc + signExtend21 0x840#21 = _; rw [hpc5a]; decide
  have hs5_ra : s5.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 79) := by
    dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc5a]; decide
  have hregs45 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13] s4 s5 := by
    have r5a5 : RegsPreserved [.x1] s5a s5 :=
      (setReg_regsPreserved (by decide) s5a _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    exact hregs5a.trans r5a5 (by decide) (by decide)
  have hrc := runChain_spec codeAt_runChain_verify KIND_BGS_GUARD layer (bgsWord1 gd.pos.toNat 0 owner)
    leaf BGS_L (bgsCap BGS_L - (cw ⟨6, by decide⟩).val) (cw ⟨6, by decide⟩).val (sigLayer.getD BGS_L 0)
    (by decide) hl16 hleaf_4096 (by decide) (by rw [hcap6_eq]; omega) s5 hpc5
    (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5a_10])
    (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5a_11])
    (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5a_12])
    (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs5a_13])
    (by rw [hregs45 .x14 (by decide), hs4_14])
    (by rw [hregs45 .x15 (by decide), hs4_15])
    (by rw [hregs45 .x16 (by decide), hs4_16])
  rw [chainWireM_bgsGuard_eq] at hrc
  have hPreRc : Steps verifyImage s
      (4 + 1 + 1 + kUr + 1 + kOwn + 7 + 1 + 13 + 16 + 1)
      (4 + 1 + 1 + cUr + 1 + cOwn + 10 + 1 + 13 + 16 + 1) s5 :=
    (((((((((hstRank0.trans hstLhu).trans hstJalUr).trans hstUr).trans hstBr).trans hstOwn).trans hstRdLf).trans
      (hstJalRsn.trans hstRsn)).trans hstChLf).trans hstJalRc)
  have hrcRun := SimRun.steps_then hPreRc hrc
  refine hrcRun.conseq (by have := he6_le; omega) ?_
  rintro s6 gEnd c ⟨cRc, ⟨hpc6, hs6_14, hs6_15, hs6_16, hregs6, hmem6, hcRc⟩, _, rfl⟩ _
  have hpc6' : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 79) := by rw [hpc6, hs5_ra]; decide
  have hregs_s4_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] s4 s6 :=
    hregs45.trans hregs6 (by decide) (by decide)
  have hregs_s_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x18, .x19, .x28, .x29, .x30, .x31] s s6 :=
    hregs_s_s4.trans hregs_s4_s6 (by decide) (by decide)
  have hmem_s4_s5 : MemEqOutside runChainMem s4 s5 := fun a _ => by
    dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem5a a]
  have hmem_s_s6 : MemEqOutside verBgsLayerMem s s6 :=
    (memEqOutside_mono hmem_s_s4 (by simp [verBgsLayerMem, bgsUnrankMem])).trans
      (memEqOutside_mono (hmem_s4_s5.trans hmem6) (by simp [verBgsLayerMem, runChainMem]))
  have hmem_s2_s5 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s2 s5 := fun a _ => by
    dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem5a a, hmem_s2_s4 a]
  have hmem_s2_s6 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s2 s6 :=
    hmem_s2_s5.trans (memEqOutside_mono hmem6 (by simp [runChainMem]))
  have hdig6 : ∀ j : Fin 7, (s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val := by
    intro j
    have hhal : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
      intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> decide
    have heq := hmem_s2_s6.getByte hhal (ADDR_DIGITS + BitVec.ofNat 64 j.val) (fun rng hrng => by
      have hj7 : j.val < 7 := j.isLt
      rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
          bv_ofNat_toNat_small (n := 0x1300 + j.val) (by omega)]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> omega)
    rw [heq]; exact hdig2 j
  have ⟨hstRc, hcyRc⟩ := hcRc ▸ runChain_cost_le (cw ⟨6, by decide⟩).val
  exact ⟨hpc6',
    by rw [hregs_s4_s6 .x9 (by decide), hs4_9],
    hs6_14, hs6_15, hs6_16,
    by rw [hregs_s4_s6 .x18 (by decide), r34 .x18 (by decide), hs3_18],
    by rw [hregs_s4_s6 .x19 (by decide), hs4_19],
    hregs_s_s6, hmem_s_s6, hdig6,
    by simp only [ExecCost.add]; have := he6_le; omega,
    by simp only [ExecCost.add]; have := he6_le; omega⟩

private theorem verBgsLayer_leaf_simRun (pos layer owner leaf : Nat) (gEnd : Node)
    (childRoot : Option Node) (s6 : MachineState)
    (hl16 : layer < 16) (hleaf_4096 : leaf < 4096)
    (hpc6' : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 79))
    (hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 layer)
    (hs6_9 : s6.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs6_14 : s6.getReg .x14 = nodeLo0 gEnd)
    (hs6_15 : s6.getReg .x15 = nodeLo1 gEnd)
    (hs6_16 : s6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gEnd))
    (hs6_19 : s6.getReg .x19 = BitVec.ofNat 64 leaf)
    (hchild : match childRoot with
      | none => layer = BGS_R - 1
      | some cr => layer < BGS_R - 1 ∧
          s6.getReg .x23 = nodeLo0 cr ∧ s6.getReg .x24 = nodeLo1 cr ∧ s6.getReg .x25 = BitVec.ofNat 64 (nodeHiBit cr)) :
    SimRun verifyImage s6 (qQuery (wireBgsLeaf pos 0 layer owner leaf gEnd childRoot)) 27
      (fun sHash leafAns c =>
        sHash.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 108) ∧
        sHash.getMem 0x1200#64 = nodeLo0 (ansNode leafAns) ∧
        sHash.getMem 0x1208#64 = nodeLo1 (ansNode leafAns) ∧
        sHash.getMem 0x1210#64 = leafAns.extractLsb' 128 64 ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s6 sHash ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s6 sHash ∧
        c.steps ≤ 27 ∧
        c.cycles ≤ 26 + ORACLE_QUERY_RISCV_CYCLES * (wireBgsLeaf pos 0 layer owner leaf gEnd childRoot).blocks) := by
  have hsubLfPre : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 79)) vrBlkVblLfPre :=
    CodeAt.sub codeAt_verifyTop 79 15 (by rw [verifyTopCode_len]; decide)
  have hsubLfChild : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 94)) vrBlkVblLfChild :=
    CodeAt.sub codeAt_verifyTop 94 5 (by rw [verifyTopCode_len]; decide)
  have hsubLfBot : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 99)) vrBlkVblLfBot :=
    CodeAt.sub codeAt_verifyTop 99 2 (by rw [verifyTopCode_len]; decide)
  have hsubLfGo : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 101)) vrBlkVblLfGo :=
    CodeAt.sub codeAt_verifyTop 101 6 (by rw [verifyTopCode_len]; decide)
  have hecall_lf : verifyTopCode[107]? = some 0x00000073#32 := rfl
  have hoblLfPre : vrSymVblLfPre.res.obligs s6 := by
    simp only [Result.obligs, vrSymVblLfPre.res, Oblig.all]
  have hstLfPre : Steps verifyImage s6 15 15 _ := symRun_reloc vrSymVblLfPre vrIndepVblLfPre hsubLfPre s6 hpc6' hoblLfPre
  set s7a := vrSymVblLfPre.res.st.toState s6 (vrSymVblLfPre.res.pc.eval s6 + (0x1000#64 + BitVec.ofNat 64 (4 * 79) - 0x1000#64))
  have hregs7a : RegsPreserved [.x5, .x6, .x7] s6 s7a := SymState.regsPreserved vrPresVblLfPre s6 _
  have hmem7a_out : MemEqOutside [(0x1000, 0x1040)] s6 s7a := by
    apply hbufMemEq_of_write8; intro a hne
    simp only [s7a, SymState.toState_getMem, vrSymVblLfPre.res, memEval, Addr.eval, E.eval]
    simp [hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2]
  have hs7a_6 : s7a.getReg .x6 = 0x1000#64 := by simp [s7a, vrSymVblLfPre.res, RegFile.get, E.eval]
  have hs7a_5 : s7a.getReg .x5 =
      ((1024#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 leaf <<< 16)) |||
        (BitVec.ofNat 64 (nodeHiBit gEnd) <<< 40) := by
    simp only [s7a, SymState.toState_getReg, vrSymVblLfPre.res, RegFile.get, E.eval, BinOp.eval,
      hs6_8, hs6_19, hs6_16, show (12#64 : Word).toNat % 64 = 12 by rfl,
      show (16#64 : Word).toNat % 64 = 16 by rfl, show (40#64 : Word).toNat % 64 = 40 by rfl]
  have hs7a_m8  : s7a.getMem 0x1008#64 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
    simp [s7a, vrSymVblLfPre.res, memEval, Addr.eval, E.eval, hs6_9]
  have hs7a_m10 : s7a.getMem 0x1010#64 = nodeLo0 gEnd := by
    simp [s7a, vrSymVblLfPre.res, memEval, Addr.eval, E.eval, hs6_14]
  have hs7a_m18 : s7a.getMem 0x1018#64 = nodeLo1 gEnd := by
    simp [s7a, vrSymVblLfPre.res, memEval, Addr.eval, E.eval, hs6_15]
  have hs7a_m30 : s7a.getMem 0x1030#64 = 0#64 := by
    simp [s7a, vrSymVblLfPre.res, memEval, Addr.eval, E.eval]
  have hs7a_m38 : s7a.getMem 0x1038#64 = 0#64 := by
    simp [s7a, vrSymVblLfPre.res, memEval, Addr.eval, E.eval]
  have hStepLfMid : ∃ (kLf : Nat) (s7b : MachineState),
      kLf ≤ 5 ∧
      Steps verifyImage s7a kLf kLf s7b ∧
      s7b.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 101) ∧
      RegsPreserved [.x5, .x7] s7a s7b ∧
      MemEqOutside [(0x1000, 0x1040)] s7a s7b ∧
      s7b.getReg .x5 = packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer leaf 0 0
        (match childRoot with | none => hiMaskOf [gEnd] | some cr => hiMaskOf [gEnd, cr]) ∧
      s7b.getReg .x6 = 0x1000#64 ∧
      s7b.getMem 0x1008#64 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
      s7b.getMem 0x1010#64 = nodeLo0 gEnd ∧
      s7b.getMem 0x1018#64 = nodeLo1 gEnd ∧
      s7b.getMem 0x1020#64 = (match childRoot with | none => 0#64 | some cr => nodeLo0 cr) ∧
      s7b.getMem 0x1028#64 = (match childRoot with | none => 0#64 | some cr => nodeLo1 cr) ∧
      s7b.getMem 0x1030#64 = 0#64 ∧
      s7b.getMem 0x1038#64 = 0#64 := by
    cases childRoot with
    | none =>
      have hl7 : layer = 7 := by dsimp only at hchild; unfold BGS_R at hchild; exact hchild
      have hpc7a : s7a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 99) := by
        simp only [s7a, SymState.toState_pc, vrSymVblLfPre.res, E.eval, CmpOp.eval, hs6_8, hl7,
          show ((7#64 : Word) == 7#64) = true by decide, ↓reduceIte]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 79)) 0x50#64
      have hoblBot : vrSymVblLfBot.res.obligs s7a := by
        simp only [Result.obligs, vrSymVblLfBot.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs7a_6]
        decide
      have hstBot : Steps verifyImage s7a 2 2 _ := symRun_reloc vrSymVblLfBot vrIndepVblLfBot hsubLfBot s7a hpc7a hoblBot
      set s7b := vrSymVblLfBot.res.st.toState s7a (vrSymVblLfBot.res.pc.eval s7a + (0x1000#64 + BitVec.ofNat 64 (4 * 99) - 0x1000#64))
      have hmem7b : MemEqOutside [(0x1000, 0x1040)] s7a s7b := by
        apply hbufMemEq_of_write8; intro a hne
        simp only [s7b, SymState.toState_getMem, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6]
        simp [hne.2.2.2.2.1, hne.2.2.2.2.2.1]
      refine ⟨2, s7b, by omega, hstBot, ?_,
        (fun r _ => SymState.regsPreserved vrPresVblLfBot s7a _ r (by simp)),
        hmem7b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [s7b, SymState.toState_pc, vrSymVblLfBot.res, E.eval]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 99)) 8#64
      · rw [(SymState.regsPreserved vrPresVblLfBot s7a _) .x5 (by decide), hs7a_5]
        exact pack_bgsLeaf_w0_none layer leaf gEnd hl16 hleaf_4096
      · exact (SymState.regsPreserved vrPresVblLfBot s7a _) .x6 (by decide) |>.trans hs7a_6
      · rw [show s7b.getMem 0x1008#64 = s7a.getMem 0x1008#64 by simp [s7b, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m8]
      · rw [show s7b.getMem 0x1010#64 = s7a.getMem 0x1010#64 by simp [s7b, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m10]
      · rw [show s7b.getMem 0x1018#64 = s7a.getMem 0x1018#64 by simp [s7b, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m18]
      · simp [s7b, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6]
      · simp [s7b, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6]
      · rw [show s7b.getMem 0x1030#64 = s7a.getMem 0x1030#64 by simp [s7b, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m30]
      · rw [show s7b.getMem 0x1038#64 = s7a.getMem 0x1038#64 by simp [s7b, vrSymVblLfBot.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m38]
    | some cr =>
      obtain ⟨hlt7, hcr23, hcr24, hcr25⟩ := hchild
      have hne7 : layer ≠ 7 := by unfold BGS_R at hlt7; omega
      have hbe7 : (BitVec.ofNat 64 layer == 7#64) = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        have h1 := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_small (by omega)] at h1
        exact hne7 h1
      have hpc7a : s7a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 94) := by
        simp only [s7a, SymState.toState_pc, vrSymVblLfPre.res, E.eval, CmpOp.eval, hs6_8, hbe7,
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 79)) 0x3c#64
      have hoblChild : vrSymVblLfChild.res.obligs s7a := by
        simp only [Result.obligs, vrSymVblLfChild.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs7a_6]
        decide
      have hstChild : Steps verifyImage s7a 5 5 _ :=
        symRun_reloc vrSymVblLfChild vrIndepVblLfChild hsubLfChild s7a hpc7a hoblChild
      set s7b := vrSymVblLfChild.res.st.toState s7a (vrSymVblLfChild.res.pc.eval s7a + (0x1000#64 + BitVec.ofNat 64 (4 * 94) - 0x1000#64))
      have hmem7b : MemEqOutside [(0x1000, 0x1040)] s7a s7b := by
        apply hbufMemEq_of_write8; intro a hne
        simp only [s7b, SymState.toState_getMem, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6]
        simp [hne.2.2.2.2.1, hne.2.2.2.2.2.1]
      have hregs7b : RegsPreserved [.x5, .x7] s7a s7b := SymState.regsPreserved vrPresVblLfChild s7a _
      refine ⟨5, s7b, le_rfl, hstChild, ?_, hregs7b, hmem7b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [s7b, SymState.toState_pc, vrSymVblLfChild.res, E.eval]
        exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 94)) 0x1c#64
      · simp only [s7b, SymState.toState_getReg, vrSymVblLfChild.res, RegFile.get, E.eval, BinOp.eval,
          hs7a_5, hregs7a .x25 (by decide), hcr25, show (41#64 : Word).toNat % 64 = 41 by rfl]
        exact pack_bgsLeaf_w0_some layer leaf gEnd cr hl16 hleaf_4096
      · exact hregs7b .x6 (by decide) |>.trans hs7a_6
      · rw [show s7b.getMem 0x1008#64 = s7a.getMem 0x1008#64 by simp [s7b, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m8]
      · rw [show s7b.getMem 0x1010#64 = s7a.getMem 0x1010#64 by simp [s7b, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m10]
      · rw [show s7b.getMem 0x1018#64 = s7a.getMem 0x1018#64 by simp [s7b, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m18]
      · simp [s7b, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6, hregs7a .x23 (by decide), hcr23]
      · simp [s7b, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6, hregs7a .x24 (by decide), hcr24]
      · rw [show s7b.getMem 0x1030#64 = s7a.getMem 0x1030#64 by simp [s7b, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m30]
      · rw [show s7b.getMem 0x1038#64 = s7a.getMem 0x1038#64 by simp [s7b, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6], hs7a_m38]
  obtain ⟨kLf, s7b, hkLf, hstLfMid, hpc7b, hregs7b, hmem7b, hs7b_5, hs7b_6, hs7b_m8, hs7b_m10,
    hs7b_m18, hs7b_m20, hs7b_m28, hs7b_m30, hs7b_m38⟩ := hStepLfMid
  have hoblGo : vrSymVblLfGo.res.obligs s7b := by
    simp only [Result.obligs, vrSymVblLfGo.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs7b_6]
    decide
  have hstGo : Steps verifyImage s7b 6 6 _ := symRun_reloc vrSymVblLfGo vrIndepVblLfGo hsubLfGo s7b hpc7b hoblGo
  set s8 := vrSymVblLfGo.res.st.toState s7b (vrSymVblLfGo.res.pc.eval s7b + (0x1000#64 + BitVec.ofNat 64 (4 * 101) - 0x1000#64))
  have hregs78 : RegsPreserved [.x5, .x10, .x11, .x12] s7b s8 := SymState.regsPreserved vrPresVblLfGo s7b _
  have hregs_s6_s7b : RegsPreserved [.x5, .x6, .x7] s6 s7b :=
    hregs7a.trans hregs7b (by decide) (by decide)
  have hregs_s6_s8 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s6 s8 :=
    hregs_s6_s7b.trans hregs78 (by decide) (by decide)
  have hmem_s6_s8 : MemEqOutside [(0x1000, 0x1040)] s6 s8 := by
    have hm8 : MemEqOutside [(0x1000, 0x1040)] s7b s8 := by
      apply hbufMemEq_of_write8; intro a hne
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval, hs7b_6]
      simp [hne.1]
    exact (hmem7a_out.trans hmem7b).trans hm8
  have hpc8 : s8.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 107) := by
    simp only [s8, SymState.toState_pc, vrSymVblLfGo.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 101)) 0x18#64
  have hs8_5  : s8.getReg .x5  = 0#64 := by simp [s8, vrSymVblLfGo.res, RegFile.get, E.eval]
  have hs8_10 : s8.getReg .x10 = ADDR_HBUF := by simp [s8, vrSymVblLfGo.res, RegFile.get, E.eval]; rfl
  have hs8_11 : s8.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s8, vrSymVblLfGo.res, RegFile.get, E.eval]
  have hs8_12 : s8.getReg .x12 = ADDR_HOUT := by simp [s8, vrSymVblLfGo.res, RegFile.get, E.eval]; rfl
  have hvalid : hashArgumentsValid s8 = true :=
    hashArgumentsValid_of s8 ADDR_HBUF ADDR_HOUT 1 hs8_10 hs8_11 hs8_12
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s8 = wireBgsLeaf pos 0 layer owner leaf gEnd childRoot := by
    rw [hashInput_eq_mkQuery s8 ADDR_HBUF 1 (by decide) hs8_10 hs8_11 (by decide) (by decide)]
    unfold wireBgsLeaf wireCircuit
    apply mkQuery_congr; intro q hq
    have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_5, ↓reduceIte]
      cases childRoot <;> rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_m8]
      rw [if_neg (by decide)]; rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_m10]
      rw [if_neg (by decide)]; cases childRoot <;> rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_m18]
      rw [if_neg (by decide)]; cases childRoot <;> rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_m20]
      rw [if_neg (by decide)]; cases childRoot <;> rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_m28]
      rw [if_neg (by decide)]; cases childRoot <;> rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_m30]
      rw [if_neg (by decide)]; cases childRoot <;> rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
      simp only [s8, SymState.toState_getMem, vrSymVblLfGo.res, memEval, Addr.eval, E.eval,
        hs7b_6, hs7b_m38]
      rw [if_neg (by decide)]; cases childRoot <;> rfl
  have hfEcall : fetch verifyImage s8 = some (.base .ECALL) := by
    rw [top_fetch_eq 107 _ hecall_lf s8 hpc8, decode_ecall]
  have hPreLf : Steps verifyImage s6 (15 + kLf + 6) (15 + kLf + 6) s8 :=
    (hstLfPre.trans hstLfMid).trans hstGo
  refine (SimRun.steps_then hPreLf (SimRun.of_hash hfEcall hs8_5 hvalid hquery)).conseq (by omega) ?_
  rintro sHash leafAns c ⟨c', ⟨rfl, rfl⟩, _, rfl⟩ _
  have hwWords := writeHash_hout_words s8 leafAns hs8_12
  refine ⟨by rw [writeHash_pc, hpc8, BitVec.add_assoc]; rfl,
    hwWords.1, hwWords.2.1, hwWords.2.2.1,
    hregs_s6_s8.trans (writeHash_regsPreserved ([] : List Reg) s8 leafAns) (fun _ h => h) (by simp),
    (memEqOutside_mono hmem_s6_s8 (by simp)).trans
      (memEqOutside_mono (writeHash_memEqOutside_hout s8 leafAns hs8_12) (by simp)),
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; omega⟩

private theorem verBgsLayer_climbPost_simRun (pos layer owner leaf : Nat)
    (cw : BgsDigits) (sigLayer : List Node) (leafAns : BitVec 256) (s9 : MachineState)
    (hpos37 : pos < 2 ^ 37) (hl : layer < BGS_R) (hown_lt : owner < BGS_T)
    (hleaf_lt : leaf < BGS_T) (hsigBound : bgsLayerSigBase layer + (BGS_L + 1) ≤ TOTAL_NODES)
    (hcw_cap : ∀ j : Fin 7, (cw j).val ≤ bgsCap j.val)
    (hpc9 : s9.pc = VR_PC_ver_bgs_climb)
    (hx4 : s9.getReg .x4 = BitVec.ofNat 64 pos)
    (hx8 : s9.getReg .x8 = BitVec.ofNat 64 layer)
    (hx9 : s9.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hx18 : s9.getReg .x18 = BitVec.ofNat 64 owner)
    (_hx19 : s9.getReg .x19 = BitVec.ofNat 64 leaf)
    (hx20 : s9.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer))
    (hx21 : s9.getReg .x21 = 0#64)
    (hx22 : s9.getReg .x22 = BitVec.ofNat 64 leaf)
    (hx14 : s9.getReg .x14 = nodeLo0 (ansNode leafAns))
    (hx15 : s9.getReg .x15 = nodeLo1 (ansNode leafAns))
    (hx16 : s9.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode leafAns)))
    (hsig9 : ∀ j < 7, SigNodeAt s9 (bgsLayerSigBase layer + j) (sigLayer.getD j 0))
    (hccap9 : ∀ j < 7, s9.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j))
    (hdig9 : ∀ j : Fin 7, (s9.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val) :
    SimRun verifyImage s9 (bgsVerifyOwnerClimbM pos layer owner cw sigLayer BGS_L 0 leaf (ansNode leafAns)) 1990
      (fun t res c =>
        t.pc = (if layer = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 205) else VR_PC_ver_bgs_layer) ∧
        t.getReg .x8 = (if layer = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (layer - 1)) ∧
        t.getReg .x18 = BitVec.ofNat 64 owner ∧
        t.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer + (BGS_L + 1)) ∧
        t.getReg .x23 = nodeLo0 res ∧
        t.getReg .x24 = nodeLo1 res ∧
        t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s9 t ∧
        MemEqOutside verBgsLayerMem s9 t ∧
        c.steps ≤ 1990 ∧
        c.cycles ≤ 12010) := by
  have hsubVblPost : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 199)) vrBlkVblPost :=
    CodeAt.sub codeAt_verifyTop 199 6 (by rw [verifyTopCode_len]; decide)
  have hclimb := verBgsClimb_simRun pos layer owner (bgsLayerSigBase layer) cw sigLayer
    hpos37 hl hown_lt hsigBound hcw_cap BGS_L 0 leaf (ansNode leafAns) s9 rfl
    (by unfold BGS_L; simpa [BGS_T] using hleaf_lt)
    (by simp [hpc9, show BGS_L ≠ 0 by decide])
    hx4 hx8 hx9 hx20 hx21 hx22 hx14 hx15 hx16 hsig9 hccap9 hdig9
  rw [← bind_pure (bgsVerifyOwnerClimbM pos layer owner cw sigLayer BGS_L 0 leaf (ansNode leafAns))]
  refine (SimRun.bind hclimb (m₂ := 6)
    (P₂ := fun _ _ _ t res c =>
      t.pc = (if layer = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 205) else VR_PC_ver_bgs_layer) ∧
      t.getReg .x8 = (if layer = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (layer - 1)) ∧
      t.getReg .x18 = BitVec.ofNat 64 owner ∧
      t.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer + (BGS_L + 1)) ∧
      t.getReg .x23 = nodeLo0 res ∧
      t.getReg .x24 = nodeLo1 res ∧
      t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s9 t ∧
      MemEqOutside verBgsLayerMem s9 t ∧
      c.steps ≤ 6 ∧
      c.cycles ≤ 6)
    (fun s10 root _ ⟨hpc10, hs10_14, hs10_15, hs10_16, hregs10, hmem10, _, _⟩ _ => by
      have hstPost : Steps verifyImage s10 6 6 _ :=
        symRun_reloc vrSymVblPost vrIndepVblPost hsubVblPost s10 hpc10 trivial
      set s11 := vrSymVblPost.res.st.toState s10 (vrSymVblPost.res.pc.eval s10 + (0x1000#64 + BitVec.ofNat 64 (4 * 199) - 0x1000#64))
      have hregs11 : RegsPreserved [.x8, .x20, .x23, .x24, .x25] s10 s11 :=
        SymState.regsPreserved vrPresVblPost s10 _
      have hmem11 : ∀ a, s11.getMem a = s10.getMem a := SymState.memEq_of_nil vrMemNilVblPost s10 _
      have hregs_s9_s11 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31] s9 s11 :=
        hregs10.trans hregs11 (by decide) (by decide)
      have hmem_s9_s11 : MemEqOutside verBgsLayerMem s9 s11 :=
        (memEqOutside_mono hmem10 (by simp [verBgsLayerMem])).trans (fun a _ => hmem11 a)
      have hs10_8 : s10.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs10 .x8 (by decide), hx8]
      have hs10_20 : s10.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer) := by rw [hregs10 .x20 (by decide), hx20]
      have hpc11 : s11.pc = if layer = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 205) else VR_PC_ver_bgs_layer := by
        simp only [s11, SymState.toState_pc, vrSymVblPost.res, E.eval, CmpOp.eval, BinOp.eval, hs10_8]
        by_cases hl0 : layer = 0
        · simp only [hl0, ↓reduceIte]
          simp only [show BitVec.ofNat 64 0 + 18446744073709551615#64 = 0xffffffffffffffff#64 by decide,
            show (!BitVec.slt 0xffffffffffffffff#64 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 199)) 0x18#64
        · simp only [hl0, ↓reduceIte]
          have hsub : BitVec.ofNat 64 layer + 18446744073709551615#64 = BitVec.ofNat 64 (layer - 1) := by
            rw [show (18446744073709551615#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg]
            exact bv_sub_nat_lt64 (by omega) (by unfold BGS_R at hl; omega)
          have hslt : (!BitVec.slt (BitVec.ofNat 64 (layer - 1)) 0#64) = true := by
            rw [show (0#64 : Word) = BitVec.ofNat 64 0 by rfl, bv_ofNat_sge_small (by unfold BGS_R at hl; omega) (by decide)]
            simp
          simp only [hsub, hslt, ↓reduceIte, VR_PC_ver_bgs_layer]
          decide
      have hs11_8 : s11.getReg .x8 = if layer = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (layer - 1) := by
        simp only [s11, SymState.toState_getReg, vrSymVblPost.res, RegFile.get, E.eval, BinOp.eval, hs10_8]
        by_cases hl0 : layer = 0
        · simp only [hl0, ↓reduceIte]; decide
        · simp only [hl0, ↓reduceIte]
          rw [show (18446744073709551615#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg]
          exact bv_sub_nat_lt64 (by omega) (by unfold BGS_R at hl; omega)
      have hs11_18 : s11.getReg .x18 = BitVec.ofNat 64 owner := by
        rw [hregs_s9_s11 .x18 (by decide), hx18]
      have hs11_20 : s11.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer + (BGS_L + 1)) := by
        simp only [s11, SymState.toState_getReg, vrSymVblPost.res, RegFile.get, E.eval, BinOp.eval, hs10_20]
        rw [show (7#64 : Word) = BitVec.ofNat 64 (BGS_L + 1) by rfl]
        exact bv_ofNat_add _ _
      have hs11_23 : s11.getReg .x23 = nodeLo0 root := by simp [s11, vrSymVblPost.res, RegFile.get, E.eval, hs10_14]
      have hs11_24 : s11.getReg .x24 = nodeLo1 root := by simp [s11, vrSymVblPost.res, RegFile.get, E.eval, hs10_15]
      have hs11_25 : s11.getReg .x25 = BitVec.ofNat 64 (nodeHiBit root) := by simp [s11, vrSymVblPost.res, RegFile.get, E.eval, hs10_16]
      refine (SimRun.of_steps_val root hstPost).conseq (by omega) ?_
      rintro t res c ⟨rfl, rfl, rfl⟩ _
      exact ⟨hpc11, hs11_8, hs11_18, hs11_20, hs11_23, hs11_24, hs11_25,
        hregs_s9_s11, hmem_s9_s11, by decide, by decide⟩)).conseq (m₂ := 1990) (by unfold BGS_L; omega) ?_
  rintro t res c ⟨s10, root, c1, c2, ⟨_, _, _, _, _, _, hstCl, hcyCl⟩, _,
    ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25', hrt, hmt, hst, hcy⟩, _, rfl⟩ _
  exact ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25', hrt, hmt,
    by simp only [ExecCost.add]; unfold BGS_L at hstCl; omega,
    by simp only [ExecCost.add]; unfold BGS_L at hcyCl; omega⟩

private theorem verBgsLayer_simRun (ans : BitVec 256) (gd : GoodDigest) (hdec : decodeHMsg ans = some gd)
    (nodes : Fin TOTAL_NODES → Node) (layer : Nat) (hl : layer < BGS_R)
    (childRoot : Option Node) (s : MachineState)
    (hpc : s.pc = VR_PC_ver_bgs_layer)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer))
    (hx27 : s.getReg .x27 = hMsgW1 ans)
    (hchild : match childRoot with
      | none => layer = BGS_R - 1
      | some cr => layer < BGS_R - 1 ∧
          s.getReg .x23 = nodeLo0 cr ∧ s.getReg .x24 = nodeLo1 cr ∧ s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit cr))
    (hnodes : ∀ k : Fin TOTAL_NODES, SigNodeAt s k.val (nodes k))
    (hccap : CCapTableAt s) (hdp : BgsDpTableAt s) (hranks : RanksAt ans s) :
    let owner := if layer = 0 then gd.uIdx.val else if hlt : layer - 1 < BGS_R then (gd.leaves ⟨layer - 1, hlt⟩).val else 0
    let leaf := (gd.leaves ⟨layer, hl⟩).val
    let cw := bgsUnrank (gd.ranks ⟨layer, hl⟩)
    let sigLayer := sliceNodes nodes (bgsLayerSigBase layer) (BGS_L + 1)
    SimRun verifyImage s (bgsVerifyLayerM gd.pos.toNat layer owner leaf cw childRoot sigLayer) 2800
      (fun t res c =>
        t.pc = (if layer = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 205) else VR_PC_ver_bgs_layer) ∧
        t.getReg .x8 = (if layer = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (layer - 1)) ∧
        t.getReg .x18 = BitVec.ofNat 64 owner ∧
        t.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer + (BGS_L + 1)) ∧
        t.getReg .x23 = nodeLo0 res ∧
        t.getReg .x24 = nodeLo1 res ∧
        t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved verBgsLayerClob s t ∧
        MemEqOutside verBgsLayerMem s t ∧
        c.steps ≤ 2800 ∧
        c.cycles ≤ 13600) := by
  intro owner leaf cw sigLayer
  have hl16 : layer < 16 := by unfold BGS_R at hl; omega
  have hpos37 : gd.pos.toNat < 2 ^ 37 := gd.pos.isLt
  have hleaf_lt : leaf < BGS_T := (gd.leaves ⟨layer, hl⟩).isLt
  have hleaf_4096 : leaf < 4096 := lt_trans hleaf_lt (by decide)
  have hown_lt : owner < BGS_T := by
    have ⟨_, hf_u, hf_lf, _⟩ := decodeHMsg_fields hdec
    dsimp only [owner]
    split_ifs with h0 h1
    · exact lt_of_lt_of_le gd.uIdx.isLt (by decide : BGS_O ≤ BGS_T)
    · exact (gd.leaves ⟨layer - 1, h1⟩).isLt
    · omega
  have hsigBound : bgsLayerSigBase layer + (BGS_L + 1) ≤ TOTAL_NODES := by
    unfold bgsLayerSigBase BGS_R BGS_L TOTAL_NODES at *; omega
  have hsig_slice : ∀ j < 7, SigNodeAt s (bgsLayerSigBase layer + j) (sigLayer.getD j 0) := by
    intro j hj
    dsimp only [sigLayer]
    rw [sliceNodes_getD nodes _ _ j (by unfold BGS_L; omega) hsigBound]
    exact hnodes ⟨bgsLayerSigBase layer + j, by unfold BGS_L at hsigBound; omega⟩
  have hsubLfPost : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 108)) vrBlkVblLfPost :=
    CodeAt.sub codeAt_verifyTop 108 8 (by rw [verifyTopCode_len]; decide)
  have hsubVblPost : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 199)) vrBlkVblPost :=
    CodeAt.sub codeAt_verifyTop 199 6 (by rw [verifyTopCode_len]; decide)
  have hrcRun := verBgsLayer_pre_simRun ans gd hdec nodes layer hl s hpc hx4 hx8 hx20 hx27 hnodes hccap hdp hranks
  rw [bgsVerifyLayerM]
  let PL : MachineState → Node → ExecCost → Prop := fun t res c =>
    t.pc = (if layer = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 205) else VR_PC_ver_bgs_layer) ∧
    t.getReg .x8 = (if layer = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (layer - 1)) ∧
    t.getReg .x18 = BitVec.ofNat 64 owner ∧
    t.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer + (BGS_L + 1)) ∧
    t.getReg .x23 = nodeLo0 res ∧
    t.getReg .x24 = nodeLo1 res ∧
    t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
    RegsPreserved verBgsLayerClob s t ∧
    MemEqOutside verBgsLayerMem s t ∧
    c.steps ≤ 2030 ∧
    c.cycles ≤ 12250
  refine (SimRun.bind hrcRun (m₂ := 2030) (P₂ := fun _ _ _ => PL)
    (fun s6 gEnd _ ⟨hpc6', hs6_9, hs6_14, hs6_15, hs6_16, hs6_18, hs6_19, hregs_s_s6, hmem_s_s6, hdig6, _, _⟩ _ => by
      have hs6_4  : s6.getReg .x4  = BitVec.ofNat 64 gd.pos.toNat := by rw [hregs_s_s6 .x4  (by decide), hx4]
      have hs6_8  : s6.getReg .x8  = BitVec.ofNat 64 layer := by rw [hregs_s_s6 .x8  (by decide), hx8]
      have hs6_9'  : s6.getReg .x9  = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) := hs6_9
      have hs6_18' : s6.getReg .x18 = BitVec.ofNat 64 owner := hs6_18
      have hs6_19' : s6.getReg .x19 = BitVec.ofNat 64 leaf := by dsimp only [leaf]; exact hs6_19
      have hs6_20 : s6.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer) := by rw [hregs_s_s6 .x20 (by decide), hx20]
      have hLeafRun : SimRun verifyImage s6
          (qQuery (wireBgsLeaf gd.pos.toNat 0 layer owner leaf gEnd childRoot)) 27
          (fun sHash leafAns c =>
            sHash.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 108) ∧
            sHash.getMem 0x1200#64 = nodeLo0 (ansNode leafAns) ∧
            sHash.getMem 0x1208#64 = nodeLo1 (ansNode leafAns) ∧
            sHash.getMem 0x1210#64 = leafAns.extractLsb' 128 64 ∧
            RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12] s6 sHash ∧
            MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s6 sHash ∧
            c.steps ≤ 27 ∧
            c.cycles ≤ 26 + ORACLE_QUERY_RISCV_CYCLES * (wireBgsLeaf gd.pos.toNat 0 layer owner leaf gEnd childRoot).blocks) := by
        cases childRoot with
        | none =>
          exact verBgsLayer_leaf_simRun gd.pos.toNat layer owner leaf gEnd none s6 hl16 hleaf_4096
            hpc6' hs6_8 hs6_9' hs6_14 hs6_15 hs6_16 hs6_19' hchild
        | some cr =>
          exact verBgsLayer_leaf_simRun gd.pos.toNat layer owner leaf gEnd (some cr) s6 hl16 hleaf_4096
            hpc6' hs6_8 hs6_9' hs6_14 hs6_15 hs6_16 hs6_19'
            ⟨hchild.1, by rw [hregs_s_s6 .x23 (by decide), hchild.2.1],
              by rw [hregs_s_s6 .x24 (by decide), hchild.2.2.1],
              by rw [hregs_s_s6 .x25 (by decide), hchild.2.2.2]⟩
      -- 7. vrBlkVblLfPost (8 steps) + verBgsClimb_simRun + vrBlkVblPost (6 steps)
      refine (SimRun.bind hLeafRun (m₂ := 2000)
        (P₂ := fun _ _ _ t res c =>
          t.pc = (if layer = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 205) else VR_PC_ver_bgs_layer) ∧
          t.getReg .x8 = (if layer = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (layer - 1)) ∧
          t.getReg .x18 = BitVec.ofNat 64 owner ∧
          t.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer + (BGS_L + 1)) ∧
          t.getReg .x23 = nodeLo0 res ∧
          t.getReg .x24 = nodeLo1 res ∧
          t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved verBgsLayerClob s t ∧
          MemEqOutside verBgsLayerMem s t ∧
          c.steps ≤ 2000 ∧
          c.cycles ≤ 12020)
        (fun sHash leafAns _ ⟨hpcH, hm0, hm8, hm10, hregs_s6_sHash, hmem_s6_sHash, _, _⟩ _ => by
          have hstLfPost : Steps verifyImage sHash 8 8 _ :=
            symRun_reloc vrSymVblLfPost vrIndepVblLfPost hsubLfPost sHash hpcH trivial
          set s9 := vrSymVblLfPost.res.st.toState sHash (vrSymVblLfPost.res.pc.eval sHash + (0x1000#64 + BitVec.ofNat 64 (4 * 108) - 0x1000#64))
          have hregs9 : RegsPreserved [.x6, .x14, .x15, .x16, .x21, .x22] sHash s9 :=
            SymState.regsPreserved vrPresVblLfPost sHash _
          have hmem9 : ∀ a, s9.getMem a = sHash.getMem a := SymState.memEq_of_nil vrMemNilVblLfPost sHash _
          have hs9_14 : s9.getReg .x14 = nodeLo0 (ansNode leafAns) := by
            simp only [s9, SymState.toState_getReg, vrSymVblLfPost.res, RegFile.get, E.eval, hm0]
          have hs9_15 : s9.getReg .x15 = nodeLo1 (ansNode leafAns) := by
            simp only [s9, SymState.toState_getReg, vrSymVblLfPost.res, RegFile.get, E.eval, hm8]
          have hs9_16 : s9.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (ansNode leafAns)) := by
            simp only [s9, SymState.toState_getReg, vrSymVblLfPost.res, RegFile.get, E.eval, hm10]
            exact nodeHiBit_eq_and1 leafAns
          have hregs_s6_s9 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x21, .x22] s6 s9 :=
            hregs_s6_sHash.trans hregs9 (by decide) (by decide)
          have hregs_s_s9 : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x18, .x19, .x21, .x22, .x28, .x29, .x30, .x31] s s9 :=
            hregs_s_s6.trans hregs_s6_s9 (by decide) (by decide)
          have hmem_s_s9 : MemEqOutside verBgsLayerMem s s9 :=
            (hmem_s_s6.trans (memEqOutside_mono hmem_s6_sHash (by simp [verBgsLayerMem]))).trans (fun a _ => hmem9 a)
          have hmem_s6_s9 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s6 s9 :=
            hmem_s6_sHash.trans (fun a _ => hmem9 a)
          have hdig9 : ∀ j : Fin 7, (s9.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val := by
            intro j
            have hhal : ∀ rng ∈ ([(0x1000, 0x1040), (0x1200, 0x1220)] : List (Nat × Nat)), rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
              intro rng hrng; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> decide
            have heq := hmem_s6_s9.getByte hhal (ADDR_DIGITS + BitVec.ofNat 64 j.val) (fun rng hrng => by
              have hj7 : j.val < 7 := j.isLt
              rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
                  bv_ofNat_toNat_small (n := 0x1300 + j.val) (by omega)]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> omega)
            rw [heq]; exact hdig6 j
          have hdisj_s_s9 : ∀ rng ∈ verBgsLayerMem, 0x1000 ≤ rng.1 := by
            intro rng hrng; simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl <;> decide
          have hhal_s_s9 : ∀ rng ∈ verBgsLayerMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
            intro rng hrng; simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
            rcases hrng with rfl | rfl | rfl <;> decide
          have hsig9 : ∀ j < 7, SigNodeAt s9 (bgsLayerSigBase layer + j) (sigLayer.getD j 0) := by
            intro j hj
            have hlt : bgsLayerSigBase layer + j < TOTAL_NODES := by unfold BGS_L at hsigBound; omega
            exact InputsIntact.sigNodeAt (InputsIntact.of_memEqOutside (InputsIntact.refl s) hmem_s_s9 hdisj_s_s9) hlt (hsig_slice j hj)
          have hccap9 : ∀ j < 7, s9.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = BitVec.ofNat 8 (bgsCap j) := by
            intro j hj
            have heq := hmem_s_s9.getByte hhal_s_s9 (ADDR_CCAP + BitVec.ofNat 64 j) (fun rng hrng => by
              rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
                  bv_ofNat_toNat_small (n := 0x1320 + j) (by omega)]
              simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl | rfl <;> omega)
            rw [heq]; exact hccap j hj
          have hpc9 : s9.pc = VR_PC_ver_bgs_climb := by
            simp only [s9, SymState.toState_pc, vrSymVblLfPost.res, E.eval]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 108)) 0x20#64
          have hcw_cap : ∀ j : Fin 7, (cw j).val ≤ bgsCap j.val := fun j => bgsUnrank_cap (gd.ranks ⟨layer, hl⟩) j
          have hs9_9  : s9.getReg .x9  = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) := by rw [hregs_s6_s9 .x9  (by decide), hs6_9']
          have hs9_18 : s9.getReg .x18 = BitVec.ofNat 64 owner := by rw [hregs_s6_s9 .x18 (by decide), hs6_18']
          have hs9_19 : s9.getReg .x19 = BitVec.ofNat 64 leaf := by rw [hregs_s6_s9 .x19 (by decide), hs6_19']
          have hs9_21 : s9.getReg .x21 = 0#64 := by simp [s9, vrSymVblLfPost.res, RegFile.get, E.eval]
          have hs9_22 : s9.getReg .x22 = BitVec.ofNat 64 leaf := by
            simp [s9, vrSymVblLfPost.res, RegFile.get, E.eval]
            exact (hregs_s6_sHash .x19 (by decide)).trans hs6_19'
          have hcp := verBgsLayer_climbPost_simRun gd.pos.toNat layer owner leaf cw sigLayer leafAns s9
            hpos37 hl hown_lt hleaf_lt hsigBound hcw_cap hpc9
            (by rw [hregs_s_s9 .x4 (by decide), hx4])
            (by rw [hregs_s_s9 .x8 (by decide), hx8])
            hs9_9 hs9_18 hs9_19
            (by rw [hregs_s_s9 .x20 (by decide), hx20])
            hs9_21 hs9_22 hs9_14 hs9_15 hs9_16 hsig9 hccap9 hdig9
          refine (SimRun.steps_then hstLfPost hcp).conseq (m₂ := 2000) (by omega) ?_
          rintro t res c ⟨cCp, ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25', hrt, hmt, hstCp, hcyCp⟩, _, rfl⟩ _
          exact ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25',
            hregs_s_s9.trans hrt (by decide) (by decide),
            hmem_s_s9.trans hmt,
            by simp only [ExecCost.add]; omega,
            by simp only [ExecCost.add]; omega⟩)).conseq (m₂ := 2030) (by omega) ?_
      rintro t res c ⟨sHash, leafAns, c1, c2, ⟨_, _, _, _, _, _, hstH, hcyH⟩, _,
        ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25', hrt, hmt, hst, hcy⟩, _, rfl⟩ _
      exact ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25', hrt, hmt,
        by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add, blocks_wireBgsLeaf, ORACLE_QUERY_RISCV_CYCLES] at *; omega⟩)).conseq
    (m₂ := 2800) (by omega) ?_
  rintro t res c ⟨s6, gEnd, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, hstRc, hcyRc⟩, _,
    ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25', hrt, hmt, hst, hcy⟩, _, rfl⟩ _
  exact ⟨hpc, hx8', hx18', hx20', hx23', hx24', hx25', hrt, hmt,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; omega⟩

private theorem bgsVerifyLayersM_zero (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) (cr : Option Node) :
    bgsVerifyLayersM gd nodes 0 cr = pure (cr.getD 0) := by
  rw [bgsVerifyLayersM]

private theorem bgsVerifyLayersM_succ (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node)
    (rem : Nat) (cr : Option Node) :
    bgsVerifyLayersM gd nodes (rem + 1) cr =
      bgsVerifyLayerM gd.pos.toNat rem
        (if rem = 0 then gd.uIdx.val else if hlt : rem - 1 < BGS_R then (gd.leaves ⟨rem - 1, hlt⟩).val else 0)
        (if hlt : rem < BGS_R then (gd.leaves ⟨rem, hlt⟩).val else 0)
        (if hlt : rem < BGS_R then bgsUnrank (gd.ranks ⟨rem, hlt⟩) else bgsUnrank ⟨0, by decide⟩)
        cr (sliceNodes nodes (bgsLayerSigBase rem) (BGS_L + 1)) >>= fun nr =>
      bgsVerifyLayersM gd nodes rem (some nr) := by
  rw [bgsVerifyLayersM]; rfl

private theorem verBgsLayers_simRun (ans : BitVec 256) (gd : GoodDigest) (hdec : decodeHMsg ans = some gd)
    (nodes : Fin TOTAL_NODES → Node) :
    ∀ (rem : Nat), rem ≤ BGS_R →
    ∀ (childRoot : Option Node) (s : MachineState),
      s.pc = (if rem = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 205) else VR_PC_ver_bgs_layer) →
      (0 < rem → s.getReg .x8 = BitVec.ofNat 64 (rem - 1)) →
      (rem = 0 → s.getReg .x18 = BitVec.ofNat 64 gd.uIdx.val) →
      s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat →
      s.getReg .x20 = BitVec.ofNat 64 ((BGS_R - rem) * (BGS_L + 1)) →
      s.getReg .x27 = hMsgW1 ans →
      (match childRoot with
       | none => rem = BGS_R
       | some cr => rem < BGS_R ∧
           s.getReg .x23 = nodeLo0 cr ∧ s.getReg .x24 = nodeLo1 cr ∧ s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit cr)) →
      (∀ k : Fin TOTAL_NODES, SigNodeAt s k.val (nodes k)) →
      CCapTableAt s → BgsDpTableAt s → RanksAt ans s →
      SimRun verifyImage s (bgsVerifyLayersM gd nodes rem childRoot) (2800 * rem)
        (fun t res c =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 205) ∧
          t.getReg .x18 = BitVec.ofNat 64 gd.uIdx.val ∧
          t.getReg .x20 = BitVec.ofNat 64 BGS_OTREE_SIG_BASE ∧
          t.getReg .x23 = nodeLo0 res ∧
          t.getReg .x24 = nodeLo1 res ∧
          t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved verBgsLayerClob s t ∧
          MemEqOutside verBgsLayerMem s t ∧
          c.steps ≤ 2800 * rem ∧
          c.cycles ≤ 13600 * rem) := by
  intro rem
  induction rem with
  | zero =>
    intro _ childRoot s hpc _ h18 _ hx20 _ hchild _ _ _ _
    simp only [↓reduceIte] at hpc
    cases childRoot with
    | none => simp [BGS_R] at hchild
    | some cr =>
      obtain ⟨_, h23, h24, h25⟩ := hchild
      rw [bgsVerifyLayersM_zero]
      refine (SimRun.of_steps_val cr (Steps.refl s)).conseq (by omega) ?_
      rintro t res c ⟨rfl, rfl, rfl⟩ _
      exact ⟨hpc, h18 rfl, by simpa [BGS_R, BGS_L, BGS_OTREE_SIG_BASE] using hx20,
        h23, h24, h25, RegsPreserved.refl _ _, MemEqOutside.refl _ _, by simp, by simp⟩
  | succ rem ih =>
    intro hrem childRoot s hpc hx8 _ hx4 hx20 hx27 hchild hnodes hccap hdp hranks
    have hpc' : s.pc = VR_PC_ver_bgs_layer := by simpa using hpc
    have hx8' : s.getReg .x8 = BitVec.ofNat 64 rem := by simpa using hx8 (by omega)
    have hsig_eq : (BGS_R - (rem + 1)) * (BGS_L + 1) = bgsLayerSigBase rem := by
      unfold bgsLayerSigBase BGS_R BGS_L; omega
    have hlay' : SimRun verifyImage s
        (bgsVerifyLayerM gd.pos.toNat rem
          (if rem = 0 then gd.uIdx.val else if hlt : rem - 1 < BGS_R then (gd.leaves ⟨rem - 1, hlt⟩).val else 0)
          (gd.leaves ⟨rem, by omega⟩).val (bgsUnrank (gd.ranks ⟨rem, by omega⟩))
          childRoot (sliceNodes nodes (bgsLayerSigBase rem) (BGS_L + 1)))
        2800
        (fun t res c =>
          t.pc = (if rem = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 205) else VR_PC_ver_bgs_layer) ∧
          t.getReg .x8 = (if rem = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (rem - 1)) ∧
          t.getReg .x18 = BitVec.ofNat 64 (if rem = 0 then gd.uIdx.val else if hlt : rem - 1 < BGS_R then (gd.leaves ⟨rem - 1, hlt⟩).val else 0) ∧
          t.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase rem + (BGS_L + 1)) ∧
          t.getReg .x23 = nodeLo0 res ∧
          t.getReg .x24 = nodeLo1 res ∧
          t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
          RegsPreserved verBgsLayerClob s t ∧
          MemEqOutside verBgsLayerMem s t ∧
          c.steps ≤ 2800 ∧
          c.cycles ≤ 13600) := by
      cases childRoot with
      | none =>
        exact verBgsLayer_simRun ans gd hdec nodes rem (by omega) none s hpc' hx4 hx8'
          (hsig_eq ▸ hx20) hx27 (Nat.succ.inj (by simpa [BGS_R] using hchild))
          hnodes hccap hdp hranks
      | some cr =>
        exact verBgsLayer_simRun ans gd hdec nodes rem (by omega) (some cr) s hpc' hx4 hx8'
          (hsig_eq ▸ hx20) hx27 ⟨by omega, hchild.2.1, hchild.2.2.1, hchild.2.2.2⟩
          hnodes hccap hdp hranks
    rw [bgsVerifyLayersM_succ]
    simp only [show rem < BGS_R by omega, ↓reduceDIte]
    let PLay : MachineState → Node → ExecCost → Prop := fun t res c =>
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 205) ∧
      t.getReg .x18 = BitVec.ofNat 64 gd.uIdx.val ∧
      t.getReg .x20 = BitVec.ofNat 64 BGS_OTREE_SIG_BASE ∧
      t.getReg .x23 = nodeLo0 res ∧
      t.getReg .x24 = nodeLo1 res ∧
      t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
      RegsPreserved verBgsLayerClob s t ∧
      MemEqOutside verBgsLayerMem s t ∧
      c.steps ≤ 2800 * rem ∧
      c.cycles ≤ 13600 * rem
    refine (SimRun.bind hlay' (m₂ := 2800 * rem) (P₂ := fun _ _ _ => PLay)
      (fun s1 nr _ ⟨hpc1, hx8_1, hx18_1, hx20_1, hx23_1, hx24_1, hx25_1, hrt1, hmt1, _, _⟩ _ => by
        have ⟨hin1, hccap1, hdp1, hranks1⟩ := verBgsLayer_preserve_aux hmt1 (InputsIntact.refl s) hccap hdp hranks
        have hdisj1 : ∀ rng ∈ verBgsLayerMem, 0x1000 ≤ rng.1 := by
          intro rng hrng; simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl | rfl <;> decide
        have hnodes1 : ∀ k : Fin TOTAL_NODES, SigNodeAt s1 k.val (nodes k) := fun k =>
          InputsIntact.sigNodeAt hin1 k.isLt (hnodes k)
        have hsig1 : bgsLayerSigBase rem + (BGS_L + 1) = (BGS_R - rem) * (BGS_L + 1) := by
          unfold bgsLayerSigBase BGS_R BGS_L at *; omega
        have h18_rec : rem = 0 → s1.getReg .x18 = BitVec.ofNat 64 gd.uIdx.val := fun hrem0 => by
          simpa [hrem0] using hx18_1
        have hrec := ih (by omega) (some nr) s1 hpc1
          (fun _ => by have hne0 : rem ≠ 0 := (by omega); simp only [hne0, ↓reduceIte] at hx8_1; exact hx8_1)
          h18_rec
          (by rw [hrt1 .x4 (by decide), hx4])
          (by rw [hx20_1, hsig1])
          (by rw [hrt1 .x27 (by decide), hx27])
          ⟨by omega, hx23_1, hx24_1, hx25_1⟩ hnodes1 hccap1 hdp1 hranks1
        exact hrec.conseq le_rfl (fun t res c ⟨htpc, ht18, ht20, ht23, ht24, ht25, hrt2, hmt2, hst, hcy⟩ _ =>
          ⟨htpc, ht18, ht20, ht23, ht24, ht25, hrt1.trans hrt2 (fun _ h => h) (fun _ h => h),
            hmt1.trans hmt2, hst, hcy⟩))).conseq (m₂ := 2800 * (rem + 1)) (by omega) ?_
    rintro t res c ⟨s1, nr, c1, c2, ⟨_, _, _, _, _, _, _, _, _, hst1, hcy1⟩, _,
      ⟨htpc, ht18, ht20, ht23, ht24, ht25, hrt, hmt, hst2, hcy2⟩, _, rfl⟩ _
    exact ⟨htpc, ht18, ht20, ht23, ht24, ht25, hrt, hmt,
      by simp only [ExecCost.add]; omega,
      by simp only [ExecCost.add]; omega⟩

private theorem verBgsFts_simRun (ans : BitVec 256) (gd : GoodDigest) (hdec : decodeHMsg ans = some gd)
    (nodes : Fin TOTAL_NODES → Node) (s : MachineState)
    (hpc : s.pc = VR_PC_ver_bgs_layer)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 (BGS_R - 1))
    (hx20 : s.getReg .x20 = 0#64)
    (hx27 : s.getReg .x27 = hMsgW1 ans)
    (hnodes : ∀ k : Fin TOTAL_NODES, SigNodeAt s k.val (nodes k))
    (hccap : CCapTableAt s) (hdp : BgsDpTableAt s) (hranks : RanksAt ans s) :
    SimRun verifyImage s (bgsVerifyFtsM gd nodes) 22730
      (fun t res c =>
        t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 250) ∧
        t.getReg .x23 = nodeLo0 res ∧
        t.getReg .x24 = nodeLo1 res ∧
        t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
        RegsPreserved verBgsLayerClob s t ∧
        MemEqOutside verBgsLayerMem s t ∧
        c.steps ≤ 22730 ∧
        c.cycles ≤ 110100) := by
  have hsubUInit : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 205)) vrBlkUInit :=
    CodeAt.sub codeAt_verifyTop 205 2 (by rw [verifyTopCode_len]; decide)
  have hlays := verBgsLayers_simRun ans gd hdec nodes BGS_R le_rfl none s
    (by simp [hpc, BGS_R]) (fun _ => hx8) (fun h => absurd h (by unfold BGS_R; decide))
    hx4 (by simpa [BGS_R] using hx20) hx27 rfl hnodes hccap hdp hranks
  rw [bgsVerifyFtsM]
  dsimp only []
  refine (SimRun.bind hlays (m₂ := 330)
    (P₂ := fun _ _ _ t res c =>
      t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 250) ∧
      t.getReg .x23 = nodeLo0 res ∧
      t.getReg .x24 = nodeLo1 res ∧
      t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit res) ∧
      RegsPreserved verBgsLayerClob s t ∧
      MemEqOutside verBgsLayerMem s t ∧
      c.steps ≤ 330 ∧
      c.cycles ≤ 1300)
    (fun s1 owner0Root _ ⟨hpc1, hs1_18, hs1_20, hs1_23, hs1_24, hs1_25, hrt1, hmt1, _, _⟩ _ => by
      have hstUInit : Steps verifyImage s1 2 2 _ :=
        symRun_reloc vrSymUInit vrIndepUInit hsubUInit s1 hpc1 trivial
      set s2 := vrSymUInit.res.st.toState s1 (vrSymUInit.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 205) - 0x1000#64))
      have hregs2 : RegsPreserved [.x8, .x19] s1 s2 := SymState.regsPreserved vrPresUInit s1 _
      have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil vrMemNilUInit s1 _
      have hpc2 : s2.pc = VR_PC_ver_u_loop := by
        simp only [s2, SymState.toState_pc, vrSymUInit.res, E.eval, VR_PC_ver_u_loop]
        decide
      have hdisj1 : ∀ rng ∈ verBgsLayerMem, 0x1000 ≤ rng.1 := by
        intro rng hrng; simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
        rcases hrng with rfl | rfl | rfl <;> decide
      have hsig2 : ∀ i < BGS_U, SigNodeAt s2 (BGS_OTREE_SIG_BASE + i) ((sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U).getD i 0) := by
        intro i hi
        have hbd : BGS_OTREE_SIG_BASE + BGS_U ≤ TOTAL_NODES := by decide
        rw [sliceNodes_getD nodes BGS_OTREE_SIG_BASE BGS_U i hi hbd]
        have hin1 := InputsIntact.of_memEqOutside (InputsIntact.refl s) hmt1 hdisj1
        have hm := InputsIntact.sigNodeAt hin1 (by omega) (hnodes ⟨BGS_OTREE_SIG_BASE + i, by omega⟩)
        exact ⟨by rw [hmem2]; exact hm.1, by rw [hmem2]; exact hm.2.1, by unfold MachineState.getByte; rw [hmem2]; exact hm.2.2⟩
      have hu := verU_loop_simRun gd.pos.toNat gd.pos.isLt (sliceNodes nodes BGS_OTREE_SIG_BASE BGS_U)
        (sliceNodes_len nodes _ _) BGS_U 0 gd.uIdx.val owner0Root s2 (by omega)
        (by unfold BGS_U; exact lt_of_lt_of_le gd.uIdx.isLt (by decide : BGS_O ≤ 2 ^ 6))
        (by simp [hpc2, BGS_U])
        (by rw [hregs2 .x4 (by decide), hrt1 .x4 (by decide), hx4])
        (by simp [s2, vrSymUInit.res, RegFile.get, E.eval])
        (by simp [s2, vrSymUInit.res, RegFile.get, E.eval, hs1_18])
        (by rw [hregs2 .x20 (by decide), hs1_20])
        (by rw [hregs2 .x23 (by decide), hs1_23])
        (by rw [hregs2 .x24 (by decide), hs1_24])
        (by rw [hregs2 .x25 (by decide), hs1_25])
        hsig2
      refine (SimRun.steps_then hstUInit hu).conseq (m₂ := 330) (by unfold BGS_U; omega) ?_
      rintro t res c ⟨cU, ⟨htpc, ht23, ht24, ht25, hrtU, hmtU, hstU, hcyU⟩, _, rfl⟩ _
      have hrtU' : RegsPreserved verBgsLayerClob s1 t :=
        hregs2.trans hrtU (by decide) (by decide)
      have hmtU' : MemEqOutside verBgsLayerMem s1 t :=
        (show MemEqOutside verBgsLayerMem s1 s2 from fun a _ => hmem2 a).trans (memEqOutside_mono hmtU (by simp [verBgsLayerMem]))
      exact ⟨htpc, ht23, ht24, ht25, hrt1.trans hrtU' (fun _ h => h) (fun _ h => h),
        hmt1.trans hmtU', by simp only [ExecCost.add]; unfold BGS_U at hstU; omega,
        by simp only [ExecCost.add]; unfold BGS_U at hcyU; omega⟩)).conseq (m₂ := 22730) (by unfold BGS_R; omega) ?_
  rintro t res c ⟨s1, _, c1, c2, ⟨_, _, _, _, _, _, _, _, hst1, hcy1⟩, _,
    ⟨htpc, ht23, ht24, ht25, hrt, hmt, hst2, hcy2⟩, _, rfl⟩ _
  exact ⟨htpc, ht23, ht24, ht25, hrt, hmt,
    by simp only [ExecCost.add]; unfold BGS_R at hst1; omega,
    by simp only [ExecCost.add]; unfold BGS_R at hcy1; omega⟩

/-! ============================================================================
    SECTION 8: Phase 4 — Hypertree Loop (`ver_ht_loop`)
    ============================================================================ -/

private theorem InputsIntact.jal {s₀ s : MachineState} (h : InputsIntact s₀ s) (v p : Word) :
    InputsIntact s₀ ((s.setReg .x1 v).setPC p) := fun a ha => by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]; exact h a ha

private theorem memEq_jal (s : MachineState) (v p : Word) :
    ∀ a, ((s.setReg .x1 v).setPC p).getMem a = s.getMem a := fun a => by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem regs_jal (s : MachineState) (v p : Word) :
    RegsPreserved [.x1] s ((s.setReg .x1 v).setPC p) :=
  (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)

private theorem htSigBase_step (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + htL l + htHeight l = htSigBase (l + 1) := by
  unfold D_LAYERS at hl
  interval_cases l <;> rfl

private theorem htSigBase_bound (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + htL l + htHeight l ≤ TOTAL_NODES := by
  unfold D_LAYERS at hl
  interval_cases l <;> decide

/-- Unpacked HT counters (`unpack_ctrs`) at `ADDR_CTRS + 8 * (l + 1)`. -/
private def CtrsHtAt (ctrsHt : Fin D_LAYERS → BitVec 24) (s : MachineState) : Prop :=
  ∀ l : Fin D_LAYERS,
    s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) = BitVec.ofNat 64 (ctrsHt l).toNat

/-- Memory invariant of the hypertree phase. -/
private def HtInv (s₀ : MachineState) (ctrsHt : Fin D_LAYERS → BitVec 24) (s : MachineState) : Prop :=
  InputsIntact s₀ s ∧ HtParamsTableAt s ∧ CtrsHtAt ctrsHt s

/-- Scratch ranges avoiding the inputs, `ADDR_CTRS[0..40)` and `ADDR_HT_PARAMS[0..512)`. -/
private def HtSafe (ranges : List (Nat × Nat)) : Prop :=
  ∀ rng ∈ ranges, 0x1000 ≤ rng.1 ∧ (rng.2 ≤ 0x1350 ∨ 0x1378 ≤ rng.1) ∧
    (rng.2 ≤ 0x2c00 ∨ 0x2e00 ≤ rng.1)

private theorem htParams_word_toNat (l k : Nat) (hl : l < 4) (hk : k < 128) :
    (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k).toNat = 0x2c00 + 128 * l + k := by
  rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add,
    bv_ofNat_toNat_small (by omega)]

private theorem htParams_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (hpar : HtParamsTableAt s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x2c00 ∨ 0x2e00 ≤ rng.1) : HtParamsTableAt t := by
  intro l hl
  have hw : ∀ k, k < 128 → t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) =
      s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 k) := fun k hk =>
    hm _ (fun rng hrng => by
      have := hs rng hrng
      rw [htParams_word_toNat l k hl hk]; omega)
  have hw0 : t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) =
      s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) := by
    have h0 := hw 0 (by decide)
    rwa [BitVec.add_zero] at h0
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hpar l hl
  exact ⟨hw0.trans h0, (hw 8 (by decide)).trans h1, (hw 16 (by decide)).trans h2,
    (hw 24 (by decide)).trans h3, (hw 32 (by decide)).trans h4, (hw 40 (by decide)).trans h5,
    (hw 48 (by decide)).trans h6, (hw 56 (by decide)).trans h7, (hw 64 (by decide)).trans h8,
    (hw 72 (by decide)).trans h9⟩

private theorem ctrsHt_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    {ctrsHt : Fin D_LAYERS → BitVec 24}
    (hctr : CtrsHtAt ctrsHt s) (hm : MemEqOutside ranges s t)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1350 ∨ 0x1378 ≤ rng.1) : CtrsHtAt ctrsHt t := by
  intro l
  have hl : l.val < 4 := l.isLt
  rw [hm (BitVec.ofNat 64 (0x1350 + 8 * (l.val + 1))) (fun rng hrng => by
    have := hs rng hrng
    rw [bv_ofNat_toNat_small (by omega)]; omega)]
  exact hctr l

private theorem HtInv.of_memEqOutside {ranges : List (Nat × Nat)} {s₀ s t : MachineState}
    {ctrsHt : Fin D_LAYERS → BitVec 24}
    (h : HtInv s₀ ctrsHt s) (hm : MemEqOutside ranges s t) (hs : HtSafe ranges) :
    HtInv s₀ ctrsHt t :=
  ⟨InputsIntact.of_memEqOutside h.1 hm (fun rng hrng => (hs rng hrng).1),
   htParams_of_memEqOutside h.2.1 hm (fun rng hrng => (hs rng hrng).2.2),
   ctrsHt_of_memEqOutside h.2.2 hm (fun rng hrng => (hs rng hrng).2.1)⟩

private theorem HtInv.of_memEq {s₀ s t : MachineState} {ctrsHt : Fin D_LAYERS → BitVec 24}
    (h : HtInv s₀ ctrsHt s) (hm : ∀ a, t.getMem a = s.getMem a) : HtInv s₀ ctrsHt t :=
  h.of_memEqOutside (ranges := []) (fun a _ => hm a) (fun _ h => by simp at h)

private theorem htSafe_hbuf : HtSafe [(0x1000, 0x1040)] := by unfold HtSafe; decide
private theorem htSafe_hout : HtSafe [(0x1200, 0x1220)] := by unfold HtSafe; decide
private theorem htSafe_dig : HtSafe [(0x1240, 0x1260)] := by unfold HtSafe; decide
private theorem htSafe_dw : HtSafe decodeWotsMem := by unfold HtSafe decodeWotsMem; decide
private theorem htSafe_er : HtSafe bgsExtractRanksMem := by unfold HtSafe bgsExtractRanksMem; decide
private theorem htSafe_bgsLayer : HtSafe verBgsLayerMem := by unfold HtSafe verBgsLayerMem; decide
private theorem htSafe_vt : HtSafe (htVerTreeMem SP_INIT) := by
  unfold HtSafe htVerTreeMem; rw [sp_init_toNat]; unfold MEMORY_BYTES; decide

private theorem htAddr_obligs (s : MachineState) (l : Nat) (hl : l < D_LAYERS)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l) : vrSymHtAddr.res.obligs s := by
  unfold D_LAYERS at hl
  simp only [Result.obligs, vrSymHtAddr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs3]
  interval_cases l <;> decide

private theorem htAddr_facts (s : MachineState) (l remPos : Nat) (hl : l < D_LAYERS)
    (hrem : remPos < 2 ^ 37)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l) (hs4 : s.getReg .x4 = BitVec.ofNat 64 remPos)
    (hpar : HtParamsTableAt s) (pc : Word) :
    (vrSymHtAddr.res.st.toState s pc).getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) ∧
    (vrSymHtAddr.res.st.toState s pc).getReg .x19 = BitVec.ofNat 64 (htHeight l) ∧
    (vrSymHtAddr.res.st.toState s pc).getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) ∧
    (vrSymHtAddr.res.st.toState s pc).getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) ∧
    (vrSymHtAddr.res.st.toState s pc).getReg .x7 =
      s.getMem (BitVec.ofNat 64 (0x1350 + 8 * (l + 1))) := by
  unfold D_LAYERS at hl
  have haddr : BitVec.ofNat 64 l <<< 7 + 11264#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
    interval_cases l <;> decide
  have hcaddr : (BitVec.ofNat 64 l + 1#64) <<< 3 + 4944#64 = BitVec.ofNat 64 (0x1350 + 8 * (l + 1)) := by
    interval_cases l <;> decide
  have hh : s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l)) = BitVec.ofNat 64 (htHeight l) :=
    (hpar l hl).1
  have hhl : htHeight l ≤ 10 := by interval_cases l <;> decide
  have hmod : (BitVec.ofNat 64 (htHeight l)).toNat % 64 = htHeight l := by
    rw [bv_ofNat_toNat_small (by omega)]; omega
  have hsh7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr]
  · simp only [SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh7,
      haddr, hh]
  · simp only [SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hs4,
      hsh7, haddr, hh, hmod]
    exact bv_and_two_pow_sub_one hrem (by omega)
  · simp only [SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hs4,
      hsh7, haddr, hh, hmod]
    exact bv_ofNat_shr (lt_trans hrem (by decide))
  · simp only [SymState.toState_getReg, vrSymHtAddr.res, RegFile.get, E.eval, BinOp.eval, hs3, hsh3,
      hcaddr]

private theorem htHdr_facts (s : MachineState) (l leaf ctrL tree : Nat) (curRoot : Node)
    (hl : l < 16) (hlf : leaf < 4096) (hc : ctrL < 2 ^ 24)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l) (hs20 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs7 : s.getReg .x7 = BitVec.ofNat 64 ctrL)
    (hs25 : s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot))
    (hs18 : s.getReg .x18 = BitVec.ofNat 64 tree) (hs23 : s.getReg .x23 = nodeLo0 curRoot)
    (hs24 : s.getReg .x24 = nodeLo1 curRoot) (pc : Word) :
    hashInput (vrSymHtHdr.res.st.toState s pc) = wireHWots l tree leaf ctrL curRoot ∧
    hashArgumentsValid (vrSymHtHdr.res.st.toState s pc) = true ∧
    (vrSymHtHdr.res.st.toState s pc).getReg .x5 = 0#64 ∧
    (vrSymHtHdr.res.st.toState s pc).getReg .x12 = ADDR_HOUT ∧
    MemEqOutside [(0x1000, 0x1040)] s (vrSymHtHdr.res.st.toState s pc) := by
  have h10 : (vrSymHtHdr.res.st.toState s pc).getReg .x10 = ADDR_HBUF := by
    simp [vrSymHtHdr.res, RegFile.get, E.eval, ADDR_HBUF]
  have h11 : (vrSymHtHdr.res.st.toState s pc).getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    simp [vrSymHtHdr.res, RegFile.get, E.eval]
  have h12 : (vrSymHtHdr.res.st.toState s pc).getReg .x12 = ADDR_HOUT := by
    simp [vrSymHtHdr.res, RegFile.get, E.eval, ADDR_HOUT]
  refine ⟨?_, hashArgumentsValid_of _ ADDR_HBUF ADDR_HOUT 1 h10 h11 h12 le_rfl (by decide) (by decide)
      (by decide) (by decide), by simp [vrSymHtHdr.res, RegFile.get, E.eval], h12, ?_⟩
  · rw [hashInput_eq_mkQuery _ ADDR_HBUF 1 le_rfl h10 h11 (by decide) (by decide)]
    unfold wireHWots
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
    have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
    have hsh24 : (24#64 : Word).toNat % 64 = 24 := rfl
    have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, hs3, hs20, hs7, hs25, hsh8, hsh12, hsh24, hsh48, ↓reduceIte]
      exact pack_wireHWots_w0 l leaf ctrL curRoot hl hlf hc
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, hs18, ↓reduceIte]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, hs23, ↓reduceIte]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, hs24, ↓reduceIte]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
      simp only [SymState.toState_getMem, vrSymHtHdr.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
  · apply SymState.memEqOutside
    intro kv hkv a ha
    have ha' := ha (0x1000, 0x1040) List.mem_cons_self
    simp only [vrSymHtHdr.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval] at heq; rw [heq] at ha'; revert ha'; decide)

private theorem htCallVt_facts (s : MachineState) (l : Nat) (hl : l < D_LAYERS)
    (hs3 : s.getReg .x3 = BitVec.ofNat 64 l)
    (hs26 : s.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l))
    (hpar : HtParamsTableAt s) (pc : Word) :
    vrSymHtCallVt.res.obligs s ∧
    (vrSymHtCallVt.res.st.toState s pc).getReg .x9 = BitVec.ofNat 64 l ∧
    (vrSymHtCallVt.res.st.toState s pc).getReg .x24 = BitVec.ofNat 64 (htL l) ∧
    (vrSymHtCallVt.res.st.toState s pc).getReg .x25 = BitVec.ofNat 64 (htW l - 1) := by
  unfold D_LAYERS at hl
  obtain ⟨_, hL, hW, -⟩ := hpar l hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Result.obligs, vrSymHtCallVt.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs26]
    interval_cases l <;> decide
  · simp only [SymState.toState_getReg, vrSymHtCallVt.res, RegFile.get, E.eval, hs3]
  · simp only [SymState.toState_getReg, vrSymHtCallVt.res, RegFile.get, E.eval, BinOp.eval, hs26, hL]
  · simp only [SymState.toState_getReg, vrSymHtCallVt.res, RegFile.get, E.eval, BinOp.eval, hs26, hW]
    have hw1 : 1 ≤ htW l := by interval_cases l <;> decide
    have h := bv_ofNat_add_neg1 (n := htW l - 1) (by interval_cases l <;> decide)
    rwa [Nat.sub_add_cancel hw1] at h

private theorem htVt_steps_le (l : Nat) (hl : l < D_LAYERS) :
    htVerTreeMaxSteps (htL l) (htHeight l) (htV l) ≤ 14050 ∧
    htVerTreeMaxCycles (htL l) (htHeight l) (htV l) ≤ 104097 := by
  unfold D_LAYERS at hl
  interval_cases l <;> decide

private theorem verHt_loop (s₀ : MachineState) (nodes : Fin TOTAL_NODES → Node)
    (ctrsHt : Fin D_LAYERS → BitVec 24)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (nodes k)) :
    ∀ (rem l remPos : Nat) (curRoot : Node) (s : MachineState),
      1 ≤ rem → l + rem = D_LAYERS → remPos < 2 ^ 37 →
      s.pc = VR_PC_ver_ht_loop →
      s.getReg .x2 = SP_INIT →
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x4 = BitVec.ofNat 64 remPos →
      s.getReg .x21 = BitVec.ofNat 64 (htSigBase l) →
      s.getReg .x23 = nodeLo0 curRoot →
      s.getReg .x24 = nodeLo1 curRoot →
      s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot) →
      HtInv s₀ ctrsHt s →
      SimRun verifyImage s (verifyHtLoop nodes ctrsHt rem remPos curRoot) (15000 * rem)
        (fun t res cost =>
          InputsIntact s₀ t ∧
          cost.steps ≤ 15000 * rem ∧
          cost.cycles ≤ 105000 * rem ∧
          match res with
          | none => t.pc = VR_PC_ver_fail
          | some topRoot =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 307) ∧
              t.getReg .x23 = nodeLo0 topRoot ∧
              t.getReg .x24 = nodeLo1 topRoot) := by
  have hsubAddr : CodeAt verifyImage VR_PC_ver_ht_loop vrBlkHtAddr := by
    simpa [vrBlkHtAddr, VR_PC_ver_ht_loop] using
      CodeAt.sub codeAt_verifyTop 252 16 (by rw [verifyTopCode_len]; decide)
  have hsubHdr : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 268)) vrBlkHtHdr :=
    CodeAt.sub codeAt_verifyTop 268 23 (by rw [verifyTopCode_len]; decide)
  have hsubDw : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 292)) vrBlkHtCallDw :=
    CodeAt.sub codeAt_verifyTop 292 1 (by rw [verifyTopCode_len]; decide)
  have hsubChk : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 294)) vrBlkHtChk :=
    CodeAt.sub codeAt_verifyTop 294 1 (by rw [verifyTopCode_len]; decide)
  have hsubVt : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 295)) vrBlkHtCallVt :=
    CodeAt.sub codeAt_verifyTop 295 4 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 300)) vrBlkHtPost :=
    CodeAt.sub codeAt_verifyTop 300 7 (by rw [verifyTopCode_len]; decide)
  have hecall_code : verifyTopCode[291]? = some 0x00000073#32 := rfl
  have hjal_dw_code : verifyTopCode[293]? = some 0x440000ef#32 := rfl
  have hjal_vt_code : verifyTopCode[299]? = some 0x580000ef#32 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro l remPos curRoot s _ hlrem hremPos hpc hsp hs3 hs4 hs21 hs23 hs24 hs25 hinv
    have hllt : l < D_LAYERS := by unfold D_LAYERS at *; omega
    have hl4 : l < 4 := hllt
    have hl_eq : D_LAYERS - (rem' + 1) = l := by omega
    have hhl_le : htHeight l ≤ 10 := by interval_cases l <;> decide
    have hhl_ge : 1 ≤ htHeight l := by interval_cases l <;> decide
    have hleaf_lt : remPos % 2 ^ htHeight l < 4096 :=
      lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (le_trans (Nat.pow_le_pow_right (by decide) hhl_le) (by decide))
    have hctrL : (ctrsHt ⟨l, hllt⟩).toNat < 2 ^ 24 := (ctrsHt ⟨l, hllt⟩).isLt
    -- 1. HtAddr (16 steps)
    have hstAddr : Steps verifyImage s 16 16 _ :=
      symRun_reloc vrSymHtAddr vrIndepHtAddr hsubAddr s hpc (htAddr_obligs s l hllt hs3)
    set s1 := vrSymHtAddr.res.st.toState s (vrSymHtAddr.res.pc.eval s + (VR_PC_ver_ht_loop - 0x1000#64))
      with hs1_def
    obtain ⟨hs1_26, hs1_19, hs1_20, hs1_18, hs1_7⟩ :=
      htAddr_facts s l remPos hllt hremPos hs3 hs4 hinv.2.1
        (vrSymHtAddr.res.pc.eval s + (VR_PC_ver_ht_loop - 0x1000#64))
    have hregs1 : RegsPreserved [.x5, .x6, .x7, .x18, .x19, .x20, .x26] s s1 :=
      SymState.regsPreserved vrPresHtAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtAddr s _
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 268) := by
      simp only [s1, SymState.toState_pc, vrSymHtAddr.res, E.eval]; decide
    have hs1_3 : s1.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs1 .x3 (by decide), hs3]
    have hs1_23 : s1.getReg .x23 = nodeLo0 curRoot := by rw [hregs1 .x23 (by decide), hs23]
    have hs1_24 : s1.getReg .x24 = nodeLo1 curRoot := by rw [hregs1 .x24 (by decide), hs24]
    have hs1_25 : s1.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot) := by
      rw [hregs1 .x25 (by decide), hs25]
    have hs1_7' : s1.getReg .x7 = BitVec.ofNat 64 (ctrsHt ⟨l, hllt⟩).toNat := by
      rw [hs1_7]; exact hinv.2.2 ⟨l, hllt⟩
    have hinv1 : HtInv s₀ ctrsHt s1 := hinv.of_memEq hmem1
    -- 2. HtHdr (23 steps)
    have hstHdr : Steps verifyImage s1 23 23 _ :=
      symRun_reloc vrSymHtHdr vrIndepHtHdr hsubHdr s1 hpc1 trivial
    set s2 := vrSymHtHdr.res.st.toState s1
      (vrSymHtHdr.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 268) - 0x1000#64)) with hs2_def
    obtain ⟨hq2, hv2, hs2_5, hs2_12, hm2⟩ := htHdr_facts s1 l (remPos % 2 ^ htHeight l)
      (ctrsHt ⟨l, hllt⟩).toNat (remPos / 2 ^ htHeight l) curRoot (by omega) hleaf_lt hctrL
      hs1_3 hs1_20 hs1_7' hs1_25 hs1_18 hs1_23 hs1_24
      (vrSymHtHdr.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 268) - 0x1000#64))
    have hregs2 : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x28] s1 s2 :=
      SymState.regsPreserved vrPresHtHdr s1 _
    have hpc2 : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 291) := by
      simp only [s2, SymState.toState_pc, vrSymHtHdr.res, E.eval]; decide
    have hinv2 : HtInv s₀ ctrsHt s2 := hinv1.of_memEqOutside hm2 htSafe_hbuf
    have hfEcall : fetch verifyImage s2 = some (.base .ECALL) := by
      rw [top_fetch_eq 291 _ hecall_code s2 hpc2, decode_ecall]
    have hPre : Steps verifyImage s (16 + 23) (16 + 23) s2 := hstAddr.trans hstHdr
    have hPreHash := SimRun.steps_then hPre (SimRun.of_hash hfEcall hs2_5 hv2 hq2)
    unfold verifyHtLoop
    simp only [hl_eq]
    let Pht2 : MachineState → Option Node → ExecCost → Prop := fun t res c =>
      InputsIntact s₀ t ∧
      c.steps ≤ 14960 + 15000 * rem' ∧
      c.cycles ≤ 104830 + 105000 * rem' ∧
      match res with
      | none => t.pc = VR_PC_ver_fail
      | some topRoot =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 307) ∧
          t.getReg .x23 = nodeLo0 topRoot ∧
          t.getReg .x24 = nodeLo1 topRoot
    refine (SimRun.bind hPreHash (m₂ := 14960 + 15000 * rem') (P₂ := fun _ _ _ => Pht2)
      (fun sHash wAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
      subst hsHash_eq
      have hpcH : (writeHash s2 wAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 292) := by
        rw [writeHash_pc, hpc2]; decide
      have hwW := writeHash_getMem_words s2 wAns
      rw [hs2_12] at hwW
      have hinvH : HtInv s₀ ctrsHt (writeHash s2 wAns) :=
        hinv2.of_memEqOutside (writeHash_memEqOutside_hout s2 wAns hs2_12) htSafe_hout
      -- 3. HtCallDw (1 step): a0 := gp
      have hstDwA : Steps verifyImage (writeHash s2 wAns) 1 1 _ :=
        symRun_reloc vrSymHtCallDw vrIndepHtCallDw hsubDw _ hpcH trivial
      set s3 := vrSymHtCallDw.res.st.toState (writeHash s2 wAns)
        (vrSymHtCallDw.res.pc.eval (writeHash s2 wAns) + (0x1000#64 + BitVec.ofNat 64 (4 * 292) - 0x1000#64))
        with hs3_def
      have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 293) := by
        simp only [s3, SymState.toState_pc, vrSymHtCallDw.res, E.eval]; decide
      have hregs3 : RegsPreserved [.x10] (writeHash s2 wAns) s3 :=
        SymState.regsPreserved vrPresHtCallDw _ _
      have hmem3 : ∀ a, s3.getMem a = (writeHash s2 wAns).getMem a :=
        SymState.memEq_of_nil vrMemNilHtCallDw _ _
      have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 l := by
        simp only [s3, SymState.toState_getReg, vrSymHtCallDw.res, RegFile.get, E.eval, writeHash_getReg]
        rw [hregs2 .x3 (by decide), hs1_3]
      -- jal decode_wots (1 step)
      have hfJalDw : fetch verifyImage s3 = some (.base (.JAL .x1 0x440#21)) := by
        rw [top_fetch_eq 293 _ hjal_dw_code s3 hpc3, decode_jal_dw]
      have hstJalDw := Steps.of_jal_ra hfJalDw
      set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x440#21) with hs4_def
      have hpc4 : s4.pc = VR_PC_decode_wots := by
        change s3.pc + signExtend21 0x440#21 = _; rw [hpc3]; decide
      have hs4_ra : s4.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 294) := by
        rw [hs4_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc3]; decide
      have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 l := by
        rw [hs4_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs3_10]
      have hmem4 : ∀ a, s4.getMem a = (writeHash s2 wAns).getMem a := fun a => by
        rw [hs4_def, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]
      have hinv4 : HtInv s₀ ctrsHt s4 := hinvH.of_memEq hmem4
      obtain ⟨kDw, cDw, s5, hkDw, hcDw, hstDw, hpc5, hdwPost, hregs5, hmem5⟩ :=
        decodeWots_spec codeAt_decodeWots_verify l hllt wAns s4 hpc4 hs4_10 hinv4.2.1
          (by rw [hmem4]; exact hwW.1) (by rw [hmem4]; exact hwW.2.1)
      have hpc5' : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 294) := by rw [hpc5, hs4_ra]; decide
      have hinv5 : HtInv s₀ ctrsHt s5 := hinv4.of_memEqOutside hmem5 htSafe_dw
      -- HtChk (1 step): beqz a0, ver_fail
      have hstChk : Steps verifyImage s5 1 1 _ :=
        symRun_reloc vrSymHtChk vrIndepHtChk hsubChk s5 hpc5' trivial
      set s6 := vrSymHtChk.res.st.toState s5
        (vrSymHtChk.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 294) - 0x1000#64)) with hs6_def
      have hregs6 : RegsPreserved [] s5 s6 := SymState.regsPreserved vrPresHtChk s5 _
      have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil vrMemNilHtChk s5 _
      have hinv6 : HtInv s₀ ctrsHt s6 := hinv5.of_memEq hmem6
      have hDwAll : Steps verifyImage (writeHash s2 wAns) (1 + 1 + kDw + 1) (1 + 1 + cDw + 1) s6 :=
        Steps.of_eq (((hstDwA.trans hstJalDw).trans hstDw).trans hstChk) (by omega) (by omega)
      cases hdw : decodeWots l wAns with
      | none =>
        rw [hdw] at hdwPost
        try dsimp only at hdwPost
        have hpc6 : s6.pc = VR_PC_ver_fail := by
          simp only [s6, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, hdwPost,
            beq_self_eq_true, ↓reduceIte]
          decide
        refine (SimRun.of_steps_val (none : Option Node) hDwAll).conseq
          (m₂ := 14960 + 15000 * rem') (by omega) ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        exact ⟨hinv6.1, by simp; omega, by simp; omega, hpc6⟩
      | some vHt =>
        rw [hdw] at hdwPost
        obtain ⟨hs5_a0, hdig5⟩ := hdwPost
        have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 295) := by
          simp only [s6, SymState.toState_pc, vrSymHtChk.res, E.eval, CmpOp.eval, hs5_a0,
            show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
          decide
        have hr16 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29,
            .x30, .x31] s1 s6 := by
          have r34 : RegsPreserved [.x1] s3 s4 :=
            (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _)
              (fun _ h => h) (by simp)
          have a : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x28] s1 (writeHash s2 wAns) :=
            hregs2.trans (writeHash_regsPreserved [] s2 wAns) (fun _ h => h) (by simp)
          have b : RegsPreserved [.x5, .x6, .x10, .x11, .x12, .x28] s1 s3 :=
            a.trans hregs3 (fun _ h => h) (by decide)
          have c : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12, .x28] s1 s4 :=
            b.trans r34 (by decide) (by decide)
          have d : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29,
              .x30, .x31] s1 s5 :=
            c.trans hregs5 (by decide) (by decide)
          exact d.trans hregs6 (fun _ h => h) (by simp)
        have hs6_3 : s6.getReg .x3 = BitVec.ofNat 64 l := by rw [hr16 .x3 (by decide), hs1_3]
        have hs6_26 : s6.getReg .x26 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
          rw [hr16 .x26 (by decide), hs1_26]
        obtain ⟨hobVt, hs7_9, hs7_24, hs7_25⟩ := htCallVt_facts s6 l hllt hs6_3 hs6_26 hinv6.2.1
          (vrSymHtCallVt.res.pc.eval s6 + (0x1000#64 + BitVec.ofNat 64 (4 * 295) - 0x1000#64))
        -- HtCallVt (4 steps)
        have hstVt : Steps verifyImage s6 4 4 _ :=
          symRun_reloc vrSymHtCallVt vrIndepHtCallVt hsubVt s6 hpc6 hobVt
        set s7 := vrSymHtCallVt.res.st.toState s6
          (vrSymHtCallVt.res.pc.eval s6 + (0x1000#64 + BitVec.ofNat 64 (4 * 295) - 0x1000#64))
          with hs7_def
        have hregs7 : RegsPreserved [.x9, .x24, .x25] s6 s7 := SymState.regsPreserved vrPresHtCallVt s6 _
        have hmem7 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil vrMemNilHtCallVt s6 _
        have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 299) := by
          simp only [s7, SymState.toState_pc, vrSymHtCallVt.res, E.eval]; decide
        -- jal ht_ver_tree (1 step)
        have hfJalVt : fetch verifyImage s7 = some (.base (.JAL .x1 0x580#21)) := by
          rw [top_fetch_eq 299 _ hjal_vt_code s7 hpc7, decode_jal_hvt]
        have hstJalVt := Steps.of_jal_ra hfJalVt
        set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 0x580#21) with hs8_def
        have hpc8 : s8.pc = VR_PC_ht_ver_tree := by
          change s7.pc + signExtend21 0x580#21 = _; rw [hpc7]; decide
        have hs8_ra : s8.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 300) := by
          rw [hs8_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc7]; decide
        have hs8_r : ∀ r, r ≠ .x1 → s8.getReg r = s7.getReg r := fun r hr => by
          rw [hs8_def, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]
        have hmem8 : ∀ a, s8.getMem a = s6.getMem a := fun a => by
          rw [hs8_def, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7]
        have hinv8 : HtInv s₀ ctrsHt s8 := hinv6.of_memEq hmem8
        have hr17 : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x24, .x25,
            .x28, .x29, .x30, .x31] s1 s7 := hr16.trans hregs7 (by decide) (by decide)
        have hr18 : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x24, .x25,
            .x28, .x29, .x30, .x31] s1 s8 := hr17.trans (regs_jal s7 _ _) (fun _ h => h) (by decide)
        have hs8_2 : s8.getReg .x2 = SP_INIT := by
          rw [hr18 .x2 (by decide), hregs1 .x2 (by decide), hsp]
        have hs8_3 : s8.getReg .x3 = BitVec.ofNat 64 l := by rw [hr18 .x3 (by decide), hs1_3]
        have hs8_9 : s8.getReg .x9 = BitVec.ofNat 64 l := by rw [hs8_r .x9 (by decide), hs7_9]
        have hs8_18 : s8.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
          rw [hr18 .x18 (by decide), hs1_18]
        have hs8_19 : s8.getReg .x19 = BitVec.ofNat 64 (htHeight l) := by
          rw [hr18 .x19 (by decide), hs1_19]
        have hs8_20 : s8.getReg .x20 = BitVec.ofNat 64 (remPos % 2 ^ htHeight l) := by
          rw [hr18 .x20 (by decide), hs1_20]
        have hs8_21 : s8.getReg .x21 = BitVec.ofNat 64 (htSigBase l) := by
          rw [hr18 .x21 (by decide), hregs1 .x21 (by decide), hs21]
        have hs8_24 : s8.getReg .x24 = BitVec.ofNat 64 (htL l) := by rw [hs8_r .x24 (by decide), hs7_24]
        have hs8_25 : s8.getReg .x25 = BitVec.ofNat 64 (htW l - 1) := by
          rw [hs8_r .x25 (by decide), hs7_25]
        have hvalidW : wotsValid l vHt := ((decodeWots_some_iff l wAns vHt).mp hdw).2
        have hsumV : (∑ i ∈ Finset.range (htL l), htVf vHt i) = htV l := htVf_sum hvalidW
        have hsigBound : htSigBase l + htL l + htHeight l ≤ TOTAL_NODES := htSigBase_bound l hllt
        have hdig8 : ∀ ci < htL l,
            (s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = htVf vHt ci := fun ci hci => by
          have hL23 : htL l ≤ 23 := by interval_cases l <;> decide
          have hci23 : ci < 23 := by omega
          have hgb : s8.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) =
              s5.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
            unfold MachineState.getByte; rw [hmem8, hmem6]
          rw [hgb]
          refine (hdig5 ⟨ci, hci23⟩ hci).trans ?_
          simp [htVf, hci23]
        have hvt := htVerTree_spec l (remPos / 2 ^ htHeight l) (htHeight l) (remPos % 2 ^ htHeight l)
          (htSigBase l) (htVf vHt) (sliceNodes nodes (htSigBase l) (htL l))
          (sliceNodes nodes (htSigBase l + htL l) (htHeight l))
          (by omega) hhl_ge (by omega) hleaf_lt (sliceNodes_len _ _ _) (sliceNodes_len _ _ _) hsigBound
          (fun ci hci => htVf_le hvalidW ci hci)
          s8 hpc8 hs8_9 hs8_18 hs8_19 hs8_20 hs8_21 hs8_24 hs8_25
          (by rw [hs8_2]; exact sp_init_al)
          (by rw [hs8_2, sp_init_toNat]; unfold MEMORY_BYTES; decide)
          (by rw [hs8_2]; exact sp_init_hi)
          hdig8
          (fun i hi => by
            have hi' : i < htL l := by have h := hi; rwa [sliceNodes_len] at h
            have hklt : htSigBase l + i < TOTAL_NODES := by omega
            rw [sliceNodes_getElem nodes (htSigBase l) (htL l) (by omega) i hi]
            exact hinv8.1.sigNodeAt hklt (hsig₀ ⟨htSigBase l + i, hklt⟩))
          (fun i hi => by
            have hi' : i < htHeight l := by have h := hi; rwa [sliceNodes_len] at h
            have hklt : htSigBase l + htL l + i < TOTAL_NODES := by omega
            rw [sliceNodes_getElem nodes (htSigBase l + htL l) (htHeight l) (by omega) i hi,
              sliceNodes_len nodes (htSigBase l) (htL l)]
            exact hinv8.1.sigNodeAt hklt (hsig₀ ⟨htSigBase l + htL l + i, hklt⟩))
        dsimp only at hvt
        rw [hsumV] at hvt
        have hPrep : Steps verifyImage (writeHash s2 wAns) (1 + 1 + kDw + 1 + 4 + 1)
            (1 + 1 + cDw + 1 + 4 + 1) s8 :=
          Steps.of_eq ((hDwAll.trans hstVt).trans hstJalVt) (by omega) (by omega)
        have hVtRun := SimRun.steps_then hPrep hvt
        have hvtle := htVt_steps_le l hllt
        let PhtTail : MachineState → Option Node → ExecCost → Prop := fun t res c =>
          InputsIntact s₀ t ∧
          c.steps ≤ 7 + 15000 * rem' ∧
          c.cycles ≤ 7 + 105000 * rem' ∧
          match res with
          | none => t.pc = VR_PC_ver_fail
          | some topRoot =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 307) ∧
              t.getReg .x23 = nodeLo0 topRoot ∧
              t.getReg .x24 = nodeLo1 topRoot
        refine (SimRun.bind hVtRun (m₂ := 7 + 15000 * rem') (P₂ := fun _ _ _ => PhtTail)
          (fun s9 nextRoot _ ⟨_, ⟨hpc9, hs9_14, hs9_15, hs9_16, hs9_21, hregs9, hmem9, _, _, _, _⟩, _, _⟩ _ => by
            have hpc9' : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 300) := by rw [hpc9, hs8_ra]; decide
            rw [hs8_2] at hmem9
            have hinv9 : HtInv s₀ ctrsHt s9 := hinv8.of_memEqOutside hmem9 htSafe_vt
            -- HtPost (7 steps)
            have hstPost : Steps verifyImage s9 7 7 _ :=
              symRun_reloc vrSymHtPost vrIndepHtPost hsubPost s9 hpc9' trivial
            set s10 := vrSymHtPost.res.st.toState s9
              (vrSymHtPost.res.pc.eval s9 + (0x1000#64 + BitVec.ofNat 64 (4 * 300) - 0x1000#64))
              with hs10_def
            have hregs10 : RegsPreserved [.x3, .x4, .x5, .x23, .x24, .x25] s9 s10 :=
              SymState.regsPreserved vrPresHtPost s9 _
            have hmem10 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil vrMemNilHtPost s9 _
            have hinv10 : HtInv s₀ ctrsHt s10 := hinv9.of_memEq hmem10
            have hs9_3 : s9.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs9 .x3 (by decide), hs8_3]
            have hs9_18 : s9.getReg .x18 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
              rw [hregs9 .x18 (by decide), hs8_18]
            have hs10_23 : s10.getReg .x23 = nodeLo0 nextRoot := by
              simp [s10, vrSymHtPost.res, RegFile.get, E.eval, hs9_14]
            have hs10_24 : s10.getReg .x24 = nodeLo1 nextRoot := by
              simp [s10, vrSymHtPost.res, RegFile.get, E.eval, hs9_15]
            have hs10_25 : s10.getReg .x25 = BitVec.ofNat 64 (nodeHiBit nextRoot) := by
              simp [s10, vrSymHtPost.res, RegFile.get, E.eval, hs9_16]
            have hs10_3 : s10.getReg .x3 = BitVec.ofNat 64 (l + 1) := by
              simp only [s10, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, BinOp.eval,
                hs9_3]
              rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
            have hs10_4 : s10.getReg .x4 = BitVec.ofNat 64 (remPos / 2 ^ htHeight l) := by
              simp only [s10, SymState.toState_getReg, vrSymHtPost.res, RegFile.get, E.eval, hs9_18]
            cases rem' with
            | zero =>
              have hl3 : l = 3 := by unfold D_LAYERS at hlrem; omega
              subst hl3
              have hpc10 : s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 307) := by
                simp only [s10, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval, hs9_3]
                decide
              unfold verifyHtLoop
              refine (SimRun.of_steps_val (some nextRoot) hstPost).conseq (m₂ := 7 + 15000 * 0)
                (by omega) ?_
              rintro t res c ⟨rfl, rfl, rfl⟩ _
              exact ⟨hinv10.1, by simp, by simp, hpc10, hs10_23, hs10_24⟩
            | succ rem'' =>
              have hlt4 : l + 1 < 4 := by unfold D_LAYERS at hlrem; omega
              have hslt : BitVec.slt (BitVec.ofNat 64 l + 1#64) 4#64 = true := by
                rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
                  show (4#64 : Word) = BitVec.ofNat 64 4 from rfl,
                  bv_ofNat_slt_small (a := l + 1) (b := 4) (by omega) (by decide)]
                simp [hlt4]
              have hpc10 : s10.pc = VR_PC_ver_ht_loop := by
                simp only [s10, SymState.toState_pc, vrSymHtPost.res, E.eval, CmpOp.eval, BinOp.eval,
                  hs9_3, hslt, ↓reduceIte]
                decide
              have htree_lt : remPos / 2 ^ htHeight l < 2 ^ 37 :=
                lt_of_le_of_lt (Nat.div_le_self _ _) hremPos
              have hrec := ih (l + 1) (remPos / 2 ^ htHeight l) nextRoot s10 (by omega) (by omega)
                htree_lt hpc10
                (by rw [hregs10 .x2 (by decide), hregs9 .x2 (by decide), hs8_2])
                hs10_3 hs10_4
                (by rw [hregs10 .x21 (by decide), hs9_21, htSigBase_step l hllt])
                hs10_23 hs10_24 hs10_25 hinv10
              refine (SimRun.steps_then hstPost hrec).conseq (m₂ := 7 + 15000 * (rem'' + 1)) le_rfl ?_
              rintro t res c ⟨c', ⟨htinp, hst', hcy', hmatch⟩, _, rfl⟩ _
              exact ⟨htinp, by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch⟩)).conseq
          (m₂ := 14960 + 15000 * rem') (by omega) ?_
        rintro t res c ⟨s9, nextRoot, cVt, cTail, ⟨cV, ⟨_, _, _, _, _, _, _, hstV, hcyV, _, _⟩, _, rfl⟩, _,
          ⟨htinp, hstT, hcyT, hmatch⟩, _, rfl⟩ _
        refine ⟨htinp, ?_, ?_, hmatch⟩
        · simp only [ExecCost.add] at *; omega
        · simp only [ExecCost.add] at *; omega)).conseq
      (m₂ := 15000 * (rem' + 1)) (by omega) ?_
    rintro t res cost ⟨sHash, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
      ⟨htinp, hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨htinp, ?_, ?_, hmatch⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES] at *; omega

/-! ============================================================================
    SECTION 9: Final PK Check & Hypertree Phase Wrapper
    ============================================================================ -/

/-- Final PK check (`0x14dc..0x14f4`) or immediate `ver_fail` when `htRes = none`. -/
private theorem verify_phase_pk (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (htRes : Option Node) (s : MachineState)
    (hinp : InputsIntact s₀ s)
    (hmatch : match htRes with
      | none => s.pc = VR_PC_ver_fail
      | some topRoot =>
          s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 307) ∧
          s.getReg .x23 = nodeLo0 topRoot ∧
          s.getReg .x24 = nodeLo1 topRoot) :
    SimRun verifyImage s
      (match htRes with
       | none => pure none
       | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none) 6
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles ≤ 6) := by
  have hsubPk0 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 307)) vrBlkPk0 :=
    CodeAt.sub codeAt_verifyTop 307 2 (by rw [verifyTopCode_len]; decide)
  have hsubPk1 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 309)) vrBlkPk1 :=
    CodeAt.sub codeAt_verifyTop 309 2 (by rw [verifyTopCode_len]; decide)
  have hsubOk : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 311)) vrBlkOk :=
    CodeAt.sub codeAt_verifyTop 311 2 (by rw [verifyTopCode_len]; decide)
  have hecallOk_code : verifyTopCode[313]? = some 0x00000073#32 := rfl
  have hpk0 : s.getMem 32#64 = pk.extractLsb' 0 64 := by
    rw [hinp 32#64 (by decide)]; simpa [LAYOUT_PK] using hpk₀ 0 (by decide)
  have hpk1 : s.getMem 40#64 = pk.extractLsb' 64 64 := by
    rw [hinp 40#64 (by decide)]; simpa [LAYOUT_PK] using hpk₀ 1 (by decide)
  cases htRes with
  | none =>
    refine (verFail_simRun s hmatch).conseq (m₂ := 6) (by omega) ?_
    rintro t res c ⟨rfl, hf, hx5, hx10, rfl⟩ _
    exact ⟨hf, hx5, by simp [hx10], by simp⟩
  | some topRoot =>
    obtain ⟨hpc, hs23, hs24⟩ := hmatch
    have hstPk0 : Steps verifyImage s 2 2 _ := symRun_reloc vrSymPk0 vrIndepPk0 hsubPk0 s hpc trivial
    set s1 := vrSymPk0.res.st.toState s
      (vrSymPk0.res.pc.eval s + (0x1000#64 + BitVec.ofNat 64 (4 * 307) - 0x1000#64)) with hs1_def
    have hregs1 : RegsPreserved [.x5] s s1 := SymState.regsPreserved vrPresPk0 s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilPk0 s _
    have hs1_24 : s1.getReg .x24 = nodeLo1 topRoot := by rw [hregs1 .x24 (by decide), hs24]
    have hpk1' : s1.getMem 40#64 = pk.extractLsb' 64 64 := by rw [hmem1, hpk1]
    by_cases hlo0 : nodeLo0 topRoot = pk.extractLsb' 0 64
    · have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 309) := by
        simp only [s1, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval, hs23, hpk0, hlo0,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        decide
      have hstPk1 : Steps verifyImage s1 2 2 _ := symRun_reloc vrSymPk1 vrIndepPk1 hsubPk1 s1 hpc1 trivial
      set s2 := vrSymPk1.res.st.toState s1
        (vrSymPk1.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 309) - 0x1000#64)) with hs2_def
      by_cases hlo1 : nodeLo1 topRoot = pk.extractLsb' 64 64
      · have hpk_eq : nodeLo topRoot = pk := (nodeLo_eq_iff topRoot pk).mpr ⟨hlo0, hlo1⟩
        simp only [hpk_eq, ↓reduceIte]
        have hpc2 : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 311) := by
          simp only [s2, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval, hs1_24, hpk1', hlo1,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          decide
        have hstOk : Steps verifyImage s2 2 2 _ := symRun_reloc vrSymOk vrIndepOk hsubOk s2 hpc2 trivial
        set s3 := vrSymOk.res.st.toState s2
          (vrSymOk.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 311) - 0x1000#64)) with hs3_def
        have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 313) := by
          simp only [s3, SymState.toState_pc, vrSymOk.res, E.eval]; decide
        have hOkSteps : Steps verifyImage s 6 6 s3 :=
          Steps.of_eq ((hstPk0.trans hstPk1).trans hstOk) rfl rfl
        refine (SimRun.of_steps_val (some ()) hOkSteps).conseq le_rfl ?_
        rintro t res c ⟨rfl, rfl, rfl⟩ _
        refine ⟨by rw [top_fetch_eq 313 _ hecallOk_code s3 hpc3, decode_ecall],
          by simp [s3, vrSymOk.res, RegFile.get, E.eval],
          by simp [s3, vrSymOk.res, RegFile.get, E.eval], by simp⟩
      · have hpk_ne : nodeLo topRoot ≠ pk := fun h => hlo1 ((nodeLo_eq_iff topRoot pk).mp h).2
        simp only [hpk_ne, ↓reduceIte]
        have hpc2 : s2.pc = VR_PC_ver_fail := by
          simp only [s2, SymState.toState_pc, vrSymPk1.res, E.eval, CmpOp.eval, hs1_24, hpk1',
            bne_iff_ne.mpr hlo1, ↓reduceIte]
          decide
        have hP01 : Steps verifyImage s 4 4 s2 := Steps.of_eq (hstPk0.trans hstPk1) rfl rfl
        refine (SimRun.steps_then hP01 (verFail_simRun s2 hpc2)).conseq (m₂ := 6) le_rfl ?_
        rintro t res c ⟨c', ⟨rfl, hf, hx5, hx10, rfl⟩, _, rfl⟩ _
        exact ⟨hf, hx5, by simp [hx10], by simp [ExecCost.add]⟩
    · have hpk_ne : nodeLo topRoot ≠ pk := fun h => hlo0 ((nodeLo_eq_iff topRoot pk).mp h).1
      simp only [hpk_ne, ↓reduceIte]
      have hpc1 : s1.pc = VR_PC_ver_fail := by
        simp only [s1, SymState.toState_pc, vrSymPk0.res, E.eval, CmpOp.eval, hs23, hpk0,
          bne_iff_ne.mpr hlo0, ↓reduceIte]
        decide
      refine (SimRun.steps_then hstPk0 (verFail_simRun s1 hpc1)).conseq (m₂ := 6) (by omega) ?_
      rintro t res c ⟨c', ⟨rfl, hf, hx5, hx10, rfl⟩, _, rfl⟩ _
      exact ⟨hf, hx5, by simp [hx10], by simp [ExecCost.add]⟩

/-- `ht_init` (`0x13f8`) + 4-layer hypertree loop + final PK check. -/
private theorem verify_tail_ht_pk (s₀ : MachineState) (pk : PublicKey)
    (nodes : Fin TOTAL_NODES → Node) (ctrsHt : Fin D_LAYERS → BitVec 24)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (nodes k))
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (pos : Nat) (hpos : pos < 2 ^ 37) (forestRoot : Node) (s : MachineState)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 250))
    (hsp : s.getReg .x2 = SP_INIT)
    (hs4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hs23 : s.getReg .x23 = nodeLo0 forestRoot)
    (hs24 : s.getReg .x24 = nodeLo1 forestRoot)
    (hs25 : s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit forestRoot))
    (hinv : HtInv s₀ ctrsHt s) :
    SimRun verifyImage s
      (do
        let topRes ← verifyHtLoop nodes ctrsHt D_LAYERS pos forestRoot
        match topRes with
        | none => pure none
        | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none)
      60008
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles ≤ 420008) := by
  have hsubInit : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 250)) vrBlkHtInit :=
    CodeAt.sub codeAt_verifyTop 250 2 (by rw [verifyTopCode_len]; decide)
  have hstI : Steps verifyImage s 2 2 _ := symRun_reloc vrSymHtInit vrIndepHtInit hsubInit s hpc trivial
  set s1 := vrSymHtInit.res.st.toState s
    (vrSymHtInit.res.pc.eval s + (0x1000#64 + BitVec.ofNat 64 (4 * 250) - 0x1000#64)) with hs1_def
  have hregs1 : RegsPreserved [.x3, .x21] s s1 := SymState.regsPreserved vrPresHtInit s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilHtInit s _
  have hpc1 : s1.pc = VR_PC_ver_ht_loop := by
    simp only [s1, SymState.toState_pc, vrSymHtInit.res, E.eval]; decide
  have hloop := verHt_loop s₀ nodes ctrsHt hsig₀ D_LAYERS 0 pos forestRoot s1 (by decide) (by simp)
    hpos hpc1
    (by rw [hregs1 .x2 (by decide), hsp])
    (by simp [s1, vrSymHtInit.res, RegFile.get, E.eval])
    (by rw [hregs1 .x4 (by decide), hs4])
    (by simp [s1, vrSymHtInit.res, RegFile.get, E.eval, htSigBase])
    (by rw [hregs1 .x23 (by decide), hs23])
    (by rw [hregs1 .x24 (by decide), hs24])
    (by rw [hregs1 .x25 (by decide), hs25])
    (hinv.of_memEq hmem1)
  let Ppk : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
    fetch verifyImage t = some (.base .ECALL) ∧
    t.getReg .x5 = 1#64 ∧
    (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
    cost.cycles ≤ 6
  refine (SimRun.steps_then hstI (SimRun.bind hloop (m₂ := 6) (P₂ := fun _ _ _ => Ppk)
    (fun s2 htRes _ ⟨hinp2, _, _, hmatch2⟩ _ =>
      verify_phase_pk s₀ pk hpk₀ htRes s2 hinp2 hmatch2))).conseq (m₂ := 60008)
    (by unfold D_LAYERS; omega) ?_
  rintro t idealOut c ⟨c', ⟨s2, htRes, c1, c2, ⟨_, _, hcy1, _⟩, _, ⟨hf, hx5, hout, hcy2⟩, _, rfl⟩, _,
    rfl⟩ _
  refine ⟨hf, hx5, hout, ?_⟩
  simp only [ExecCost.add, D_LAYERS] at hcy1 hcy2 ⊢; omega

/-! ============================================================================
    SECTION 10: Phases 1–3 — Tables, `H_msg`, `check_hmsg`, Ranks, BGS FTS
    ============================================================================ -/

private theorem ccap_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : CCapTableAt s) (hm : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1320 ∨ 0x1328 ≤ rng.1) : CCapTableAt t := by
  intro j hj
  rw [hm.getByte hal (ADDR_CCAP + BitVec.ofNat 64 j) (fun rng hrng => by
    have := hs rng hrng
    rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_small (n := 0x1320 + j) (by omega)]
    omega)]
  exact h j hj

private theorem dp_of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : BgsDpTableAt s) (hm : MemEqOutside ranges s t)
    (hal : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (hs : ∀ rng ∈ ranges, rng.2 ≤ 0x1400) : BgsDpTableAt t := by
  intro m hm7 rem hrem
  have hrem' : rem ≤ BGS_E := hrem
  unfold BGS_E at hrem'
  rw [hm.getHalfword hal (ADDR_DP + BitVec.ofNat 64 (32 * m + 2 * rem)) (fun rng hrng => by
    have := hs rng hrng
    rw [show ADDR_DP = BitVec.ofNat 64 0x1400 from rfl, bv_ofNat_add,
      bv_ofNat_toNat_small (n := 0x1400 + (32 * m + 2 * rem)) (by omega)]
    omega)]
  exact h m hm7 rem hrem

private theorem ccap_of_memEq {s t : MachineState} (h : CCapTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : CCapTableAt t := fun j hj => by
  unfold MachineState.getByte; rw [hm]; exact h j hj

private theorem dp_of_memEq {s t : MachineState} (h : BgsDpTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : BgsDpTableAt t := fun m hm7 rem hrem => by
  unfold MachineState.getHalfword; rw [hm]; exact h m hm7 rem hrem

private theorem htParams_of_memEq {s t : MachineState} (h : HtParamsTableAt s)
    (hm : ∀ a, t.getMem a = s.getMem a) : HtParamsTableAt t :=
  htParams_of_memEqOutside (ranges := []) h (fun a _ => hm a) (fun _ h => by simp at h)

private theorem writeHash_memEqOutside_dig (s : MachineState) (mAns : BitVec 256)
    (hs12 : s.getReg .x12 = ADDR_DIG) :
    MemEqOutside [(0x1240, 0x1260)] s (writeHash s mAns) := by
  apply writeHash_memEqOutside s mAns
  intro k hk addr haddr
  rw [hs12]
  have ha := haddr (0x1240, 0x1260) List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> intro heq <;> rw [heq] at ha <;> revert ha <;> decide

/-- Phase 2 (`0x1074..0x1098`): `check_hmsg` + `extract_ranks` + BGS init, then FTS and HT tail. -/
private theorem verify_phase2 (s₀ : MachineState) (pk : PublicKey) (p : ParsedSig) (mAns : BitVec 256)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k))
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (sH : MachineState)
    (hpcH : sH.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 29))
    (hspH : sH.getReg .x2 = SP_INIT)
    (hdigH : DigValid mAns sH)
    (hinvH : HtInv s₀ p.ctrsHt sH)
    (hccapH : CCapTableAt sH) (hdpH : BgsDpTableAt sH) :
    SimRun verifyImage sH
      (match decodeHMsg mAns with
       | none => pure none
       | some gd => do
           let forestRoot ← bgsVerifyFtsM gd p.nodes
           let topRes ← verifyHtLoop p.nodes p.ctrsHt D_LAYERS gd.pos.toNat forestRoot
           match topRes with
           | none => pure none
           | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none)
      83000
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles ≤ 530300) := by
  have hjalCh_code : verifyTopCode[29]? = some 0x714000ef#32 := rfl
  have hsubChk : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 30)) vrBlkHMsgChk :=
    CodeAt.sub codeAt_verifyTop 30 1 (by rw [verifyTopCode_len]; decide)
  have hjalEr_code : verifyTopCode[31]? = some 0x7a0000ef#32 := rfl
  have hsubInit : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 32)) vrBlkBgsInit :=
    CodeAt.sub codeAt_verifyTop 32 7 (by rw [verifyTopCode_len]; decide)
  have hdig0 : sH.getMem ADDR_DIG = hMsgW0 mAns := by
    have h := hdigH 0 (by decide); simp at h; exact h
  have hdig1 : sH.getMem (ADDR_DIG + 8#64) = hMsgW1 mAns := by
    have h := hdigH 1 (by decide); simp at h; exact h
  have hdig2 : sH.getMem (ADDR_DIG + 16#64) = hMsgW2 mAns := by
    have h := hdigH 2 (by decide); simp at h; exact h
  have hdig3 : sH.getMem (ADDR_DIG + 24#64) = hMsgW3 mAns := by
    have h := hdigH 3 (by decide); simp at h; exact h
  -- jal check_hmsg (1 step) + check_hmsg (≤ 35 steps)
  have hfJalCh : fetch verifyImage sH = some (.base (.JAL .x1 0x714#21)) := by
    rw [top_fetch_eq 29 _ hjalCh_code sH hpcH, decode_jal_bgs_chk]
  have hstJalCh := Steps.of_jal_ra hfJalCh
  set sC0 := (sH.setReg .x1 (sH.pc + 4#64)).setPC (sH.pc + signExtend21 0x714#21) with hsC0_def
  have hpcC0 : sC0.pc = VR_PC_bgs_check_hmsg := by
    change sH.pc + signExtend21 0x714#21 = _; rw [hpcH]; decide
  have hsC0_ra : sC0.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 30) := by
    rw [hsC0_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpcH]; decide
  have hmemC0 : ∀ a, sC0.getMem a = sH.getMem a := memEq_jal sH _ _
  obtain ⟨kCh, cCh, sC1, hkCh, hcCh, hstCh, hpcC1, hsC1_a0, hregsCh, hmemCh⟩ :=
    bgsCheckHMsg_spec codeAt_bgsCheckHMsg_verify mAns sC0 hpcC0
      (by rw [hmemC0]; exact hdig0) (by rw [hmemC0]; exact hdig2) (by rw [hmemC0]; exact hdig3)
  have hpcC1' : sC1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 30) := by rw [hpcC1, hsC0_ra]; decide
  -- HMsgChk (1 step): beqz a0, ver_fail
  have hstChk : Steps verifyImage sC1 1 1 _ :=
    symRun_reloc vrSymHMsgChk vrIndepHMsgChk hsubChk sC1 hpcC1' trivial
  set s7 := vrSymHMsgChk.res.st.toState sC1
    (vrSymHMsgChk.res.pc.eval sC1 + (0x1000#64 + BitVec.ofNat 64 (4 * 30) - 0x1000#64)) with hs7_def
  have hregs7 : RegsPreserved [] sC1 s7 := SymState.regsPreserved vrPresHMsgChk sC1 _
  have hmem7 : ∀ a, s7.getMem a = sH.getMem a := fun a =>
    (SymState.memEq_of_nil vrMemNilHMsgChk sC1 _ a).trans ((hmemCh a).trans (hmemC0 a))
  have hChkAll : Steps verifyImage sH (1 + kCh + 1) (1 + cCh + 1) s7 :=
    Steps.of_eq ((hstJalCh.trans hstCh).trans hstChk) (by omega) (by omega)
  cases hdm : decodeHMsg mAns with
  | none =>
    rw [hdm] at hsC1_a0
    have hsC1_a0' : sC1.getReg .x10 = 0#64 := by simpa using hsC1_a0
    have hpc7 : s7.pc = VR_PC_ver_fail := by
      simp only [s7, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0',
        beq_self_eq_true, ↓reduceIte]
      decide
    refine (SimRun.steps_then hChkAll (verFail_simRun s7 hpc7)).conseq (m₂ := 83000) (by omega) ?_
    rintro t res c ⟨c', ⟨rfl, hf, hx5, hx10, rfl⟩, _, rfl⟩ _
    exact ⟨hf, hx5, by simp [hx10], by simp [ExecCost.add]; omega⟩
  | some gd =>
    rw [hdm] at hsC1_a0
    have hsC1_a0' : sC1.getReg .x10 = 1#64 := by simpa using hsC1_a0
    have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 31) := by
      simp only [s7, SymState.toState_pc, vrSymHMsgChk.res, E.eval, CmpOp.eval, hsC1_a0',
        show (1#64 == 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
      decide
    -- jal extract_ranks (1 step) + extract_ranks (88 steps, 142 cycles)
    have hfJalEr : fetch verifyImage s7 = some (.base (.JAL .x1 0x7a0#21)) := by
      rw [top_fetch_eq 31 _ hjalEr_code s7 hpc7, decode_jal_bgs_er]
    have hstJalEr := Steps.of_jal_ra hfJalEr
    set s8 := (s7.setReg .x1 (s7.pc + 4#64)).setPC (s7.pc + signExtend21 0x7a0#21) with hs8_def
    have hpc8 : s8.pc = VR_PC_bgs_extract_ranks := by
      change s7.pc + signExtend21 0x7a0#21 = _; rw [hpc7]; decide
    have hs8_ra : s8.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 32) := by
      rw [hs8_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc7]; decide
    have hmem8 : ∀ a, s8.getMem a = sH.getMem a := fun a => (memEq_jal s7 _ _ a).trans (hmem7 a)
    obtain ⟨s9, hst9, hpc9, hranks9, hregs9, hmem9⟩ :=
      bgsExtractRanks_spec codeAt_bgsExtractRanks_verify mAns s8 hpc8
        (by rw [hmem8]; exact hdig2) (by rw [hmem8]; exact hdig3)
    have hpc9' : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 32) := by rw [hpc9, hs8_ra]; decide
    -- BgsInit (7 steps)
    have hstInit : Steps verifyImage s9 7 7 _ :=
      symRun_reloc vrSymBgsInit vrIndepBgsInit hsubInit s9 hpc9' trivial
    set s10 := vrSymBgsInit.res.st.toState s9
      (vrSymBgsInit.res.pc.eval s9 + (0x1000#64 + BitVec.ofNat 64 (4 * 32) - 0x1000#64)) with hs10_def
    have hregs10 : RegsPreserved [.x4, .x5, .x6, .x8, .x20, .x27] s9 s10 :=
      SymState.regsPreserved vrPresBgsInit s9 _
    have hmem10 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil vrMemNilBgsInit s9 _
    have hpc10 : s10.pc = VR_PC_ver_bgs_layer := by
      simp only [s10, SymState.toState_pc, vrSymBgsInit.res, E.eval]; decide
    have hm89 : ∀ a : Word, (a.toNat < 0x1330 ∨ 0x1340 ≤ a.toNat) → s9.getMem a = sH.getMem a :=
      fun a ha => (hmem9 a (fun rng hrng => by
        simp only [bgsExtractRanksMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
        subst hrng; exact ha)).trans (hmem8 a)
    have hdig9_0 : s9.getMem 4672#64 = hMsgW0 mAns := by
      rw [hm89 4672#64 (by decide)]; exact hdig0
    have hdig9_1 : s9.getMem 4680#64 = hMsgW1 mAns := by
      rw [hm89 4680#64 (by decide)]; exact hdig1
    have hsh27 : (27#64 : Word).toNat % 64 = 27 := rfl
    have hs10_4 : s10.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat := by
      simp only [s10, SymState.toState_getReg, vrSymBgsInit.res, RegFile.get, E.eval, BinOp.eval,
        hdig9_0, hsh27]
      rw [hMsgW0_shr27, (decodeHMsg_fields hdm).1]
    have hs10_27 : s10.getReg .x27 = hMsgW1 mAns := by
      simp only [s10, SymState.toState_getReg, vrSymBgsInit.res, RegFile.get, E.eval, hdig9_1]
    have hs10_8 : s10.getReg .x8 = BitVec.ofNat 64 (BGS_R - 1) := by
      simp [s10, vrSymBgsInit.res, RegFile.get, E.eval, BGS_R]
    have hs10_20 : s10.getReg .x20 = 0#64 := by
      simp [s10, vrSymBgsInit.res, RegFile.get, E.eval]
    -- memory invariants at s10
    have hinv8 : HtInv s₀ p.ctrsHt s8 := hinvH.of_memEq hmem8
    have hinv10 : HtInv s₀ p.ctrsHt s10 :=
      (hinv8.of_memEqOutside hmem9 htSafe_er).of_memEq hmem10
    have hal_er : ∀ rng ∈ bgsExtractRanksMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
      unfold bgsExtractRanksMem; decide
    have hccap10 : CCapTableAt s10 :=
      ccap_of_memEq (ccap_of_memEqOutside (ccap_of_memEq hccapH hmem8) hmem9 hal_er
        (by unfold bgsExtractRanksMem; decide)) hmem10
    have hdp10 : BgsDpTableAt s10 :=
      dp_of_memEq (dp_of_memEqOutside (dp_of_memEq hdpH hmem8) hmem9 hal_er
        (by unfold bgsExtractRanksMem; decide)) hmem10
    have hranks10 : RanksAt mAns s10 := fun idx => by
      unfold MachineState.getHalfword; rw [hmem10]; exact hranks9 idx
    have hnodes10 : ∀ k : Fin TOTAL_NODES, SigNodeAt s10 k.val (p.nodes k) := fun k =>
      hinv10.1.sigNodeAt k.isLt (hsig₀ k)
    have hr_H10 : RegsPreserved [.x1, .x4, .x5, .x6, .x7, .x8, .x10, .x11, .x20, .x27, .x28, .x29, .x30,
        .x31] sH s10 := by
      have a : RegsPreserved [.x1, .x5, .x6, .x7, .x10] sH sC1 :=
        (regs_jal sH _ _).trans hregsCh (by decide) (by decide)
      have b : RegsPreserved [.x1, .x5, .x6, .x7, .x10] sH s8 :=
        (a.trans hregs7 (fun _ h => h) (by simp)).trans (regs_jal s7 _ _) (fun _ h => h) (by decide)
      have c : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30, .x31] sH s9 :=
        b.trans hregs9 (by decide) (by decide)
      exact c.trans hregs10 (by decide) (by decide)
    have hfts := verBgsFts_simRun mAns gd hdm p.nodes s10 hpc10 hs10_4 hs10_8 hs10_20 hs10_27
      hnodes10 hccap10 hdp10 hranks10
    have hPreSteps : Steps verifyImage sH (1 + kCh + 1 + 1 + 88 + 7) (1 + cCh + 1 + 1 + 142 + 7) s10 :=
      Steps.of_eq (((hChkAll.trans hstJalEr).trans hst9).trans hstInit) (by omega) (by omega)
    let Ptail : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
      fetch verifyImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
      cost.cycles ≤ 420008
    refine (SimRun.steps_then hPreSteps (SimRun.bind hfts (m₂ := 60008) (P₂ := fun _ _ _ => Ptail)
      (fun s11 forestRoot _ ⟨hpc11, hs11_23, hs11_24, hs11_25, hrt11, hmt11, _, _⟩ _ =>
        verify_tail_ht_pk s₀ pk p.nodes p.ctrsHt hsig₀ hpk₀ gd.pos.toNat gd.pos.isLt forestRoot s11
          hpc11
          (by rw [hrt11 .x2 (by decide), hr_H10 .x2 (by decide), hspH])
          (by rw [hrt11 .x4 (by decide), hs10_4])
          hs11_23 hs11_24 hs11_25
          (hinv10.of_memEqOutside hmt11 htSafe_bgsLayer)))).conseq (m₂ := 83000) (by omega) ?_
    rintro t idealOut c ⟨c', ⟨s11, fr, c1, c2, ⟨_, _, _, _, _, _, _, hcy1⟩, _, ⟨hf, hx5, hout, hcy2⟩, _,
      rfl⟩, _, rfl⟩ _
    refine ⟨hf, hx5, hout, ?_⟩
    simp only [ExecCost.add] at hcy1 hcy2 ⊢; omega

/-- Master `SimRun` from an abstract initial state `s₀` (keeps `initialState` out of the kernel). -/
private theorem verify_simRun_aux (msg : Message) (pk : PublicKey) (p : ParsedSig) (v120 : BitVec 120)
    (s₀ : MachineState)
    (hpc₀ : s₀.pc = 0x1000#64)
    (hclear₀ : (s₀.getByte 3046#64).getLsbD 7 = false)
    (hsp₀ : s₀.getReg .x2 = SP_INIT)
    (hsig₀ : ∀ k : Fin TOTAL_NODES, SigNodeAt s₀ k.val (p.nodes k))
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (hmsg₀ : ∀ k < 4, s₀.getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * k)) = msg.extractLsb' (64 * k) 64)
    (hr₀ : s₀.getMem (BitVec.ofNat 64 LAYOUT_SIG) = p.r.extractLsb' 0 64 ∧
      s₀.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = p.r.extractLsb' 64 64)
    (hctrB₀ : ∀ j < 15, s₀.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j)) =
      v120.extractLsb' (8 * j) 8)
    (hfts : v120.extractLsb' 0 26 = p.ctrFts)
    (hht0 : (v120.extractLsb' 26 23).zeroExtend 64 = BitVec.ofNat 64 (p.ctrsHt ⟨0, by decide⟩).toNat)
    (hht1 : (v120.extractLsb' 49 23).zeroExtend 64 = BitVec.ofNat 64 (p.ctrsHt ⟨1, by decide⟩).toNat)
    (hht2 : (v120.extractLsb' 72 24).zeroExtend 64 = BitVec.ofNat 64 (p.ctrsHt ⟨2, by decide⟩).toNat)
    (hht3 : (v120.extractLsb' 96 24).zeroExtend 64 = BitVec.ofNat 64 (p.ctrsHt ⟨3, by decide⟩).toNat) :
    SimRun verifyImage s₀
      (do
        let hAns ← hQuery (wireHMsg p.ctrFts.toNat p.r msg)
        match decodeHMsg hAns with
        | none => pure none
        | some gd => do
            let forestRoot ← bgsVerifyFtsM gd p.nodes
            let topRes ← verifyHtLoop p.nodes p.ctrsHt D_LAYERS gd.pos.toNat forestRoot
            match topRes with
            | none => pure none
            | some topRoot => if nodeLo topRoot = pk then pure (some ()) else pure none)
      100000
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles + 1 ≤ C_LIMIT) := by
  -- (a) jal init_tables + init_tables (93 steps)
  have hjalIT : verifyTopCode[0]? = some 0x4b9000ef#32 := rfl
  have hfIT : fetch verifyImage s₀ = some (.base (.JAL .x1 0xcb8#21)) := by
    rw [top_fetch_eq 0 _ hjalIT s₀ (by rw [hpc₀]; decide), decode_jal_init_tables]
  have hstJIT := Steps.of_jal_ra hfIT
  set sA := (s₀.setReg .x1 (s₀.pc + 4#64)).setPC (s₀.pc + signExtend21 0xcb8#21) with hsA_def
  have hpcA : sA.pc = 0x1cb8#64 := by
    change s₀.pc + signExtend21 0xcb8#21 = _; rw [hpc₀]; decide
  have hraA : sA.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by
    rw [hsA_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc₀]
  obtain ⟨s1, hst1, hpc1, hccap1, hpar1, hregs1, hmem1⟩ :=
    VerifyPadding.startOK sA hpcA (by simpa [hsA_def,MachineState.getByte] using hclear₀)
  have hpc1' : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by rw [hpc1, hraA]; decide
  -- (b) jal bgs_build_dp + bgs_build_dp (≤ 6500 steps)
  have hjalDp : verifyTopCode[1]? = some 0x664000ef#32 := rfl
  have hfDp : fetch verifyImage s1 = some (.base (.JAL .x1 0x664#21)) := by
    rw [top_fetch_eq 1 _ hjalDp s1 hpc1', decode_jal_bgs_build_dp]
  have hstJDp := Steps.of_jal_ra hfDp
  set sB := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x664#21) with hsB_def
  have hpcB : sB.pc = VR_PC_bgs_build_dp := by
    change s1.pc + signExtend21 0x664#21 = _; rw [hpc1']; decide
  have hraB : sB.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by
    rw [hsB_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1']; decide
  have hccapB : CCapTableAt sB := ccap_of_memEq hccap1 (memEq_jal s1 _ _)
  obtain ⟨kDp, cDp, s2, hkDp, hcDp, hst2, hpc2, hdp2, hregs2, hmem2⟩ :=
    bgsBuildDp_spec codeAt_bgsBuildDp_verify sB hpcB hccapB
  have hpc2' : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by rw [hpc2, hraB]; decide
  -- (c) jal unpack_ctrs + unpack_ctrs (119 steps)
  have hjalUc : verifyTopCode[2]? = some 0x40d000ef#32 := rfl
  have hfUc : fetch verifyImage s2 = some (.base (.JAL .x1 0xc0c#21)) := by
    rw [top_fetch_eq 2 _ hjalUc s2 hpc2', decode_jal_unpack_ctrs]
  have hstJUc := Steps.of_jal_ra hfUc
  set sC := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 0xc0c#21) with hsC_def
  have hpcC : sC.pc = VR_PC_unpack_ctrs := by
    change s2.pc + signExtend21 0xc0c#21 = _; rw [hpc2']; decide
  have hraC : sC.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 3) := by
    rw [hsC_def, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc2']; decide
  have hinp1 : InputsIntact s₀ s1 :=
    ((InputsIntact.refl s₀).jal _ _).of_memEqOutside hmem1 (by unfold initTablesMem; decide)
  have hinpC : InputsIntact s₀ sC :=
    ((hinp1.jal _ _).of_memEqOutside hmem2 (by unfold bgsBuildDpMem; decide)).jal _ _
  obtain ⟨s3, hst3, hpc3, hregs3, hc0, hc1, hc2, hc3, hc4, hmem3⟩ :=
    unpackCtrs_spec codeAt_unpackCtrs_verify v120 sC hpcC (fun j hj => by
      rw [hinpC.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR + j))
        (by rw [bv_ofNat_toNat_small (by unfold LAYOUT_SIG OFF_CTR; omega)]
            unfold LAYOUT_SIG OFF_CTR; omega)]
      exact hctrB₀ j hj)
  have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 3) := by rw [hpc3, hraC]; decide
  have hinp3 : InputsIntact s₀ s3 := hinpC.of_memEqOutside hmem3 (by unfold unpackCtrsMem; decide)
  have hpar3 : HtParamsTableAt s3 := by
    have hB : HtParamsTableAt sB := htParams_of_memEq hpar1 (memEq_jal s1 _ _)
    have h2 := htParams_of_memEqOutside hB hmem2 (by unfold bgsBuildDpMem; decide)
    have hC : HtParamsTableAt sC := htParams_of_memEq h2 (memEq_jal s2 _ _)
    exact htParams_of_memEqOutside hC hmem3 (by unfold unpackCtrsMem; decide)
  have hctr3 : CtrsHtAt p.ctrsHt s3 := by
    have e1 : ADDR_CTRS + 8#64 = BitVec.ofNat 64 (0x1350 + 8 * (0 + 1)) := by decide
    have e2 : ADDR_CTRS + 16#64 = BitVec.ofNat 64 (0x1350 + 8 * (1 + 1)) := by decide
    have e3 : ADDR_CTRS + 24#64 = BitVec.ofNat 64 (0x1350 + 8 * (2 + 1)) := by decide
    have e4 : ADDR_CTRS + 32#64 = BitVec.ofNat 64 (0x1350 + 8 * (3 + 1)) := by decide
    rw [e1] at hc1; rw [e2] at hc2; rw [e3] at hc3; rw [e4] at hc4
    intro l
    change Fin 4 at l
    fin_cases l
    · exact hc1.trans hht0
    · exact hc2.trans hht1
    · exact hc3.trans hht2
    · exact hc4.trans hht3
  have hal_dp : ∀ rng ∈ bgsBuildDpMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by unfold bgsBuildDpMem; decide
  have hal_uc : ∀ rng ∈ unpackCtrsMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by unfold unpackCtrsMem; decide
  have hccap3 : CCapTableAt s3 := by
    have h2 := ccap_of_memEqOutside hccapB hmem2 hal_dp (by unfold bgsBuildDpMem; decide)
    have hC : CCapTableAt sC := ccap_of_memEq h2 (memEq_jal s2 _ _)
    exact ccap_of_memEqOutside hC hmem3 hal_uc (by unfold unpackCtrsMem; decide)
  have hdp3 : BgsDpTableAt s3 := by
    have hC : BgsDpTableAt sC := dp_of_memEq hdp2 (memEq_jal s2 _ _)
    exact dp_of_memEqOutside hC hmem3 hal_uc (by unfold unpackCtrsMem; decide)
  have hr03 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s₀ s3 := by
    have a : RegsPreserved [.x1, .x5, .x6, .x7] s₀ s1 := (regs_jal s₀ _ _).trans hregs1 (by decide) (by decide)
    have a' : RegsPreserved [.x1, .x5, .x6, .x7] s₀ sB := a.trans (regs_jal s1 _ _) (fun _ h => h) (by decide)
    have b : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s₀ s2 :=
      a'.trans hregs2 (by decide) (by decide)
    have b' : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s₀ sC :=
      b.trans (regs_jal s2 _ _) (fun _ h => h) (by decide)
    exact b'.trans hregs3 (fun _ h => h) (by decide)
  -- (d) HMsg0 block (25 steps) + H_msg ecall
  have hsubHM0 : CodeAt verifyImage (0x1000#64 + BitVec.ofNat 64 (4 * 3)) vrBlkHMsg0 :=
    CodeAt.sub codeAt_verifyTop 3 25 (by rw [verifyTopCode_len]; decide)
  have hecallHM_code : verifyTopCode[28]? = some 0x00000073#32 := rfl
  have hstHM0 : Steps verifyImage s3 25 25 _ := symRun_reloc vrSymHMsg0 vrIndepHMsg0 hsubHM0 s3 hpc3' trivial
  set s4 := vrSymHMsg0.res.st.toState s3
    (vrSymHMsg0.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 3) - 0x1000#64)) with hs4_def
  have hregs4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s3 s4 :=
    SymState.regsPreserved vrPresHMsg0 s3 _
  have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 28) := by
    simp only [s4, SymState.toState_pc, vrSymHMsg0.res, E.eval]; decide
  have hs4_5 : s4.getReg .x5 = 0#64 := by simp [s4, vrSymHMsg0.res, RegFile.get, E.eval]
  have hs4_10 : s4.getReg .x10 = ADDR_HBUF := by simp [s4, vrSymHMsg0.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by
    simp [s4, vrSymHMsg0.res, RegFile.get, E.eval]
  have hs4_12 : s4.getReg .x12 = ADDR_DIG := by simp [s4, vrSymHMsg0.res, RegFile.get, E.eval, ADDR_DIG]
  have hm4 : MemEqOutside [(0x1000, 0x1040)] s3 s4 := by
    apply SymState.memEqOutside
    intro kv hkv a ha
    have ha' := ha (0x1000, 0x1040) List.mem_cons_self
    simp only [vrSymHMsg0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; simp only [Addr.eval] at heq; rw [heq] at ha'; revert ha'; decide)
  have hfEcallHM : fetch verifyImage s4 = some (.base .ECALL) := by
    rw [top_fetch_eq 28 _ hecallHM_code s4 hpc4, decode_ecall]
  have hvalidHM : hashArgumentsValid s4 = true :=
    hashArgumentsValid_of s4 ADDR_HBUF ADDR_DIG 1 hs4_10 hs4_11 hs4_12 le_rfl (by decide) (by decide)
      (by decide) (by decide)
  have hctrW : s3.getMem 4944#64 = p.ctrFts.zeroExtend 64 := by rw [← hfts]; exact hc0
  have hqueryHM : hashInput s4 = wireHMsg p.ctrFts.toNat p.r msg := by
    rw [hashInput_eq_mkQuery s4 ADDR_HBUF 1 le_rfl hs4_10 hs4_11 (by decide) (by decide)]
    unfold wireHMsg
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval, BinOp.eval,
        BitVec.reduceEq, hctrW, hsh32, ↓reduceIte]
      exact pack_wireHMsg_w0 p.ctrFts
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 80#64 (by decide)]; simpa [LAYOUT_SIG] using hr₀.1
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 88#64 (by decide)]; simpa [LAYOUT_SIG] using hr₀.2
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 48#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 0 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 56#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 1 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 64#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 2 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
      rw [hinp3 72#64 (by decide)]; simpa [LAYOUT_MSG] using hmsg₀ 3 (by decide)
    · rw [show ADDR_HBUF + BitVec.ofNat 64 (8 * 7) = 0x1038#64 by decide]
      simp only [s4, SymState.toState_getMem, vrSymHMsg0.res, memEval, Addr.eval, E.eval,
        BitVec.reduceEq, Nat.reduceEqDiff, ↓reduceIte]
  have hinv4 : HtInv s₀ p.ctrsHt s4 := HtInv.of_memEqOutside ⟨hinp3, hpar3, hctr3⟩ hm4 htSafe_hbuf
  have hal_hbuf : ∀ rng ∈ [((0x1000 : Nat), (0x1040 : Nat))], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by decide
  have hccap4 : CCapTableAt s4 := ccap_of_memEqOutside hccap3 hm4 hal_hbuf (by decide)
  have hdp4 : BgsDpTableAt s4 := dp_of_memEqOutside hdp3 hm4 hal_hbuf (by decide)
  have hPre : Steps verifyImage s₀ (1 + 97 + 1 + kDp + 1 + 119 + 25) (1 + 142 + 1 + cDp + 1 + 119 + 25) s4 :=
    Steps.of_eq ((((((hstJIT.trans hst1).trans hstJDp).trans hst2).trans hstJUc).trans hst3).trans hstHM0)
      (by omega) (by omega)
  have hHMsgRun := SimRun.steps_then hPre (SimRun.of_hash hfEcallHM hs4_5 hvalidHM hqueryHM)
  let Ptail : MachineState → Option Unit → ExecCost → Prop := fun t idealOut cost =>
    fetch verifyImage t = some (.base .ECALL) ∧
    t.getReg .x5 = 1#64 ∧
    (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
    cost.cycles ≤ 530300
  refine (SimRun.bind hHMsgRun (m₂ := 83000) (P₂ := fun _ _ _ => Ptail)
    (fun sHash mAns _ ⟨_, ⟨hsHash_eq, _⟩, _, _⟩ _ => by
      subst hsHash_eq
      have hpcH : (writeHash s4 mAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 29) := by
        rw [writeHash_pc, hpc4]; decide
      have hspH : (writeHash s4 mAns).getReg .x2 = SP_INIT := by
        rw [writeHash_getReg, hregs4 .x2 (by decide), hr03 .x2 (by decide), hsp₀]
      have hwDig := writeHash_getMem_words s4 mAns
      rw [hs4_12] at hwDig
      have hdigH : DigValid mAns (writeHash s4 mAns) := by
        intro k hk
        have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hc with rfl | rfl | rfl | rfl
        · simpa using hwDig.1
        · exact hwDig.2.1
        · exact hwDig.2.2.1
        · exact hwDig.2.2.2
      have hmH := writeHash_memEqOutside_dig s4 mAns hs4_12
      have hal_dig : ∀ rng ∈ [((0x1240 : Nat), (0x1260 : Nat))], rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
        decide
      exact verify_phase2 s₀ pk p mAns hsig₀ hpk₀ (writeHash s4 mAns) hpcH hspH hdigH
        (hinv4.of_memEqOutside hmH htSafe_dig)
        (ccap_of_memEqOutside hccap4 hmH hal_dig (by decide))
        (dp_of_memEqOutside hdp4 hmH hal_dig (by decide)))).conseq (m₂ := 100000)
    (by omega) ?_
  rintro t idealOut cost ⟨sHash, mAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
    ⟨hf, hx5, hout, hcy2⟩, _, rfl⟩ _
  refine ⟨hf, hx5, hout, ?_⟩
  simp only [ExecCost.add, blocks_wireHMsg, ORACLE_QUERY_RISCV_CYCLES, C_LIMIT] at hcy2 ⊢
  omega

/-! ============================================================================
    SECTION 11: Entry Adapter, `verify_execSim` & Certificate Theorems
    ============================================================================ -/

private theorem vr_extractLsb'_extractLsb' {n : Nat} (x : BitVec n) (a b c d : Nat) (h : c + d ≤ b) :
    (x.extractLsb' a b).extractLsb' c d = x.extractLsb' (a + c) d := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and,
    show c + i < b by omega, Nat.add_assoc]

private theorem vr_zeroExtend_eq_ofNat {w : Nat} (y : BitVec w) :
    y.zeroExtend 64 = BitVec.ofNat 64 y.toNat := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.setWidth 64 y).toNat = (BitVec.ofNat 64 y.toNat).toNat
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem vr_setWidth24_toNat (y : BitVec 23) : (y.setWidth 24).toNat = y.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (lt_trans y.isLt (by decide))]

/-- Entry adapter from `initialState submission .verify` to the abstract-state master simulation. -/
private theorem verify_simRun (msg : Message) (pk : PublicKey) (sig : Bytes S_BYTES) :
    SimRun verifyImage (initialState submission .verify (msg, pk, sig)) (verifyIdeal (msg, pk, sig)) 100000
      (fun t idealOut cost =>
        fetch verifyImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        (if t.getReg .x10 = 0#64 then some () else none) = idealOut ∧
        cost.cycles + 1 ≤ C_LIMIT) := by
  have hbytes : ∀ i < S_BYTES, (initialState submission .verify (msg, pk, sig)).getByte
      (BitVec.ofNat 64 (LAYOUT_SIG + i)) = sig.extractLsb' (8 * i) 8 :=
    fun i hi => initialState_verify_sigBytes msg pk sig i hi
  have padRead : ((initialState submission .verify (msg,pk,sig)).getByte 3046#64).getLsbD 7 =
      sig.getLsbD 23735 := by
    have H := hbytes 2966 (by decide)
    change (initialState submission .verify (msg,pk,sig)).getByte 3046#64 = sig.extractLsb' 23728 8 at H
    rw [H,BitVec.getLsbD_extractLsb']; rfl
  unfold verifyIdeal
  dsimp only
  cases hdec : decodeSig sig with
  | none =>
    have bad : sig.getLsbD 23735 = true := by
      cases h : sig.getLsbD 23735 <;> simp [decodeSig,h] at hdec ⊢
    let s0 := initialState submission .verify (msg,pk,sig)
    have pc := initialState_verify_pc msg pk sig
    have hj : verifyTopCode[0]? = some 0x4b9000ef#32 := rfl
    have hf : fetch verifyImage s0 = some (.base (.JAL .x1 0xcb8#21)) := by
      rw [top_fetch_eq 0 _ hj s0 (by simpa [s0] using pc),decode_jal_init_tables]
    have hs := Steps.of_jal_ra hf
    let s1 := (s0.setReg .x1 (s0.pc+4#64)).setPC (s0.pc + signExtend21 0xcb8#21)
    have hpc1 : s1.pc=0x1cb8#64 := by change s0.pc + signExtend21 0xcb8#21 = _; dsimp only [s0]; rw [pc]; decide
    obtain ⟨u,hg,hgu,_,_⟩ := VerifyPadding.dispatch s1 hpc1
    have hbit : (s1.getByte 3046#64).getLsbD 7 = true := by
      simpa [s0,s1,MachineState.getByte] using padRead.trans bad
    simp only [hbit,↓reduceIte] at hgu
    refine (SimRun.steps_then (hs.trans hg) (verFail_simRun u hgu)).conseq (by decide) ?_
    rintro t result c ⟨cc,⟨rfl,halt,hx5,hx10,rfl⟩,_,rfl⟩ _
    refine ⟨halt,hx5,by simp [hx10],?_⟩
    decide
  | some p =>
    have hp := hdec
    have clearInput := pad_false_of_decode hp
    unfold decodeSig at hp
    simp only [clearInput, Bool.false_eq_true, ↓reduceIte] at hp
    injection hp with hp
    exact verify_simRun_aux msg pk p (sig.extractLsb' 23736 120) _
      (initialState_verify_pc msg pk sig) (padRead.trans (pad_false_of_decode hdec)) (initialState_verify_sp msg pk sig)
      (fun k => public_node_at _ sig p hbytes hdec k)
      (fun k hk => initialState_verify_pk msg pk sig k hk)
      (fun k hk => initialState_verify_msg msg pk sig k hk)
      (initialState_verify_sig_r msg pk sig hdec)
      (fun j hj => by
        rw [vr_extractLsb'_extractLsb' sig 23736 120 (8 * j) 8 (by omega),
          show LAYOUT_SIG + OFF_CTR + j = LAYOUT_SIG + (2967 + j) by unfold OFF_CTR; omega,
          show 23736 + 8 * j = 8 * (2967 + j) by omega]
        exact hbytes _ (by unfold S_BYTES; omega))
      (by subst hp; exact vr_extractLsb'_extractLsb' sig 23736 120 0 26 (by omega))
      (by subst hp
          exact (congrArg (BitVec.zeroExtend 64) (vr_extractLsb'_extractLsb' sig 23736 120 26 23 (by omega))).trans
            ((vr_zeroExtend_eq_ofNat _).trans (congrArg (BitVec.ofNat 64) (vr_setWidth24_toNat _).symm)))
      (by subst hp
          exact (congrArg (BitVec.zeroExtend 64) (vr_extractLsb'_extractLsb' sig 23736 120 49 23 (by omega))).trans
            ((vr_zeroExtend_eq_ofNat _).trans (congrArg (BitVec.ofNat 64) (vr_setWidth24_toNat _).symm)))
      (by subst hp
          exact (congrArg (BitVec.zeroExtend 64) (vr_extractLsb'_extractLsb' sig 23736 120 72 24 (by omega))).trans
            (vr_zeroExtend_eq_ofNat _))
      (by subst hp
          exact (congrArg (BitVec.zeroExtend 64) (vr_extractLsb'_extractLsb' sig 23736 120 96 24 (by omega))).trans
            (vr_zeroExtend_eq_ofNat _))

/-- Master exact lockstep simulation theorem for `verifyImage` under `CYCLE_LIMIT` fuel. -/
theorem verify_execSim (input : Input submission.sizes .verify) :
    ExecSim (fun e idealOut blks _calls =>
      (if e.exit = .success then some () else none) = idealOut ∧
      e.compressions = blks ∧
      e.cycles ≤ C_LIMIT)
      (Riscv.execute verifyImage CYCLE_LIMIT (initialState submission .verify input))
      (verifyIdeal input) := by
  rcases input with ⟨msg, pk, sig⟩
  refine (verify_simRun msg pk sig).halt (by decide : 100000 + 1 ≤ CYCLE_LIMIT) ?_
  intro t idealOut c ⟨hf, hx5, hout, hcy⟩ _
  refine ⟨hf, hx5, ?_, rfl, hcy⟩
  by_cases h0 : t.getReg .x10 = 0#64
  · simpa [h0] using hout
  · simpa [h0] using hout

/-! ### Exported `Certificate` Verification Requirements

Field lemmas for `Submission.run` are stated for an abstract `sub`, so no defeq check ever
unfolds the concrete RISC-V execution of `submission`. -/

private theorem run_verify_eval_fields (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    let e := evalWithAnswerFn h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input))
    (evalWithAnswerFn h (sub.run .verify input)).output = (if e.exit = .success then some () else none) ∧
    (evalWithAnswerFn h (sub.run .verify input)).compressions = e.compressions ∧
    (evalWithAnswerFn h (sub.run .verify input)).cycles = e.cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact ⟨rfl, rfl, rfl⟩

private theorem calls_run_verify (h : Hash) (sub : Submission) (input : Input sub.sizes .verify) :
    calls h (sub.run .verify input) =
      hashCalls h (Riscv.execute (sub.image .verify) CYCLE_LIMIT (initialState sub .verify input)) := by
  unfold Submission.run
  rw [Security.FiniteTable.calls_bind]
  simp only [Security.FiniteTable.calls_pure, Nat.add_zero]
  rfl

private theorem idealProgram_verify (input : Input submission.sizes .verify) :
    idealProgram .verify input = verifyIdeal input := rfl

private theorem image_verify : submission.image .verify = verifyImage := rfl

theorem verify_output (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).output =
      evalWithAnswerFn h (idealProgram .verify input) := by
  rw [(run_verify_eval_fields h submission input).1, image_verify, idealProgram_verify]
  exact ((verify_execSim input).eval h).1

theorem verify_compressions (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).compressions =
      compBlocks h (idealProgram .verify input) := by
  rw [(run_verify_eval_fields h submission input).2.1, image_verify, idealProgram_verify]
  exact ((verify_execSim input).eval h).2.1

theorem verify_calls (h : Hash) (input : Input submission.sizes .verify) :
    calls h (idealProgram .verify input) ≤ calls h (submission.run .verify input) := by
  rw [calls_run_verify, image_verify, idealProgram_verify]
  exact le_of_eq ((verify_execSim input).hashCalls_eq h).symm

theorem verify_cycles : submission.VerificationCycles 596400 := by
  intro h input
  rw [(run_verify_eval_fields h submission input).2.2, image_verify]
  exact ((verify_execSim input).eval h).2.2

theorem verify_compressionLimit : submission.VerificationCompressionLimit := by
  intro h input
  rw [verify_compressions h input, idealProgram_verify]
  have hle : compBlocks h (verifyIdeal input) ≤ VERIFY_MAX_BLOCKS :=
    compBlocks_verifyIdeal_le h input
  exact le_trans (Nat.mul_le_mul_left VERIFICATION_COMPRESSIONS_PER_BYTE_DENOMINATOR hle)
    verify_blocks_le

theorem verify_termination (h : Hash) (input : Input submission.sizes .verify) :
    (evalWithAnswerFn h (submission.run .verify input)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt (verify_cycles h input) (by decide)

end ShrincsGolfCandidate.Bgs4.Machine.VerifyProof
