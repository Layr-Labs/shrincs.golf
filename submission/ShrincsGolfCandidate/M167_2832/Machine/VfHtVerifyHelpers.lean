import ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
import ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
import ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers
import ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers

/-!
# `M167_2832` HT Verification Helpers (`VfHtVerifyHelpers.lean`)

Instruction-fetch lemmas for `CODE_ht_verify` (`0x2474`, 271 insns), header-packing
(`wireHWots`, `wireH`), `GoodDigest` tree/leaf bounds, `decodeHWotsCarry`/`divmod144`
and `auth0Reconstruct`/`u128_mul_add_merkle` bridges, WOTS buffer payload framing
(`wireWotsLeaf`), and HT chain/climb arithmetic helpers.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open scoped BigOperators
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
open ShrincsGolfCandidate.M167_2832.Machine.VfBgsVerifyHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Single-Instruction Fetch Lemmas for `CODE_ht_verify` (`0x2474`, 271 insns) -/

theorem hv_insn_69  : CODE_ht_verify[69]?  = some 0x00000073#32 := by decide
theorem hv_insn_76  : CODE_ht_verify[76]?  = some 0xd35fe0ef#32 := by decide
theorem hv_insn_103 : CODE_ht_verify[103]? = some 0x9dcff0ef#32 := by decide
theorem hv_insn_120 : CODE_ht_verify[120]? = some 0x19d0006f#32 := by decide
theorem hv_insn_144 : CODE_ht_verify[144]? = some 0xb71fe0ef#32 := by decide
theorem hv_insn_170 : CODE_ht_verify[170]? = some 0x00000073#32 := by decide
theorem hv_insn_171 : CODE_ht_verify[171]? = some 0x1f8000ef#32 := by decide
theorem hv_insn_221 : CODE_ht_verify[221]? = some 0x9edfe0ef#32 := by decide
theorem hv_insn_222 : CODE_ht_verify[222]? = some 0x2c4000ef#32 := by decide
theorem hv_insn_270 : CODE_ht_verify[270]? = some 0x00008067#32 := by decide
theorem hv_zloop_eq : (CODE_ht_verify.drop 108).take 3 = CODE_zeroLoop := by decide

/-! ### Code of the repeated nodes and chain-source dispatcher

A leaf is hashed `1 + htLeafExtra ly` times via `rep_sel` (`hout_nodem` or `rep_nodem`).
A climb node is hashed `1 + htNodeExtra ly k ∈ {1, 2, 3}` times via `rep_sel_climb`
(`hout_nodem`, `rep_nodem`, or `rep_nodem2`).
Chain-source selection dispatches through `hv_pick_ch` (`s1a`, `s1b`, or regular chain). -/

structure HvRepCode (image : Image) (base : Word) : Prop where
  rep : RepAt image (base + 0x4bc#64)
  rep2 : Rep2At image (base + 0x5ac#64)
  sel : CodeAt image (base + 0x4a4#64) CODE_rep_sel
  selClimb : CodeAt image (base + 0x63c#64) CODE_VF_rep_sel_climb
  red : CodeAt image (base - 0x12d4#64) CODE_hout_nodem
  pickCh : CodeAt image (base + 0xb7c#64) CODE_VF_hv_pick_ch

theorem hvRepCode_VF : HvRepCode verifyImage 0x2474#64 :=
  ⟨codeAt_VF_rep_nodem,
   codeAt_VF_rep2_nodem,
   codeAt_VF_rep_sel,
   codeAt_VF_rep_sel_climb,
   codeAt_VF_hout_nodem,
   codeAt_VF_hv_pick_ch⟩

/-! ### Header Packing (`wireHWots` and `wireH`) -/

theorem packHdr0_hHt_rv64 (ly idx h : Nat) (hly : ly < 16) (hidx : idx < 4096) (hh : h < 32) :
    (((512#64 ||| (BitVec.ofNat 64 ly <<< 12)) ||| (BitVec.ofNat 64 idx <<< 16)) |||
      (BitVec.ofNat 64 h <<< 28)) = packHdr0 0 KIND_H_HT ly idx h 0 0 := by
  have hm := packHdr0_or_fields 0 KIND_H_HT ly idx h 0 (by decide) (by decide) hly hidx hh (by decide)
  simpa [KIND_H_HT, show (0#64 ||| (2#64 <<< 8) : Word) = 512#64 from rfl] using hm

theorem wireHWots_hdr0_rv64 (ly lf ctr : Nat) (left right : Node)
    (hly : ly < 16) (hlf : lf < 4096) (hctr : ctr < 2 ^ 24) :
    (((((4#64 ||| (BitVec.ofNat 64 ly <<< 8)) ||| (BitVec.ofNat 64 lf <<< 12)) |||
        (BitVec.ofNat 64 ctr <<< 24)) |||
        (BitVec.ofNat 64 (nodeHiBit left) <<< 48)) |||
        (BitVec.ofNat 64 (nodeHiBit right) <<< 49)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (ly % 16) * 2 ^ 8 + (lf % 4096) * 2 ^ 12 +
        (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit left * 2 ^ 48 + nodeHiBit right * 2 ^ 49) := by
  have hhl : nodeHiBit left < 2 := nodeHiBit_lt2 left
  have hhr : nodeHiBit right < 2 := nodeHiBit_lt2 right
  have h1 : (4#64 : Word) ||| (BitVec.ofNat 64 ly <<< 8) = BitVec.ofNat 64 (4 + ly * 2 ^ 8) :=
    bv_or_shift_eq_add (by decide) (by decide) (by omega)
  have h2 : BitVec.ofNat 64 (4 + ly * 2 ^ 8) ||| (BitVec.ofNat 64 lf <<< 12) =
      BitVec.ofNat 64 (4 + ly * 2 ^ 8 + lf * 2 ^ 12) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  have h3a : 4 + ly * 2 ^ 8 + lf * 2 ^ 12 < 2 ^ 24 := by omega
  have h3b : ctr * 2 ^ 24 < 2 ^ 64 := by
    have h48 : (2 : Nat) ^ 24 * 2 ^ 24 = 2 ^ 48 := by rw [← pow_add]
    have h1 := Nat.mul_lt_mul_of_pos_right hctr (by positivity : 0 < 2 ^ 24)
    have h2 : (2 : Nat) ^ 48 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  have h3 := bv_or_shift_eq_add h3a (by decide) h3b
  have h4a : 4 + ly * 2 ^ 8 + lf * 2 ^ 12 + ctr * 2 ^ 24 < 2 ^ 48 := by
    have h48 : (2 : Nat) ^ 24 * 2 ^ 24 = 2 ^ 48 := by rw [← pow_add]
    have hle : (ctr + 1) * 2 ^ 24 ≤ 2 ^ 24 * 2 ^ 24 := Nat.mul_le_mul_right _ hctr
    have hexp : (ctr + 1) * 2 ^ 24 = ctr * 2 ^ 24 + 2 ^ 24 := by ring
    omega
  have h4b : nodeHiBit left * 2 ^ 48 < 2 ^ 64 := by
    have h1 := Nat.mul_lt_mul_of_pos_right hhl (by positivity : 0 < 2 ^ 48)
    have h2 : 2 * 2 ^ 48 ≤ 2 ^ 64 := by norm_num
    linarith
  have h4 := bv_or_shift_eq_add h4a (by decide) h4b
  have h5a : 4 + ly * 2 ^ 8 + lf * 2 ^ 12 + ctr * 2 ^ 24 + nodeHiBit left * 2 ^ 48 < 2 ^ 49 := by
    have h49 : (2 : Nat) ^ 49 = 2 ^ 48 + 2 ^ 48 := by rw [pow_succ]; ring
    have hle : nodeHiBit left * 2 ^ 48 ≤ 2 ^ 48 := by
      rcases (show nodeHiBit left = 0 ∨ nodeHiBit left = 1 by omega) with h | h <;> simp [h]
    omega
  have h5b : nodeHiBit right * 2 ^ 49 < 2 ^ 64 := by
    have h1 := Nat.mul_lt_mul_of_pos_right hhr (by positivity : 0 < 2 ^ 49)
    have h2 : 2 * 2 ^ 49 ≤ 2 ^ 64 := by norm_num
    linarith
  have h5 := bv_or_shift_eq_add h5a (by decide) h5b
  rw [h1, h2, h3, h4, h5]
  apply congrArg (BitVec.ofNat 64)
  rw [Nat.mod_eq_of_lt hly, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hctr]

/-! ### `GoodDigest` HT Bounds and Tree-Index Shift -/

theorem gd_posNat_lt (gd : GoodDigest) : gd.posNat < 2 ^ 38 := by
  have h0 := gd.lf0.isLt; have h1 := gd.lf1.isLt; have h2 := gd.lf2.isLt; have h3 := gd.lf3.isLt
  simp only [htN] at h0 h1 h2 h3
  simp only [GoodDigest.posNat, GoodDigest.htPos, htPosToNat]
  omega

theorem gd_htLeafAt_lt_htN (gd : GoodDigest) {ly : Nat} (hly : ly < 4) :
    gd.htLeafAt ly < htN ly := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl
  · exact gd.lf0.isLt
  · exact gd.lf1.isLt
  · exact gd.lf2.isLt
  · exact gd.lf3.isLt

theorem gd_htLeafAt_lt_pow (gd : GoodDigest) {ly : Nat} (hly : ly < 4) :
    gd.htLeafAt ly < 2 ^ (htHeight ly) := by
  have hlt := gd_htLeafAt_lt_htN gd hly
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
    (simp only [htN, htHeight] at hlt ⊢; omega)

theorem gd_htTree_3 (gd : GoodDigest) : htTree 3 gd.posNat = 0 := by
  have h := gd_posNat_lt gd
  simp only [htTree, htBitOffset, htHeight]
  exact Nat.div_eq_of_lt h

theorem gd_htTree_eq_shr (gd : GoodDigest) {ly : Nat} (hly : ly < 4) :
    BitVec.ofNat 64 gd.posNat >>>
      ((BitVec.ofNat 64 (htHeight ly) + BitVec.ofNat 64 (htBitOffset ly)).toNat % 64) =
    BitVec.ofNat 64 (htTree ly gd.posNat) := by
  have hpos := gd_posNat_lt gd
  have hsh : (BitVec.ofNat 64 (htHeight ly) + BitVec.ofNat 64 (htBitOffset ly)).toNat % 64 =
      htBitOffset ly + htHeight ly := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  rw [hsh, bv_shr_ofNat_eq gd.posNat (htBitOffset ly + htHeight ly) (by omega)]
  rfl

theorem htTree_lt_pow64 (gd : GoodDigest) (ly : Nat) : htTree ly gd.posNat < 2 ^ 64 :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans (gd_posNat_lt gd) (by decide))

/-! ### `decodeHWotsCarry` ↔ `divmod144` & `auth0Reconstruct` ↔ `u128_mul_add_merkle` -/

theorem hWotsX144_eq_words (wa : BitVec 256) :
    hWotsX144 wa =
      (wa.extractLsb' 0 64).toNat +
      (wa.extractLsb' 64 64).toNat * 2 ^ 64 +
      ((wa.extractLsb' 128 64).toNat % 2 ^ 16) * 2 ^ 128 := by
  unfold hWotsX144
  have h0 : (wa.extractLsb' 0 64).toNat = wa.toNat % 2 ^ 64 := by
    simp [BitVec.extractLsb'_toNat]
  have h1 : (wa.extractLsb' 64 64).toNat = (wa.toNat / 2 ^ 64) % 2 ^ 64 := by
    simp [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have h2 : (wa.extractLsb' 128 64).toNat % 2 ^ 16 = (wa.toNat / 2 ^ 128) % 2 ^ 16 := by
    simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    have h64 : (2 : Nat) ^ 64 = 2 ^ 16 * 2 ^ 48 := by rw [← pow_add]
    rw [h64, Nat.mod_mul_right_mod]
  have h144 : (wa.extractLsb' 0 144).toNat = wa.toNat % 2 ^ 144 := by
    simp [BitVec.extractLsb'_toNat]
  rw [h0, h1, h2, h144]
  have p128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have p144 : (2 : Nat) ^ 144 = 2 ^ 128 * 2 ^ 16 := by rw [← pow_add]
  have s1 := Nat.div_add_mod wa.toNat (2 ^ 64)
  have s2 := Nat.div_add_mod (wa.toNat / 2 ^ 64) (2 ^ 64)
  have s3 := Nat.div_add_mod (wa.toNat / 2 ^ 128) (2 ^ 16)
  have hdiv128 : wa.toNat / 2 ^ 128 = (wa.toNat / 2 ^ 64) / 2 ^ 64 := by
    rw [p128, Nat.div_div_eq_div_mul]
  have hdecomp : wa.toNat =
      (wa.toNat % 2 ^ 64 + ((wa.toNat / 2 ^ 64) % 2 ^ 64) * 2 ^ 64 +
        ((wa.toNat / 2 ^ 128) % 2 ^ 16) * 2 ^ 128) +
      ((wa.toNat / 2 ^ 128) / 2 ^ 16) * 2 ^ 144 := by
    rw [hdiv128] at s3 ⊢; rw [p144]
    calc wa.toNat = 2 ^ 64 * (wa.toNat / 2 ^ 64) + wa.toNat % 2 ^ 64 := s1.symm
      _ = 2 ^ 64 * (2 ^ 64 * ((wa.toNat / 2 ^ 64) / 2 ^ 64) + (wa.toNat / 2 ^ 64) % 2 ^ 64) +
            wa.toNat % 2 ^ 64 := by rw [s2]
      _ = wa.toNat % 2 ^ 64 + ((wa.toNat / 2 ^ 64) % 2 ^ 64) * 2 ^ 64 +
            ((wa.toNat / 2 ^ 64) / 2 ^ 64) * 2 ^ 128 := by rw [p128]; ring
      _ = wa.toNat % 2 ^ 64 + ((wa.toNat / 2 ^ 64) % 2 ^ 64) * 2 ^ 64 +
            (2 ^ 16 * (((wa.toNat / 2 ^ 64) / 2 ^ 64) / 2 ^ 16) +
              ((wa.toNat / 2 ^ 64) / 2 ^ 64) % 2 ^ 16) * 2 ^ 128 := by rw [s3]
      _ = _ := by ring
  have hlt : wa.toNat % 2 ^ 64 + ((wa.toNat / 2 ^ 64) % 2 ^ 64) * 2 ^ 64 +
      ((wa.toNat / 2 ^ 128) % 2 ^ 16) * 2 ^ 128 < 2 ^ 144 := by
    have a0 := Nat.mod_lt wa.toNat (by positivity : 0 < 2 ^ 64)
    have a1 := Nat.mod_lt (wa.toNat / 2 ^ 64) (by positivity : 0 < 2 ^ 64)
    have a2 := Nat.mod_lt (wa.toNat / 2 ^ 128) (by positivity : 0 < 2 ^ 16)
    have hlo : wa.toNat % 2 ^ 64 + ((wa.toNat / 2 ^ 64) % 2 ^ 64) * 2 ^ 64 < 2 ^ 128 := by
      have : (((wa.toNat / 2 ^ 64) % 2 ^ 64) + 1) * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 := Nat.mul_le_mul_right _ a1
      linarith [a0, p128]
    have : (((wa.toNat / 2 ^ 128) % 2 ^ 16) + 1) * 2 ^ 128 ≤ 2 ^ 16 * 2 ^ 128 := Nat.mul_le_mul_right _ a2
    linarith [hlo, p144]
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem div_lt_khit_iff (ly X : Nat) :
    X / N_HTX ly < K_HIT_144 * htCarryT ly ↔ X < K_HIT_144 * htCarryT ly * N_HTX ly := by
  rw [Nat.div_lt_iff_lt_mul (nHtx_pos ly)]

theorem div_nhtx_lt_pow64 (ly X : Nat) (hX : X < 2 ^ 144) : X / N_HTX ly < 2 ^ 64 := by
  have hge : 2 ^ 80 ≤ N_HTX ly := by
    rcases ly with _ | _ | _ | _ | k <;> (simp only [N_HTX, N_HTX_0, N_HTX_2]; norm_num)
  have hmul : 2 ^ 64 * 2 ^ 80 = 2 ^ 144 := by rw [← pow_add]
  exact Nat.div_lt_of_lt_mul (by
    calc X < 2 ^ 144 := hX
      _ = 2 ^ 64 * 2 ^ 80 := hmul.symm
      _ ≤ 2 ^ 64 * N_HTX ly := Nat.mul_le_mul_left _ hge
      _ = N_HTX ly * 2 ^ 64 := Nat.mul_comm _ _)

theorem khit_mul_carryT_lt_pow64 (ly : Nat) : K_HIT_144 * htCarryT ly < 2 ^ 64 := by
  rcases ly with _ | _ | _ | _ | k <;> (simp only [K_HIT_144, htCarryT]; decide)

theorem htCarryT_lt_pow64 (ly : Nat) : htCarryT ly < 2 ^ 64 := by
  rcases ly with _ | _ | _ | _ | k <;> (simp only [htCarryT]; decide)

theorem htMaxCtr_lt_pow24 (ly : Nat) : htMaxCtr ly < 2 ^ 24 := by
  rcases ly with _ | _ | _ | _ | k <;> (simp only [htMaxCtr]; decide)

theorem auth0Rem_fit {ly rem carry : Nat} (hly : ly < 4)
    (hrem : rem < htAuth0HiRadix ly * 2 ^ 104) (hcarry : carry < htCarryT ly) :
    rem * htCarryT ly + carry < 2 ^ 128 := by
  have hprod : htAuth0HiRadix ly * 2 ^ 104 * htCarryT ly ≤ 2 ^ 128 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [htAuth0HiRadix, htCarryT]; norm_num)
  have h1 : (rem + 1) * htCarryT ly ≤ htAuth0HiRadix ly * 2 ^ 104 * htCarryT ly :=
    Nat.mul_le_mul_right _ hrem
  have h2 : (rem + 1) * htCarryT ly = rem * htCarryT ly + htCarryT ly := by ring
  omega

/-! ### WOTS+C Buffer Framing (`ADDR_WBUF = 0x1600`, `wireWotsLeaf`) -/

/-- `ends` (`length ≤ 22`) stored as 16-byte `(lo0, lo1)` entries at `ADDR_WBUF + 16 + 16*i`,
    with all remaining u64 words up to `ADDR_WBUF + 384` zeroed. -/
def WotsEndsInBuf (s : MachineState) (ends : List Node) : Prop :=
  (∀ i (hi : i < ends.length),
    s.getMem (ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * i)) = nodeLo0 ends[i] ∧
    s.getMem (ADDR_WBUF + BitVec.ofNat 64 (24 + 16 * i)) = nodeLo1 ends[i]) ∧
  (∀ j, 2 + 2 * ends.length ≤ j → j < 48 →
    s.getMem (ADDR_WBUF + BitVec.ofNat 64 (8 * j)) = 0#64)

theorem wotsEndsInBuf_of_zero {s : MachineState}
    (hz : ∀ j, 0x1600 ≤ j → j < 0x1780 → j % 8 = 0 → s.getMem (BitVec.ofNat 64 j) = 0#64) :
    WotsEndsInBuf s [] := by
  refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun j hj1 hj2 => ?_⟩
  have haddr : ADDR_WBUF + BitVec.ofNat 64 (8 * j) = BitVec.ofNat 64 (0x1600 + 8 * j) := by
    rw [show ADDR_WBUF = BitVec.ofNat 64 0x1600 from rfl, bv_ofNat_add]
  rw [haddr]
  exact hz (0x1600 + 8 * j) (by omega) (by omega) (by omega)

theorem wotsBuf_hashInput_eq_wireWotsLeaf (s : MachineState) (ly tree lf : Nat) (ends : List Node)
    (hlen : ends.length ≤ 22)
    (ha0 : s.getReg .x10 = ADDR_WBUF)
    (ha1 : s.getReg .x11 = 384#64)
    (hw0 : s.getMem ADDR_WBUF = packHdr0 0 KIND_WOTS_LEAF ly lf 0 0 (hiMaskOf ends))
    (hw1 : s.getMem (ADDR_WBUF + 8#64) = BitVec.ofNat 64 tree)
    (hbuf : WotsEndsInBuf s ends) :
    hashInput s = wireWotsLeaf ly tree lf ends := by
  unfold wireWotsLeaf wireCircuit
  apply hashInput_eq_mkQuery s ADDR_WBUF 6 (by decide) _ ha0 ha1 (by decide) (by decide)
  intro j hj
  rcases j with _ | _ | k
  · simpa [TAG_CIRCUIT] using hw0
  · simpa using hw1
  · simp only [show ¬(k + 2 = 0) by omega, show ¬(k + 2 = 1) by omega, ↓reduceIte,
      show k + 2 - 2 = k by omega]
    unfold nodesPayloadWord
    by_cases hk : k / 2 < ends.length
    · rw [List.getElem?_eq_getElem hk]; dsimp only
      have hpair := hbuf.1 (k / 2) hk
      by_cases hev : k % 2 = 0
      · rw [if_pos hev]
        have haddr : ADDR_WBUF + BitVec.ofNat 64 (8 * (k + 2)) =
            ADDR_WBUF + BitVec.ofNat 64 (16 + 16 * (k / 2)) := by
          congr 1; congr 1; omega
        rw [haddr]; exact hpair.1
      · rw [if_neg hev]
        have haddr : ADDR_WBUF + BitVec.ofNat 64 (8 * (k + 2)) =
            ADDR_WBUF + BitVec.ofNat 64 (24 + 16 * (k / 2)) := by
          congr 1; congr 1; omega
        rw [haddr]; exact hpair.2
    · rw [List.getElem?_eq_none (by omega)]; dsimp only
      exact hbuf.2 (k + 2) (by omega) (by omega)

/-! ### HT Chain & Climb Indexing / Cost Helpers -/

theorem htChainNarrOff_eq (ly : Nat) (hly : ly < 4) : htChainNarrOff ly = 8 + htChainOff ly := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

theorem htMerkleNarrOff_eq (ly : Nat) (hly : ly < 4) : htMerkleNarrOff ly = 133 + htMerkleOff ly := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

theorem htVerifyChainsM_acc (ly tree lf s1a s1b chainOff : Nat) (wdigs : WotsDigits) (p : ParsedSig) :
    ∀ rem c off acc,
      htVerifyChainsM ly tree lf s1a s1b chainOff wdigs p rem c off acc =
        (fun tail => acc.reverse ++ tail) <$>
          htVerifyChainsM ly tree lf s1a s1b chainOff wdigs p rem c off [] := by
  intro rem
  induction rem with
  | zero => intro c off acc; simp [htVerifyChainsM]
  | succ rem ih =>
    intro c off acc
    simp only [htVerifyChainsM, map_bind]
    congr 1; funext e
    rw [ih (c + 1) _ (e :: acc), ih (c + 1) _ [e]]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind]
    congr 1; funext x; simp [List.append_assoc]

theorem wotsValid_sum_range {ly : Nat} {v : WotsDigits} (hv : wotsValid ly v) :
    (∑ c ∈ Finset.range (htL ly), wotsNat v c) = htV ly := by
  have h22 : htL ly ≤ 22 := htL_le_22 ly
  have hsum : wotsSum v = ∑ i ∈ Finset.range 22, wotsNat v i := by
    unfold wotsSum
    have h1 : (∑ i : Fin 22, (v i).val) = ∑ i : Fin 22, wotsNat v i.val := by
      apply Finset.sum_congr rfl; intro i _; simp [wotsNat, i.isLt]
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => wotsNat v i) 22]
  have hsplit : (∑ i ∈ Finset.range 22, wotsNat v i) =
      (∑ i ∈ Finset.range (htL ly), wotsNat v i) +
      (∑ i ∈ Finset.range (22 - htL ly), wotsNat v (htL ly + i)) := by
    conv_lhs => rw [show (22 : Nat) = htL ly + (22 - htL ly) by omega, Finset.sum_range_add]
  have hzero : (∑ i ∈ Finset.range (22 - htL ly), wotsNat v (htL ly + i)) = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have hi' := Finset.mem_range.mp hi
    unfold wotsNat; rw [dif_pos (by omega)]
    exact hv.2.1 ⟨htL ly + i, by omega⟩ (by dsimp; omega)
  have htot := hv.2.2
  rw [hsum, hsplit, hzero, Nat.add_zero] at htot
  exact htot

theorem wotsValid_digit_lt {ly : Nat} {v : WotsDigits} (hv : wotsValid ly v) {c : Nat} (hc : c < htL ly) :
    wotsNat v c < htW ly := by
  have h22 : c < 22 := lt_of_lt_of_le hc (htL_le_22 ly)
  unfold wotsNat; rw [dif_pos h22]; exact hv.1 ⟨c, h22⟩

theorem htChains_sum_succ (v : WotsDigits) (c rem : Nat) :
    (∑ j ∈ Finset.range (rem + 1), wotsNat v (c + j)) =
      wotsNat v c + ∑ j ∈ Finset.range rem, wotsNat v (c + 1 + j) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.add_zero]
  rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  congr 1; omega

/-- Number of hashed Merkle climb iterations in `hv_mk_loop` for HT layer `ly ∈ 0..3`. -/
def htClimbN (ly : Nat) : Nat := if ly = 3 then 9 else htHeight ly - 1

/-- Second calls in the `n` last climb steps of layer `ly`. -/
def htClimbEx (ly : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => htNodeExtra ly (htClimbN ly - (n + 1)) + htClimbEx ly n

private def rsA : List (BitVec 32) := CODE_rep_sel.take 2
private def rsC : List (BitVec 32) := (CODE_rep_sel.drop 4).take 1
private def rsD : List (BitVec 32) := (CODE_rep_sel.drop 5).take 1
shrincs_block rsSymA := symRun {} rsA 0x1000#64 4
shrincs_block rsSymC := symRun {} rsC 0x1000#64 3
shrincs_block rsSymD := symRun {} rsD 0x1000#64 3
private theorem rsIndepA : allPcIndep rsA = true := rfl
private theorem rsIndepC : allPcIndep rsC = true := rfl
private theorem rsIndepD : allPcIndep rsD = true := rfl

private theorem rs_leaf : ∀ ly < 4, (BitVec.ofNat 64 ly + 18446744073709551613#64 != 0#64) = decide (htLeafExtra ly = 1) := by
  decide

/-- `rep_sel`, entered after the leaf hash (word 0): to `rep_nodem` where the leaf is hashed
    twice (`ly < 3`), else to `hout_nodem` (`ly = 3`). -/
theorem repSel_spec {image : Image} {base : Word} (hc : HvRepCode image base) (ly : Nat) (hly : ly < 4)
    (s : MachineState) (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hpc : s.pc = base + 0x4a4#64) :
    ∃ t : MachineState, ∃ n, n ≤ 4 ∧ Steps image s n n t ∧
      t.pc = (if htLeafExtra ly = 1 then base + 0x4bc#64 else base - 0x12d4#64) ∧
      RegsPreserved [.x5] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hA : CodeAt image (base + 0x4a4#64) rsA := by simpa [rsA] using CodeAt.sub hc.sel 0 2 (by decide)
  have hC : CodeAt image (base + 0x4b4#64) rsC := by
    have h := CodeAt.sub hc.sel 4 1 (by decide); rwa [BitVec.add_assoc] at h
  have hD : CodeAt image (base + 0x4b8#64) rsD := by
    have h := CodeAt.sub hc.sel 5 1 (by decide); rwa [BitVec.add_assoc] at h
  have hst := symRun_reloc rsSymA rsIndepA hA s hpc (by simp [Result.obligs, rsSymA.res, Oblig.all])
  set u := rsSymA.res.st.toState s _ with hu
  have hupc : u.pc = base + 0x4b4#64 := by
    simp only [hu, SymState.toState_pc, rsSymA.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hu5 : (u.getReg .x5 != 0#64) = decide (htLeafExtra ly = 1) := by
    simp only [hu, SymState.toState_getReg, rsSymA.res, RegFile.get, E.eval, BinOp.eval, hx8]
    exact rs_leaf ly hly
  have hru : RegsPreserved [.x5] s u := SymState.regsPreserved (by decide) s _
  have hmu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hstC := symRun_reloc rsSymC rsIndepC hC u hupc (by simp [Result.obligs, rsSymC.res, Oblig.all])
  set v := rsSymC.res.st.toState u _ with hv
  have hrv : RegsPreserved [.x5] s v :=
    hru.trans (SymState.regsPreserved (clob := [.x5]) (by decide) u _) (fun _ h => h) (fun _ h => h)
  have hmv : ∀ a, v.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (hmu a)
  by_cases he : htLeafExtra ly = 1
  · refine ⟨v, _, by decide, hst.trans hstC, ?_, hrv, hmv⟩
    rw [if_pos he]
    simp only [hv, SymState.toState_pc, rsSymC.res, E.eval, BinOp.eval, CmpOp.eval, hu5, he, decide_true, ↓reduceIte]
    exact bv_reloc_off base _ _ _ rfl
  · have hvpc : v.pc = base + 0x4b8#64 := by
      simp only [hv, SymState.toState_pc, rsSymC.res, E.eval, BinOp.eval, CmpOp.eval, hu5, he, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hstD := symRun_reloc rsSymD rsIndepD hD v hvpc (by simp [Result.obligs, rsSymD.res, Oblig.all])
    refine ⟨_, _, by decide, (hst.trans hstC).trans hstD, ?_,
      hrv.trans (SymState.regsPreserved (clob := [.x5]) (by decide) v _) (fun _ h => h) (fun _ h => h),
      fun a => (SymState.memEq_of_nil rfl v _ a).trans (hmv a)⟩
    rw [if_neg he]
    simp only [SymState.toState_pc, rsSymD.res, E.eval, BitVec.sub_eq_add_neg base]
    exact bv_reloc_off base _ _ _ rfl

private def rscA  : List (BitVec 32) := CODE_VF_rep_sel_climb.take 2
private def rscB  : List (BitVec 32) := (CODE_VF_rep_sel_climb.drop 2).take 2
private def rscE0 : List (BitVec 32) := (CODE_VF_rep_sel_climb.drop 4).take 1
private def rscE1 : List (BitVec 32) := (CODE_VF_rep_sel_climb.drop 5).take 1
private def rscC  : List (BitVec 32) := (CODE_VF_rep_sel_climb.drop 6).take 2
private def rscE2 : List (BitVec 32) := (CODE_VF_rep_sel_climb.drop 8).take 1
shrincs_block rscSymA  := symRun {} rscA  0x1000#64 4
shrincs_block rscSymB  := symRun {} rscB  0x1000#64 4
shrincs_block rscSymE0 := symRun {} rscE0 0x1000#64 3
shrincs_block rscSymE1 := symRun {} rscE1 0x1000#64 3
shrincs_block rscSymC  := symRun {} rscC  0x1000#64 4
shrincs_block rscSymE2 := symRun {} rscE2 0x1000#64 3
private theorem rscIndepA  : allPcIndep rscA  = true := rfl
private theorem rscIndepB  : allPcIndep rscB  = true := rfl
private theorem rscIndepE0 : allPcIndep rscE0 = true := rfl
private theorem rscIndepE1 : allPcIndep rscE1 = true := rfl
private theorem rscIndepC  : allPcIndep rscC  = true := rfl
private theorem rscIndepE2 : allPcIndep rscE2 = true := rfl

/-- `rep_sel_climb` (`CODE_VF_rep_sel_climb` at `base + 0x63c#64`): dispatches `htNodeExtra ly k ∈ {0, 1, 2}`
    to `hout_nodem` (`e=0`), `rep_nodem` (`e=1`), or `rep_nodem2` (`e=2`) in exactly 5 steps. -/
theorem repSelClimb_spec {image : Image} {base : Word} (hc : HvRepCode image base) (ly k : Nat)
    (hly : ly < 4) (hk : k < htClimbN ly) (s : MachineState)
    (hpc : s.pc = base + 0x63c#64)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 ly)
    (hx26 : s.getReg .x26 = BitVec.ofNat 64 k) :
    ∃ t : MachineState, Steps image s 5 5 t ∧
      t.pc = (if htNodeExtra ly k = 2 then base + 0x5ac#64
              else if htNodeExtra ly k = 1 then base + 0x4bc#64
              else base - 0x12d4#64) ∧
      RegsPreserved [.x5] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  have hk9 : k < 9 := lt_of_lt_of_le hk (by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide)
  have hA : CodeAt image (base + 0x63c#64) rscA := by simpa [rscA] using CodeAt.sub hc.selClimb 0 2 (by decide)
  have hB : CodeAt image (base + 0x644#64) rscB := by
    have h := CodeAt.sub hc.selClimb 2 2 (by decide); rwa [BitVec.add_assoc] at h
  have hE0 : CodeAt image (base + 0x64c#64) rscE0 := by
    have h := CodeAt.sub hc.selClimb 4 1 (by decide); rwa [BitVec.add_assoc] at h
  have hE1 : CodeAt image (base + 0x650#64) rscE1 := by
    have h := CodeAt.sub hc.selClimb 5 1 (by decide); rwa [BitVec.add_assoc] at h
  have hC : CodeAt image (base + 0x654#64) rscC := by
    have h := CodeAt.sub hc.selClimb 6 2 (by decide); rwa [BitVec.add_assoc] at h
  have hE2 : CodeAt image (base + 0x65c#64) rscE2 := by
    have h := CodeAt.sub hc.selClimb 8 1 (by decide); rwa [BitVec.add_assoc] at h
  have hstA := symRun_reloc rscSymA rscIndepA hA s hpc (by simp [Result.obligs, rscSymA.res, Oblig.all])
  set u := rscSymA.res.st.toState s _ with hu
  have hru : RegsPreserved [.x5] s u := SymState.regsPreserved (by decide) s _
  have hmu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  by_cases h3 : ly = 3
  · subst h3
    have hupc : u.pc = base + 0x644#64 := by
      simp only [hu, SymState.toState_pc, rscSymA.res, E.eval, BinOp.eval, CmpOp.eval, hx8]
      exact bv_reloc_off base _ _ _ rfl
    have hstB := symRun_reloc rscSymB rscIndepB hB u hupc (by simp [Result.obligs, rscSymB.res, Oblig.all])
    set v := rscSymB.res.st.toState u _ with hv
    have hrv : RegsPreserved [.x5] s v :=
      hru.trans (SymState.regsPreserved (by decide) u _) (fun _ h => h) (fun _ h => h)
    have hmv : ∀ a, v.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (hmu a)
    by_cases hk8 : k = 8
    · subst hk8
      have hvpc : v.pc = base + 0x64c#64 := by
        simp only [hv, SymState.toState_pc, rscSymB.res, E.eval, BinOp.eval, CmpOp.eval,
          hru .x26 (by decide), hx26]
        exact bv_reloc_off base _ _ _ rfl
      have hstE0 := symRun_reloc rscSymE0 rscIndepE0 hE0 v hvpc (by simp [Result.obligs, rscSymE0.res, Oblig.all])
      refine ⟨_, Steps.of_eq ((hstA.trans hstB).trans hstE0) (by decide) (by decide), ?_,
        hrv.trans (SymState.regsPreserved (clob := [.x5]) (by decide) v _) (fun _ h => h) (fun _ h => h),
        fun a => (SymState.memEq_of_nil rfl v _ a).trans (hmv a)⟩
      simp only [htNodeExtra, show ¬(3 < 2) by decide, show (3 : Nat) ≠ 2 by decide, show ¬(8 < 8) by decide,
        ↓reduceIte, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 1 by decide]
      simp only [SymState.toState_pc, rscSymE0.res, E.eval, BitVec.sub_eq_add_neg base]
      exact bv_reloc_off base _ _ _ rfl
    · have hne8 : (BitVec.ofNat 64 k + 18446744073709551608#64 != 0#64) = true := by
        have hlt : k < 8 := by omega
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hvpc : v.pc = base + 0x650#64 := by
        simp only [hv, SymState.toState_pc, rscSymB.res, E.eval, BinOp.eval, CmpOp.eval,
          hru .x26 (by decide), hx26, hne8, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstE1 := symRun_reloc rscSymE1 rscIndepE1 hE1 v hvpc (by simp [Result.obligs, rscSymE1.res, Oblig.all])
      refine ⟨_, Steps.of_eq ((hstA.trans hstB).trans hstE1) (by decide) (by decide), ?_,
        hrv.trans (SymState.regsPreserved (clob := [.x5]) (by decide) v _) (fun _ h => h) (fun _ h => h),
        fun a => (SymState.memEq_of_nil rfl v _ a).trans (hmv a)⟩
      have hex : htNodeExtra 3 k = 1 := by unfold htNodeExtra; simp [show k < 8 by omega]
      rw [hex]; simp only [show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
      simp only [SymState.toState_pc, rscSymE1.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
  · have hne3 : (BitVec.ofNat 64 ly + 18446744073709551613#64 != 0#64) = true := by
      rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
    have hupc : u.pc = base + 0x654#64 := by
      simp only [hu, SymState.toState_pc, rscSymA.res, E.eval, BinOp.eval, CmpOp.eval, hx8, hne3, ↓reduceIte]
      exact bv_reloc_off base _ _ _ rfl
    have hstC := symRun_reloc rscSymC rscIndepC hC u hupc (by simp [Result.obligs, rscSymC.res, Oblig.all])
    set v := rscSymC.res.st.toState u _ with hv
    have hrv : RegsPreserved [.x5] s v :=
      hru.trans (SymState.regsPreserved (by decide) u _) (fun _ h => h) (fun _ h => h)
    have hmv : ∀ a, v.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil rfl u _ a).trans (hmu a)
    have hult : (BitVec.ofNat 64 k).ult 4#64 = decide (k < 4) := by
      rw [bv_ult_eq, bv_ofNat_toNat_of_lt (by omega), show (4#64 : Word).toNat = 4 from rfl]
    by_cases hk4 : k < 4
    · have hvpc : v.pc = base + 0x650#64 := by
        simp only [hv, SymState.toState_pc, rscSymC.res, E.eval, BinOp.eval, CmpOp.eval,
          hru .x26 (by decide), hx26, hult, hk4, decide_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstE1 := symRun_reloc rscSymE1 rscIndepE1 hE1 v hvpc (by simp [Result.obligs, rscSymE1.res, Oblig.all])
      refine ⟨_, Steps.of_eq ((hstA.trans hstC).trans hstE1) (by decide) (by decide), ?_,
        hrv.trans (SymState.regsPreserved (clob := [.x5]) (by decide) v _) (fun _ h => h) (fun _ h => h),
        fun a => (SymState.memEq_of_nil rfl v _ a).trans (hmv a)⟩
      have hex : htNodeExtra ly k = 1 := by
        rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> (unfold htNodeExtra; simp [hk4])
      rw [hex]; simp only [show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
      simp only [SymState.toState_pc, rscSymE1.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    · have hvpc : v.pc = base + 0x65c#64 := by
        simp only [hv, SymState.toState_pc, rscSymC.res, E.eval, BinOp.eval, CmpOp.eval,
          hru .x26 (by decide), hx26, hult, hk4, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hstE2 := symRun_reloc rscSymE2 rscIndepE2 hE2 v hvpc (by simp [Result.obligs, rscSymE2.res, Oblig.all])
      refine ⟨_, Steps.of_eq ((hstA.trans hstC).trans hstE2) (by decide) (by decide), ?_,
        hrv.trans (SymState.regsPreserved (clob := [.x5]) (by decide) v _) (fun _ h => h) (fun _ h => h),
        fun a => (SymState.memEq_of_nil rfl v _ a).trans (hmv a)⟩
      have hex : htNodeExtra ly k = 2 := by
        rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;>
          (simp [htClimbN, htHeight] at hk; unfold htNodeExtra; simp [hk4, show k < 9 by omega, hk])
      rw [hex]; simp only [↓reduceIte]
      simp only [SymState.toState_pc, rscSymE2.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl

/-- Auth node list used by `htVerifyClimbM` in `verifyHtLayerM` for layer `ly ∈ 0..3`. -/
def htAuthList (p : ParsedSig) (auth0 authTop : Node) (ly : Nat) : List Node :=
  if ly < 3 then auth0 :: sliceMerkle p (htMerkleOff ly) (htHeight ly - 2)
  else auth0 :: sliceMerkle p (htMerkleOff 3) 7 ++ [authTop]

theorem htAuthList_getD_0 (p : ParsedSig) (auth0 authTop : Node) (ly : Nat) :
    (htAuthList p auth0 authTop ly).getD 0 0 = auth0 := by
  unfold htAuthList; split_ifs <;> rfl

theorem htAuthList_getD_top3 (p : ParsedSig) (auth0 authTop : Node) :
    (htAuthList p auth0 authTop 3).getD 8 0 = authTop := by
  unfold htAuthList
  rw [if_neg (by decide)]
  have hlen : (sliceMerkle p (htMerkleOff 3) 7).length = 7 := by simp [sliceMerkle]
  rw [List.getD_eq_getElem?_getD]
  change (sliceMerkle p (htMerkleOff 3) 7 ++ [authTop])[7]?.getD 0 = authTop
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl

theorem htAuthList_getD_mid (p : ParsedSig) (auth0 authTop : Node) {ly k : Nat}
    (hly : ly < 4) (hk0 : 0 < k) (hk : k < htClimbN ly) (hnotTop : ¬(ly = 3 ∧ k = 8)) :
    (htAuthList p auth0 authTop ly).getD k 0 =
      p.merkle ⟨htMerkleOff ly + (k - 1), by
        rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
          (simp [htClimbN, htHeight, htMerkleOff, N_MERKLE_UNCARRY] at hk hnotTop ⊢; omega)⟩ := by
  have hk_sub : k - 1 < (if ly < 3 then htHeight ly - 2 else 7) := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp [htClimbN, htHeight] at hk hnotTop ⊢; omega)
  have hidx : htMerkleOff ly + (k - 1) < N_MERKLE_UNCARRY := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp [htClimbN, htHeight, htMerkleOff, N_MERKLE_UNCARRY] at hk hnotTop ⊢; omega)
  unfold htAuthList
  by_cases h3 : ly < 3
  · rw [if_pos h3, List.getD_eq_getElem?_getD]
    cases k with
    | zero => omega
    | succ j =>
      have hj : j < htHeight ly - 2 := by simpa [h3] using hk_sub
      rw [Nat.add_sub_cancel] at hidx
      simp only [List.getElem?_cons_succ, Nat.add_sub_cancel, sliceMerkle,
        List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some, dif_pos hidx]
  · have hly3 : ly = 3 := by omega
    subst hly3
    rw [if_neg h3, List.getD_eq_getElem?_getD]
    cases k with
    | zero => omega
    | succ j =>
      have hj7 : j < 7 := by simpa [h3] using hk_sub
      have hlen7 : (sliceMerkle p (htMerkleOff 3) 7).length = 7 := by simp [sliceMerkle]
      rw [Nat.add_sub_cancel] at hidx
      change ((sliceMerkle p (htMerkleOff 3) 7 ++ [authTop])[j]?).getD 0 = _
      rw [List.getElem?_append_left (by omega)]
      simp only [Nat.add_sub_cancel, sliceMerkle, List.getElem?_map, List.getElem?_range hj7,
        Option.map_some, Option.getD_some, dif_pos hidx]

end ShrincsGolfCandidate.M167_2832.Machine.VfHtVerifyHelpers
