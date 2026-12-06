import ShrincsGolfCandidate.Bgs4.Machine.VerTree
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs

/-!
# `S = 2,883 B` inline BGS-CC FTS verify of `verify`'s `_start` (words `30..263`)

The BGS verify climb and the forest Merkle reduce are inline code in `_start`. This file proves them against
`Scheme.bgsVerifyFtsM` with the wire nodes in `NARR` (`NarrSigAt`):

* `verU_loop` / `verU_store`: forest auth climb (`ver_u_loop`, words `213..263`) ↔ `bgsVerifyMerkleM` over the
  lower `u - 1 = 3` levels, then the merged forest root: `store_child` writes
  `mergedChildren (uIdx >> 3) top uAuth[3]` to `CHILD` and jumps to `ver_ht_init` (word `264`);
* `verClimb_loop`: owner-tree climb (`ver_bgs_climb`, words `121..204`) ↔ `bgsVerifyOwnerClimbM` (state
  `(chain node, raw answer)`);
* `verBgsLayer_spec`: one BGS layer (`ver_bgs_layer`, words `37..210`) ↔ `bgsVerifyLayerM`: the `D180`
  codeword `layerCw gd s = d180Unrank (ranks s)` (`RANKS[s] = d180Sel k_s`, `bgs_unrank`), butterfly owner
  `openOwnerNat gd s` (`< 128`), the leaf guard with `a7 = 1` (step `0` `step1NodeOf`), the bottom layer's
  leaf node = guard top (no `wireBgsLeaf`, `bgsVerifyLeafNodeM`);
* `verBgsFts_spec`: words `30..263` ↔ `bgsVerifyFtsM gd (bgsNodesOf p)`; the forest root's ordered children end
  at `CHILD` (`ChildAt`) and `tp = pos`, ready for `VerHtLoop.verHt_spec` at word `264`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BgsVerify

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
open ShrincsGolfCandidate.Bgs4.Machine.VerTree

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Generic helpers -/

private abbrev TP (k : Nat) : Word := 0x1000#64 + BitVec.ofNat 64 (4 * k)

private theorem RegsPreserved.trans_same {c : List Reg} {s t u : MachineState}
    (h₁ : RegsPreserved c s t) (h₂ : RegsPreserved c t u) :
    RegsPreserved c s u := fun r hr => (h₂ r hr).trans (h₁ r hr)

private theorem memEqOutside_mono {r₁ r₂ : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside r₁ s t) (hsub : ∀ rng ∈ r₁, rng ∈ r₂) : MemEqOutside r₂ s t :=
  fun a ha => h a (fun rng hr => ha rng (hsub rng hr))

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

private theorem writeHash_memEqOutside_hout (s : MachineState) (mAns : BitVec 256)
    (hs12 : s.getReg .x12 = ADDR_HOUT) :
    MemEqOutside [(0x1200, 0x1220)] s (writeHash s mAns) := by
  apply writeHash_memEqOutside s mAns
  intro k hk addr haddr
  rw [hs12]
  have ha := haddr (0x1200, 0x1220) List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> intro heq <;> rw [heq] at ha <;> revert ha <;> decide

private theorem bv_ofNat_xor_64 {n : Nat} (hn : n < 64) :
    (BitVec.ofNat 64 n ^^^ 1#64) = BitVec.ofNat 64 (n ^^^ 1) := by
  have hlt : n ^^^ 1 < 64 := Nat.xor_lt_two_pow (n := 6) hn (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, bv_ofNat_toNat_small (by omega),
      show (1#64 : Word).toNat = 1 by rfl, bv_ofNat_toNat_small (by omega)]

private theorem bgsCap_le_7 {j : Nat} (hj : j < 5) : bgsCap j ≤ 7 := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem bgsWord1_lt (pos owner : Nat) : bgsWord1 pos 0 owner < 2 ^ 64 := by
  unfold bgsWord1; omega

private theorem pack_bgsWord1 (pos owner : Nat) (hpos : pos < 2 ^ 37) (hown : owner < 128) :
    (BitVec.ofNat 64 pos ||| (BitVec.ofNat 64 owner <<< 48)) =
      BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
  have hmul : owner * 2 ^ 48 < 2 ^ 64 := by
    calc owner * 2 ^ 48 ≤ 127 * 2 ^ 48 := Nat.mul_le_mul_right _ (by omega)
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


/-! ### `H_msg` fields, `sliceNodes` and `NARR` -/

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

private theorem hMsgW1_extract5 (ans : BitVec 256) (off : Nat) (hoff : off + 5 ≤ 64) :
    ((hMsgW1 ans >>> off) &&& 31#64) = BitVec.ofNat 64 (ans.extractLsb' (64 + off) 5).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h31 : (31#64 : Word).getLsbD i = decide (i < 5) := getLsbD_mask64 5 i hi
  simp only [hMsgW1, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, h31, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and]
  by_cases hi5 : i < 5
  · rw [BitVec.getLsbD_extractLsb']
    simp only [hi5, show off + i < 64 by omega, decide_true, Bool.true_and, Bool.and_true,
      show 64 + (off + i) = 64 + off + i by omega]
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
    simp [hi5]
  · have hlt : (ans.extractLsb' (64 + off) 5).toNat < 2 ^ 5 := BitVec.isLt _
    simp only [hi5, decide_false, Bool.and_false]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem hMsgW1_extract2 (ans : BitVec 256) (off : Nat) (hoff : off + 2 ≤ 64) :
    ((hMsgW1 ans >>> off) &&& 3#64) = BitVec.ofNat 64 (ans.extractLsb' (64 + off) 2).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h3 : (3#64 : Word).getLsbD i = decide (i < 2) := getLsbD_mask64 2 i hi
  simp only [hMsgW1, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, h3, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and]
  by_cases hi2 : i < 2
  · rw [BitVec.getLsbD_extractLsb']
    simp only [hi2, show off + i < 64 by omega, decide_true, Bool.true_and, Bool.and_true,
      show 64 + (off + i) = 64 + off + i by omega]
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
    simp [hi2]
  · have hlt : (ans.extractLsb' (64 + off) 2).toNat < 2 ^ 2 := BitVec.isLt _
    simp only [hi2, decide_false, Bool.and_false]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem hMsgW1_extract2_0 (ans : BitVec 256) :
    (hMsgW1 ans &&& 3#64) = BitVec.ofNat 64 (ans.extractLsb' 64 2).toNat := by
  rw [← BitVec.ushiftRight_zero (hMsgW1 ans)]
  exact hMsgW1_extract2 ans 0 (by decide)

private theorem hMsgW1_extract4 (ans : BitVec 256) :
    (hMsgW1 ans &&& 15#64) = BitVec.ofNat 64 (ans.extractLsb' 64 4).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h15 : (15#64 : Word).getLsbD i = decide (i < 4) := getLsbD_mask64 4 i hi
  simp only [hMsgW1, BitVec.getLsbD_and, h15, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
  by_cases hi4 : i < 4
  · rw [BitVec.getLsbD_extractLsb']
    simp only [hi4, show i < 64 by omega, decide_true, Bool.true_and, Bool.and_true]
    rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
    simp [hi4]
  · have hlt : (ans.extractLsb' 64 4).toNat < 2 ^ 4 := BitVec.isLt _
    simp only [hi4, decide_false, Bool.and_false]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem extractLsb_2_eq_mod4 (ans : BitVec 256) (off k : Nat) (hk : 2 ≤ k) :
    (ans.extractLsb' off 2).toNat = (ans.extractLsb' off k).toNat % 4 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_toNat_eq_getLsbD, BitVec.getLsbD_extractLsb']
  have hmod : ((ans.extractLsb' off k).toNat % 4).testBit i = (decide (i < 2) && (ans.extractLsb' off k).getLsbD i) := by
    rw [show (4 : Nat) = 2 ^ 2 by rfl, Nat.testBit_mod_two_pow, testBit_toNat_eq_getLsbD]
  rw [hmod, BitVec.getLsbD_extractLsb']
  by_cases hi2 : i < 2
  · have hik : i < k := lt_of_lt_of_le hi2 hk
    simp [hi2, hik]
  · simp [hi2]

private theorem bv_mul5_ofNat (n : Nat) (hn : n < 16) :
    (BitVec.ofNat 64 n <<< ((2#64 : Word).toNat % 64)) + BitVec.ofNat 64 n = BitVec.ofNat 64 (5 * n) := by
  rw [show (2#64 : Word).toNat % 64 = 2 from rfl, bv_ofNat_shl, show 2 ^ 2 = 4 by rfl, bv_ofNat_add]
  congr 1; omega

private theorem pack_owner_shl5 (a b : Nat) (ha : a < 32) (hb : b < 4) :
    (BitVec.ofNat 64 a ||| (BitVec.ofNat 64 b <<< 5)) = BitVec.ofNat 64 (a + 32 * b) := by
  have hmul : b * 2 ^ 5 < 2 ^ 64 := by omega
  rw [bv_or_shift_eq_add ha (by decide) hmul, show b * 2 ^ 5 = 32 * b by omega]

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

private theorem getByte_ld_bu5_ccap (s : MachineState) :
    UnOp.eval (.ld .bu 5) (s.getMem 0x1320#64) = (s.getByte (ADDR_CCAP + 5#64)).zeroExtend 64 := rfl

private theorem getByte_ld_bu5_dig (s : MachineState) :
    UnOp.eval (.ld .bu 5) (s.getMem 0x1300#64) = (s.getByte (ADDR_DIGITS + 5#64)).zeroExtend 64 := rfl

private theorem vr_shl40_hiMask_singleton (g : Node) :
    BitVec.ofNat 64 (nodeHiBit g) <<< 40 = BitVec.ofNat 64 (hiMaskOf [g]) <<< 40 := by
  rw [hiMaskOf_singleton]

/-! ### `_start` BGS blocks -/

private def vrBlkFtsInit    : List (BitVec 32) := (verifyTopCode.drop 30).take 7
private def vrBlkVblRank0   : List (BitVec 32) := (verifyTopCode.drop 37).take 4
private def vrBlkVblBr0     : List (BitVec 32) := (verifyTopCode.drop 43).take 1
private def vrBlkVblBr1     : List (BitVec 32) := (verifyTopCode.drop 44).take 2
private def vrBlkVblOwn2    : List (BitVec 32) := (verifyTopCode.drop 46).take 11
private def vrBlkVblOwn1    : List (BitVec 32) := (verifyTopCode.drop 57).take 6
private def vrBlkVblOwn0    : List (BitVec 32) := (verifyTopCode.drop 63).take 1
private def vrBlkVblRdLf    : List (BitVec 32) := (verifyTopCode.drop 64).take 8
private def vrBlkVblChLf    : List (BitVec 32) := (verifyTopCode.drop 73).take 17
private def vrBlkVblBotChk  : List (BitVec 32) := (verifyTopCode.drop 91).take 2
private def vrBlkVblLfPre   : List (BitVec 32) := (verifyTopCode.drop 93).take 13
private def vrBlkVblLfChild : List (BitVec 32) := (verifyTopCode.drop 106).take 3
private def vrBlkVblLfGo    : List (BitVec 32) := (verifyTopCode.drop 109).take 1
private def vrBlkVblLfPost  : List (BitVec 32) := (verifyTopCode.drop 111).take 2
private def vrBlkVbcCurCh   : List (BitVec 32) := (verifyTopCode.drop 113).take 14
private def vrBlkVbcA7      : List (BitVec 32) := (verifyTopCode.drop 128).take 1
private def vrBlkVbcRdSib   : List (BitVec 32) := (verifyTopCode.drop 130).take 4
private def vrBlkVbcSibCh0  : List (BitVec 32) := (verifyTopCode.drop 135).take 3
private def vrBlkVbcSibCh1  : List (BitVec 32) := (verifyTopCode.drop 139).take 3
private def vrBlkVbcSibCh2  : List (BitVec 32) := (verifyTopCode.drop 143).take 11
private def vrBlkVbcPre     : List (BitVec 32) := (verifyTopCode.drop 155).take 15
private def vrBlkVbcPost    : List (BitVec 32) := (verifyTopCode.drop 171).take 3
private def vrBlkVblPost    : List (BitVec 32) := (verifyTopCode.drop 174).take 6
private def vrBlkUInit      : List (BitVec 32) := (verifyTopCode.drop 180).take 2
private def vrBlkURead      : List (BitVec 32) := (verifyTopCode.drop 182).take 1
private def vrBlkUChk       : List (BitVec 32) := (verifyTopCode.drop 184).take 2
private def vrBlkUStore     : List (BitVec 32) := (verifyTopCode.drop 186).take 4
private def vrBlkUJDone     : List (BitVec 32) := (verifyTopCode.drop 191).take 1
private def vrBlkUGo        : List (BitVec 32) := (verifyTopCode.drop 192).take 12
private def vrBlkUPost      : List (BitVec 32) := (verifyTopCode.drop 205).take 5
private def vrBlkEhrPre     : List (BitVec 32) := (AutoLayout.VR_CODE_hash_merkle_pair.drop 19).take 7
private def vrBlkEhrPost    : List (BitVec 32) := (AutoLayout.VR_CODE_hash_merkle_pair.drop 27).take 1

shrincs_block vrSymFtsInit    := symRun {} vrBlkFtsInit    0x1000#64 8
shrincs_block vrSymVblRank0   := symRun {} vrBlkVblRank0   0x1000#64 8
shrincs_block vrSymVblBr0     := symRun {} vrBlkVblBr0     0x1000#64 4
shrincs_block vrSymVblBr1     := symRun {} vrBlkVblBr1     0x1000#64 4
shrincs_block vrSymVblOwn2    := symRun {} vrBlkVblOwn2    0x1000#64 16
shrincs_block vrSymVblOwn1    := symRun {} vrBlkVblOwn1    0x1000#64 8
shrincs_block vrSymVblOwn0    := symRun {} vrBlkVblOwn0    0x1000#64 4
shrincs_block vrSymVblRdLf    := symRun {} vrBlkVblRdLf    0x1000#64 12
shrincs_block vrSymVblChLf    := symRun {} vrBlkVblChLf    0x1000#64 24
shrincs_block vrSymVblBotChk  := symRun {} vrBlkVblBotChk  0x1000#64 4
shrincs_block vrSymVblLfPre   := symRun {} vrBlkVblLfPre   0x1000#64 16
shrincs_block vrSymVblLfChild := symRun {} vrBlkVblLfChild 0x1000#64 8
shrincs_block vrSymVblLfGo    := symRun {} vrBlkVblLfGo    0x1000#64 4
shrincs_block vrSymVblLfPost  := symRun {} vrBlkVblLfPost  0x1000#64 4
shrincs_block vrSymVbcCurCh   := symRun {} vrBlkVbcCurCh   0x1000#64 24
shrincs_block vrSymVbcA7      := symRun {} vrBlkVbcA7      0x1000#64 4
shrincs_block vrSymVbcRdSib   := symRun {} vrBlkVbcRdSib   0x1000#64 8
shrincs_block vrSymVbcSibCh0  := symRun {} vrBlkVbcSibCh0  0x1000#64 4
shrincs_block vrSymVbcSibCh1  := symRun {} vrBlkVbcSibCh1  0x1000#64 4
shrincs_block vrSymVbcSibCh2  := symRun {} vrBlkVbcSibCh2  0x1000#64 16
shrincs_block vrSymVbcPre     := symRun {} vrBlkVbcPre     0x1000#64 20
shrincs_block vrSymVbcPost    := symRun {} vrBlkVbcPost    0x1000#64 4
shrincs_block vrSymVblPost    := symRun {} vrBlkVblPost    0x1000#64 8
shrincs_block vrSymUInit      := symRun {} vrBlkUInit      0x1000#64 4
shrincs_block vrSymURead      := symRun {} vrBlkURead      0x1000#64 4
shrincs_block vrSymUChk       := symRun {} vrBlkUChk       0x1000#64 4
shrincs_block vrSymUStore     := symRun {} vrBlkUStore     0x1000#64 8
shrincs_block vrSymUJDone     := symRun {} vrBlkUJDone     0x1000#64 4
shrincs_block vrSymUGo        := symRun {} vrBlkUGo        0x1000#64 16
shrincs_block vrSymUPost      := symRun {} vrBlkUPost      0x1000#64 8
shrincs_block vrSymEhrPre     := symRun {} vrBlkEhrPre     0x1000#64 10
shrincs_block vrSymEhrPost    := symRun {} vrBlkEhrPost    0x1000#64 4

private theorem vrIndepFtsInit    : allPcIndep vrBlkFtsInit    = true := rfl
private theorem vrIndepVblRank0   : allPcIndep vrBlkVblRank0   = true := rfl
private theorem vrIndepVblBr0     : allPcIndep vrBlkVblBr0     = true := rfl
private theorem vrIndepVblBr1     : allPcIndep vrBlkVblBr1     = true := rfl
private theorem vrIndepVblOwn2    : allPcIndep vrBlkVblOwn2    = true := rfl
private theorem vrIndepVblOwn1    : allPcIndep vrBlkVblOwn1    = true := rfl
private theorem vrIndepVblOwn0    : allPcIndep vrBlkVblOwn0    = true := rfl
private theorem vrIndepVblRdLf    : allPcIndep vrBlkVblRdLf    = true := rfl
private theorem vrIndepVblChLf    : allPcIndep vrBlkVblChLf    = true := rfl
private theorem vrIndepVblBotChk  : allPcIndep vrBlkVblBotChk  = true := rfl
private theorem vrIndepVblLfPre   : allPcIndep vrBlkVblLfPre   = true := rfl
private theorem vrIndepVblLfChild : allPcIndep vrBlkVblLfChild = true := rfl
private theorem vrIndepVblLfGo    : allPcIndep vrBlkVblLfGo    = true := rfl
private theorem vrIndepVblLfPost  : allPcIndep vrBlkVblLfPost  = true := rfl
private theorem vrIndepVbcCurCh   : allPcIndep vrBlkVbcCurCh   = true := rfl
private theorem vrIndepVbcA7      : allPcIndep vrBlkVbcA7      = true := rfl
private theorem vrIndepVbcRdSib   : allPcIndep vrBlkVbcRdSib   = true := rfl
private theorem vrIndepVbcSibCh0  : allPcIndep vrBlkVbcSibCh0  = true := rfl
private theorem vrIndepVbcSibCh1  : allPcIndep vrBlkVbcSibCh1  = true := rfl
private theorem vrIndepVbcSibCh2  : allPcIndep vrBlkVbcSibCh2  = true := rfl
private theorem vrIndepVbcPre     : allPcIndep vrBlkVbcPre     = true := rfl
private theorem vrIndepVbcPost    : allPcIndep vrBlkVbcPost    = true := rfl
private theorem vrIndepVblPost    : allPcIndep vrBlkVblPost    = true := rfl
private theorem vrIndepUInit      : allPcIndep vrBlkUInit      = true := rfl
private theorem vrIndepURead      : allPcIndep vrBlkURead      = true := rfl
private theorem vrIndepUChk       : allPcIndep vrBlkUChk       = true := rfl
private theorem vrIndepUStore     : allPcIndep vrBlkUStore     = true := rfl
private theorem vrIndepUJDone     : allPcIndep vrBlkUJDone     = true := rfl
private theorem vrIndepUGo        : allPcIndep vrBlkUGo        = true := rfl
private theorem vrIndepUPost      : allPcIndep vrBlkUPost      = true := rfl
private theorem vrIndepEhrPre     : allPcIndep vrBlkEhrPre     = true := rfl
private theorem vrIndepEhrPost    : allPcIndep vrBlkEhrPost    = true := rfl

private theorem vrPresFtsInit    : regFilePreserved [.x4, .x5, .x6, .x8, .x20, .x27] vrSymFtsInit.res.st.regs = true := rfl
private theorem vrPresVblRank0   : regFilePreserved [.x5, .x6] vrSymVblRank0.res.st.regs = true := rfl
private theorem vrPresVblBr0     : regFilePreserved [] vrSymVblBr0.res.st.regs = true := rfl
private theorem vrPresVblBr1     : regFilePreserved [.x5] vrSymVblBr1.res.st.regs = true := rfl
private theorem vrPresVblOwn2    : regFilePreserved [.x5, .x6, .x7, .x18] vrSymVblOwn2.res.st.regs = true := rfl
private theorem vrPresVblOwn1    : regFilePreserved [.x5, .x6, .x18] vrSymVblOwn1.res.st.regs = true := rfl
private theorem vrPresVblOwn0    : regFilePreserved [.x18] vrSymVblOwn0.res.st.regs = true := rfl
private theorem vrPresVblRdLf    : regFilePreserved [.x7, .x9, .x10, .x19] vrSymVblRdLf.res.st.regs = true := rfl
private theorem vrPresVblChLf    : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x17] vrSymVblChLf.res.st.regs = true := rfl
private theorem vrPresVblBotChk  : regFilePreserved [.x7] vrSymVblBotChk.res.st.regs = true := rfl
private theorem vrPresVblLfPre   : regFilePreserved [.x5, .x6, .x7] vrSymVblLfPre.res.st.regs = true := rfl
private theorem vrPresVblLfChild : regFilePreserved [.x5, .x7] vrSymVblLfChild.res.st.regs = true := rfl
private theorem vrPresVblLfGo    : regFilePreserved [.x13] vrSymVblLfGo.res.st.regs = true := rfl
private theorem vrPresVblLfPost  : regFilePreserved [.x21, .x22] vrSymVblLfPost.res.st.regs = true := rfl
private theorem vrPresVbcCurCh   : regFilePreserved [.x5, .x7, .x10, .x11, .x12, .x26] vrSymVbcCurCh.res.st.regs = true := rfl
private theorem vrPresVbcA7      : regFilePreserved [.x17] vrSymVbcA7.res.st.regs = true := rfl
private theorem vrPresVbcRdSib   : regFilePreserved [.x10, .x23, .x24, .x25] vrSymVbcRdSib.res.st.regs = true := rfl
private theorem vrPresVbcSibCh0  : regFilePreserved [.x5] vrSymVbcSibCh0.res.st.regs = true := rfl
private theorem vrPresVbcSibCh1  : regFilePreserved [.x5] vrSymVbcSibCh1.res.st.regs = true := rfl
private theorem vrPresVbcSibCh2  : regFilePreserved [.x7, .x10, .x11, .x12, .x17] vrSymVbcSibCh2.res.st.regs = true := rfl
private theorem vrPresVbcPre     : regFilePreserved [.x5, .x7, .x11, .x12, .x13, .x22, .x28, .x29, .x30] vrSymVbcPre.res.st.regs = true := rfl
private theorem vrPresVbcPost    : regFilePreserved [.x5, .x21] vrSymVbcPost.res.st.regs = true := rfl
private theorem vrPresVblPost    : regFilePreserved [.x8, .x20, .x23, .x24, .x25] vrSymVblPost.res.st.regs = true := rfl
private theorem vrPresUInit      : regFilePreserved [.x8, .x19] vrSymUInit.res.st.regs = true := rfl
private theorem vrPresURead      : regFilePreserved [.x10] vrSymURead.res.st.regs = true := rfl
private theorem vrPresUChk       : regFilePreserved [.x5] vrSymUChk.res.st.regs = true := rfl
private theorem vrPresUStore     : regFilePreserved [.x5, .x28, .x29, .x30] vrSymUStore.res.st.regs = true := rfl
private theorem vrPresUJDone     : regFilePreserved [] vrSymUJDone.res.st.regs = true := rfl
private theorem vrPresUGo        : regFilePreserved [.x5, .x7, .x11, .x12, .x13, .x19, .x28, .x29, .x30] vrSymUGo.res.st.regs = true := rfl
private theorem vrPresUPost      : regFilePreserved [.x8, .x23, .x24, .x25] vrSymUPost.res.st.regs = true := rfl
private theorem vrPresEhrPre     : regFilePreserved [.x5, .x10, .x11, .x12] vrSymEhrPre.res.st.regs = true := rfl
private theorem vrPresEhrPost    : regFilePreserved [.x10] vrSymEhrPost.res.st.regs = true := rfl

private theorem vrMemNilFtsInit    : vrSymFtsInit.res.st.mem = [] := rfl
private theorem vrMemNilVblRank0   : vrSymVblRank0.res.st.mem = [] := rfl
private theorem vrMemNilVblBr0     : vrSymVblBr0.res.st.mem = [] := rfl
private theorem vrMemNilVblBr1     : vrSymVblBr1.res.st.mem = [] := rfl
private theorem vrMemNilVblOwn2    : vrSymVblOwn2.res.st.mem = [] := rfl
private theorem vrMemNilVblOwn1    : vrSymVblOwn1.res.st.mem = [] := rfl
private theorem vrMemNilVblOwn0    : vrSymVblOwn0.res.st.mem = [] := rfl
private theorem vrMemNilVblRdLf    : vrSymVblRdLf.res.st.mem = [] := rfl
private theorem vrMemNilVblChLf    : vrSymVblChLf.res.st.mem = [] := rfl
private theorem vrMemNilVblLfGo    : vrSymVblLfGo.res.st.mem = [] := rfl
private theorem vrMemNilVblLfPost  : vrSymVblLfPost.res.st.mem = [] := rfl
private theorem vrMemNilVbcCurCh   : vrSymVbcCurCh.res.st.mem = [] := rfl
private theorem vrMemNilVbcA7      : vrSymVbcA7.res.st.mem = [] := rfl
private theorem vrMemNilVbcRdSib   : vrSymVbcRdSib.res.st.mem = [] := rfl
private theorem vrMemNilVbcSibCh0  : vrSymVbcSibCh0.res.st.mem = [] := rfl
private theorem vrMemNilVbcSibCh1  : vrSymVbcSibCh1.res.st.mem = [] := rfl
private theorem vrMemNilVbcSibCh2  : vrSymVbcSibCh2.res.st.mem = [] := rfl
private theorem vrMemNilVbcPre     : vrSymVbcPre.res.st.mem = [] := rfl
private theorem vrMemNilVbcPost    : vrSymVbcPost.res.st.mem = [] := rfl
private theorem vrMemNilVblPost    : vrSymVblPost.res.st.mem = [] := rfl
private theorem vrMemNilUInit      : vrSymUInit.res.st.mem = [] := rfl
private theorem vrMemNilURead      : vrSymURead.res.st.mem = [] := rfl
private theorem vrMemNilUChk       : vrSymUChk.res.st.mem = [] := rfl
private theorem vrMemNilUStore     : vrSymUStore.res.st.mem = [] := rfl
private theorem vrMemNilUJDone     : vrSymUJDone.res.st.mem = [] := rfl
private theorem vrMemNilVblBotChk  : vrSymVblBotChk.res.st.mem = [] := rfl
private theorem vrMemNilUGo        : vrSymUGo.res.st.mem = [] := rfl
private theorem vrMemNilUPost      : vrSymUPost.res.st.mem = [] := rfl
private theorem vrMemNilEhrPost    : vrSymEhrPost.res.st.mem = [] := rfl

private theorem decode_lhu_x10_x5_0 : decodeInstruction 0x0002d503#32 = some (.base (.LHU .x10 .x5 0#12)) := rfl
private theorem decode_lbu_x13_x5_0 : decodeInstruction 0x0002c683#32 = some (.base (.LBU .x13 .x5 0#12)) := rfl
private theorem decode_lbu_x6_x5_0  : decodeInstruction 0x0002c303#32 = some (.base (.LBU .x6 .x5 0#12)) := rfl

private theorem vrCallUr : ∀ s : MachineState, s.pc = TP 42 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 43)).setPC AutoLayout.VR_PC_bgs_unrank) :=
  Steps.of_jal_ra_code codeAt_verifyTop 42 0x5a0000ef#32 _ rfl rfl _ _ rfl (by decide)
private theorem vrCallRsnLf : ∀ s : MachineState, s.pc = TP 72 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 73)).setPC AutoLayout.VR_PC_read_sig_node) :=
  Steps.of_jal_ra_code codeAt_verifyTop 72 0x139000ef#32 _ rfl rfl _ _ rfl (by decide)
private theorem vrCallRcLf : ∀ s : MachineState, s.pc = TP 90 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 91)).setPC AutoLayout.VR_PC_run_chain) :=
  Steps.of_jal_ra_code codeAt_verifyTop 90 0x788000ef#32 _ rfl rfl _ _ rfl (by decide)
private theorem vrCallEhrLf : ∀ s : MachineState, s.pc = TP 110 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 111)).setPC AutoLayout.VR_PC_ecall_hash_red) :=
  Steps.of_jal_ra_code codeAt_verifyTop 110 0x025000ef#32 _ rfl rfl _ _ rfl (by decide)
private theorem vrCallRcCur : ∀ s : MachineState, s.pc = TP 129 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 130)).setPC AutoLayout.VR_PC_run_chain) :=
  Steps.of_jal_ra_code codeAt_verifyTop 129 0x6ec000ef#32 _ rfl rfl _ _ rfl (by decide)
private theorem vrCallRsnSib : ∀ s : MachineState, s.pc = TP 134 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 135)).setPC AutoLayout.VR_PC_read_sig_node) :=
  Steps.of_jal_ra_code codeAt_verifyTop 134 0x041000ef#32 _ rfl rfl _ _ rfl (by decide)
private theorem vrCallRcSib : ∀ s : MachineState, s.pc = TP 154 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 155)).setPC AutoLayout.VR_PC_run_chain) :=
  Steps.of_jal_ra_code codeAt_verifyTop 154 0x688000ef#32 _ rfl rfl _ _ rfl (by decide)
private theorem vrCallHmpClimb : ∀ s : MachineState, s.pc = TP 170 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 171)).setPC AutoLayout.VR_PC_hash_merkle_pair) :=
  Steps.of_jal_ra_code codeAt_verifyTop 170 0x6e8000ef#32 _ rfl rfl _ _ rfl (by decide)
private theorem vrCallRsnU : ∀ s : MachineState, s.pc = TP 183 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 184)).setPC AutoLayout.VR_PC_read_sig_node) :=
  Steps.of_jal_ra_code codeAt_verifyTop 183 0x77c000ef#32 _ rfl rfl _ _ rfl (by decide)
private theorem vrCallSc : ∀ s : MachineState, s.pc = TP 190 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 191)).setPC AutoLayout.VR_PC_store_child) :=
  Steps.of_jal_ra_code codeAt_verifyTop 190 0x121000ef#32 _ rfl rfl _ _ rfl (by decide)
private theorem vrCallHmpU : ∀ s : MachineState, s.pc = TP 204 →
    Steps verifyImage s 1 1 ((s.setReg .x1 (TP 205)).setPC AutoLayout.VR_PC_hash_merkle_pair) :=
  Steps.of_jal_ra_code codeAt_verifyTop 204 0x660000ef#32 _ rfl rfl _ _ rfl (by decide)

/-! ### `ecall_hash_red` (`AutoLayout.VR_PC_ecall_hash_red`) -/

private def ecallHashRedVerifyClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x28, .x29]

private theorem ecallHashRed_verify_spec (q : Query) (hqb : q.blocks = 1) (s : MachineState)
    (hpc : s.pc = AutoLayout.VR_PC_ecall_hash_red)
    (hx6 : s.getReg .x6 = ADDR_HBUF)
    (hx13 : s.getReg .x13 = 57#64)
    (hq : mkQuery 1 le_rfl (fun j => if j < 6 then s.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * j)) else 0#64) = q) :
    SimRun verifyImage s (hQuery q) 27
      (fun t ans cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 (chainNodeOf ans) ∧
        t.getReg .x15 = nodeLo1 (chainNodeOf ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
        HoutAt t ans ∧
        RegsPreserved ecallHashRedVerifyClob s t ∧
        MemEqOutside [(0x1030, 0x1040), (0x1200, 0x1220)] s t ∧
        cost.steps ≤ 27 ∧
        cost.cycles ≤ 27 + ORACLE_QUERY_RISCV_CYCLES) := by
  have hcode : CodeAt verifyImage AutoLayout.VR_PC_ecall_hash_red (AutoLayout.VR_CODE_hash_merkle_pair.drop 19) :=
    CodeAt.sub AutoLayout.codeAt_VR_hash_merkle_pair 19 9 (by decide)
  have hsubPre : CodeAt verifyImage AutoLayout.VR_PC_ecall_hash_red vrBlkEhrPre :=
    CodeAt.sub hcode 0 7 (by decide)
  have hsubPost : CodeAt verifyImage (AutoLayout.VR_PC_ecall_hash_red + BitVec.ofNat 64 (4 * 8)) vrBlkEhrPost :=
    CodeAt.sub hcode 8 1 (by decide)
  have hecall : (AutoLayout.VR_CODE_hash_merkle_pair.drop 19)[7]? = some 0x00000073#32 := rfl
  have hobl : vrSymEhrPre.res.obligs s := by
    simp only [Result.obligs, vrSymEhrPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx6, ADDR_HBUF]; decide
  have hst0 : Steps verifyImage s 7 7 _ := symRun_reloc vrSymEhrPre vrIndepEhrPre hsubPre s hpc hobl
  set s1 := vrSymEhrPre.res.st.toState s (vrSymEhrPre.res.pc.eval s + (AutoLayout.VR_PC_ecall_hash_red - 0x1000#64))
  have hpc1 : s1.pc = AutoLayout.VR_PC_ecall_hash_red + BitVec.ofNat 64 (4 * 7) := by
    simp only [s1, SymState.toState_pc, vrSymEhrPre.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x5, .x10, .x11, .x12] s s1 := SymState.regsPreserved vrPresEhrPre s _
  have hs1_5 : s1.getReg .x5 = 0#64 := by simp [s1, vrSymEhrPre.res, RegFile.get, E.eval]
  have hs1_10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, vrSymEhrPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 64 := by simp [s1, vrSymEhrPre.res, RegFile.get, E.eval]
  have hs1_12 : s1.getReg .x12 = ADDR_HOUT := by simp [s1, vrSymEhrPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hmem1 : MemEqOutside [(0x1030, 0x1040)] s s1 := by
    intro a ha
    have hout := ha (0x1030, 0x1040) (by simp)
    have h48 : a ≠ 0x1030#64 := by intro h; rw [h] at hout; simp at hout
    have h56 : a ≠ 0x1038#64 := by intro h; rw [h] at hout; simp at hout
    simp only [s1, SymState.toState_getMem, vrSymEhrPre.res, memEval, Addr.eval, E.eval, hx6, ADDR_HBUF]
    simp [h48, h56]
  have hfEcall : fetch verifyImage s1 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 7 _ hecall s1 hpc1, decode_ecall]
  have hvalid : hashArgumentsValid s1 = true :=
    hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_10 hs1_11 hs1_12
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s1 = q := by
    rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 (by decide) hs1_10 hs1_11 (by decide) (by decide), ← hq]
    apply mkQuery_congr
    intro w hw
    split_ifs with hlt
    · have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [BitVec.add_zero]; exact hmem1 _ (by decide)
      · exact hmem1 _ (by decide)
      · exact hmem1 _ (by decide)
      · exact hmem1 _ (by decide)
      · exact hmem1 _ (by decide)
      · exact hmem1 _ (by decide)
    · have hcases : w = 6 ∨ w = 7 := by omega
      rcases hcases with rfl | rfl
      · simp [s1, vrSymEhrPre.res, memEval, Addr.eval, E.eval, hx6, ADDR_HBUF]
      · simp [s1, vrSymEhrPre.res, memEval, Addr.eval, E.eval, hx6, ADDR_HBUF]
  have hPreHash := SimRun.steps_then hst0 (SimRun.of_hash hfEcall hs1_5 hvalid hquery)
  have hAll := SimRun.then_exists (k := 16) (cyc := 19) hPreHash
    (Q := fun u ans _ t' =>
      t'.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t'.getReg .x14 = nodeLo0 (chainNodeOf ans) ∧
      t'.getReg .x15 = nodeLo1 (chainNodeOf ans) ∧
      t'.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
      HoutAt t' ans ∧
      RegsPreserved (.x10 :: houtRedClob) u t' ∧
      (∀ a, t'.getMem a = u.getMem a))
    (fun u ans _ hP _ => by
      obtain ⟨c', ⟨hu, _⟩, _, _⟩ := hP
      have hupc : u.pc = AutoLayout.VR_PC_ecall_hash_red + BitVec.ofNat 64 (4 * 8) := by
        rw [hu, writeHash_pc, hpc1]; decide
      have hstP : Steps verifyImage u 1 1 _ := symRun_reloc vrSymEhrPost vrIndepEhrPost hsubPost u hupc trivial
      set u1 := vrSymEhrPost.res.st.toState u
        (vrSymEhrPost.res.pc.eval u + (AutoLayout.VR_PC_ecall_hash_red + BitVec.ofNat 64 (4 * 8) - 0x1000#64))
      have hpcu1 : u1.pc = AutoLayout.VR_PC_hout_red := by
        simp only [u1, SymState.toState_pc, vrSymEhrPost.res, E.eval]; decide
      have hregsu1 : RegsPreserved [.x10] u u1 := SymState.regsPreserved vrPresEhrPost u _
      have hmemu1 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil vrMemNilEhrPost u _
      have hu1_10 : u1.getReg .x10 = 57#64 := by
        simp only [u1, SymState.toState_getReg, vrSymEhrPost.res, RegFile.get, E.eval]
        rw [hu, writeHash_getReg, hregs1 .x13 (by decide), hx13]
      have hHu1 : HoutAt u1 ans := HoutAt.of_memEq hmemu1 (by rw [hu]; exact HoutAt.writeHash ans hs1_12)
      obtain ⟨v, hstH, hpcv, h14, h15, h16, hregsH, hmemH⟩ :=
        houtRed_chain_spec codeAt_houtRed_verify u1 hpcu1 ans hHu1.1 hHu1.2.1 hHu1.2.2.1 hu1_10
      have hu1_1 : u1.getReg .x1 = s.getReg .x1 := by
        rw [hregsu1 .x1 (by decide), hu, writeHash_getReg, hregs1 .x1 (by decide)]
      refine ⟨v, Steps.of_eq (hstP.trans hstH) rfl rfl, by rw [hpcv, hu1_1], h14, h15, h16,
        HoutAt.of_memEq hmemH hHu1, RegsPreserved.trans_same (hregsu1.mono (by decide)) (hregsH.mono (by decide)),
        fun a => by rw [hmemH a, hmemu1 a]⟩)
  refine hAll.conseq (m₂ := 27) (by omega) ?_
  rintro t' ans cost ⟨u, c₁, ⟨c', ⟨hu, rfl⟩, _, rfl⟩, _, ⟨htpc, h14, h15, h16, htH, hregsH, hmemH⟩, rfl⟩ _
  refine ⟨htpc, h14, h15, h16, htH, ?_, ?_, ?_, ?_⟩
  · refine RegsPreserved.trans_same ?_ (hregsH.mono (by decide))
    refine RegsPreserved.trans_same ?_ (by rw [hu]; exact writeHash_regsPreserved _ _ _)
    exact hregs1.mono (by decide)
  · intro a ha
    have ha1 := ha (0x1030, 0x1040) (by simp)
    have ha2 := ha (0x1200, 0x1220) (by simp)
    rw [hmemH a, hu]
    have hmw : (writeHash s1 ans).getMem a = s1.getMem a := by
      apply writeHash_memEqOutside (ranges := [(0x1200, 0x1220)])
      · intro k hk ad had heq
        have h' := had (0x1200, 0x1220) (by simp)
        rw [heq, hs1_12] at h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> simp [ADDR_HOUT] at h'
      · exact fun r hr => by simp at hr; subst hr; exact ha2
    rw [hmw, hmem1 a (fun r hr => by simp at hr; subst hr; exact ha1)]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, hqb, ORACLE_QUERY_RISCV_CYCLES]; omega

/-! ### Forest auth climb (`ver_u_loop`, words `182..209`) ↔ `bgsVerifyMerkleM` -/

/-- Registers written by one `ver_u_loop` pass. -/
def verUClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x19, .x23, .x24, .x25, .x28, .x29, .x30]

private def hbhoMem : List (Nat × Nat) := [(0x1000, 0x1040), (0x1200, 0x1220)]

private theorem jal_regs (s : MachineState) (v p : Word) : RegsPreserved [.x1] s ((s.setReg .x1 v).setPC p) :=
  (setReg_regsPreserved (by decide) s _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)

private theorem verU_iter (pos h idx : Nat) (sib : Node) (cur : BitVec 256) (hpos : pos < 2 ^ 37)
    (hh : h < 3) (hidx : idx < 4096)
    (s : MachineState) (hpc : s.pc = TP 182)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 pos)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 h)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx)
    (hx23 : s.getReg .x23 = nodeLo0 (merkleNodeOf cur))
    (hx24 : s.getReg .x24 = nodeLo1 (merkleNodeOf cur))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cur)))
    (hsib : NarrAt s (139 + h) sib) :
    let left := if idx % 2 = 0 then merkleNodeOf cur else sib
    let right := if idx % 2 = 0 then sib else merkleNodeOf cur
    SimRun verifyImage s (hQuery (wireBgsMerkle pos 0 h (idx / 2) left right)) 66
      (fun t ans c =>
        t.pc = TP 182 ∧
        t.getReg .x23 = nodeLo0 (merkleNodeOf ans) ∧
        t.getReg .x24 = nodeLo1 (merkleNodeOf ans) ∧
        t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
        HoutAt t ans ∧
        t.getReg .x8 = BitVec.ofNat 64 (h + 1) ∧
        t.getReg .x19 = BitVec.ofNat 64 (idx / 2) ∧
        RegsPreserved verUClob s t ∧
        MemEqOutside hbhoMem s t ∧
        c.steps ≤ 66 ∧ c.cycles ≤ 199) := by
  intro left right
  have hsubRd : CodeAt verifyImage (TP 182) vrBlkURead :=
    CodeAt.sub codeAt_verifyTop 182 1 (by rw [verifyTopCode_len]; decide)
  have hsubChk : CodeAt verifyImage (TP 184) vrBlkUChk :=
    CodeAt.sub codeAt_verifyTop 184 2 (by rw [verifyTopCode_len]; decide)
  have hsubGo : CodeAt verifyImage (TP 192) vrBlkUGo :=
    CodeAt.sub codeAt_verifyTop 192 12 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (TP 205) vrBlkUPost :=
    CodeAt.sub codeAt_verifyTop 205 5 (by rw [verifyTopCode_len]; decide)
  have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
  have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
  -- [182] a0 = 139 + s0
  have hst1 : Steps verifyImage s 1 1 _ := symRun_reloc vrSymURead vrIndepURead hsubRd s hpc trivial
  set s1 := vrSymURead.res.st.toState s (vrSymURead.res.pc.eval s + (TP 182 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = TP 183 := by simp only [hs1d, SymState.toState_pc, vrSymURead.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved vrPresURead s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilURead s _
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (139 + h) := by
    simp only [hs1d, SymState.toState_getReg, vrSymURead.res, RegFile.get, E.eval, BinOp.eval, hx8]
    rw [show (139#64 : Word) = BitVec.ofNat 64 139 from rfl, bv_ofNat_add, Nat.add_comm]
  -- [183] call read_sig_node
  have hstJ := vrCallRsnU s1 hpc1
  set s2 := (s1.setReg .x1 (TP 184)).setPC AutoLayout.VR_PC_read_sig_node with hs2d
  have hm2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  obtain ⟨s3a, hstRsn, hpc3', hs3a_14, hs3a_15, hs3a_16, hmem3, hregs3⟩ :=
    readSigNode_narr codeAt_readSigNode_verify s2 rfl (139 + h) (by unfold N_NARR; omega)
      (by rw [hs2d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x10 _ (by decide), hs1_10])
      sib ⟨by rw [hm2]; exact hsib.1, by rw [hm2]; exact hsib.2.1, by rw [hm2]; exact hsib.2.2⟩
  have hpc3a : s3a.pc = TP 184 := by
    rw [hpc3', hs2d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
  have hregs_s3a : RegsPreserved [.x1, .x5, .x6, .x10, .x14, .x15, .x16] s s3a := by
    refine RegsPreserved.trans_same ?_ (hregs3.mono (by decide))
    refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
    refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s1 _)
    exact hregs1.mono (by decide)
  -- [184..185] `li t0, 3; bne s0, t0, vu_go` taken (`h < 3`)
  have hstChk : Steps verifyImage s3a 2 2 _ := symRun_reloc vrSymUChk vrIndepUChk hsubChk s3a hpc3a trivial
  set s3 := vrSymUChk.res.st.toState s3a (vrSymUChk.res.pc.eval s3a + (TP 184 - 0x1000#64)) with hs3d
  have hpc3 : s3.pc = TP 192 := by
    have h8 : s3a.getReg .x8 = BitVec.ofNat 64 h := by rw [hregs_s3a .x8 (by decide), hx8]
    have hne : (BitVec.ofNat 64 h != 3#64) = true := by
      rw [bne_iff_ne, ne_eq]; intro heq
      have := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_small (by omega)] at this; simp at this; omega
    simp only [hs3d, SymState.toState_pc, vrSymUChk.res, E.eval, CmpOp.eval, h8, hne, ↓reduceIte]
    decide
  have hregsChk : RegsPreserved [.x5] s3a s3 := SymState.regsPreserved vrPresUChk s3a _
  have hregs_s3 : RegsPreserved [.x1, .x5, .x6, .x10, .x14, .x15, .x16] s s3 :=
    RegsPreserved.trans_same hregs_s3a (hregsChk.mono (by decide))
  have hmem_s3 : ∀ a, s3.getMem a = s.getMem a := fun a => by
    rw [SymState.memEq_of_nil vrMemNilUChk s3a _ a, hmem3, hm2]
  have hs3_14 : s3.getReg .x14 = nodeLo0 sib := by rw [hregsChk .x14 (by decide), hs3a_14]
  have hs3_15 : s3.getReg .x15 = nodeLo1 sib := by rw [hregsChk .x15 (by decide), hs3a_15]
  have hs3_16 : s3.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib) := by rw [hregsChk .x16 (by decide), hs3a_16]
  have hs3_4  : s3.getReg .x4  = BitVec.ofNat 64 pos := by rw [hregs_s3 .x4 (by decide), hx4]
  have hs3_8  : s3.getReg .x8  = BitVec.ofNat 64 h := by rw [hregs_s3 .x8 (by decide), hx8]
  have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 idx := by rw [hregs_s3 .x19 (by decide), hx19]
  have hs3_23 : s3.getReg .x23 = nodeLo0 (merkleNodeOf cur) := by rw [hregs_s3 .x23 (by decide), hx23]
  have hs3_24 : s3.getReg .x24 = nodeLo1 (merkleNodeOf cur) := by rw [hregs_s3 .x24 (by decide), hx24]
  have hs3_25 : s3.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cur)) := by rw [hregs_s3 .x25 (by decide), hx25]
  have hand1 : (BitVec.ofNat 64 idx &&& 1#64) = BitVec.ofNat 64 (idx % 2) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega),
        show (1#64 : Word).toNat = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
        bv_ofNat_toNat_small (by omega)]
  -- [192..203] prepare inputs and [204] call hash_merkle_pair
  have hstGo : Steps verifyImage s3 12 12 _ := symRun_reloc vrSymUGo vrIndepUGo hsubGo s3 hpc3 trivial
  set s4 := vrSymUGo.res.st.toState s3 (vrSymUGo.res.pc.eval s3 + (TP 192 - 0x1000#64)) with hs4d
  have hregs4 : RegsPreserved [.x5, .x7, .x11, .x12, .x13, .x19, .x28, .x29, .x30] s3 s4 :=
    SymState.regsPreserved vrPresUGo s3 _
  have hmem4 : ∀ a, s4.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vrMemNilUGo s3 _ a).trans (hmem_s3 a)
  have hpc4 : s4.pc = TP 204 := by simp only [hs4d, SymState.toState_pc, vrSymUGo.res, E.eval]; decide
  have hs4_14 : s4.getReg .x14 = nodeLo0 sib := by rw [hregs4 .x14 (by decide), hs3_14]
  have hs4_15 : s4.getReg .x15 = nodeLo1 sib := by rw [hregs4 .x15 (by decide), hs3_15]
  have hs4_16 : s4.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib) := by rw [hregs4 .x16 (by decide), hs3_16]
  have hs4_28 : s4.getReg .x28 = nodeLo0 (merkleNodeOf cur) := by
    simp only [hs4d, SymState.toState_getReg, vrSymUGo.res, RegFile.get, E.eval, hs3_23]
  have hs4_29 : s4.getReg .x29 = nodeLo1 (merkleNodeOf cur) := by
    simp only [hs4d, SymState.toState_getReg, vrSymUGo.res, RegFile.get, E.eval, hs3_24]
  have hs4_30 : s4.getReg .x30 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cur)) := by
    simp only [hs4d, SymState.toState_getReg, vrSymUGo.res, RegFile.get, E.eval, hs3_25]
  have hs4_12 : s4.getReg .x12 = BitVec.ofNat 64 (idx % 2) := by
    simp only [hs4d, SymState.toState_getReg, vrSymUGo.res, RegFile.get, E.eval, BinOp.eval, hs3_19, hand1]
  have hs4_19 : s4.getReg .x19 = BitVec.ofNat 64 (idx / 2) := by
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    simp only [hs4d, SymState.toState_getReg, vrSymUGo.res, RegFile.get, E.eval, BinOp.eval, hs3_19, hsh1]
    exact bv_ofNat_shr_small (by omega)
  have hs4_11 : s4.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 0) := by
    simp only [hs4d, SymState.toState_getReg, vrSymUGo.res, RegFile.get, E.eval, hs3_4]
    exact pos_eq_bgsWord1 pos hpos
  have hs4_13 : s4.getReg .x13 = 56#64 := by
    simp [hs4d, vrSymUGo.res, RegFile.get, E.eval]
  let hdr0 : Word := (1536#64 ||| (BitVec.ofNat 64 (idx / 2) <<< 16)) ||| (BitVec.ofNat 64 h <<< 28)
  have hs4_5 : s4.getReg .x5 = hdr0 := by
    have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
    simp only [hs4d, SymState.toState_getReg, vrSymUGo.res, RegFile.get, E.eval, BinOp.eval,
      hs3_19, hs3_8, hsh1, hsh16, hsh28, hdr0]
    rw [bv_ofNat_shr_small (by omega), pow_one]
  have hstJ2 := vrCallHmpU s4 hpc4
  set s5 := (s4.setReg .x1 (TP 205)).setPC AutoLayout.VR_PC_hash_merkle_pair with hs5d
  have hm5 : ∀ a, s5.getMem a = s.getMem a := fun a => by
    rw [hs5d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem4]
  have hs5_ne : ∀ r, r ≠ Reg.x1 → s5.getReg r = s4.getReg r := fun r hr => by
    rw [hs5d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s4 .x1 r _ (Ne.symm hr)]
  have hHmp := hashMerklePair_spec false hdr0 (BitVec.ofNat 64 (bgsWord1 pos 0 0)) (merkleNodeOf cur) sib
    (idx % 2) (Nat.mod_lt _ (by decide)) s5 rfl
    (by rw [hs5_ne .x5 (by decide), hs4_5])
    (by rw [hs5_ne .x11 (by decide), hs4_11])
    (by rw [hs5_ne .x12 (by decide), hs4_12])
    (by rw [hs5_ne .x13 (by decide), hs4_13]; rfl)
    (by rw [hs5_ne .x28 (by decide), hs4_28])
    (by rw [hs5_ne .x29 (by decide), hs4_29])
    (by rw [hs5_ne .x30 (by decide), hs4_30])
    (by rw [hs5_ne .x14 (by decide), hs4_14])
    (by rw [hs5_ne .x15 (by decide), hs4_15])
    (by rw [hs5_ne .x16 (by decide), hs4_16])
  have hq_eq : mkQuery 1 le_rfl (fun j =>
      if j = 0 then hdr0 ||| (BitVec.ofNat 64 (hiMaskOf [left, right]) <<< 40)
      else if j = 1 then BitVec.ofNat 64 (bgsWord1 pos 0 0)
      else if j = 2 then nodeLo0 left
      else if j = 3 then nodeLo1 left
      else if j = 4 then nodeLo0 right
      else if j = 5 then nodeLo1 right
      else 0#64) = wireBgsMerkle pos 0 h (idx / 2) left right := by
    unfold wireBgsMerkle wireCircuit
    apply mkQuery_congr; intro w hw
    have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [↓reduceIte, hdr0]
      exact pack_bgsMerkle_w0 (idx / 2) h left right (by omega) (by omega)
    · simp
    · simp [nodesPayloadWord]
    · simp [nodesPayloadWord]
    · simp [nodesPayloadWord]
    · simp [nodesPayloadWord]
    · simp [nodesPayloadWord]
    · simp [nodesPayloadWord]
  dsimp only at hHmp
  rw [hq_eq] at hHmp
  have hPre : Steps verifyImage s (1 + 1 + 7 + 2 + 12 + 1) (1 + 1 + 7 + 2 + 12 + 1) s5 :=
    Steps.of_eq (((((hst1.trans hstJ).trans hstRsn).trans hstChk).trans hstGo).trans hstJ2) rfl rfl
  have hPreHash := SimRun.steps_then hPre hHmp
  have hregs_s5 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x19, .x28, .x29, .x30] s s5 := by
    refine RegsPreserved.trans_same ?_ ((jal_regs s4 _ _).mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs4.mono (by decide))
    exact hregs_s3.mono (by decide)
  -- [205..209] s7..s9 = a4..a6, s0++, j ver_u_loop
  have hAll := SimRun.then_exists (k := 5) (cyc := 5) hPreHash
    (Q := fun v ans _ w =>
      w.pc = TP 182 ∧
      w.getReg .x23 = nodeLo0 (merkleNodeOf ans) ∧
      w.getReg .x24 = nodeLo1 (merkleNodeOf ans) ∧
      w.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf ans)) ∧
      HoutAt w ans ∧
      w.getReg .x8 = BitVec.ofNat 64 (h + 1) ∧
      w.getReg .x19 = BitVec.ofNat 64 (idx / 2) ∧
      RegsPreserved [.x8, .x23, .x24, .x25] v w ∧
      (∀ a, w.getMem a = v.getMem a))
    (fun v ans _ hP _ => by
      obtain ⟨c', ⟨hvpc, hv14, hv15, hv16, hvH, hregsH, hmemH, _, _, _, _⟩, _, _⟩ := hP
      simp only [Bool.false_eq_true, ↓reduceIte] at hv14 hv15 hv16
      have hvpc' : v.pc = TP 205 := by
        rw [hvpc, hs5d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
      have hstP : Steps verifyImage v 5 5 _ := symRun_reloc vrSymUPost vrIndepUPost hsubPost v hvpc' trivial
      set w := vrSymUPost.res.st.toState v (vrSymUPost.res.pc.eval v + (TP 205 - 0x1000#64)) with hw
      have hregsP : RegsPreserved [.x8, .x23, .x24, .x25] v w := SymState.regsPreserved vrPresUPost v _
      have hmemP : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil vrMemNilUPost v _
      have hv8 : v.getReg .x8 = BitVec.ofNat 64 h := by
        rw [hregsH .x8 (by decide), hs5_ne .x8 (by decide), hregs4 .x8 (by decide), hs3_8]
      refine ⟨w, hstP, ?_, ?_, ?_, ?_, HoutAt.of_memEq hmemP hvH, ?_, ?_, hregsP, hmemP⟩
      · simp only [hw, SymState.toState_pc, vrSymUPost.res, E.eval]; decide
      · simp [hw, vrSymUPost.res, RegFile.get, E.eval, hv14]
      · simp [hw, vrSymUPost.res, RegFile.get, E.eval, hv15]
      · simp [hw, vrSymUPost.res, RegFile.get, E.eval, hv16]
      · simp only [hw, SymState.toState_getReg, vrSymUPost.res, RegFile.get, E.eval, BinOp.eval, hv8, bv_ofNat_add]
      · rw [hregsP .x19 (by decide), hregsH .x19 (by decide), hs5_ne .x19 (by decide), hs4_19])
  refine hAll.conseq (m₂ := 66) (by omega) ?_
  rintro t ans cost ⟨v, c₁, ⟨c', ⟨_, _, _, _, _, hregsH, hmemH, hstH, hcyH, _, _⟩, _, rfl⟩, _,
    ⟨htpc, ht23, ht24, ht25, htH, ht8, ht19, hregsP, hmemP⟩, rfl⟩ _
  refine ⟨htpc, ht23, ht24, ht25, htH, ht8, ht19, ?_, ?_, ?_, ?_⟩
  · refine RegsPreserved.trans_same ?_ (hregsP.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregsH.mono (by decide))
    exact hregs_s5.mono (by decide)
  · intro a ha
    rw [hmemP a, hmemH a (fun rng hrng => ha rng (by simp [hbhoMem] at hrng ⊢; rcases hrng with rfl | rfl <;> simp)), hm5 a]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hcyH ⊢; omega

/-- Forest auth loop over the hashed auth nodes `auth` (`NARR[139 + h + i]`, levels `h .. h + |auth| - 1 < 3`). -/
private theorem verU_loop (pos : Nat) (hpos : pos < 2 ^ 37) :
    ∀ (auth : List Node) (h idx : Nat) (cur : BitVec 256) (s : MachineState),
      h + auth.length ≤ 3 → idx < 4096 →
      s.pc = TP 182 →
      s.getReg .x4 = BitVec.ofNat 64 pos →
      s.getReg .x8 = BitVec.ofNat 64 h →
      s.getReg .x19 = BitVec.ofNat 64 idx →
      s.getReg .x23 = nodeLo0 (merkleNodeOf cur) →
      s.getReg .x24 = nodeLo1 (merkleNodeOf cur) →
      s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cur)) →
      HoutAt s cur →
      (∀ i (hi : i < auth.length), NarrAt s (139 + h + i) auth[i]) →
      SimRun verifyImage s (bgsVerifyMerkleM pos h idx auth cur) (66 * auth.length)
        (fun t root c =>
          t.pc = TP 182 ∧ HoutAt t root ∧
          t.getReg .x8 = BitVec.ofNat 64 (h + auth.length) ∧
          t.getReg .x19 = BitVec.ofNat 64 (idx / 2 ^ auth.length) ∧
          t.getReg .x23 = nodeLo0 (merkleNodeOf root) ∧
          t.getReg .x24 = nodeLo1 (merkleNodeOf root) ∧
          t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf root)) ∧
          RegsPreserved verUClob s t ∧ MemEqOutside hbhoMem s t ∧
          c.steps ≤ 66 * auth.length ∧ c.cycles ≤ 199 * auth.length) := by
  intro auth
  induction auth with
  | nil =>
    intro h idx cur s _ _ hpc _ hx8 hx19 hx23 hx24 hx25 hH _
    simp only [bgsVerifyMerkleM]
    refine (SimRun.of_steps_val cur (Steps.refl s)).conseq (m₂ := 66 * ([] : List Node).length) (by simp) ?_
    rintro t root c ⟨rfl, rfl, rfl⟩ _
    simp only [List.length_nil, Nat.add_zero, pow_zero, Nat.div_one, Nat.mul_zero, le_refl, and_true]
    exact ⟨hpc, hH, hx8, hx19, hx23, hx24, hx25, RegsPreserved.refl _ _, MemEqOutside.refl _ _⟩
  | cons sib rest ih =>
    intro h idx cur s hlen hidx hpc hx4 hx8 hx19 hx23 hx24 hx25 _ hauth
    simp only [List.length_cons] at hlen
    have hh : h < 3 := by omega
    have hsib : NarrAt s (139 + h) sib := by have h0 := hauth 0 (by simp); rwa [Nat.add_zero] at h0
    have hiter := verU_iter pos h idx sib cur hpos hh hidx s hpc hx4 hx8 hx19 hx23 hx24 hx25 hsib
    simp only [bgsVerifyMerkleM]
    refine (SimRun.bind hiter (fun s1 ans c₁ ⟨hs1_pc, hs1_23, hs1_24, hs1_25, hs1_H, hs1_8, hs1_19,
        hregs1, hmem1, _, _⟩ _ => by
      exact ih (h + 1) (idx / 2) ans s1 (by omega) (by omega) hs1_pc
        (by rw [hregs1 .x4 (by decide), hx4]) hs1_8 hs1_19 hs1_23 hs1_24 hs1_25 hs1_H
        (fun i hi => by
          have hprev : NarrAt s (139 + h + (i + 1)) ((sib :: rest)[i + 1]'(by simp only [List.length_cons]; omega)) :=
            hauth (i + 1) (by simp only [List.length_cons]; omega)
          rw [show 139 + (h + 1) + i = 139 + h + (i + 1) by omega]
          exact NarrAt.of_memEqOutside (by unfold N_NARR; omega)
            hmem1 (by intro r hr; simp [hbhoMem] at hr; rcases hr with rfl | rfl <;> decide) hprev)
    )).conseq (m₂ := 66 * (sib :: rest).length) (by simp only [List.length_cons]; omega) ?_
    rintro t root c ⟨s1, ans, c₁, c₂, ⟨_, _, _, _, _, _, _, hregs1, hmem1, hst1, hcy1⟩, _,
      ⟨htpc, htH, ht8, ht19, ht23, ht24, ht25, hregs2, hmem2, hst2, hcy2⟩, _, rfl⟩ _
    simp only [List.length_cons]
    refine ⟨htpc, htH, by rw [ht8]; congr 1; omega,
      by rw [ht19, Nat.div_div_eq_div_mul, ← pow_succ'], ht23, ht24, ht25,
      hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2,
      by simp only [ExecCost.add] at hst2 ⊢; omega,
      by simp only [ExecCost.add] at hcy2 ⊢; omega⟩

/-- `ver_u_loop` at `s0 = 3` (the merged forest root): `[182]` `a0 = 142`, `[183]` read the top sibling,
    `[184..185]` fall through, `[186..189]` `t3..t5 = s7..s9`, `t0 = s3 & 1`, `[190]` `call store_child`,
    `[191]` `j ver_ht_init`. `27` steps / `27` cycles; `CHILD = mergedChildren idx top sib`, no hash. -/
private theorem verU_store (idx : Nat) (sib : Node) (top : BitVec 256) (hidx : idx < 4096)
    (s : MachineState) (hpc : s.pc = TP 182)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 3)
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 idx)
    (hx23 : s.getReg .x23 = nodeLo0 (merkleNodeOf top))
    (hx24 : s.getReg .x24 = nodeLo1 (merkleNodeOf top))
    (hx25 : s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf top)))
    (hsib : NarrAt s (139 + 3) sib) :
    ∃ t : MachineState, Steps verifyImage s 27 27 t ∧
      t.pc = TP 210 ∧
      ChildAt t (mergedChildren idx top sib) ∧
      RegsPreserved [.x1, .x5, .x6, .x10, .x14, .x15, .x16, .x28, .x29, .x30] s t ∧
      MemEqOutside childMem s t := by
  have hsubRd : CodeAt verifyImage (TP 182) vrBlkURead :=
    CodeAt.sub codeAt_verifyTop 182 1 (by rw [verifyTopCode_len]; decide)
  have hsubChk : CodeAt verifyImage (TP 184) vrBlkUChk :=
    CodeAt.sub codeAt_verifyTop 184 2 (by rw [verifyTopCode_len]; decide)
  have hsubSt : CodeAt verifyImage (TP 186) vrBlkUStore :=
    CodeAt.sub codeAt_verifyTop 186 4 (by rw [verifyTopCode_len]; decide)
  have hsubJ : CodeAt verifyImage (TP 191) vrBlkUJDone :=
    CodeAt.sub codeAt_verifyTop 191 1 (by rw [verifyTopCode_len]; decide)
  -- [182] a0 = 139 + 3
  have hst1 : Steps verifyImage s 1 1 _ := symRun_reloc vrSymURead vrIndepURead hsubRd s hpc trivial
  set s1 := vrSymURead.res.st.toState s (vrSymURead.res.pc.eval s + (TP 182 - 0x1000#64)) with hs1d
  have hpc1 : s1.pc = TP 183 := by simp only [hs1d, SymState.toState_pc, vrSymURead.res, E.eval]; decide
  have hregs1 : RegsPreserved [.x10] s s1 := SymState.regsPreserved vrPresURead s _
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilURead s _
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (139 + 3) := by
    simp only [hs1d, SymState.toState_getReg, vrSymURead.res, RegFile.get, E.eval, BinOp.eval, hx8]
    rfl
  -- [183] call read_sig_node
  have hstJ := vrCallRsnU s1 hpc1
  set s2 := (s1.setReg .x1 (TP 184)).setPC AutoLayout.VR_PC_read_sig_node with hs2d
  have hm2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
    rw [hs2d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1]
  obtain ⟨s3, hstRsn, hpc3', hs3_14, hs3_15, hs3_16, hmem3, hregs3⟩ :=
    readSigNode_narr codeAt_readSigNode_verify s2 rfl (139 + 3) (by unfold N_NARR; omega)
      (by rw [hs2d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s1 .x1 .x10 _ (by decide), hs1_10])
      sib ⟨by rw [hm2]; exact hsib.1, by rw [hm2]; exact hsib.2.1, by rw [hm2]; exact hsib.2.2⟩
  have hpc3 : s3.pc = TP 184 := by
    rw [hpc3', hs2d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
  have hregs_s3 : RegsPreserved [.x1, .x5, .x6, .x10, .x14, .x15, .x16] s s3 := by
    refine RegsPreserved.trans_same ?_ (hregs3.mono (by decide))
    refine RegsPreserved.trans_same ?_ (setPC_regsPreserved _ _ _)
    refine RegsPreserved.trans_same ?_ (setReg_regsPreserved (by decide) s1 _)
    exact hregs1.mono (by decide)
  have hmem_s3 : ∀ a, s3.getMem a = s.getMem a := fun a => by rw [hmem3, hm2]
  -- [184..185] `li t0, 3; bne s0, t0` falls through
  have hstChk : Steps verifyImage s3 2 2 _ := symRun_reloc vrSymUChk vrIndepUChk hsubChk s3 hpc3 trivial
  set s4 := vrSymUChk.res.st.toState s3 (vrSymUChk.res.pc.eval s3 + (TP 184 - 0x1000#64)) with hs4d
  have hregs4 : RegsPreserved [.x5] s3 s4 := SymState.regsPreserved vrPresUChk s3 _
  have hpc4 : s4.pc = TP 186 := by
    have h8 : s3.getReg .x8 = BitVec.ofNat 64 3 := by rw [hregs_s3 .x8 (by decide), hx8]
    simp only [hs4d, SymState.toState_pc, vrSymUChk.res, E.eval, CmpOp.eval, h8]
    decide
  -- [186..189] t3..t5 = s7..s9, t0 = s3 & 1
  have hstSt : Steps verifyImage s4 4 4 _ := symRun_reloc vrSymUStore vrIndepUStore hsubSt s4 hpc4 trivial
  set s5 := vrSymUStore.res.st.toState s4 (vrSymUStore.res.pc.eval s4 + (TP 186 - 0x1000#64)) with hs5d
  have hregs5 : RegsPreserved [.x5, .x28, .x29, .x30] s4 s5 := SymState.regsPreserved vrPresUStore s4 _
  have hpc5 : s5.pc = TP 190 := by simp only [hs5d, SymState.toState_pc, vrSymUStore.res, E.eval]; decide
  have hr4 : ∀ r, r ∉ [Reg.x1, .x5, .x6, .x10, .x14, .x15, .x16] → s4.getReg r = s.getReg r := fun r hr => by
    rw [hregs4 r (by revert hr; simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto), hregs_s3 r hr]
  have hs5_5 : s5.getReg .x5 = BitVec.ofNat 64 (idx % 2) := by
    simp only [hs5d, SymState.toState_getReg, vrSymUStore.res, RegFile.get, E.eval, BinOp.eval,
      hr4 .x19 (by decide), hx19]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega),
        show (1#64 : Word).toNat = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
        bv_ofNat_toNat_small (by omega)]
  have hs5_28 : s5.getReg .x28 = nodeLo0 (merkleNodeOf top) := by
    simp only [hs5d, SymState.toState_getReg, vrSymUStore.res, RegFile.get, E.eval, hr4 .x23 (by decide), hx23]
  have hs5_29 : s5.getReg .x29 = nodeLo1 (merkleNodeOf top) := by
    simp only [hs5d, SymState.toState_getReg, vrSymUStore.res, RegFile.get, E.eval, hr4 .x24 (by decide), hx24]
  have hs5_30 : s5.getReg .x30 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf top)) := by
    simp only [hs5d, SymState.toState_getReg, vrSymUStore.res, RegFile.get, E.eval, hr4 .x25 (by decide), hx25]
  have hs5_14 : s5.getReg .x14 = nodeLo0 sib := by rw [hregs5 .x14 (by decide), hregs4 .x14 (by decide), hs3_14]
  have hs5_15 : s5.getReg .x15 = nodeLo1 sib := by rw [hregs5 .x15 (by decide), hregs4 .x15 (by decide), hs3_15]
  have hs5_16 : s5.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib) := by
    rw [hregs5 .x16 (by decide), hregs4 .x16 (by decide), hs3_16]
  -- [190] call store_child
  have hstJ2 := vrCallSc s5 hpc5
  set s6 := (s5.setReg .x1 (TP 191)).setPC AutoLayout.VR_PC_store_child with hs6d
  have g6 : ∀ r, r ≠ Reg.x1 → s6.getReg r = s5.getReg r := fun r hr => by
    rw [hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s5 .x1 r _ (Ne.symm hr)]
  obtain ⟨s7, hstSc, hpc7, hch7, hregs7, hmem7⟩ :=
    storeChild_spec s6 rfl (merkleNodeOf top) sib (idx % 2) (Nat.mod_lt _ (by decide))
      (by rw [g6 .x5 (by decide), hs5_5]) (by rw [g6 .x28 (by decide), hs5_28]) (by rw [g6 .x29 (by decide), hs5_29])
      (by rw [g6 .x30 (by decide), hs5_30]) (by rw [g6 .x14 (by decide), hs5_14]) (by rw [g6 .x15 (by decide), hs5_15])
      (by rw [g6 .x16 (by decide), hs5_16])
  have hpc7' : s7.pc = TP 191 := by
    rw [hpc7, hs6d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
  -- [191] j ver_ht_init
  have hstJd : Steps verifyImage s7 1 1 _ := symRun_reloc vrSymUJDone vrIndepUJDone hsubJ s7 hpc7' trivial
  set s8 := vrSymUJDone.res.st.toState s7 (vrSymUJDone.res.pc.eval s7 + (TP 191 - 0x1000#64)) with hs8d
  have hregs8 : RegsPreserved [] s7 s8 := SymState.regsPreserved vrPresUJDone s7 _
  have hmem8 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil vrMemNilUJDone s7 _
  have hpc8 : s8.pc = TP 210 := by simp only [hs8d, SymState.toState_pc, vrSymUJDone.res, E.eval]; decide
  have hm6 : ∀ a, s6.getMem a = s.getMem a := fun a => by
    rw [hs6d, MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.memEq_of_nil vrMemNilUStore s4 _,
      SymState.memEq_of_nil vrMemNilUChk s3 _, hmem_s3]
  refine ⟨s8, Steps.of_eq (((((((hst1.trans hstJ).trans hstRsn).trans hstChk).trans hstSt).trans hstJ2).trans
      hstSc).trans hstJd) rfl rfl, hpc8, ?_, ?_, ?_⟩
  · unfold mergedChildren; exact ChildAt.of_memEq hmem8 hch7
  · intro r hr
    have hr1 : r ≠ Reg.x1 := fun h => hr (by subst h; decide)
    have hr5 : r ≠ Reg.x5 := fun h => hr (by subst h; decide)
    have hr6 : r ≠ Reg.x6 := fun h => hr (by subst h; decide)
    have hr28 : r ≠ Reg.x28 := fun h => hr (by subst h; decide)
    have hr29 : r ≠ Reg.x29 := fun h => hr (by subst h; decide)
    have hr30 : r ≠ Reg.x30 := fun h => hr (by subst h; decide)
    rw [hregs8 r (by simp), hregs7 r (by simp [hr6]), g6 r hr1, hregs5 r (by simp [hr5, hr28, hr29, hr30]),
      hregs4 r (by simp [hr5]), hregs_s3 r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; intro hc
        rcases hc with h | h | h | h | h | h | h <;> subst h <;> exact hr (by decide))]
  · intro a ha; rw [hmem8 a, hmem7 a ha, hm6 a]

/-! ### Owner-tree climb (`ver_bgs_climb`, words `112..194`) ↔ `bgsVerifyOwnerClimbM` -/

private theorem hbho_aligned : ∀ rng ∈ hbhoMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  intro rng hrng; simp only [hbhoMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl <;> decide

private theorem ccap_of_hbho {s t : MachineState} (hm : MemEqOutside hbhoMem s t) (h : CCapTableAt s) :
    CCapTableAt t := by
  intro j hj
  rw [hm.getByte hbho_aligned (ADDR_CCAP + BitVec.ofNat 64 j) (fun rng hrng => by
    rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
    simp only [hbhoMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl <;> omega)]
  exact h j hj

private theorem dig_of_hbho {s t : MachineState} (hm : MemEqOutside hbhoMem s t) {j : Nat} (hj : j < 24) :
    t.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) :=
  hm.getByte hbho_aligned _ (fun rng hrng => by
    rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
    simp only [hbhoMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl <;> omega)

private theorem narr_of_hbho {s t : MachineState} (hm : MemEqOutside hbhoMem s t) {j : Nat} {nd : Node}
    (hj : j < N_NARR) (h : NarrAt s j nd) : NarrAt t j nd :=
  NarrAt.of_memEqOutside hj hm (by
    intro r hr; simp only [hbhoMem, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide) h

/-- Registers written by the owner climb. -/
def verClimbClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x21, .x22, .x23, .x24, .x25,
    .x26, .x28, .x29, .x30, .x31]

/-- Node reduction held in `a4..a6` by the climb: `chainNodeOf` while levels remain, `merkleNodeOf`
    after the last (`j = 0`) level. -/
def climbRed (rem : Nat) (a : BitVec 256) : Node := if rem = 0 then merkleNodeOf a else chainNodeOf a

/-- Step / cycle bounds of the climb from height `h0` with `rem` levels left. -/
def climbSteps : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, h0 => (133 + 52 * bgsCap (4 - h0)) + climbSteps rem (h0 + 1)

def climbCycles : Nat → Nat → Nat
  | 0, _ => 0
  | rem + 1, h0 => (266 + 316 * bgsCap (4 - h0)) + climbCycles rem (h0 + 1)

theorem climb_five : climbSteps 5 0 = 2173 ∧ climbCycles 5 0 = 10494 := by decide

private theorem rc_cost_bounds {thr start n : Nat} {c : ExecCost}
    (h : c = if n = 0 then ⟨2, 2, 0, 0⟩ else
      ((ExecCost.mk 13 13 0 0).add (rcLoopCost thr start n)).add ⟨1, 1, 0, 0⟩) :
    c.steps ≤ 14 + 26 * n ∧ c.cycles ≤ 14 + 158 * n ∧ c.blocks = n ∧ c.calls = n := by
  subst h; exact runChain_cost_le thr start n

private theorem jal_mem (s : MachineState) (v p : Word) : ∀ a, ((s.setReg .x1 v).setPC p).getMem a = s.getMem a :=
  fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem jal_getReg (s : MachineState) (v p : Word) {r : Reg} (hr : r ≠ .x1) :
    ((s.setReg .x1 v).setPC p).getReg r = s.getReg r := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hr)]

private theorem jal_ra (s : MachineState) (v p : Word) : ((s.setReg .x1 v).setPC p).getReg .x1 = v := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]

private theorem lbu_byte_eq {s : MachineState} {rd : Reg} {a : Word} (hrd : rd ≠ .x0) :
    ((s.setReg rd ((s.getByte a).zeroExtend 64)).setPC (s.pc + 4#64)).getReg rd = (s.getByte a).zeroExtend 64 := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd]

private theorem zext_byte_ofNat {b : BitVec 8} {n : Nat} (h : b.toNat = n) (hn : n < 256) :
    b.zeroExtend 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq; rw [bv_zeroExtend8_toNat, h, bv_ofNat_toNat_small (by omega)]

private theorem verClimb_iter (pos layer owner eb h0 idx : Nat) (cw : BgsDigits) (sigLayer : List Node)
    (nd : Node) (hl : layer < 9) (hown : owner < 128) (heb : eb + 5 ≤ N_NARR)
    (hcw : ∀ j : Fin 6, (cw j).val ≤ bgsCap j.val) (hh0 : h0 < 5) (hidx : idx < 32)
    (s : MachineState) (hpc : s.pc = TP 113)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 eb)
    (hx21 : s.getReg .x21 = BitVec.ofNat 64 h0)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 idx)
    (hx14 : s.getReg .x14 = nodeLo0 nd)
    (hx15 : s.getReg .x15 = nodeLo1 nd)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd))
    (hsig : ∀ j < 5, NarrAt s (eb + j) (sigLayer.getD j 0))
    (hccap : CCapTableAt s)
    (hdig : ∀ j : Fin 6, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val) :
    let j := 4 - h0
    let cap := bgsCap j
    let e := if hj : j < 6 then (cw ⟨j, hj⟩).val else 0
    SimRun verifyImage s
      (do
        let gCur ← bgsGuardChainM pos layer owner j idx 0 cap nd
        let gSib ← bgsGuardChainM pos layer owner j (idx ^^^ 1) (cap - e) e (sigLayer.getD j 0)
        hQuery (wireBgsNode pos 0 layer owner j (idx / 2)
          (if idx % 2 = 0 then gCur else gSib) (if idx % 2 = 0 then gSib else gCur)))
      (133 + 52 * cap)
      (fun t ans c =>
        t.pc = (if h0 + 1 < 5 then TP 113 else TP 174) ∧
        t.getReg .x14 = nodeLo0 (climbRed (4 - h0) ans) ∧
        t.getReg .x15 = nodeLo1 (climbRed (4 - h0) ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (climbRed (4 - h0) ans)) ∧
        HoutAt t ans ∧
        t.getReg .x21 = BitVec.ofNat 64 (h0 + 1) ∧
        t.getReg .x22 = BitVec.ofNat 64 (idx / 2) ∧
        RegsPreserved verClimbClob s t ∧ MemEqOutside hbhoMem s t ∧
        c.steps ≤ 133 + 52 * cap ∧ c.cycles ≤ 266 + 316 * cap) := by
  intro j cap e
  have hj5 : j < 5 := by omega
  have hj6 : j < 6 := by omega
  have hcap7 : cap ≤ 7 := bgsCap_le_7 hj5
  have he_def : e = (cw ⟨j, hj6⟩).val := by simp [e, hj6]
  have he_le : e ≤ cap := by rw [he_def]; exact hcw ⟨j, hj6⟩
  have hl16 : layer < 16 := by omega
  have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
  have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
  have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
  have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
  have hjsub : 4#64 - BitVec.ofNat 64 h0 = BitVec.ofNat 64 j := bv_ofNat_sub (by omega) (by omega)
  have hsubCurCh : CodeAt verifyImage (TP 113) vrBlkVbcCurCh :=
    CodeAt.sub codeAt_verifyTop 113 14 (by rw [verifyTopCode_len]; decide)
  have hsubA7 : CodeAt verifyImage (TP 128) vrBlkVbcA7 :=
    CodeAt.sub codeAt_verifyTop 128 1 (by rw [verifyTopCode_len]; decide)
  have hsubRdSib : CodeAt verifyImage (TP 130) vrBlkVbcRdSib :=
    CodeAt.sub codeAt_verifyTop 130 4 (by rw [verifyTopCode_len]; decide)
  have hsubSib0 : CodeAt verifyImage (TP 135) vrBlkVbcSibCh0 :=
    CodeAt.sub codeAt_verifyTop 135 3 (by rw [verifyTopCode_len]; decide)
  have hsubSib1 : CodeAt verifyImage (TP 139) vrBlkVbcSibCh1 :=
    CodeAt.sub codeAt_verifyTop 139 3 (by rw [verifyTopCode_len]; decide)
  have hsubSib2 : CodeAt verifyImage (TP 143) vrBlkVbcSibCh2 :=
    CodeAt.sub codeAt_verifyTop 143 11 (by rw [verifyTopCode_len]; decide)
  have hsubPre : CodeAt verifyImage (TP 155) vrBlkVbcPre :=
    CodeAt.sub codeAt_verifyTop 155 15 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (TP 171) vrBlkVbcPost :=
    CodeAt.sub codeAt_verifyTop 171 3 (by rw [verifyTopCode_len]; decide)
  have hlbu127 : verifyTopCode[127]? = some 0x0002c683#32 := rfl
  have hlbu138 : verifyTopCode[138]? = some 0x0002c303#32 := rfl
  have hlbu142 : verifyTopCode[142]? = some 0x0002c683#32 := rfl
  have hcapB : (s.getByte (ADDR_CCAP + BitVec.ofNat 64 j)).toNat = cap := by
    rw [hccap j hj6, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  ---------------------------------------------------------------- 1. cur guard chain setup
  have hst1a : Steps verifyImage s 14 14 _ := symRun_reloc vrSymVbcCurCh vrIndepVbcCurCh hsubCurCh s hpc trivial
  set s1a := vrSymVbcCurCh.res.st.toState s (vrSymVbcCurCh.res.pc.eval s + (TP 113 - 0x1000#64)) with hs1ad
  have hpc1a : s1a.pc = TP 127 := by simp only [hs1ad, SymState.toState_pc, vrSymVbcCurCh.res, E.eval]; decide
  have hregs1a : RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x26] s s1a := SymState.regsPreserved vrPresVbcCurCh s _
  have hmem1a : ∀ a, s1a.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilVbcCurCh s _
  have hs1a_26 : s1a.getReg .x26 = BitVec.ofNat 64 j := by
    simp only [hs1ad, SymState.toState_getReg, vrSymVbcCurCh.res, RegFile.get, E.eval, BinOp.eval, hx21, hjsub]
  have hs1a_10 : s1a.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer idx j 0 0 := by
    simp only [hs1ad, SymState.toState_getReg, vrSymVbcCurCh.res, RegFile.get, E.eval, BinOp.eval,
      hx8, hx22, hx21, hsh12, hsh16, hsh28, hjsub]
    exact pack_bgsGuard_w0 layer idx j hl16 (by omega) (by omega)
  have hs1a_11 : s1a.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
    simp only [hs1ad, SymState.toState_getReg, vrSymVbcCurCh.res, RegFile.get, E.eval, hx9]
  have hs1a_12 : s1a.getReg .x12 = BitVec.ofNat 64 0 := by simp [hs1ad, vrSymVbcCurCh.res, RegFile.get, E.eval]
  have hs1a_5 : s1a.getReg .x5 + signExtend12 0#12 = ADDR_CCAP + BitVec.ofNat 64 j := by
    simp only [hs1ad, SymState.toState_getReg, vrSymVbcCurCh.res, RegFile.get, E.eval, BinOp.eval, hx21, hjsub]
    simp [signExtend12, ADDR_CCAP, BitVec.add_comm]
  have hstLbu1 := Steps.of_lbu (by rw [CodeAt.fetch_at codeAt_verifyTop 127 _ hlbu127 s1a hpc1a, decode_lbu_x13_x5_0])
    (show accessValid (s1a.getReg .x5 + signExtend12 0#12) 1 = true by
      rw [hs1a_5, show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add]
      exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _))
  set s1 := (s1a.setReg .x13 ((s1a.getByte (s1a.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC
    (s1a.pc + 4#64) with hs1d
  have hpc1 : s1.pc = TP 128 := by change s1a.pc + 4#64 = _; rw [hpc1a]; decide
  have hregs1 : RegsPreserved [.x13] s1a s1 :=
    (setReg_regsPreserved (by decide) s1a _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1a]
  have hs1_13 : s1.getReg .x13 = BitVec.ofNat 64 cap := by
    rw [hs1d, lbu_byte_eq (by decide), hs1a_5]
    apply zext_byte_ofNat (by unfold MachineState.getByte; rw [hmem1a]; exact hcapB) (by omega)
  have hstA7 : Steps verifyImage s1 1 1 _ := symRun_reloc vrSymVbcA7 vrIndepVbcA7 hsubA7 s1 hpc1 trivial
  set s1b := vrSymVbcA7.res.st.toState s1 (vrSymVbcA7.res.pc.eval s1 + (TP 128 - 0x1000#64)) with hs1bd
  have hpc1b : s1b.pc = TP 129 := by simp only [hs1bd, SymState.toState_pc, vrSymVbcA7.res, E.eval]; decide
  have hregs1b : RegsPreserved [.x17] s1 s1b := SymState.regsPreserved vrPresVbcA7 s1 _
  have hmem1b : ∀ a, s1b.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil vrMemNilVbcA7 s1 _ a).trans (hmem1 a)
  have hs1b_17 : s1b.getReg .x17 = BitVec.ofNat 64 0 := by simp [hs1bd, vrSymVbcA7.res, RegFile.get, E.eval]
  have hstJ1 := vrCallRcCur s1b hpc1b
  set s2 := (s1b.setReg .x1 (TP 130)).setPC AutoLayout.VR_PC_run_chain with hs2d
  have hregs_s2 : RegsPreserved [.x1, .x5, .x7, .x10, .x11, .x12, .x13, .x17, .x26] s s2 := by
    refine RegsPreserved.trans_same ?_ ((jal_regs s1b _ _).mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs1b.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs1.mono (by decide))
    exact hregs1a.mono (by decide)
  have hr2 : ∀ r, r ∉ [Reg.x1, .x17] → s2.getReg r = s1.getReg r := fun r hr => by
    have hr' : r ≠ .x1 ∧ r ≠ .x17 := by simpa using hr
    rw [hs2d, jal_getReg _ _ _ hr'.1, hregs1b r (by simpa using hr'.2)]
  have hrc1 := runChain_spec codeAt_runChain_verify KIND_BGS_GUARD layer (bgsWord1 pos 0 owner) idx j 0 0 cap
    nd (by decide) hl16 (by omega) (by omega) (by decide) (by omega) s2 rfl
    (by rw [hr2 .x10 (by decide), hs1d, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1a_10])
    (by rw [hr2 .x11 (by decide), hs1d, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1a_11])
    (by rw [hr2 .x12 (by decide), hs1d, MachineState.getReg_setPC,
      MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1a_12])
    (by rw [hr2 .x13 (by decide), hs1_13])
    (by rw [hregs_s2 .x14 (by decide), hx14])
    (by rw [hregs_s2 .x15 (by decide), hx15])
    (by rw [hregs_s2 .x16 (by decide), hx16])
    (by rw [hs2d, jal_getReg _ _ _ (by decide), hs1b_17])
  rw [chainWireM_eq_bgsGuardChainM pos layer owner j idx 0 (Or.inr ⟨by unfold BGS_L; omega, rfl⟩) cap 0
    nd (by omega)] at hrc1
  have hPre1 : Steps verifyImage s (14 + 1 + 1 + 1) (14 + 1 + 1 + 1) s2 :=
    Steps.of_eq (((hst1a.trans hstLbu1).trans hstA7).trans hstJ1) rfl rfl
  have hrc1Run := SimRun.steps_then hPre1 hrc1
  let PC1 : MachineState → BitVec 256 → ExecCost → Prop := fun t ans c =>
    t.pc = (if h0 + 1 < 5 then TP 113 else TP 174) ∧
    t.getReg .x14 = nodeLo0 (climbRed (4 - h0) ans) ∧
    t.getReg .x15 = nodeLo1 (climbRed (4 - h0) ans) ∧
    t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (climbRed (4 - h0) ans)) ∧
    HoutAt t ans ∧
    t.getReg .x21 = BitVec.ofNat 64 (h0 + 1) ∧
    t.getReg .x22 = BitVec.ofNat 64 (idx / 2) ∧
    RegsPreserved verClimbClob s t ∧ MemEqOutside hbhoMem s t ∧
    c.steps ≤ 102 + 26 * e ∧ c.cycles ≤ 235 + 158 * e
  refine (SimRun.bind hrc1Run (m₂ := 102 + 26 * e) (P₂ := fun _ _ _ => PC1)
    (fun s3 gCur _ ⟨cR1, ⟨hpc3, hs3_14, hs3_15, hs3_16, hregs3, hmem3, _⟩, _, _⟩ _ => by
      ---------------------------------------------------------- 2. read sib + sib chain setup
      have hpc3' : s3.pc = TP 130 := by rw [hpc3, hs2d, jal_ra]; decide
      have hmem_s3 : MemEqOutside hbhoMem s s3 := fun a ha => by
        rw [hmem3 a ha, hs2d, jal_mem, hmem1b]
      have hregs_s3 : RegsPreserved (runChainClob ++ [.x1, .x13, .x17, .x26]) s s3 :=
        RegsPreserved.trans_same (hregs_s2.mono (by decide)) (hregs3.mono (by decide))
      have hs3_26 : s3.getReg .x26 = BitVec.ofNat 64 j := by
        rw [hregs3 .x26 (by decide), hr2 .x26 (by decide), hs1d, MachineState.getReg_setPC,
          MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1a_26]
      have hs3_17 : s3.getReg .x17 = BitVec.ofNat 64 0 := by
        rw [hregs3 .x17 (by decide), hs2d, jal_getReg _ _ _ (by decide), hs1b_17]
      have hst4 : Steps verifyImage s3 4 4 _ := symRun_reloc vrSymVbcRdSib vrIndepVbcRdSib hsubRdSib s3 hpc3' trivial
      set s4 := vrSymVbcRdSib.res.st.toState s3 (vrSymVbcRdSib.res.pc.eval s3 + (TP 130 - 0x1000#64)) with hs4d
      have hpc4 : s4.pc = TP 134 := by simp only [hs4d, SymState.toState_pc, vrSymVbcRdSib.res, E.eval]; decide
      have hregs4 : RegsPreserved [.x10, .x23, .x24, .x25] s3 s4 := SymState.regsPreserved vrPresVbcRdSib s3 _
      have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil vrMemNilVbcRdSib s3 _
      have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 (eb + j) := by
        simp only [hs4d, SymState.toState_getReg, vrSymVbcRdSib.res, RegFile.get, E.eval, BinOp.eval,
          hregs_s3 .x20 (by decide), hx20, hs3_26, bv_ofNat_add]
      have hs4_23 : s4.getReg .x23 = nodeLo0 gCur := by simp [hs4d, vrSymVbcRdSib.res, RegFile.get, E.eval, hs3_14]
      have hs4_24 : s4.getReg .x24 = nodeLo1 gCur := by simp [hs4d, vrSymVbcRdSib.res, RegFile.get, E.eval, hs3_15]
      have hs4_25 : s4.getReg .x25 = BitVec.ofNat 64 (nodeHiBit gCur) := by
        simp [hs4d, vrSymVbcRdSib.res, RegFile.get, E.eval, hs3_16]
      have hstJ2 := vrCallRsnSib s4 hpc4
      set s5 := (s4.setReg .x1 (TP 135)).setPC AutoLayout.VR_PC_read_sig_node with hs5d
      have hnarr5 : NarrAt s5 (eb + j) (sigLayer.getD j 0) := by
        have h0 := narr_of_hbho hmem_s3 (by omega) (hsig j hj5)
        exact ⟨by rw [hs5d, jal_mem, hmem4]; exact h0.1, by rw [hs5d, jal_mem, hmem4]; exact h0.2.1,
          by rw [hs5d, jal_mem, hmem4]; exact h0.2.2⟩
      obtain ⟨s6, hstRsn, hpc6', hs6_14, hs6_15, hs6_16, hmem6, hregs6⟩ :=
        readSigNode_narr codeAt_readSigNode_verify s5 rfl (eb + j) (by omega)
          (by rw [hs5d, jal_getReg _ _ _ (by decide), hs4_10]) _ hnarr5
      have hpc6 : s6.pc = TP 135 := by rw [hpc6', hs5d, jal_ra]; decide
      have hmem_s6 : MemEqOutside hbhoMem s s6 := fun a ha => by
        rw [hmem6, hs5d, jal_mem, hmem4, hmem_s3 a ha]
      have hregs36 : RegsPreserved [.x1, .x5, .x6, .x10, .x14, .x15, .x16, .x23, .x24, .x25] s3 s6 := by
        refine RegsPreserved.trans_same ?_ (hregs6.mono (by decide))
        refine RegsPreserved.trans_same ?_ ((jal_regs s4 _ _).mono (by decide))
        exact hregs4.mono (by decide)
      have hccap6 : CCapTableAt s6 := ccap_of_hbho hmem_s6 hccap
      have hs6_26 : s6.getReg .x26 = BitVec.ofNat 64 j := by rw [hregs36 .x26 (by decide), hs3_26]
      -- [135..138] t1 = CCAP[j]
      have hst7a : Steps verifyImage s6 3 3 _ := symRun_reloc vrSymVbcSibCh0 vrIndepVbcSibCh0 hsubSib0 s6 hpc6 trivial
      set s7a := vrSymVbcSibCh0.res.st.toState s6 (vrSymVbcSibCh0.res.pc.eval s6 + (TP 135 - 0x1000#64)) with hs7ad
      have hpc7a : s7a.pc = TP 138 := by simp only [hs7ad, SymState.toState_pc, vrSymVbcSibCh0.res, E.eval]; decide
      have hregs7a : RegsPreserved [.x5] s6 s7a := SymState.regsPreserved vrPresVbcSibCh0 s6 _
      have hs7a_5 : s7a.getReg .x5 + signExtend12 0#12 = ADDR_CCAP + BitVec.ofNat 64 j := by
        simp only [hs7ad, SymState.toState_getReg, vrSymVbcSibCh0.res, RegFile.get, E.eval, BinOp.eval, hs6_26]
        simp [signExtend12, ADDR_CCAP, BitVec.add_comm]
      have hmem7a : ∀ a, s7a.getMem a = s6.getMem a := SymState.memEq_of_nil vrMemNilVbcSibCh0 s6 _
      have hstLbu2 := Steps.of_lbu (by rw [CodeAt.fetch_at codeAt_verifyTop 138 _ hlbu138 s7a hpc7a, decode_lbu_x6_x5_0])
        (show accessValid (s7a.getReg .x5 + signExtend12 0#12) 1 = true by
          rw [hs7a_5, show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add]
          exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _))
      set s7b := (s7a.setReg .x6 ((s7a.getByte (s7a.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC
        (s7a.pc + 4#64) with hs7bd
      have hpc7b : s7b.pc = TP 139 := by change s7a.pc + 4#64 = _; rw [hpc7a]; decide
      have hmem7b : ∀ a, s7b.getMem a = s6.getMem a := fun a => by
        rw [hs7bd, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7a]
      have hregs7b : RegsPreserved [.x5, .x6] s6 s7b :=
        RegsPreserved.trans_same (hregs7a.mono (by decide))
          (((setReg_regsPreserved (by decide) s7a _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
            : RegsPreserved [.x6] s7a s7b).mono (by decide))
      have hs7b_6 : s7b.getReg .x6 = BitVec.ofNat 64 cap := by
        rw [hs7bd, lbu_byte_eq (by decide), hs7a_5]
        apply zext_byte_ofNat _ (by omega)
        have hgb : s7a.getByte (ADDR_CCAP + BitVec.ofNat 64 j) = s6.getByte (ADDR_CCAP + BitVec.ofNat 64 j) := by
          unfold MachineState.getByte; rw [hmem7a]
        rw [hgb, hccap6 j hj6, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      -- [139..142] a3 = DIGITS[j]
      have hs7b_26 : s7b.getReg .x26 = BitVec.ofNat 64 j := by rw [hregs7b .x26 (by decide), hs6_26]
      have hst7c : Steps verifyImage s7b 3 3 _ := symRun_reloc vrSymVbcSibCh1 vrIndepVbcSibCh1 hsubSib1 s7b hpc7b trivial
      set s7c := vrSymVbcSibCh1.res.st.toState s7b (vrSymVbcSibCh1.res.pc.eval s7b + (TP 139 - 0x1000#64)) with hs7cd
      have hpc7c : s7c.pc = TP 142 := by simp only [hs7cd, SymState.toState_pc, vrSymVbcSibCh1.res, E.eval]; decide
      have hregs7c : RegsPreserved [.x5] s7b s7c := SymState.regsPreserved vrPresVbcSibCh1 s7b _
      have hs7c_5 : s7c.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 j := by
        simp only [hs7cd, SymState.toState_getReg, vrSymVbcSibCh1.res, RegFile.get, E.eval, BinOp.eval, hs7b_26]
        simp [signExtend12, ADDR_DIGITS, BitVec.add_comm]
      have hmem7c : ∀ a, s7c.getMem a = s6.getMem a := fun a =>
        (SymState.memEq_of_nil vrMemNilVbcSibCh1 s7b _ a).trans (hmem7b a)
      have hstLbu3 := Steps.of_lbu (by rw [CodeAt.fetch_at codeAt_verifyTop 142 _ hlbu142 s7c hpc7c, decode_lbu_x13_x5_0])
        (show accessValid (s7c.getReg .x5 + signExtend12 0#12) 1 = true by
          rw [hs7c_5, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add]
          exact accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES; omega) (Nat.mod_one _))
      set s7d := (s7c.setReg .x13 ((s7c.getByte (s7c.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC
        (s7c.pc + 4#64) with hs7dd
      have hpc7d : s7d.pc = TP 143 := by change s7c.pc + 4#64 = _; rw [hpc7c]; decide
      have hmem7d : ∀ a, s7d.getMem a = s6.getMem a := fun a => by
        rw [hs7dd, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem7c]
      have hregs7d : RegsPreserved [.x5, .x6, .x13] s6 s7d := by
        refine RegsPreserved.trans_same ?_ ((((setReg_regsPreserved (by decide) s7c _).trans (setPC_regsPreserved [] _ _)
          (fun _ h => h) (by simp)) : RegsPreserved [.x13] s7c s7d).mono (by decide))
        refine RegsPreserved.trans_same ?_ (hregs7c.mono (by decide))
        exact hregs7b.mono (by decide)
      have hs7d_13 : s7d.getReg .x13 = BitVec.ofNat 64 e := by
        rw [hs7dd, lbu_byte_eq (by decide), hs7c_5]
        apply zext_byte_ofNat _ (by omega)
        have hgb : s7c.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j) := by
          unfold MachineState.getByte; rw [hmem7c]
          exact congrArg (fun w => extractByte w (byteOffset (ADDR_DIGITS + BitVec.ofNat 64 j)))
            (by have := dig_of_hbho hmem_s6 (j := j) (by omega); unfold MachineState.getByte at this
                exact hmem_s6 _ (by
                  intro rng hrng
                  have hal : (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 j)).toNat = 0x1300 := by
                    rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add]
                    interval_cases j <;> decide
                  rw [hal]; simp only [hbhoMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
                  rcases hrng with rfl | rfl <;> decide))
        rw [hgb, he_def]; exact hdig ⟨j, hj6⟩
      have hs7d_6 : s7d.getReg .x6 = BitVec.ofNat 64 cap := by
        rw [hs7dd, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
          hregs7c .x6 (by decide), hs7b_6]
      -- [143..153] sib chain header
      have hst7 : Steps verifyImage s7d 11 11 _ := symRun_reloc vrSymVbcSibCh2 vrIndepVbcSibCh2 hsubSib2 s7d hpc7d trivial
      set s7 := vrSymVbcSibCh2.res.st.toState s7d (vrSymVbcSibCh2.res.pc.eval s7d + (TP 143 - 0x1000#64)) with hs7d'
      have hpc7 : s7.pc = TP 154 := by simp only [hs7d', SymState.toState_pc, vrSymVbcSibCh2.res, E.eval]; decide
      have hregs7 : RegsPreserved [.x7, .x10, .x11, .x12, .x17] s7d s7 := SymState.regsPreserved vrPresVbcSibCh2 s7d _
      have hmem7 : ∀ a, s7.getMem a = s6.getMem a := fun a =>
        (SymState.memEq_of_nil vrMemNilVbcSibCh2 s7d _ a).trans (hmem7d a)
      have hregs_s3_7 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x24, .x25]
          s3 s7 := by
        refine RegsPreserved.trans_same ?_ (hregs7.mono (by decide))
        refine RegsPreserved.trans_same ?_ (hregs7d.mono (by decide))
        exact hregs36.mono (by decide)
      have hs7_8 : s7.getReg .x8 = BitVec.ofNat 64 layer := by
        rw [hregs_s3_7 .x8 (by decide), hregs_s3 .x8 (by decide), hx8]
      have hs7_9 : s7.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
        rw [hregs_s3_7 .x9 (by decide), hregs_s3 .x9 (by decide), hx9]
      have hs7_22 : s7.getReg .x22 = BitVec.ofNat 64 idx := by
        rw [hregs_s3_7 .x22 (by decide), hregs_s3 .x22 (by decide), hx22]
      have hs7_26 : s7.getReg .x26 = BitVec.ofNat 64 j := by rw [hregs_s3_7 .x26 (by decide), hs3_26]
      have hs7_17 : s7.getReg .x17 = BitVec.ofNat 64 0 := by simp [hs7d', vrSymVbcSibCh2.res, RegFile.get, E.eval]
      have hs7_13 : s7.getReg .x13 = BitVec.ofNat 64 e := by rw [hregs7 .x13 (by decide), hs7d_13]
      have hs7_12 : s7.getReg .x12 = BitVec.ofNat 64 (cap - e) := by
        simp only [hs7d', SymState.toState_getReg, vrSymVbcSibCh2.res, RegFile.get, E.eval, BinOp.eval, hs7d_6, hs7d_13]
        exact bv_ofNat_sub he_le (by omega)
      have hs7_10 : s7.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer (idx ^^^ 1) j 0 0 := by
        simp only [hs7d', SymState.toState_getReg, vrSymVbcSibCh2.res, RegFile.get, E.eval, BinOp.eval,
          hregs7d .x8 (by decide), hregs36 .x8 (by decide), hregs_s3 .x8 (by decide), hx8,
          hregs7d .x22 (by decide), hregs36 .x22 (by decide), hregs_s3 .x22 (by decide), hx22,
          hregs7d .x26 (by decide), hs6_26, hsh12, hsh16, hsh28]
        rw [bv_ofNat_xor_64 (by omega)]
        exact pack_bgsGuard_w0 layer (idx ^^^ 1) j hl16 (by have := Nat.xor_lt_two_pow (n := 5) hidx (by decide : 1 < 2 ^ 5); omega) (by omega)
      have hs7_11 : s7.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
        simp only [hs7d', SymState.toState_getReg, vrSymVbcSibCh2.res, RegFile.get, E.eval,
          hregs7d .x9 (by decide), hregs36 .x9 (by decide), hregs_s3 .x9 (by decide), hx9]
      have hstJ3 := vrCallRcSib s7 hpc7
      set s8 := (s7.setReg .x1 (TP 155)).setPC AutoLayout.VR_PC_run_chain with hs8d
      have hrc2 := runChain_spec codeAt_runChain_verify KIND_BGS_GUARD layer (bgsWord1 pos 0 owner) (idx ^^^ 1) j 0
        (cap - e) e (sigLayer.getD j 0) (by decide) hl16
        (by have := Nat.xor_lt_two_pow (n := 5) hidx (by decide : 1 < 2 ^ 5); omega) (by omega) (by decide)
        (by omega) s8 rfl
        (by rw [hs8d, jal_getReg _ _ _ (by decide), hs7_10])
        (by rw [hs8d, jal_getReg _ _ _ (by decide), hs7_11])
        (by rw [hs8d, jal_getReg _ _ _ (by decide), hs7_12])
        (by rw [hs8d, jal_getReg _ _ _ (by decide), hs7_13])
        (by rw [hs8d, jal_getReg _ _ _ (by decide), hregs7 .x14 (by decide), hregs7d .x14 (by decide), hs6_14])
        (by rw [hs8d, jal_getReg _ _ _ (by decide), hregs7 .x15 (by decide), hregs7d .x15 (by decide), hs6_15])
        (by rw [hs8d, jal_getReg _ _ _ (by decide), hregs7 .x16 (by decide), hregs7d .x16 (by decide), hs6_16])
        (by rw [hs8d, jal_getReg _ _ _ (by decide), hs7_17])
      rw [chainWireM_eq_bgsGuardChainM pos layer owner j (idx ^^^ 1) 0 (Or.inr ⟨by unfold BGS_L; omega, rfl⟩) e
        (cap - e) (sigLayer.getD j 0) (by omega)] at hrc2
      have hPre2 : Steps verifyImage s3 (4 + 1 + 7 + 3 + 1 + 3 + 1 + 11 + 1) (4 + 1 + 7 + 3 + 1 + 3 + 1 + 11 + 1) s8 :=
        Steps.of_eq ((((((((hst4.trans hstJ2).trans hstRsn).trans hst7a).trans hstLbu2).trans hst7c).trans
          hstLbu3).trans hst7).trans hstJ3) rfl rfl
      have hrc2Run := SimRun.steps_then hPre2 hrc2
      have hmem_s8 : MemEqOutside hbhoMem s s8 := fun a ha => by rw [hs8d, jal_mem, hmem7, hmem_s6 a ha]
      have hregs_s3_8 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x23, .x24, .x25]
          s3 s8 := RegsPreserved.trans_same hregs_s3_7 ((jal_regs s7 _ _).mono (by decide))
      let PN : MachineState → BitVec 256 → ExecCost → Prop := fun t ans c =>
        t.pc = (if h0 + 1 < 5 then TP 113 else TP 174) ∧
        t.getReg .x14 = nodeLo0 (climbRed (4 - h0) ans) ∧
        t.getReg .x15 = nodeLo1 (climbRed (4 - h0) ans) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (climbRed (4 - h0) ans)) ∧
        HoutAt t ans ∧
        t.getReg .x21 = BitVec.ofNat 64 (h0 + 1) ∧
        t.getReg .x22 = BitVec.ofNat 64 (idx / 2) ∧
        RegsPreserved verClimbClob s t ∧ MemEqOutside hbhoMem s t ∧
        c.steps ≤ 56 ∧ c.cycles ≤ 189
      refine (SimRun.bind hrc2Run (m₂ := 56) (P₂ := fun _ _ _ => PN)
        (fun s9 gSib _ ⟨cR2, ⟨hpc9, hs9_14, hs9_15, hs9_16, hregs9, hmem9, _⟩, _, _⟩ _ => by
          have hpc9' : s9.pc = TP 155 := by rw [hpc9, hs8d, jal_ra]; decide
          have hregs_48 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17] s4 s8 := by
            refine RegsPreserved.trans_same ?_ ((jal_regs s7 _ _).mono (by decide))
            refine RegsPreserved.trans_same ?_ (hregs7.mono (by decide))
            refine RegsPreserved.trans_same ?_ (hregs7d.mono (by decide))
            refine RegsPreserved.trans_same ?_ (hregs6.mono (by decide))
            exact (jal_regs s4 _ _).mono (by decide)
          have hregs_s9 : RegsPreserved (runChainClob ++ [.x1, .x13, .x17, .x26, .x23, .x24, .x25]) s s9 := by
            refine RegsPreserved.trans_same ?_ (hregs9.mono (by decide))
            refine RegsPreserved.trans_same ?_ (hregs_s3_8.mono (by decide))
            exact hregs_s3.mono (by decide)
          have hmem_s9 : MemEqOutside hbhoMem s s9 := hmem_s8.trans hmem9
          have hs9_23 : s9.getReg .x23 = nodeLo0 gCur := by
            rw [hregs9 .x23 (by decide), hregs_48 .x23 (by decide), hs4_23]
          have hs9_24 : s9.getReg .x24 = nodeLo1 gCur := by
            rw [hregs9 .x24 (by decide), hregs_48 .x24 (by decide), hs4_24]
          have hs9_25 : s9.getReg .x25 = BitVec.ofNat 64 (nodeHiBit gCur) := by
            rw [hregs9 .x25 (by decide), hregs_48 .x25 (by decide), hs4_25]
          have hs9_22 : s9.getReg .x22 = BitVec.ofNat 64 idx := by rw [hregs_s9 .x22 (by decide), hx22]
          have hs9_8 : s9.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs_s9 .x8 (by decide), hx8]
          have hs9_9 : s9.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hregs_s9 .x9 (by decide), hx9]
          have hs9_21 : s9.getReg .x21 = BitVec.ofNat 64 h0 := by rw [hregs_s9 .x21 (by decide), hx21]
          have hs9_26 : s9.getReg .x26 = BitVec.ofNat 64 j := by
            rw [hregs9 .x26 (by decide), hs8d, jal_getReg _ _ _ (by decide), hs7_26]
          -- [155..169] t3..t5 = gCur, a2 = idx % 2, s6 = idx / 2, t0 = hdr0, a1 = w1, a3 = 56/57
          have hstPre : Steps verifyImage s9 15 15 _ := symRun_reloc vrSymVbcPre vrIndepVbcPre hsubPre s9 hpc9' trivial
          set s10 := vrSymVbcPre.res.st.toState s9 (vrSymVbcPre.res.pc.eval s9 + (TP 155 - 0x1000#64)) with hs10d
          have hregs10 : RegsPreserved [.x5, .x7, .x11, .x12, .x13, .x22, .x28, .x29, .x30] s9 s10 :=
            SymState.regsPreserved vrPresVbcPre s9 _
          have hmem10 : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil vrMemNilVbcPre s9 _
          have hpc10 : s10.pc = TP 170 := by simp only [hs10d, SymState.toState_pc, vrSymVbcPre.res, E.eval]; decide
          have hs10_14 : s10.getReg .x14 = nodeLo0 gSib := by rw [hregs10 .x14 (by decide), hs9_14]
          have hs10_15 : s10.getReg .x15 = nodeLo1 gSib := by rw [hregs10 .x15 (by decide), hs9_15]
          have hs10_16 : s10.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gSib) := by rw [hregs10 .x16 (by decide), hs9_16]
          have hs10_28 : s10.getReg .x28 = nodeLo0 gCur := by
            simp [hs10d, vrSymVbcPre.res, RegFile.get, E.eval, hs9_23]
          have hs10_29 : s10.getReg .x29 = nodeLo1 gCur := by
            simp [hs10d, vrSymVbcPre.res, RegFile.get, E.eval, hs9_24]
          have hs10_30 : s10.getReg .x30 = BitVec.ofNat 64 (nodeHiBit gCur) := by
            simp [hs10d, vrSymVbcPre.res, RegFile.get, E.eval, hs9_25]
          have hs10_12 : s10.getReg .x12 = BitVec.ofNat 64 (idx % 2) := by
            simp only [hs10d, SymState.toState_getReg, vrSymVbcPre.res, RegFile.get, E.eval, BinOp.eval, hs9_22]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega),
                show (1#64 : Word).toNat = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
                bv_ofNat_toNat_small (by omega)]
          have hs10_22 : s10.getReg .x22 = BitVec.ofNat 64 (idx / 2) := by
            simp only [hs10d, SymState.toState_getReg, vrSymVbcPre.res, RegFile.get, E.eval, BinOp.eval, hs9_22, hsh1]
            rw [bv_ofNat_shr_small (by omega), pow_one]
          have hs10_11 : s10.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
            simp [hs10d, vrSymVbcPre.res, RegFile.get, E.eval, hs9_9]
          have hs10_21 : s10.getReg .x21 = BitVec.ofNat 64 h0 := by rw [hregs10 .x21 (by decide), hs9_21]
          let hdr0 : Word :=
            ((1280#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 (idx / 2) <<< 16)) |||
              (BitVec.ofNat 64 j <<< 28)
          have hs10_5 : s10.getReg .x5 = hdr0 := by
            simp only [hs10d, SymState.toState_getReg, vrSymVbcPre.res, RegFile.get, E.eval, BinOp.eval,
              hs9_8, hs9_22, hs9_26, hsh1, hsh12, hsh16, hsh28, hdr0]
            rw [bv_ofNat_shr_small (by omega), pow_one]
          have hred : (if BitVec.ult 0#64 (BitVec.ofNat 64 j) then (1#64 : Word) else 0#64) + 56#64 =
              if !decide (j = 0) then 57#64 else 56#64 := by
            by_cases hj0 : j = 0
            · rw [hj0]; decide
            · have hult : BitVec.ult 0#64 (BitVec.ofNat 64 j) = true := by
                simp only [BitVec.ult, bv_ofNat_toNat_small (show j < 0x10000000 by omega), decide_eq_true_eq]
                show 0 < j; omega
              rw [hult]; simp [hj0]
          have hs10_13 : s10.getReg .x13 = if !decide (j = 0) then 57#64 else 56#64 := by
            simp only [hs10d, SymState.toState_getReg, vrSymVbcPre.res, RegFile.get, E.eval, BinOp.eval, hs9_26]
            exact hred
          -- [170] call hash_merkle_pair
          have hstJ4 := vrCallHmpClimb s10 hpc10
          set s11 := (s10.setReg .x1 (TP 171)).setPC AutoLayout.VR_PC_hash_merkle_pair with hs11d
          have hm11 : ∀ a, s11.getMem a = s9.getMem a := fun a => by
            rw [hs11d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem10]
          have hs11_ne : ∀ r, r ≠ Reg.x1 → s11.getReg r = s10.getReg r := fun r hr => by
            rw [hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_ne s10 .x1 r _ (Ne.symm hr)]
          have hHmp := hashMerklePair_spec (!decide (j = 0)) hdr0 (BitVec.ofNat 64 (bgsWord1 pos 0 owner))
            gCur gSib (idx % 2) (Nat.mod_lt _ (by decide)) s11 rfl
            (by rw [hs11_ne .x5 (by decide), hs10_5])
            (by rw [hs11_ne .x11 (by decide), hs10_11])
            (by rw [hs11_ne .x12 (by decide), hs10_12])
            (by rw [hs11_ne .x13 (by decide), hs10_13])
            (by rw [hs11_ne .x28 (by decide), hs10_28])
            (by rw [hs11_ne .x29 (by decide), hs10_29])
            (by rw [hs11_ne .x30 (by decide), hs10_30])
            (by rw [hs11_ne .x14 (by decide), hs10_14])
            (by rw [hs11_ne .x15 (by decide), hs10_15])
            (by rw [hs11_ne .x16 (by decide), hs10_16])
          let left := if idx % 2 = 0 then gCur else gSib
          let right := if idx % 2 = 0 then gSib else gCur
          have hq_eq : mkQuery 1 le_rfl (fun q =>
              if q = 0 then hdr0 ||| (BitVec.ofNat 64 (hiMaskOf [left, right]) <<< 40)
              else if q = 1 then BitVec.ofNat 64 (bgsWord1 pos 0 owner)
              else if q = 2 then nodeLo0 left
              else if q = 3 then nodeLo1 left
              else if q = 4 then nodeLo0 right
              else if q = 5 then nodeLo1 right
              else 0#64) = wireBgsNode pos 0 layer owner j (idx / 2) left right := by
            unfold wireBgsNode wireCircuit
            apply mkQuery_congr; intro w hw
            have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
            rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · simp only [↓reduceIte, hdr0]
              exact pack_bgsNode_w0 layer (idx / 2) j left right hl16 (by omega) (by omega)
            · simp
            · simp [nodesPayloadWord]
            · simp [nodesPayloadWord]
            · simp [nodesPayloadWord]
            · simp [nodesPayloadWord]
            · simp [nodesPayloadWord]
            · simp [nodesPayloadWord]
          dsimp only at hHmp
          rw [hq_eq] at hHmp
          have hPreN : Steps verifyImage s9 (15 + 1) (15 + 1) s11 := hstPre.trans hstJ4
          have hNodeRun := SimRun.steps_then hPreN hHmp
          have hregs_s11 : RegsPreserved (runChainClob ++ [.x1, .x13, .x17, .x26, .x23, .x24, .x25, .x22]) s s11 := by
            refine RegsPreserved.trans_same ?_ ((jal_regs s10 _ _).mono (by decide))
            refine RegsPreserved.trans_same ?_ (hregs10.mono (by decide))
            exact hregs_s9.mono (by decide)
          have hmem_s11 : MemEqOutside hbhoMem s s11 := fun a ha => by rw [hm11, hmem_s9 a ha]
          have hcr : ∀ ans : BitVec 256,
              (if (!decide (j = 0)) = true then chainNodeOf ans else merkleNodeOf ans) = climbRed (4 - h0) ans := by
            intro ans
            by_cases hj0 : j = 0
            · have h4 : 4 - h0 = 0 := hj0
              simp [climbRed, hj0, h4]
            · have h4 : ¬ (4 - h0 = 0) := hj0
              simp [climbRed, hj0, h4]
          -- [171..173] s5++, t0 = 5, blt s5, t0, ver_bgs_climb
          have hAll := SimRun.then_exists (k := 3) (cyc := 3) hNodeRun
            (Q := fun v ans _ w =>
              w.pc = (if h0 + 1 < 5 then TP 113 else TP 174) ∧
              w.getReg .x14 = nodeLo0 (climbRed (4 - h0) ans) ∧
              w.getReg .x15 = nodeLo1 (climbRed (4 - h0) ans) ∧
              w.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (climbRed (4 - h0) ans)) ∧
              HoutAt w ans ∧
              w.getReg .x21 = BitVec.ofNat 64 (h0 + 1) ∧
              RegsPreserved [.x5, .x21] v w ∧
              (∀ a, w.getMem a = v.getMem a))
            (fun v ans _ hP _ => by
              obtain ⟨c', ⟨hvpc, hv14, hv15, hv16, hvH, hregsH, hmemH, _, _, _, _⟩, _, _⟩ := hP
              rw [hcr ans] at hv14 hv15 hv16
              have hvpc' : v.pc = TP 171 := by
                rw [hvpc, hs11d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
              have hstP : Steps verifyImage v 3 3 _ := symRun_reloc vrSymVbcPost vrIndepVbcPost hsubPost v hvpc' trivial
              set w := vrSymVbcPost.res.st.toState v (vrSymVbcPost.res.pc.eval v + (TP 171 - 0x1000#64)) with hw
              have hregsP : RegsPreserved [.x5, .x21] v w := SymState.regsPreserved vrPresVbcPost v _
              have hmemP : ∀ a, w.getMem a = v.getMem a := SymState.memEq_of_nil vrMemNilVbcPost v _
              have hv21 : v.getReg .x21 = BitVec.ofNat 64 h0 := by
                rw [hregsH .x21 (by decide), hs11_ne .x21 (by decide), hs10_21]
              have hslt : BitVec.slt (BitVec.ofNat 64 h0 + 1#64) 5#64 = decide (h0 + 1 < 5) := by
                rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
                    show (5#64 : Word) = BitVec.ofNat 64 5 by rfl]
                exact bv_ofNat_slt_small (by omega) (by decide)
              refine ⟨w, hstP, ?_, ?_, ?_, ?_, HoutAt.of_memEq hmemP hvH, ?_, hregsP, hmemP⟩
              · simp only [hw, SymState.toState_pc, vrSymVbcPost.res, E.eval, CmpOp.eval, BinOp.eval, hv21, hslt]
                by_cases hlt : h0 + 1 < 5
                · simp only [hlt, decide_true, ↓reduceIte]; decide
                · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
              · rw [hregsP .x14 (by decide), hv14]
              · rw [hregsP .x15 (by decide), hv15]
              · rw [hregsP .x16 (by decide), hv16]
              · simp only [hw, SymState.toState_getReg, vrSymVbcPost.res, RegFile.get, E.eval, BinOp.eval, hv21,
                  bv_ofNat_add])
          refine hAll.conseq (m₂ := 56) (by omega) ?_
          rintro t ans c ⟨v, c₁, ⟨c', ⟨hvpc, hv14, hv15, hv16, hvH, hregsH, hmemH, hstH, hcyH, _, _⟩, _, rfl⟩,
            _, ⟨htpc, ht14, ht15, ht16, htH, ht21, hregsP, hmemP⟩, rfl⟩ _
          refine ⟨htpc, ht14, ht15, ht16, htH, ht21, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hregsP .x22 (by decide), hregsH .x22 (by decide), hs11_ne .x22 (by decide), hs10_22]
          · refine RegsPreserved.trans_same ?_ (hregsP.mono (by decide))
            refine RegsPreserved.trans_same ?_ (hregsH.mono (by decide))
            exact hregs_s11.mono (by decide)
          · intro a ha
            rw [hmemP a, hmemH a (fun rng hrng => ha rng (by simp [hbhoMem] at hrng ⊢; rcases hrng with rfl | rfl <;> simp)),
              hmem_s11 a ha]
          · simp only [ExecCost.add]; omega
          · simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hcyH ⊢; omega)).conseq (m₂ := 102 + 26 * e) (by omega) ?_
      rintro t ans c ⟨s9, gSib, c1, c2, ⟨cR2, ⟨_, _, _, _, _, _, hcR2⟩, _, rfl⟩, _,
        ⟨htpc, ht14, ht15, ht16, htH, ht21, ht22, hrt, hmt, hst, hcy⟩, _, rfl⟩ _
      obtain ⟨hs2, hc2, _, _⟩ := rc_cost_bounds hcR2
      refine ⟨htpc, ht14, ht15, ht16, htH, ht21, ht22, hrt, hmt, ?_, ?_⟩
      · simp only [ExecCost.add]; omega
      · simp only [ExecCost.add]; omega)).conseq (m₂ := 133 + 52 * cap) (by omega) ?_
  rintro t ans c ⟨s3, gCur, c1, c2, ⟨cR1, ⟨_, _, _, _, _, _, hcR1⟩, _, rfl⟩, _,
    ⟨htpc, ht14, ht15, ht16, htH, ht21, ht22, hrt, hmt, hst, hcy⟩, _, rfl⟩ _
  obtain ⟨hs1', hc1', _, _⟩ := rc_cost_bounds hcR1
  refine ⟨htpc, ht14, ht15, ht16, htH, ht21, ht22, hrt, hmt, ?_, ?_⟩
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add]; omega

private theorem narr_dig_ccap_of_hbho {s t : MachineState} (hm : MemEqOutside hbhoMem s t) {eb : Nat}
    (heb : eb + 5 ≤ N_NARR) {sigLayer : List Node} {cw : BgsDigits}
    (hsig : ∀ j < 5, NarrAt s (eb + j) (sigLayer.getD j 0)) (hccap : CCapTableAt s)
    (hdig : ∀ j : Fin 6, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val) :
    (∀ j < 5, NarrAt t (eb + j) (sigLayer.getD j 0)) ∧ CCapTableAt t ∧
    (∀ j : Fin 6, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val) :=
  ⟨fun j hj => narr_of_hbho hm (by omega) (hsig j hj), ccap_of_hbho hm hccap,
   fun j => by rw [dig_of_hbho hm (by have := j.isLt; omega)]; exact hdig j⟩

/-- Node held in `a4..a6` at a climb state: the state's chain node while levels remain, `merkleNodeOf` of its raw
    answer after the last (`j = 0`) level. -/
def climbNd (rem : Nat) (st : Node × BitVec 256) : Node := if rem = 0 then merkleNodeOf st.2 else st.1

/-- **Owner climb**: `rem` levels from height `h0` (`rem + h0 = 5`) ↔ `bgsVerifyOwnerClimbM` (state
    `(chain-type current node, raw answer)`). On exit (`ver_bgs_climb` falls through to word `174`)
    `a4..a6 = merkleNodeOf res.2` and `HOUT = res.2`. -/
theorem verClimb_loop (pos layer owner eb : Nat) (cw : BgsDigits) (sigLayer : List Node)
    (hl : layer < 9) (hown : owner < 128) (heb : eb + 5 ≤ N_NARR)
    (hcw : ∀ j : Fin 6, (cw j).val ≤ bgsCap j.val) :
    ∀ (rem h0 idx : Nat) (st : Node × BitVec 256) (s : MachineState),
      rem + h0 = BGS_L → idx < 2 ^ rem →
      s.pc = (if rem = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 174) else 0x1000#64 + BitVec.ofNat 64 (4 * 113)) →
      s.getReg .x8 = BitVec.ofNat 64 layer →
      s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) →
      s.getReg .x20 = BitVec.ofNat 64 eb →
      s.getReg .x21 = BitVec.ofNat 64 h0 →
      s.getReg .x22 = BitVec.ofNat 64 idx →
      s.getReg .x14 = nodeLo0 (climbNd rem st) →
      s.getReg .x15 = nodeLo1 (climbNd rem st) →
      s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (climbNd rem st)) →
      (rem = 0 → HoutAt s st.2) →
      (∀ j < 5, NarrAt s (eb + j) (sigLayer.getD j 0)) →
      CCapTableAt s →
      (∀ j : Fin 6, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val) →
      SimRun verifyImage s (bgsVerifyOwnerClimbM pos layer owner cw sigLayer rem h0 idx st) (climbSteps rem h0)
        (fun t res c =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 174) ∧
          t.getReg .x14 = nodeLo0 (merkleNodeOf res.2) ∧
          t.getReg .x15 = nodeLo1 (merkleNodeOf res.2) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf res.2)) ∧
          HoutAt t res.2 ∧
          RegsPreserved verClimbClob s t ∧ MemEqOutside hbhoMem s t ∧
          c.steps ≤ climbSteps rem h0 ∧ c.cycles ≤ climbCycles rem h0) := by
  intro rem
  induction rem with
  | zero =>
    intro h0 idx st s _ _ hpc _ _ _ _ _ hx14 hx15 hx16 hH _ _ _
    simp only [↓reduceIte] at hpc
    simp only [climbNd, ↓reduceIte] at hx14 hx15 hx16
    rw [bgsVerifyOwnerClimbM]
    refine (SimRun.of_steps_val st (Steps.refl s)).conseq (by simp [climbSteps]) ?_
    rintro t res c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, hx14, hx15, hx16, hH rfl, RegsPreserved.refl _ _, MemEqOutside.refl _ _,
      by simp [climbSteps], by simp [climbCycles]⟩
  | succ rem ih =>
    intro h0 idx st s hsum hidx hpc hx8 hx9 hx20 hx21 hx22 hx14 hx15 hx16 _ hsig hccap hdig
    have hh0 : h0 < 5 := by unfold BGS_L at hsum; omega
    have hpow : 2 ^ (rem + 1) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) (by unfold BGS_L at hsum; omega)
    have hidx32 : idx < 32 := lt_of_lt_of_le hidx (le_trans hpow (by decide))
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hpc
    have hcr : climbNd (rem + 1) st = st.1 := by simp [climbNd]
    rw [hcr] at hx14 hx15 hx16
    have hiter := verClimb_iter pos layer owner eb h0 idx cw sigLayer st.1 hl hown heb hcw hh0 hidx32 s hpc
      hx8 hx9 hx20 hx21 hx22 hx14 hx15 hx16 hsig hccap hdig
    have hideal : bgsVerifyOwnerClimbM pos layer owner cw sigLayer (rem + 1) h0 idx st =
        (do
          let gCur ← bgsGuardChainM pos layer owner (4 - h0) idx 0 (bgsCap (4 - h0)) st.1
          let gSib ← bgsGuardChainM pos layer owner (4 - h0) (idx ^^^ 1)
            (bgsCap (4 - h0) - (if hj : 4 - h0 < 6 then (cw ⟨4 - h0, hj⟩).val else 0))
            (if hj : 4 - h0 < 6 then (cw ⟨4 - h0, hj⟩).val else 0) (sigLayer.getD (4 - h0) 0)
          hQuery (wireBgsNode pos 0 layer owner (4 - h0) (idx / 2)
            (if idx % 2 = 0 then gCur else gSib) (if idx % 2 = 0 then gSib else gCur))) >>=
          fun ans => bgsVerifyOwnerClimbM pos layer owner cw sigLayer rem (h0 + 1) (idx / 2) (chainNodeOf ans, ans) := by
      rw [bgsVerifyOwnerClimbM]
      simp only [bind_assoc]
      rfl
    rw [hideal]
    refine (SimRun.bind hiter (fun s1 ans c₁ ⟨hs1_pc, hs1_14, hs1_15, hs1_16, hs1_H, hs1_21, hs1_22,
        hregs1, hmem1, _, _⟩ _ => by
      obtain ⟨hsig1, hccap1, hdig1⟩ := narr_dig_ccap_of_hbho hmem1 heb hsig hccap hdig
      have hrem : 4 - h0 = rem := by unfold BGS_L at hsum; omega
      rw [hrem] at hs1_14 hs1_15 hs1_16
      have hnd : climbNd rem (chainNodeOf ans, ans) = climbRed rem ans := by
        unfold climbNd climbRed; split <;> rfl
      exact ih (h0 + 1) (idx / 2) (chainNodeOf ans, ans) s1 (by omega)
        (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← pow_succ]; exact hidx))
        (by rw [hs1_pc]; by_cases hr0 : rem = 0
            · have : ¬ (h0 + 1 < 5) := by unfold BGS_L at hsum; omega
              simp [hr0, this]; decide
            · have : h0 + 1 < 5 := by unfold BGS_L at hsum; omega
              simp [hr0, this]; decide)
        (by rw [hregs1 .x8 (by decide), hx8]) (by rw [hregs1 .x9 (by decide), hx9])
        (by rw [hregs1 .x20 (by decide), hx20]) hs1_21 hs1_22 (by rw [hnd]; exact hs1_14)
        (by rw [hnd]; exact hs1_15) (by rw [hnd]; exact hs1_16)
        (fun _ => hs1_H) hsig1 hccap1 hdig1)).conseq (m₂ := climbSteps (rem + 1) h0)
      (by simp only [climbSteps]; have : 4 - h0 = 4 - h0 := rfl; omega) ?_
    rintro t res c ⟨s1, ans, c₁, c₂, ⟨_, _, _, _, _, _, _, hregs1, hmem1, hst1, hcy1⟩, _,
      ⟨htpc, ht14, ht15, ht16, htH, hregs2, hmem2, hst2, hcy2⟩, _, rfl⟩ _
    refine ⟨htpc, ht14, ht15, ht16, htH, hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), hmem1.trans hmem2, ?_, ?_⟩
    · simp only [ExecCost.add, climbSteps]; omega
    · simp only [ExecCost.add, climbCycles]; omega

/-! ### One BGS layer (`ver_bgs_layer`, words `37..210`) ↔ `bgsVerifyLayerM` -/

/-- The `6` signature nodes of BGS layer `layer` in `NARR`: edge `j < 5` at `14 + 5 * layer + j`, the leaf
    guard at `layer`. -/
theorem sigLayer_getD (p : ParsedSig) {layer j : Nat} (hl : layer < 9) (hj : j < 6) :
    (sliceNodes (bgsNodesOf p) (bgsLayerSigBase layer) (BGS_L + 1)).getD j 0 =
      narrNodeOf p (if j < 5 then 14 + 5 * layer + j else layer) := by
  have hb : bgsLayerSigBase layer + (BGS_L + 1) ≤ TOTAL_NODES := by
    unfold bgsLayerSigBase BGS_R BGS_L TOTAL_NODES; omega
  rw [sliceNodes_getD _ _ _ j (by unfold BGS_L; omega) hb]
  have hk : bgsLayerSigBase layer + j < 58 := by unfold bgsLayerSigBase BGS_R BGS_L; omega
  rw [← narrNodeOf_bgs p ⟨bgsLayerSigBase layer + j, by unfold TOTAL_NODES at hb ⊢; omega⟩ hk]
  congr 1
  have hk6 : bgsLayerSigBase layer + j = 6 * (8 - layer) + j := by
    unfold bgsLayerSigBase BGS_R BGS_L; rw [Nat.mul_comm]
  simp only [hk6]
  unfold narrOfBgs narrEdge narrLeafGuard
  rw [if_pos (by omega)]
  have hmod : (6 * (8 - layer) + j) % 6 = j := by omega
  have hdiv : (6 * (8 - layer) + j) / 6 = 8 - layer := by omega
  rw [hmod, hdiv]
  split_ifs <;> omega

/-- `bgs_extract_ranks`' output (`D180`): the select-table entry `d180Sel k_idx` (the full-codebook rank of the
    `k_idx`-th kept codeword, `d180SelFin`) at `RANKS + 2 idx`. -/
def RanksAt (ans : BitVec 256) (s : MachineState) : Prop :=
  ∀ idx : Fin BGS_R,
    (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (d180SelFin (extractRank ans idx)).val

/-- Memory written by one BGS layer: `HBUF[0..64)`, `HOUT`, `DIGITS[0..8)`. -/
def verBgsLayerMem : List (Nat × Nat) := [(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1308)]

private theorem layerMem_aligned : ∀ rng ∈ verBgsLayerMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
  intro rng hrng; simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
  rcases hrng with rfl | rfl | rfl <;> decide

/-- Every BGS-phase invariant survives a `verBgsLayerMem` frame. -/
theorem bgsInv_of_layerMem {s t : MachineState} {ans : BitVec 256} {p : ParsedSig}
    (hm : MemEqOutside verBgsLayerMem s t) (hn : NarrSigAt s p) (hccap : CCapTableAt s)
    (hdp : BgsDpTableAt s) (hranks : RanksAt ans s) :
    NarrSigAt t p ∧ CCapTableAt t ∧ BgsDpTableAt t ∧ RanksAt ans t := by
  refine ⟨fun i hi => NarrAt.of_memEqOutside hi hm (by
      intro r hr; simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> decide) (hn i hi), ?_, ?_, ?_⟩
  · intro j hj
    rw [hm.getByte layerMem_aligned (ADDR_CCAP + BitVec.ofNat 64 j) (fun rng hrng => by
      rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
      simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> omega)]
    exact hccap j hj
  · intro m hm' rem hrem
    unfold BGS_E at hrem
    rw [hm.getHalfword layerMem_aligned (ADDR_DP + BitVec.ofNat 64 (64 * m + 2 * rem)) (fun rng hrng => by
      rw [show ADDR_DP = BitVec.ofNat 64 0x1400 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
      simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> omega)]
    exact hdp m hm' rem (by unfold BGS_E; omega)
  · intro idx
    have hi : idx.val < 9 := idx.isLt
    rw [hm.getHalfword layerMem_aligned (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val)) (fun rng hrng => by
      rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
      simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl | rfl <;> omega)]
    exact hranks idx

/-- Layer owner of `bgsVerifyLayersM` (`openOwnerNat`). -/
abbrev layerOwner (gd : GoodDigest) (layer : Nat) : Nat := openOwnerNat gd layer

private theorem layerOwner_lt (gd : GoodDigest) (layer : Nat) : layerOwner gd layer < 128 :=
  openOwnerNat_lt gd layer

private theorem openOwnerNat_mod4_succ (gd : GoodDigest) (k : Nat) (hk : k < BGS_R) :
    openOwnerNat gd (k + 1) % 4 = (gd.leaves ⟨k, hk⟩).val % 4 := by
  unfold openOwnerNat
  simp only [hk, ↓reduceDIte]
  omega

private theorem openOwnerNat_step2 (gd : GoodDigest) (layer : Nat) (hl2 : 2 ≤ layer) (hl : layer < BGS_R) :
    openOwnerNat gd layer =
      (gd.leaves ⟨layer - 1, by omega⟩).val + 32 * ((gd.leaves ⟨layer - 2, by omega⟩).val % 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, layer = k + 2 := ⟨layer - 2, by omega⟩
  conv_lhs =>
    rw [show k + 2 = (k + 1) + 1 by omega]
    unfold openOwnerNat
    simp only [show k + 1 < BGS_R by omega, ↓reduceDIte, openOwnerNat_mod4_succ gd k (by omega)]
  rfl

private theorem verBgsLayer_pre (ans : BitVec 256) (gd : GoodDigest) (hdec : decodeHMsg ans = some gd)
    (p : ParsedSig) (layer : Nat) (hl : layer < BGS_R) (s : MachineState)
    (hpc : s.pc = TP 37)
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hx27 : s.getReg .x27 = hMsgW1 ans)
    (hnarr : NarrSigAt s p) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s) (hranks : RanksAt ans s) :
    let owner := layerOwner gd layer
    let leaf := (gd.leaves ⟨layer, hl⟩).val
    let cw := d180Unrank (gd.ranks ⟨layer, hl⟩)
    let sigLayer := sliceNodes (bgsNodesOf p) (bgsLayerSigBase layer) (BGS_L + 1)
    SimRun verifyImage s
      (bgsGuardChainM gd.pos.toNat layer owner BGS_L leaf
        (bgsCap BGS_L - (cw ⟨5, by decide⟩).val) (cw ⟨5, by decide⟩).val (sigLayer.getD BGS_L 0))
      927
      (fun s6 gEnd c =>
        s6.pc = TP 91 ∧
        s6.getReg .x9 = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) ∧
        s6.getReg .x14 = nodeLo0 gEnd ∧
        s6.getReg .x15 = nodeLo1 gEnd ∧
        s6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gEnd) ∧
        s6.getReg .x18 = BitVec.ofNat 64 owner ∧
        s6.getReg .x19 = BitVec.ofNat 64 leaf ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19,
          .x28, .x29, .x30, .x31] s s6 ∧
        MemEqOutside verBgsLayerMem s s6 ∧
        (∀ j : Fin 6, (s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val) ∧
        c.steps ≤ 927 ∧ c.cycles ≤ 1983) := by
  intro owner leaf cw sigLayer
  have ⟨hf_pos, hf_u, hf_lf, hf_rk⟩ := decodeHMsg_fields hdec
  have hl9 : layer < 9 := hl
  have hl16 : layer < 16 := by omega
  have hpos37 : gd.pos.toNat < 2 ^ 37 := gd.pos.isLt
  have hleaf_lt : leaf < 32 := (gd.leaves ⟨layer, hl⟩).isLt
  have hown_lt : owner < 128 := layerOwner_lt gd layer
  have hsubRank0 : CodeAt verifyImage (TP 37) vrBlkVblRank0 :=
    CodeAt.sub codeAt_verifyTop 37 4 (by rw [verifyTopCode_len]; decide)
  have hsubBr0 : CodeAt verifyImage (TP 43) vrBlkVblBr0 :=
    CodeAt.sub codeAt_verifyTop 43 1 (by rw [verifyTopCode_len]; decide)
  have hsubBr1 : CodeAt verifyImage (TP 44) vrBlkVblBr1 :=
    CodeAt.sub codeAt_verifyTop 44 2 (by rw [verifyTopCode_len]; decide)
  have hsubOwn2 : CodeAt verifyImage (TP 46) vrBlkVblOwn2 :=
    CodeAt.sub codeAt_verifyTop 46 11 (by rw [verifyTopCode_len]; decide)
  have hsubOwn1 : CodeAt verifyImage (TP 57) vrBlkVblOwn1 :=
    CodeAt.sub codeAt_verifyTop 57 6 (by rw [verifyTopCode_len]; decide)
  have hsubOwn0 : CodeAt verifyImage (TP 63) vrBlkVblOwn0 :=
    CodeAt.sub codeAt_verifyTop 63 1 (by rw [verifyTopCode_len]; decide)
  have hsubRdLf : CodeAt verifyImage (TP 64) vrBlkVblRdLf :=
    CodeAt.sub codeAt_verifyTop 64 8 (by rw [verifyTopCode_len]; decide)
  have hsubChLf : CodeAt verifyImage (TP 73) vrBlkVblChLf :=
    CodeAt.sub codeAt_verifyTop 73 17 (by rw [verifyTopCode_len]; decide)
  have hlhu_rank : verifyTopCode[41]? = some 0x0002d503#32 := rfl
  -- 1. [37..41] t0 = RANKS + 2 s0, lhu a0
  have hstRank0 : Steps verifyImage s 4 4 _ := symRun_reloc vrSymVblRank0 vrIndepVblRank0 hsubRank0 s hpc trivial
  set s1a := vrSymVblRank0.res.st.toState s (vrSymVblRank0.res.pc.eval s + (TP 37 - 0x1000#64)) with hs1ad
  have hregs1a : RegsPreserved [.x5, .x6] s s1a := SymState.regsPreserved vrPresVblRank0 s _
  have hmem1a : ∀ a, s1a.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilVblRank0 s _
  have hpc1a : s1a.pc = TP 41 := by simp only [hs1ad, SymState.toState_pc, vrSymVblRank0.res, E.eval]; decide
  have hs1a_5 : s1a.getReg .x5 = ADDR_RANKS + BitVec.ofNat 64 (2 * layer) := by
    simp only [hs1ad, SymState.toState_getReg, vrSymVblRank0.res, RegFile.get, E.eval, BinOp.eval, hx8]
    rw [show (1#64 : Word).toNat % 64 = 1 by rfl, bv_ofNat_shl, show 2 ^ 1 = 2 by rfl, Nat.mul_comm]
    apply BitVec.eq_of_toNat_eq
    simp only [ADDR_RANKS, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hflhu : fetch verifyImage s1a = some (.base (.LHU .x10 .x5 0#12)) := by
    rw [CodeAt.fetch_at codeAt_verifyTop 41 _ hlhu_rank s1a hpc1a, decode_lhu_x10_x5_0]
  have haddr_lhu : s1a.getReg .x5 + signExtend12 0#12 = ADDR_RANKS + BitVec.ofNat 64 (2 * layer) := by
    rw [hs1a_5]; simp [signExtend12]
  have hval_lhu : accessValid (s1a.getReg .x5 + signExtend12 0#12) 2 = true := by
    rw [haddr_lhu, show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add]
    exact accessValid_of_nat _ 2
      (by rw [bv_ofNat_toNat_small (n := 0x1330 + 2 * layer) (by omega)]; unfold MEMORY_BYTES; omega)
      (by rw [bv_ofNat_toNat_small (n := 0x1330 + 2 * layer) (by omega)]; omega)
  have hstLhu := Steps.of_lhu hflhu hval_lhu
  set s1 := (s1a.setReg .x10 ((s1a.getHalfword (s1a.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC
    (s1a.pc + 4#64) with hs1d
  have hpc1 : s1.pc = TP 42 := by change s1a.pc + 4#64 = _; rw [hpc1a]; decide
  have hregs1 : RegsPreserved [.x5, .x6, .x10] s s1 :=
    RegsPreserved.trans_same (hregs1a.mono (by decide))
      ((((setReg_regsPreserved (by decide) s1a _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
        : RegsPreserved [.x10] s1a s1).mono (by decide))
  have hmem1 : ∀ a, s1.getMem a = s.getMem a := fun a => by
    rw [hs1d, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1a a]
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (d180SelFin (gd.ranks ⟨layer, hl⟩)).val := by
    rw [hs1d, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), haddr_lhu]
    have hhw : s1a.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * layer)) =
        s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * layer)) := by
      unfold MachineState.getHalfword; rw [hmem1a]
    rw [hhw]; have hrk := hranks ⟨layer, hl⟩; rw [← hf_rk] at hrk
    apply BitVec.eq_of_toNat_eq
    change (BitVec.setWidth 64 (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * layer)))).toNat =
      (BitVec.ofNat 64 (d180SelFin (gd.ranks ⟨layer, hl⟩)).val).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hrk]
  -- 2. [42] call bgs_unrank
  have hstJUr := vrCallUr s1 hpc1
  set s2a := (s1.setReg .x1 (TP 43)).setPC AutoLayout.VR_PC_bgs_unrank with hs2ad
  have hdp2a : BgsDpTableAt s2a := fun m hm rem hrem => by
    have hdp0 := hdp m hm rem hrem
    unfold MachineState.getHalfword at hdp0 ⊢
    rw [hs2ad, jal_mem, hmem1]; exact hdp0
  obtain ⟨kUr, cUr, s2, hkUr, hcUr, hstUr, hpc2, hdig2, hregsUr, hmemUr⟩ :=
    bgsUnrank_spec codeAt_bgsUnrank_verify (d180SelFin (gd.ranks ⟨layer, hl⟩)) s2a rfl
      (by rw [hs2ad, jal_getReg _ _ _ (by decide), hs1_10]) hdp2a
  have hpc2' : s2.pc = TP 43 := by rw [hpc2, hs2ad, jal_ra]; decide
  have hregs_s2 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s s2 := by
    refine RegsPreserved.trans_same ?_ (hregsUr.mono (by decide))
    refine RegsPreserved.trans_same ?_ ((jal_regs s1 _ _).mono (by decide))
    exact hregs1.mono (by decide)
  have hmem_s2 : MemEqOutside bgsUnrankMem s s2 := fun a ha => by
    rw [hmemUr a ha, hs2ad, jal_mem, hmem1]
  have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs_s2 .x8 (by decide), hx8]
  have hs2_27 : s2.getReg .x27 = hMsgW1 ans := by rw [hregs_s2 .x27 (by decide), hx27]
  -- 3. [43..63] beqz s0 + owner (s=0 / s=1 / s≥2)
  have hstBr0 : Steps verifyImage s2 1 1 _ := symRun_reloc vrSymVblBr0 vrIndepVblBr0 hsubBr0 s2 hpc2' trivial
  set s2b := vrSymVblBr0.res.st.toState s2 (vrSymVblBr0.res.pc.eval s2 + (TP 43 - 0x1000#64)) with hs2bd
  have hregs2b : RegsPreserved ([] : List Reg) s2 s2b := SymState.regsPreserved vrPresVblBr0 s2 _
  have hmem2b : ∀ a, s2b.getMem a = s2.getMem a := SymState.memEq_of_nil vrMemNilVblBr0 s2 _
  have hs2b_27 : s2b.getReg .x27 = hMsgW1 ans := by rw [hregs2b .x27 (by decide), hs2_27]
  have hs2b_8 : s2b.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs2b .x8 (by decide), hs2_8]
  have hStepOwn : ∃ (kOwn cOwn : Nat) (s3a : MachineState),
      kOwn ≤ 13 ∧ cOwn ≤ 13 ∧ Steps verifyImage s2b kOwn cOwn s3a ∧ s3a.pc = TP 64 ∧
      RegsPreserved [.x5, .x6, .x7, .x18] s2b s3a ∧ (∀ a, s3a.getMem a = s2b.getMem a) ∧
      s3a.getReg .x18 = BitVec.ofNat 64 owner := by
    by_cases hl0 : layer = 0
    · have hown0 : owner = gd.uIdx.val := by simp [owner, layerOwner, openOwnerNat, hl0]
      have hpc2b : s2b.pc = TP 63 := by
        simp only [hs2bd, SymState.toState_pc, vrSymVblBr0.res, E.eval, CmpOp.eval, hs2_8, hl0]; decide
      have hstOwn0 : Steps verifyImage s2b 1 1 _ :=
        symRun_reloc vrSymVblOwn0 vrIndepVblOwn0 hsubOwn0 s2b hpc2b trivial
      set s3a := vrSymVblOwn0.res.st.toState s2b (vrSymVblOwn0.res.pc.eval s2b + (TP 63 - 0x1000#64)) with hs3ad
      refine ⟨1, 1, s3a, by omega, by omega, hstOwn0, ?_,
        (SymState.regsPreserved vrPresVblOwn0 s2b _).mono (by decide), SymState.memEq_of_nil vrMemNilVblOwn0 s2b _, ?_⟩
      · simp only [hs3ad, SymState.toState_pc, vrSymVblOwn0.res, E.eval]; decide
      · simp only [hs3ad, SymState.toState_getReg, vrSymVblOwn0.res, RegFile.get, E.eval, BinOp.eval, hs2b_27]
        rw [hMsgW1_extract4 ans, hown0, hf_u]; rfl
    · have hne0 : (BitVec.ofNat 64 layer == 0#64) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have h1 := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_small (by omega)] at h1; exact hl0 h1
      have hpc2b : s2b.pc = TP 44 := by
        simp only [hs2bd, SymState.toState_pc, vrSymVblBr0.res, E.eval, CmpOp.eval, hs2_8, hne0,
          Bool.false_eq_true, ↓reduceIte]; decide
      have hstBr1 : Steps verifyImage s2b 2 2 _ :=
        symRun_reloc vrSymVblBr1 vrIndepVblBr1 hsubBr1 s2b hpc2b trivial
      set s2c := vrSymVblBr1.res.st.toState s2b (vrSymVblBr1.res.pc.eval s2b + (TP 44 - 0x1000#64)) with hs2cd
      have hregs2c : RegsPreserved [.x5] s2b s2c := SymState.regsPreserved vrPresVblBr1 s2b _
      have hmem2c : ∀ a, s2c.getMem a = s2b.getMem a := SymState.memEq_of_nil vrMemNilVblBr1 s2b _
      have hs2c_27 : s2c.getReg .x27 = hMsgW1 ans := by rw [hregs2c .x27 (by decide), hs2b_27]
      have hs2c_8 : s2c.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs2c .x8 (by decide), hs2b_8]
      by_cases hl1 : layer = 1
      · have hown1 : owner = (gd.leaves ⟨0, by unfold BGS_R; omega⟩).val + 32 * (gd.uIdx.val % 4) := by
          simp [owner, layerOwner, openOwnerNat, hl1, show 0 < BGS_R by unfold BGS_R; omega]
        have hpc2c : s2c.pc = TP 57 := by
          simp only [hs2cd, SymState.toState_pc, vrSymVblBr1.res, E.eval, CmpOp.eval, hs2b_8, hl1]; decide
        have hstOwn1 : Steps verifyImage s2c 6 6 _ :=
          symRun_reloc vrSymVblOwn1 vrIndepVblOwn1 hsubOwn1 s2c hpc2c trivial
        set s3a := vrSymVblOwn1.res.st.toState s2c (vrSymVblOwn1.res.pc.eval s2c + (TP 57 - 0x1000#64)) with hs3ad
        refine ⟨2 + 6, 2 + 6, s3a, by omega, by omega, hstBr1.trans hstOwn1, ?_,
          RegsPreserved.trans_same (hregs2c.mono (by decide))
            ((SymState.regsPreserved vrPresVblOwn1 s2c _).mono (by decide)),
          fun a => by rw [SymState.memEq_of_nil vrMemNilVblOwn1 s2c _, hmem2c], ?_⟩
        · simp only [hs3ad, SymState.toState_pc, vrSymVblOwn1.res, E.eval]; decide
        · simp only [hs3ad, SymState.toState_getReg, vrSymVblOwn1.res, RegFile.get, E.eval, BinOp.eval, hs2c_27]
          rw [show (4#64 : Word).toNat % 64 = 4 by rfl, show (5#64 : Word).toNat % 64 = 5 by rfl,
              hMsgW1_extract5 ans 4 (by decide), hMsgW1_extract2_0 ans,
              extractLsb_2_eq_mod4 ans 64 4 (by decide)]
          have hlf0 : (ans.extractLsb' 68 5).toNat = (gd.leaves ⟨0, by unfold BGS_R; omega⟩).val := by
            rw [hf_lf]; rfl
          have hu0 : (ans.extractLsb' 64 4).toNat = gd.uIdx.val := by rw [hf_u]; rfl
          rw [hlf0, hu0, hown1]
          exact pack_owner_shl5 _ _ (gd.leaves ⟨0, by unfold BGS_R; omega⟩).isLt (Nat.mod_lt _ (by decide))
      · have hl2 : 2 ≤ layer := by omega
        have hown2 : owner = (gd.leaves ⟨layer - 1, by omega⟩).val +
            32 * ((gd.leaves ⟨layer - 2, by omega⟩).val % 4) :=
          openOwnerNat_step2 gd layer hl2 hl
        have hne1 : (BitVec.ofNat 64 layer == 1#64) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have h1 := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_small (by omega)] at h1; exact hl1 (by simpa using h1)
        have hpc2c : s2c.pc = TP 46 := by
          simp only [hs2cd, SymState.toState_pc, vrSymVblBr1.res, E.eval, CmpOp.eval, hs2b_8, hne1,
            Bool.false_eq_true, ↓reduceIte]; decide
        have hstOwn2 : Steps verifyImage s2c 11 11 _ :=
          symRun_reloc vrSymVblOwn2 vrIndepVblOwn2 hsubOwn2 s2c hpc2c trivial
        set s3a := vrSymVblOwn2.res.st.toState s2c (vrSymVblOwn2.res.pc.eval s2c + (TP 46 - 0x1000#64)) with hs3ad
        refine ⟨2 + 11, 2 + 11, s3a, by omega, by omega, hstBr1.trans hstOwn2, ?_,
          RegsPreserved.trans_same (hregs2c.mono (by decide))
            ((SymState.regsPreserved vrPresVblOwn2 s2c _).mono (by decide)),
          fun a => by rw [SymState.memEq_of_nil vrMemNilVblOwn2 s2c _, hmem2c], ?_⟩
        · simp only [hs3ad, SymState.toState_pc, vrSymVblOwn2.res, E.eval]; decide
        · simp only [hs3ad, SymState.toState_getReg, vrSymVblOwn2.res, RegFile.get, E.eval, BinOp.eval,
            hs2c_8, hs2c_27]
          rw [bv_mul5_ofNat layer (by omega),
              show (18446744073709551615#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl,
              show (18446744073709551610#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 6) from rfl,
              bv_ofNat_add_neg_nat (by omega) (by omega),
              bv_ofNat_add_neg_nat (by omega) (by omega),
              bv_ofNat_toNat_small (by omega : 5 * layer - 1 < 0x10000000),
              Nat.mod_eq_of_lt (by omega : 5 * layer - 1 < 64),
              bv_ofNat_toNat_small (by omega : 5 * layer - 6 < 0x10000000),
              Nat.mod_eq_of_lt (by omega : 5 * layer - 6 < 64),
              hMsgW1_extract5 ans (5 * layer - 1) (by omega),
              hMsgW1_extract2 ans (5 * layer - 6) (by omega),
              extractLsb_2_eq_mod4 ans (64 + (5 * layer - 6)) 5 (by decide),
              show (5#64 : Word).toNat % 64 = 5 by rfl]
          have hlf1 : (ans.extractLsb' (64 + (5 * layer - 1)) 5).toNat = (gd.leaves ⟨layer - 1, by omega⟩).val := by
            rw [show 64 + (5 * layer - 1) = 68 + 5 * (layer - 1) by omega, hf_lf]; rfl
          have hlf2 : (ans.extractLsb' (64 + (5 * layer - 6)) 5).toNat = (gd.leaves ⟨layer - 2, by omega⟩).val := by
            rw [show 64 + (5 * layer - 6) = 68 + 5 * (layer - 2) by omega, hf_lf]; rfl
          rw [hlf1, hlf2, hown2]
          exact pack_owner_shl5 _ _ (gd.leaves ⟨layer - 1, by omega⟩).isLt (Nat.mod_lt _ (by decide))
  obtain ⟨kOwn, cOwn, s3a, hkOwn, hcOwn, hstOwn, hpc3a, hregs3a, hmem3a, hs3a_18⟩ := hStepOwn
  have hregs_s3a : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x18, .x28, .x29, .x30, .x31] s s3a := by
    refine RegsPreserved.trans_same ?_ (hregs3a.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs2b.mono (by decide))
    exact hregs_s2.mono (by decide)
  have hs3a_4 : s3a.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat := by rw [hregs_s3a .x4 (by decide), hx4]
  have hs3a_8 : s3a.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs_s3a .x8 (by decide), hx8]
  have hs3a_27 : s3a.getReg .x27 = hMsgW1 ans := by rw [hregs_s3a .x27 (by decide), hx27]
  -- 4. [64..71] word1, leaf, a0 = s0; [72] call read_sig_node
  have hstRdLf : Steps verifyImage s3a 8 8 _ := symRun_reloc vrSymVblRdLf vrIndepVblRdLf hsubRdLf s3a hpc3a trivial
  set s3 := vrSymVblRdLf.res.st.toState s3a (vrSymVblRdLf.res.pc.eval s3a + (TP 64 - 0x1000#64)) with hs3d
  have hregs3 : RegsPreserved [.x7, .x9, .x10, .x19] s3a s3 := SymState.regsPreserved vrPresVblRdLf s3a _
  have hmem3 : ∀ a, s3.getMem a = s3a.getMem a := SymState.memEq_of_nil vrMemNilVblRdLf s3a _
  have hpc3 : s3.pc = TP 72 := by simp only [hs3d, SymState.toState_pc, vrSymVblRdLf.res, E.eval]; decide
  have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) := by
    simp only [hs3d, SymState.toState_getReg, vrSymVblRdLf.res, RegFile.get, E.eval, BinOp.eval, hs3a_4, hs3a_18]
    rw [show (48#64 : Word).toNat % 64 = 48 by rfl]
    exact pack_bgsWord1 gd.pos.toNat owner hpos37 hown_lt
  have hs3_19 : s3.getReg .x19 = BitVec.ofNat 64 leaf := by
    simp only [hs3d, SymState.toState_getReg, vrSymVblRdLf.res, RegFile.get, E.eval, BinOp.eval, hs3a_8, hs3a_27]
    rw [bv_mul5_ofNat layer (by omega), bv_ofNat_add,
        bv_ofNat_toNat_small (by omega : 5 * layer + 4 < 0x10000000),
        Nat.mod_eq_of_lt (by omega : 5 * layer + 4 < 64), hMsgW1_extract5 ans (5 * layer + 4) (by omega)]
    rw [show 64 + (5 * layer + 4) = 68 + 5 * layer by omega, show leaf = (gd.leaves ⟨layer, hl⟩).val from rfl, hf_lf]
    rfl
  have hs3_10 : s3.getReg .x10 = BitVec.ofNat 64 layer := by
    simp only [hs3d, SymState.toState_getReg, vrSymVblRdLf.res, RegFile.get, E.eval, hs3a_8]
  have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 owner := by rw [hregs3 .x18 (by decide), hs3a_18]
  have hmem_s2_s3 : ∀ a, s3.getMem a = s2.getMem a := fun a => by rw [hmem3, hmem3a, hmem2b]
  have hstJRsn := vrCallRsnLf s3 hpc3
  set s4a := (s3.setReg .x1 (TP 73)).setPC AutoLayout.VR_PC_read_sig_node with hs4ad
  have hnarr4a : NarrAt s4a layer (sigLayer.getD BGS_L 0) := by
    have hidx : layer < N_NARR := by unfold N_NARR; omega
    have h0 := hnarr layer hidx
    rw [show sigLayer.getD BGS_L 0 = narrNodeOf p layer by
      simp only [sigLayer]; rw [sigLayer_getD p hl9 (by unfold BGS_L; omega)]; simp [BGS_L]]
    have hm : MemEqOutside bgsUnrankMem s s4a := fun a ha => by rw [hs4ad, jal_mem, hmem_s2_s3, hmem_s2 a ha]
    exact NarrAt.of_memEqOutside hidx hm (by
      intro r hr; simp only [bgsUnrankMem, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; decide) h0
  obtain ⟨s4, hstRsn, hpc4', hs4_14, hs4_15, hs4_16, hmem4, hregs4⟩ :=
    readSigNode_narr codeAt_readSigNode_verify s4a rfl layer (by unfold N_NARR; omega)
      (by rw [hs4ad, jal_getReg _ _ _ (by decide), hs3_10]) _ hnarr4a
  have hpc4 : s4.pc = TP 73 := by rw [hpc4', hs4ad, jal_ra]; decide
  have hregs34 : RegsPreserved [.x1, .x5, .x6, .x14, .x15, .x16] s3 s4 :=
    RegsPreserved.trans_same ((jal_regs s3 _ _).mono (by decide)) (hregs4.mono (by decide))
  have hmem_s2_s4 : ∀ a, s4.getMem a = s2.getMem a := fun a => by rw [hmem4, hs4ad, jal_mem, hmem_s2_s3]
  -- 5. [73..89] leaf-guard chain args (`a7 = 1`), [90] call run_chain
  have hcap5 : bgsCap BGS_L = 8 := rfl
  have he5_le : (cw ⟨5, by decide⟩).val ≤ 8 := by
    have := d180Unrank_cap (gd.ranks ⟨layer, hl⟩) ⟨5, by decide⟩
    rwa [show bgsCap 5 = 8 by decide] at this
  have hstChLf : Steps verifyImage s4 17 17 _ := symRun_reloc vrSymVblChLf vrIndepVblChLf hsubChLf s4 hpc4 trivial
  set s5a := vrSymVblChLf.res.st.toState s4 (vrSymVblChLf.res.pc.eval s4 + (TP 73 - 0x1000#64)) with hs5ad
  have hregs5a : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x17] s4 s5a :=
    SymState.regsPreserved vrPresVblChLf s4 _
  have hmem5a : ∀ a, s5a.getMem a = s4.getMem a := SymState.memEq_of_nil vrMemNilVblChLf s4 _
  have hpc5a : s5a.pc = TP 90 := by simp only [hs5ad, SymState.toState_pc, vrSymVblChLf.res, E.eval]; decide
  have hccap5_s4 : s4.getByte (ADDR_CCAP + 5#64) = BitVec.ofNat 8 8 := by
    have hgb : s4.getByte (ADDR_CCAP + 5#64) = s.getByte (ADDR_CCAP + 5#64) := by
      unfold MachineState.getByte; rw [hmem_s2_s4]
      rw [hmem_s2 (alignToDword (ADDR_CCAP + 5#64)) (by
        intro rng hrng; simp only [bgsUnrankMem, List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng
        rw [show alignToDword (ADDR_CCAP + 5#64) = 0x1320#64 by decide]; decide)]
    rw [hgb]; exact hccap 5 (by decide)
  have hdig5_s4 : (s4.getByte (ADDR_DIGITS + 5#64)).toNat = (cw ⟨5, by decide⟩).val := by
    have hgb : s4.getByte (ADDR_DIGITS + 5#64) =
        s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 (⟨5, by decide⟩ : Fin 6).val) := by
      unfold MachineState.getByte
      rw [show (ADDR_DIGITS + 5#64 : Word) = ADDR_DIGITS + BitVec.ofNat 64 (⟨5, by decide⟩ : Fin 6).val by decide,
          hmem_s2_s4]
    rw [hgb]; exact hdig2 ⟨5, by decide⟩
  have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 layer := by
    rw [hregs34 .x8 (by decide), hregs3 .x8 (by decide), hs3a_8]
  have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) := by
    rw [hregs34 .x9 (by decide), hs3_9]
  have hs4_19 : s4.getReg .x19 = BitVec.ofNat 64 leaf := by rw [hregs34 .x19 (by decide), hs3_19]
  have hs5a_13 : s5a.getReg .x13 = BitVec.ofNat 64 (cw ⟨5, by decide⟩).val := by
    simp only [hs5ad, SymState.toState_getReg, vrSymVblChLf.res, RegFile.get, E.eval, getByte_ld_bu5_dig]
    exact zext_byte_ofNat hdig5_s4 (by omega)
  have hs5a_12 : s5a.getReg .x12 = BitVec.ofNat 64 (bgsCap BGS_L - (cw ⟨5, by decide⟩).val) := by
    simp only [hs5ad, SymState.toState_getReg, vrSymVblChLf.res, RegFile.get, E.eval, BinOp.eval,
      getByte_ld_bu5_ccap, getByte_ld_bu5_dig, hccap5_s4, hcap5]
    rw [show (BitVec.ofNat 8 8).zeroExtend 64 = BitVec.ofNat 64 8 by decide, zext_byte_ofNat hdig5_s4 (by omega)]
    exact bv_ofNat_sub he5_le (by decide)
  have hs5a_10 : s5a.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer leaf BGS_L 0 0 := by
    simp only [hs5ad, SymState.toState_getReg, vrSymVblChLf.res, RegFile.get, E.eval, BinOp.eval, hs4_8, hs4_19]
    rw [show (12#64 : Word).toNat % 64 = 12 by rfl, show (16#64 : Word).toNat % 64 = 16 by rfl,
        show (1342177280#64 : Word) = BitVec.ofNat 64 BGS_L <<< 28 by decide]
    exact pack_bgsGuard_w0 layer leaf BGS_L hl16 (by omega) (by decide)
  have hs5a_11 : s5a.getReg .x11 = BitVec.ofNat 64 (bgsWord1 gd.pos.toNat 0 owner) := by
    simp only [hs5ad, SymState.toState_getReg, vrSymVblChLf.res, RegFile.get, E.eval, hs4_9]
  have hs5a_17 : s5a.getReg .x17 = BitVec.ofNat 64 1 := by simp [hs5ad, vrSymVblChLf.res, RegFile.get, E.eval]
  have hstJRc := vrCallRcLf s5a hpc5a
  set s5 := (s5a.setReg .x1 (TP 91)).setPC AutoLayout.VR_PC_run_chain with hs5d
  have hregs45 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x17] s4 s5 :=
    RegsPreserved.trans_same (hregs5a.mono (by decide)) ((jal_regs s5a _ _).mono (by decide))
  have hrc := runChain_spec codeAt_runChain_verify KIND_BGS_GUARD layer (bgsWord1 gd.pos.toNat 0 owner)
    leaf BGS_L 1 (bgsCap BGS_L - (cw ⟨5, by decide⟩).val) (cw ⟨5, by decide⟩).val (sigLayer.getD BGS_L 0)
    (by decide) hl16 (by omega) (by decide) (by decide) (by rw [hcap5]; omega) s5 rfl
    (by rw [hs5d, jal_getReg _ _ _ (by decide), hs5a_10])
    (by rw [hs5d, jal_getReg _ _ _ (by decide), hs5a_11])
    (by rw [hs5d, jal_getReg _ _ _ (by decide), hs5a_12])
    (by rw [hs5d, jal_getReg _ _ _ (by decide), hs5a_13])
    (by rw [hregs45 .x14 (by decide), hs4_14])
    (by rw [hregs45 .x15 (by decide), hs4_15])
    (by rw [hregs45 .x16 (by decide), hs4_16])
    (by rw [hs5d, jal_getReg _ _ _ (by decide), hs5a_17])
  rw [chainWireM_eq_bgsGuardChainM gd.pos.toNat layer owner BGS_L leaf 1 (Or.inl ⟨rfl, rfl⟩)
    (cw ⟨5, by decide⟩).val (bgsCap BGS_L - (cw ⟨5, by decide⟩).val) _ (by rw [hcap5]; omega)] at hrc
  have hPreRc : Steps verifyImage s (4 + 1 + 1 + kUr + 1 + kOwn + 8 + 1 + 7 + 17 + 1)
      (4 + 1 + 1 + cUr + 1 + cOwn + 8 + 1 + 7 + 17 + 1) s5 :=
    ((((((((((hstRank0.trans hstLhu).trans hstJUr).trans hstUr).trans hstBr0).trans hstOwn).trans hstRdLf).trans
      hstJRsn).trans hstRsn).trans hstChLf).trans hstJRc)
  have hrcRun := SimRun.steps_then hPreRc hrc
  refine hrcRun.conseq (by omega) ?_
  rintro s6 gEnd c ⟨cRc, ⟨hpc6, hs6_14, hs6_15, hs6_16, hregs6, hmem6, hcRc⟩, _, rfl⟩ _
  obtain ⟨hstRc, hcyRc, _, _⟩ := rc_cost_bounds hcRc
  have hregs_s4_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
      .x28, .x29, .x30, .x31] s4 s6 :=
    RegsPreserved.trans_same (hregs45.mono (by decide)) (hregs6.mono (by decide))
  have hregs_s_s4 : RegsPreserved [.x1, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x18, .x19,
      .x28, .x29, .x30, .x31] s s4 := by
    refine RegsPreserved.trans_same ?_ (hregs34.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs3.mono (by decide))
    exact hregs_s3a.mono (by decide)
  have hmem_s4_s6 : MemEqOutside runChainMem s4 s6 := fun a ha => by
    rw [hmem6 a ha, hs5d, jal_mem, hmem5a]
  have hmem_s_s6 : MemEqOutside verBgsLayerMem s s6 := by
    intro a ha
    have hin1 : ∀ rng ∈ runChainMem, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
      intro rng hrng; apply ha
      simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> simp [verBgsLayerMem]
    have hin2 : ∀ rng ∈ bgsUnrankMem, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
      intro rng hrng; apply ha
      simp only [bgsUnrankMem, List.mem_cons, List.not_mem_nil, or_false] at hrng; subst hrng; simp [verBgsLayerMem]
    rw [hmem_s4_s6 a hin1, hmem_s2_s4, hmem_s2 a hin2]
  have hdig6 : ∀ j : Fin 6, (s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val := by
    intro j
    have hal : ∀ rng ∈ runChainMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
      intro rng hrng; simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> decide
    have heq := hmem_s4_s6.getByte hal (ADDR_DIGITS + BitVec.ofNat 64 j.val) (fun rng hrng => by
      have hj6 : j.val < 6 := j.isLt
      rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
      simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl <;> omega)
    rw [heq]
    unfold MachineState.getByte; rw [hmem_s2_s4]
    exact hdig2 j
  exact ⟨by rw [hpc6, hs5d, jal_ra]; decide,
    by rw [hregs_s4_s6 .x9 (by decide), hs4_9],
    hs6_14, hs6_15, hs6_16,
    by rw [hregs_s4_s6 .x18 (by decide), hregs34 .x18 (by decide), hs3_18],
    by rw [hregs_s4_s6 .x19 (by decide), hs4_19],
    RegsPreserved.trans_same (hregs_s_s4.mono (by decide)) (hregs_s4_s6.mono (by decide)),
    hmem_s_s6, hdig6,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; omega⟩

/-- Non-bottom leaf hash (`[93..112]`, `s0 < 8`): `wireBgsLeaf … gEnd (some cr)` (`cr` = the child layer's
    owner root, `merkleNodeOf` form in `s7..s9`), `ecall_hash_red(57)`, then `[111..112]` `s5 = 0, s6 = leaf`. -/
private theorem verBgsLayer_leafHash (pos layer owner leaf : Nat) (gEnd cr : Node)
    (s6 : MachineState) (hl16 : layer < 16) (hleaf : leaf < 32) (hlt8 : layer < 8)
    (hpc6 : s6.pc = TP 93)
    (hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 layer)
    (hs6_9 : s6.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs6_14 : s6.getReg .x14 = nodeLo0 gEnd)
    (hs6_15 : s6.getReg .x15 = nodeLo1 gEnd)
    (hs6_16 : s6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gEnd))
    (hs6_19 : s6.getReg .x19 = BitVec.ofNat 64 leaf)
    (hcr23 : s6.getReg .x23 = nodeLo0 cr) (hcr24 : s6.getReg .x24 = nodeLo1 cr)
    (hcr25 : s6.getReg .x25 = BitVec.ofNat 64 (nodeHiBit cr)) :
    SimRun verifyImage s6 (hQuery (wireBgsLeaf pos 0 layer owner leaf gEnd (some cr))) 47
      (fun t leafAns c =>
        t.pc = TP 113 ∧
        t.getReg .x14 = nodeLo0 (chainNodeOf leafAns) ∧
        t.getReg .x15 = nodeLo1 (chainNodeOf leafAns) ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf leafAns)) ∧
        t.getReg .x21 = 0#64 ∧ t.getReg .x22 = BitVec.ofNat 64 leaf ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x28, .x29] s6 t ∧
        MemEqOutside hbhoMem s6 t ∧
        c.steps ≤ 47 ∧ c.cycles ≤ 177) := by
  have hsubLfPre : CodeAt verifyImage (TP 93) vrBlkVblLfPre :=
    CodeAt.sub codeAt_verifyTop 93 13 (by rw [verifyTopCode_len]; decide)
  have hsubLfChild : CodeAt verifyImage (TP 106) vrBlkVblLfChild :=
    CodeAt.sub codeAt_verifyTop 106 3 (by rw [verifyTopCode_len]; decide)
  have hsubLfGo : CodeAt verifyImage (TP 109) vrBlkVblLfGo :=
    CodeAt.sub codeAt_verifyTop 109 1 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (TP 111) vrBlkVblLfPost :=
    CodeAt.sub codeAt_verifyTop 111 2 (by rw [verifyTopCode_len]; decide)
  have hoblLfPre : vrSymVblLfPre.res.obligs s6 := by simp only [Result.obligs, vrSymVblLfPre.res, Oblig.all]
  have hstLfPre : Steps verifyImage s6 13 13 _ := symRun_reloc vrSymVblLfPre vrIndepVblLfPre hsubLfPre s6 hpc6 hoblLfPre
  set s7a := vrSymVblLfPre.res.st.toState s6 (vrSymVblLfPre.res.pc.eval s6 + (TP 93 - 0x1000#64)) with hs7ad
  have hregs7a : RegsPreserved [.x5, .x6, .x7] s6 s7a := SymState.regsPreserved vrPresVblLfPre s6 _
  have hmem7a_out : MemEqOutside [(0x1000, 0x1040)] s6 s7a := by
    apply hbufMemEq_of_write8; intro a hne
    simp only [hs7ad, SymState.toState_getMem, vrSymVblLfPre.res, memEval, Addr.eval, E.eval]
    simp [hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1]
  have hpc7a : s7a.pc = TP 106 := by
    simp only [hs7ad, SymState.toState_pc, vrSymVblLfPre.res, E.eval]; decide
  have hs7a_6 : s7a.getReg .x6 = 0x1000#64 := by simp [hs7ad, vrSymVblLfPre.res, RegFile.get, E.eval]
  have hs7a_5 : s7a.getReg .x5 =
      ((1024#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 leaf <<< 16)) |||
        (BitVec.ofNat 64 (nodeHiBit gEnd) <<< 40) := by
    simp only [hs7ad, SymState.toState_getReg, vrSymVblLfPre.res, RegFile.get, E.eval, BinOp.eval,
      hs6_8, hs6_19, hs6_16, show (12#64 : Word).toNat % 64 = 12 by rfl,
      show (16#64 : Word).toNat % 64 = 16 by rfl, show (40#64 : Word).toNat % 64 = 40 by rfl]
  have hs7a_m8  : s7a.getMem 0x1008#64 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
    simp [hs7ad, vrSymVblLfPre.res, memEval, Addr.eval, E.eval, hs6_9]
  have hs7a_m10 : s7a.getMem 0x1010#64 = nodeLo0 gEnd := by
    simp [hs7ad, vrSymVblLfPre.res, memEval, Addr.eval, E.eval, hs6_14]
  have hs7a_m18 : s7a.getMem 0x1018#64 = nodeLo1 gEnd := by
    simp [hs7ad, vrSymVblLfPre.res, memEval, Addr.eval, E.eval, hs6_15]
  have hs7a_m20 : s7a.getMem 0x1020#64 = nodeLo0 cr := by
    simp [hs7ad, vrSymVblLfPre.res, memEval, Addr.eval, E.eval, hcr23]
  have hs7a_m28 : s7a.getMem 0x1028#64 = nodeLo1 cr := by
    simp [hs7ad, vrSymVblLfPre.res, memEval, Addr.eval, E.eval, hcr24]
  -- [106..108] hi bit of cr into w0, w0 → HBUF[0]
  have hoblChild : vrSymVblLfChild.res.obligs s7a := by
    simp only [Result.obligs, vrSymVblLfChild.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs7a_6]; decide
  have hstChild : Steps verifyImage s7a 3 3 _ :=
    symRun_reloc vrSymVblLfChild vrIndepVblLfChild hsubLfChild s7a hpc7a hoblChild
  set s7b := vrSymVblLfChild.res.st.toState s7a (vrSymVblLfChild.res.pc.eval s7a + (TP 106 - 0x1000#64)) with hs7bd
  have hmem7b : MemEqOutside [(0x1000, 0x1040)] s7a s7b := by
    apply hbufMemEq_of_write8; intro a hne
    simp only [hs7bd, SymState.toState_getMem, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6]
    simp [hne.1]
  have hk : ∀ a : Word, a ≠ 0x1000#64 → s7b.getMem a = s7a.getMem a := by
    intro a h1
    simp only [hs7bd, SymState.toState_getMem, vrSymVblLfChild.res, memEval, Addr.eval, E.eval, hs7a_6]
    simp [h1]
  have hregs7b : RegsPreserved [.x5, .x7] s7a s7b := SymState.regsPreserved vrPresVblLfChild s7a _
  have hpc7b : s7b.pc = TP 109 := by simp only [hs7bd, SymState.toState_pc, vrSymVblLfChild.res, E.eval]; decide
  have hs7b_w0 : s7b.getMem 0x1000#64 = packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer leaf 0 0 (hiMaskOf [gEnd, cr]) := by
    simp only [hs7bd, SymState.toState_getMem, vrSymVblLfChild.res, memEval, Addr.eval, E.eval,
      hs7a_6, hs7a_5, hregs7a .x25 (by decide), hcr25, show (41#64 : Word).toNat % 64 = 41 by rfl, ↓reduceIte]
    exact pack_bgsLeaf_w0_some layer leaf gEnd cr hl16 (by omega)
  have hs7b_6 : s7b.getReg .x6 = 0x1000#64 := hregs7b .x6 (by decide) |>.trans hs7a_6
  have hs7b_m8 : s7b.getMem 0x1008#64 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
    rw [hk _ (by decide), hs7a_m8]
  have hs7b_m10 : s7b.getMem 0x1010#64 = nodeLo0 gEnd := by rw [hk _ (by decide), hs7a_m10]
  have hs7b_m18 : s7b.getMem 0x1018#64 = nodeLo1 gEnd := by rw [hk _ (by decide), hs7a_m18]
  have hs7b_m20 : s7b.getMem 0x1020#64 = nodeLo0 cr := by rw [hk _ (by decide), hs7a_m20]
  have hs7b_m28 : s7b.getMem 0x1028#64 = nodeLo1 cr := by rw [hk _ (by decide), hs7a_m28]
  -- [109] a3 = 57
  have hstGo : Steps verifyImage s7b 1 1 _ := symRun_reloc vrSymVblLfGo vrIndepVblLfGo hsubLfGo s7b hpc7b trivial
  set s7c := vrSymVblLfGo.res.st.toState s7b (vrSymVblLfGo.res.pc.eval s7b + (TP 109 - 0x1000#64)) with hs7cd
  have hregs7c : RegsPreserved [.x13] s7b s7c := SymState.regsPreserved vrPresVblLfGo s7b _
  have hmem7c : ∀ a, s7c.getMem a = s7b.getMem a := SymState.memEq_of_nil vrMemNilVblLfGo s7b _
  have hpc7c : s7c.pc = TP 110 := by simp only [hs7cd, SymState.toState_pc, vrSymVblLfGo.res, E.eval]; decide
  have hs7c_6 : s7c.getReg .x6 = 0x1000#64 := hregs7c .x6 (by decide) |>.trans hs7b_6
  have hs7c_13 : s7c.getReg .x13 = 57#64 := by simp [hs7cd, vrSymVblLfGo.res, RegFile.get, E.eval]
  -- [110] call ecall_hash_red
  have hstJ := vrCallEhrLf s7c hpc7c
  set s8 := (s7c.setReg .x1 (TP 111)).setPC AutoLayout.VR_PC_ecall_hash_red with hs8d
  have hmem8 : ∀ a, s8.getMem a = s7b.getMem a := fun a => by
    rw [hs8d, jal_mem, hmem7c]
  have hregs_s6_s8 : RegsPreserved [.x1, .x5, .x6, .x7, .x13] s6 s8 := by
    refine RegsPreserved.trans_same ?_ ((jal_regs s7c _ _).mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs7c.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregs7b.mono (by decide))
    exact hregs7a.mono (by decide)
  have hmem_s6_s8 : MemEqOutside [(0x1000, 0x1040)] s6 s8 := by
    intro a ha; rw [hmem8 a]; exact (hmem7a_out.trans hmem7b) a ha
  let q := wireBgsLeaf pos 0 layer owner leaf gEnd (some cr)
  have hqb : q.blocks = 1 := rfl
  have hEhr := ecallHashRed_verify_spec q hqb s8 rfl
    (by rw [hs8d, jal_getReg _ _ _ (by decide), hs7c_6]; rfl)
    (by rw [hs8d, jal_getReg _ _ _ (by decide), hs7c_13])
    (by
      unfold q wireBgsLeaf wireCircuit
      apply mkQuery_congr; intro w hw
      have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [ADDR_HBUF, hmem8, hs7b_w0]
      · simp [hmem8, show ADDR_HBUF + 8#64 = 0x1008#64 by decide, hs7b_m8]
      · simp [hmem8, show ADDR_HBUF + 16#64 = 0x1010#64 by decide, hs7b_m10]; rfl
      · simp [hmem8, show ADDR_HBUF + 24#64 = 0x1018#64 by decide, hs7b_m18]; rfl
      · simp [hmem8, show ADDR_HBUF + 32#64 = 0x1020#64 by decide, hs7b_m20]; rfl
      · simp [hmem8, show ADDR_HBUF + 40#64 = 0x1028#64 by decide, hs7b_m28]; rfl
      · simp [nodesPayloadWord]
      · simp [nodesPayloadWord])
  have hPreLf : Steps verifyImage s6 (13 + 3 + 1 + 1) (13 + 3 + 1 + 1) s8 :=
    ((hstLfPre.trans hstChild).trans hstGo).trans hstJ
  have hPreHash := SimRun.steps_then hPreLf hEhr
  have hAll := SimRun.then_exists (k := 2) (cyc := 2) hPreHash
    (Q := fun v leafAns _ w =>
      w.pc = TP 113 ∧
      w.getReg .x14 = nodeLo0 (chainNodeOf leafAns) ∧
      w.getReg .x15 = nodeLo1 (chainNodeOf leafAns) ∧
      w.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf leafAns)) ∧
      w.getReg .x21 = 0#64 ∧ w.getReg .x22 = BitVec.ofNat 64 leaf ∧
      RegsPreserved [.x21, .x22] v w ∧
      (∀ a, w.getMem a = v.getMem a))
    (fun v leafAns _ hP _ => by
      obtain ⟨c', ⟨hvpc, hv14, hv15, hv16, _, hregsH, hmemH, _, _⟩, _, _⟩ := hP
      have hvpc' : v.pc = TP 111 := by
        rw [hvpc, hs8d, jal_ra]; decide
      have hstP : Steps verifyImage v 2 2 _ := symRun_reloc vrSymVblLfPost vrIndepVblLfPost hsubPost v hvpc' trivial
      set w := vrSymVblLfPost.res.st.toState v (vrSymVblLfPost.res.pc.eval v + (TP 111 - 0x1000#64)) with hw
      have hregsP : RegsPreserved [.x21, .x22] v w := SymState.regsPreserved vrPresVblLfPost v _
      refine ⟨w, hstP, ?_, ?_, ?_, ?_, ?_, ?_, hregsP, SymState.memEq_of_nil vrMemNilVblLfPost v _⟩
      · simp only [hw, SymState.toState_pc, vrSymVblLfPost.res, E.eval]; decide
      · rw [hregsP .x14 (by decide), hv14]
      · rw [hregsP .x15 (by decide), hv15]
      · rw [hregsP .x16 (by decide), hv16]
      · simp [hw, vrSymVblLfPost.res, RegFile.get, E.eval]
      · simp only [hw, SymState.toState_getReg, vrSymVblLfPost.res, RegFile.get, E.eval]
        rw [hregsH .x19 (by decide), hregs_s6_s8 .x19 (by decide), hs6_19])
  refine hAll.conseq (m₂ := 47) (by omega) ?_
  rintro t ans c ⟨v, c₁, ⟨c', ⟨hvpc, hv14, hv15, hv16, hvH, hregsH, hmemH, hstH, hcyH⟩, _, rfl⟩,
    _, ⟨htpc, ht14, ht15, ht16, ht21, ht22, hregsP, hmemP⟩, rfl⟩ _
  refine ⟨htpc, ht14, ht15, ht16, ht21, ht22, ?_, ?_, ?_, ?_⟩
  · refine RegsPreserved.trans_same ?_ (hregsP.mono (by decide))
    refine RegsPreserved.trans_same ?_ (hregsH.mono (by decide))
    exact hregs_s6_s8.mono (by decide)
  · intro a ha
    have h1 := ha (0x1000, 0x1040) (by simp [hbhoMem])
    have hin : ∀ rng ∈ [(0x1000, 0x1040)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
      intro rng hrng; simp at hrng; subst hrng; exact h1
    rw [hmemP, hmemH a (fun rng hrng => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hrng
      rcases hrng with rfl | rfl
      · dsimp only at h1 ⊢; omega
      · exact ha (0x1200, 0x1220) (by simp [hbhoMem])), hmem_s6_s8 a hin]
  · simp only [ExecCost.add]; omega
  · simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at hcyH ⊢; omega

/-- Leaf node of one BGS layer (`[91..92]` bottom test, then `bgsVerifyLeafNodeM`): the guard top `gEnd` on
    the bottom layer (`childRoot = none`, `beq s0, 8` to `vbl_lh_done`), else `chainNodeOf` of the leaf hash. -/
private theorem verBgsLayer_leaf (pos layer owner leaf : Nat) (gEnd : Node) (childRoot : Option (BitVec 256))
    (s6 : MachineState) (hl16 : layer < 16) (hleaf : leaf < 32)
    (hpc6 : s6.pc = TP 91)
    (hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 layer)
    (hs6_9 : s6.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs6_14 : s6.getReg .x14 = nodeLo0 gEnd)
    (hs6_15 : s6.getReg .x15 = nodeLo1 gEnd)
    (hs6_16 : s6.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gEnd))
    (hs6_19 : s6.getReg .x19 = BitVec.ofNat 64 leaf)
    (hchild : match childRoot with
      | none => layer = 8
      | some cr => layer < 8 ∧ s6.getReg .x23 = nodeLo0 (merkleNodeOf cr) ∧
          s6.getReg .x24 = nodeLo1 (merkleNodeOf cr) ∧ s6.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cr))) :
    SimRun verifyImage s6 (bgsVerifyLeafNodeM pos layer owner leaf gEnd childRoot) 49
      (fun t leafNd c =>
        t.pc = TP 113 ∧
        t.getReg .x14 = nodeLo0 leafNd ∧
        t.getReg .x15 = nodeLo1 leafNd ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit leafNd) ∧
        t.getReg .x21 = 0#64 ∧ t.getReg .x22 = BitVec.ofNat 64 leaf ∧
        RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x21, .x22, .x28, .x29] s6 t ∧
        MemEqOutside hbhoMem s6 t ∧
        c.steps ≤ 49 ∧ c.cycles ≤ 179) := by
  have hsubBot : CodeAt verifyImage (TP 91) vrBlkVblBotChk :=
    CodeAt.sub codeAt_verifyTop 91 2 (by rw [verifyTopCode_len]; decide)
  have hsubPost : CodeAt verifyImage (TP 111) vrBlkVblLfPost :=
    CodeAt.sub codeAt_verifyTop 111 2 (by rw [verifyTopCode_len]; decide)
  have hstB : Steps verifyImage s6 2 2 _ := symRun_reloc vrSymVblBotChk vrIndepVblBotChk hsubBot s6 hpc6 trivial
  set s7 := vrSymVblBotChk.res.st.toState s6 (vrSymVblBotChk.res.pc.eval s6 + (TP 91 - 0x1000#64)) with hs7d
  have hregs7 : RegsPreserved [.x7] s6 s7 := SymState.regsPreserved vrPresVblBotChk s6 _
  have hmem7 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil vrMemNilVblBotChk s6 _
  cases childRoot with
  | none =>
    have hl8 : layer = 8 := hchild
    have hpc7 : s7.pc = TP 111 := by
      simp only [hs7d, SymState.toState_pc, vrSymVblBotChk.res, E.eval, CmpOp.eval, hs6_8, hl8,
        show ((BitVec.ofNat 64 8 : Word) == 8#64) = true by decide, ↓reduceIte]
      decide
    have hstP : Steps verifyImage s7 2 2 _ := symRun_reloc vrSymVblLfPost vrIndepVblLfPost hsubPost s7 hpc7 trivial
    set w := vrSymVblLfPost.res.st.toState s7 (vrSymVblLfPost.res.pc.eval s7 + (TP 111 - 0x1000#64)) with hw
    have hregsP : RegsPreserved [.x21, .x22] s7 w := SymState.regsPreserved vrPresVblLfPost s7 _
    simp only [bgsVerifyLeafNodeM]
    refine (SimRun.of_steps_val gEnd (hstB.trans hstP)).conseq (by omega) ?_
    rintro t nd c ⟨rfl, rfl, rfl⟩ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp, by simp⟩
    · simp only [hw, SymState.toState_pc, vrSymVblLfPost.res, E.eval]; decide
    · rw [hregsP .x14 (by decide), hregs7 .x14 (by decide), hs6_14]
    · rw [hregsP .x15 (by decide), hregs7 .x15 (by decide), hs6_15]
    · rw [hregsP .x16 (by decide), hregs7 .x16 (by decide), hs6_16]
    · simp [hw, vrSymVblLfPost.res, RegFile.get, E.eval]
    · simp only [hw, SymState.toState_getReg, vrSymVblLfPost.res, RegFile.get, E.eval]
      rw [hregs7 .x19 (by decide), hs6_19]
    · exact RegsPreserved.trans_same (hregs7.mono (by decide)) (hregsP.mono (by decide))
    · intro a _; rw [SymState.memEq_of_nil vrMemNilVblLfPost s7 _ a, hmem7]
  | some cr =>
    obtain ⟨hlt8, hcr23, hcr24, hcr25⟩ := hchild
    have hbe8 : (BitVec.ofNat 64 layer == 8#64) = false := by
      rw [beq_eq_false_iff_ne]; intro heq
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_small (by omega)] at h1; simp at h1; omega
    have hpc7 : s7.pc = TP 93 := by
      simp only [hs7d, SymState.toState_pc, vrSymVblBotChk.res, E.eval, CmpOp.eval, hs6_8, hbe8,
        Bool.false_eq_true, ↓reduceIte]
      decide
    have g : ∀ r, r ≠ Reg.x7 → s7.getReg r = s6.getReg r := fun r hr => hregs7 r (by simp [hr])
    have hHash := verBgsLayer_leafHash pos layer owner leaf gEnd (merkleNodeOf cr) s7 hl16 hleaf hlt8 hpc7
      (by rw [g .x8 (by decide), hs6_8]) (by rw [g .x9 (by decide), hs6_9])
      (by rw [g .x14 (by decide), hs6_14]) (by rw [g .x15 (by decide), hs6_15])
      (by rw [g .x16 (by decide), hs6_16]) (by rw [g .x19 (by decide), hs6_19])
      (by rw [g .x23 (by decide), hcr23]) (by rw [g .x24 (by decide), hcr24]) (by rw [g .x25 (by decide), hcr25])
    simp only [bgsVerifyLeafNodeM]
    have hAll := SimRun.steps_then hstB
      (SimRun.bind hHash (fun t a c _ _ => SimRun.of_steps_val (chainNodeOf a) (Steps.refl t)))
    refine hAll.conseq (by omega) ?_
    rintro t nd c ⟨c', ⟨u, a, c₁, c₂, ⟨hupc, hu14, hu15, hu16, hu21, hu22, hregsU, hmemU, hstU, hcyU⟩, _,
      ⟨rfl, rfl, rfl⟩, _, rfl⟩, _, rfl⟩ _
    refine ⟨hupc, hu14, hu15, hu16, hu21, hu22, ?_, ?_, ?_, ?_⟩
    · exact RegsPreserved.trans_same (hregs7.mono (by decide)) hregsU
    · intro a ha; rw [hmemU a ha, hmem7]
    · simp only [ExecCost.add]; omega
    · simp only [ExecCost.add]; omega

/-- Registers written by one BGS layer (everything but `sp`, `gp`, `tp`, `s11` and `x0`). -/
def verBgsLayerClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x20, .x21, .x22,
    .x23, .x24, .x25, .x26, .x28, .x29, .x30, .x31]

/-- **One BGS layer** (`ver_bgs_layer`, words `37..179`) ↔ `Scheme.bgsVerifyLayerM`: on exit
    `s7..s9 = merkleNodeOf root`, `HOUT = root`, `s0 = layer − 1`, `s4 = 14 + 5 (layer − 1)` and the PC is
    `ver_bgs_layer` again (`layer > 0`) or word `180` (`layer = 0`, `s2 = uIdx`). -/
theorem verBgsLayer_spec (ans : BitVec 256) (gd : GoodDigest) (hdec : decodeHMsg ans = some gd)
    (p : ParsedSig) (layer : Nat) (hl : layer < BGS_R) (childRoot : Option (BitVec 256)) (s : MachineState)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 37))
    (hx4 : s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 (14 + 5 * layer))
    (hx27 : s.getReg .x27 = hMsgW1 ans)
    (hchild : match childRoot with
      | none => layer = 8
      | some cr => layer < 8 ∧ s.getReg .x23 = nodeLo0 (merkleNodeOf cr) ∧
          s.getReg .x24 = nodeLo1 (merkleNodeOf cr) ∧
          s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cr)))
    (hnarr : NarrSigAt s p) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s) (hranks : RanksAt ans s) :
    SimRun verifyImage s
      (bgsVerifyLayerM gd.pos.toNat layer (layerOwner gd layer) (gd.leaves ⟨layer, hl⟩).val
        (d180Unrank (gd.ranks ⟨layer, hl⟩)) childRoot
        (sliceNodes (bgsNodesOf p) (bgsLayerSigBase layer) (BGS_L + 1)))
      3155
      (fun t root c =>
        t.pc = (if layer = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 180)
                else 0x1000#64 + BitVec.ofNat 64 (4 * 37)) ∧
        t.getReg .x8 = (if layer = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (layer - 1)) ∧
        t.getReg .x18 = BitVec.ofNat 64 (layerOwner gd layer) ∧
        t.getReg .x20 = BitVec.ofNat 64 (9 + 5 * layer) ∧
        t.getReg .x23 = nodeLo0 (merkleNodeOf root) ∧
        t.getReg .x24 = nodeLo1 (merkleNodeOf root) ∧
        t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf root)) ∧
        HoutAt t root ∧
        RegsPreserved verBgsLayerClob s t ∧ MemEqOutside verBgsLayerMem s t ∧
        c.steps ≤ 3155 ∧ c.cycles ≤ 12662) := by
  have hl9 : layer < 9 := hl
  have hsubVblPost : CodeAt verifyImage (TP 174) vrBlkVblPost :=
    CodeAt.sub codeAt_verifyTop 174 6 (by rw [verifyTopCode_len]; decide)
  have hpre := verBgsLayer_pre ans gd hdec p layer hl s hpc hx4 hx8 hx27 hnarr hccap hdp hranks
  set owner := layerOwner gd layer with howner
  set leaf := (gd.leaves ⟨layer, hl⟩).val with hleafd
  set cw := d180Unrank (gd.ranks ⟨layer, hl⟩) with hcwd
  set sigLayer := sliceNodes (bgsNodesOf p) (bgsLayerSigBase layer) (BGS_L + 1) with hsigd
  have hown : owner < 128 := layerOwner_lt gd layer
  have hleaf : leaf < 32 := (gd.leaves ⟨layer, hl⟩).isLt
  have hcw : ∀ j : Fin 6, (cw j).val ≤ bgsCap j.val := fun j => d180Unrank_cap _ j
  have heb : 14 + 5 * layer + 5 ≤ N_NARR := by unfold N_NARR; omega
  have hsig_s : ∀ j < 5, NarrAt s (14 + 5 * layer + j) (sigLayer.getD j 0) := by
    intro j hj
    rw [hsigd, sigLayer_getD p hl9 (by omega), if_pos hj]
    exact hnarr _ (by unfold N_NARR; omega)
  have hclimb5 := climb_five
  unfold bgsVerifyLayerM
  let PL : MachineState → BitVec 256 → ExecCost → Prop := fun t root c =>
    t.pc = (if layer = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 180) else 0x1000#64 + BitVec.ofNat 64 (4 * 37)) ∧
    t.getReg .x8 = (if layer = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (layer - 1)) ∧
    t.getReg .x18 = BitVec.ofNat 64 owner ∧
    t.getReg .x20 = BitVec.ofNat 64 (9 + 5 * layer) ∧
    t.getReg .x23 = nodeLo0 (merkleNodeOf root) ∧
    t.getReg .x24 = nodeLo1 (merkleNodeOf root) ∧
    t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf root)) ∧
    HoutAt t root ∧
    RegsPreserved verBgsLayerClob s t ∧ MemEqOutside verBgsLayerMem s t ∧
    c.steps ≤ 2228 ∧ c.cycles ≤ 10679
  let PC : MachineState → BitVec 256 → ExecCost → Prop := fun t root c =>
    t.pc = (if layer = 0 then 0x1000#64 + BitVec.ofNat 64 (4 * 180) else 0x1000#64 + BitVec.ofNat 64 (4 * 37)) ∧
    t.getReg .x8 = (if layer = 0 then 0xffffffffffffffff#64 else BitVec.ofNat 64 (layer - 1)) ∧
    t.getReg .x18 = BitVec.ofNat 64 owner ∧
    t.getReg .x20 = BitVec.ofNat 64 (9 + 5 * layer) ∧
    t.getReg .x23 = nodeLo0 (merkleNodeOf root) ∧
    t.getReg .x24 = nodeLo1 (merkleNodeOf root) ∧
    t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf root)) ∧
    HoutAt t root ∧
    RegsPreserved verBgsLayerClob s t ∧ MemEqOutside verBgsLayerMem s t ∧
    c.steps ≤ 2179 ∧ c.cycles ≤ 10500
  refine (SimRun.bind hpre (m₂ := 2228) (P₂ := fun _ _ _ => PL)
    (fun s6 gEnd c1 ⟨hpc6, hs6_9, hs6_14, hs6_15, hs6_16, hs6_18, hs6_19, hregs6, hmem6, hdig6, _, _⟩ _ => by
      have hs6_8 : s6.getReg .x8 = BitVec.ofNat 64 layer := by rw [hregs6 .x8 (by decide), hx8]
      have hchild6 : match (generalizing := false) childRoot with
          | none => layer = 8
          | some cr => layer < 8 ∧ s6.getReg .x23 = nodeLo0 (merkleNodeOf cr) ∧
              s6.getReg .x24 = nodeLo1 (merkleNodeOf cr) ∧
              s6.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cr)) := by
        cases childRoot with
        | none => exact hchild
        | some cr =>
          obtain ⟨h8, h23, h24, h25⟩ := hchild
          exact ⟨h8, by rw [hregs6 .x23 (by decide), h23], by rw [hregs6 .x24 (by decide), h24],
            by rw [hregs6 .x25 (by decide), h25]⟩
      have hleafR := verBgsLayer_leaf gd.pos.toNat layer owner leaf gEnd childRoot s6
        (by omega) hleaf hpc6 hs6_8 hs6_9 hs6_14 hs6_15 hs6_16 hs6_19 hchild6
      refine (SimRun.bind hleafR (m₂ := 2179) (P₂ := fun _ _ _ => PC)
        (fun s9 leafNd c2 ⟨hpc9, hs9_14, hs9_15, hs9_16, hs9_21, hs9_22, hregs9, hmem9, _, _⟩ _ => by
          obtain ⟨hnarr6, hccap6, _, _⟩ := bgsInv_of_layerMem hmem6 hnarr hccap hdp hranks
          have hsig6 : ∀ j < 5, NarrAt s6 (14 + 5 * layer + j) (sigLayer.getD j 0) := fun j hj =>
            NarrAt.of_memEqOutside (by unfold N_NARR; omega) hmem6 (by
              intro r hr; simp only [verBgsLayerMem, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl <;> decide) (hsig_s j hj)
          obtain ⟨hsig9, hccap9, hdig9⟩ := narr_dig_ccap_of_hbho hmem9 heb hsig6 hccap6 hdig6
          have hclimb := verClimb_loop gd.pos.toNat layer owner (14 + 5 * layer) cw sigLayer hl9 hown heb hcw
            5 0 leaf (leafNd, 0) s9 rfl (by omega) (by rw [hpc9]; decide)
            (by rw [hregs9 .x8 (by decide), hs6_8])
            (by rw [hregs9 .x9 (by decide), hs6_9])
            (by rw [hregs9 .x20 (by decide), hregs6 .x20 (by decide), hx20])
            hs9_21 hs9_22
            (by rw [hs9_14]; rfl) (by rw [hs9_15]; rfl) (by rw [hs9_16]; rfl)
            (by intro h; omega) hsig9 hccap9 hdig9
          have hAll0 := SimRun.then_steps hclimb (k := 6) (cyc := 6)
            (f := fun u => vrSymVblPost.res.st.toState u (vrSymVblPost.res.pc.eval u + (TP 174 - 0x1000#64)))
            (fun u root c hP _ => symRun_reloc vrSymVblPost vrIndepVblPost hsubVblPost u hP.1 trivial)
          have hAll := SimRun.bind hAll0 (fun t r c _ _ => SimRun.of_steps_val r.2 (Steps.refl t))
          refine hAll.conseq (by rw [hclimb5.1]) ?_
          rintro t root c ⟨t', r, c₁, c₂, ⟨u, c', ⟨hupc, hu14, hu15, hu16, huH, hregsU, hmemU, hstU, hcyU⟩, _,
            rfl, rfl⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩ _
          rw [hclimb5.1] at hstU; rw [hclimb5.2] at hcyU
          have hregsP : RegsPreserved [.x8, .x20, .x23, .x24, .x25] u
              (vrSymVblPost.res.st.toState u (vrSymVblPost.res.pc.eval u + (TP 174 - 0x1000#64))) :=
            SymState.regsPreserved vrPresVblPost u _
          have hmemP : ∀ a, (vrSymVblPost.res.st.toState u (vrSymVblPost.res.pc.eval u + (TP 174 - 0x1000#64))).getMem a
              = u.getMem a := SymState.memEq_of_nil vrMemNilVblPost u _
          have hu8 : u.getReg .x8 = BitVec.ofNat 64 layer := by
            rw [hregsU .x8 (by decide), hregs9 .x8 (by decide), hs6_8]
          have hu20 : u.getReg .x20 = BitVec.ofNat 64 (14 + 5 * layer) := by
            rw [hregsU .x20 (by decide), hregs9 .x20 (by decide), hregs6 .x20 (by decide), hx20]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, HoutAt.of_memEq hmemP huH, ?_, ?_, ?_, ?_⟩
          · simp only [SymState.toState_pc, vrSymVblPost.res, E.eval, CmpOp.eval, BinOp.eval, hu8]
            by_cases hl0 : layer = 0
            · simp only [hl0, ↓reduceIte]
              simp only [show BitVec.ofNat 64 0 + 18446744073709551615#64 = 0xffffffffffffffff#64 by decide,
                show (!BitVec.slt 0xffffffffffffffff#64 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
              decide
            · simp only [hl0, ↓reduceIte]
              have hsub : BitVec.ofNat 64 layer + 18446744073709551615#64 = BitVec.ofNat 64 (layer - 1) := by
                rw [show (18446744073709551615#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg]
                exact bv_ofNat_sub (by omega) (by omega)
              have hge : (!BitVec.slt (BitVec.ofNat 64 (layer - 1)) 0#64) = true := by
                rw [show (0#64 : Word) = BitVec.ofNat 64 0 by rfl, bv_ofNat_sge_small (by omega) (by decide)]
                simp
              simp only [hsub, hge, ↓reduceIte]
              decide
          · simp only [SymState.toState_getReg, vrSymVblPost.res, RegFile.get, E.eval, BinOp.eval, hu8]
            by_cases hl0 : layer = 0
            · simp only [hl0, ↓reduceIte]; decide
            · simp only [hl0, ↓reduceIte]
              rw [show (18446744073709551615#64 : Word) = -1#64 by decide, ← BitVec.sub_eq_add_neg]
              exact bv_ofNat_sub (by omega) (by omega)
          · rw [hregsP .x18 (by decide), hregsU .x18 (by decide), hregs9 .x18 (by decide), hs6_18]
          · simp only [SymState.toState_getReg, vrSymVblPost.res, RegFile.get, E.eval, BinOp.eval, hu20]
            rw [show (18446744073709551611#64 : Word) = BitVec.ofNat 64 (2 ^ 64 - 5) from rfl,
              bv_ofNat_add_neg_nat (by omega) (by omega)]
            congr 1; omega
          · simp [vrSymVblPost.res, RegFile.get, E.eval, hu14]
          · simp [vrSymVblPost.res, RegFile.get, E.eval, hu15]
          · simp [vrSymVblPost.res, RegFile.get, E.eval, hu16]
          · refine RegsPreserved.trans_same ?_ (hregsP.mono (by decide))
            refine RegsPreserved.trans_same ?_ (hregsU.mono (by decide))
            refine RegsPreserved.trans_same ?_ (hregs9.mono (by decide))
            exact hregs6.mono (by decide)
          · intro a ha
            have hin : ∀ rng ∈ hbhoMem, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
              intro rng hrng; apply ha
              simp only [hbhoMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
              rcases hrng with rfl | rfl <;> simp [verBgsLayerMem]
            rw [hmemP, hmemU a hin, hmem9 a hin, hmem6 a ha]
          · simp only [ExecCost.add]; omega
          · simp only [ExecCost.add]; omega)).conseq (m₂ := 2228) (by omega) ?_
      rintro t root c ⟨s9, leafNd, c2, c3, ⟨_, _, _, _, _, _, _, _, hst2, hcy2⟩, _,
        ⟨htpc, ht8, ht18, ht20, ht23, ht24, ht25, htH, hrt, hmt, hst3, hcy3⟩, _, rfl⟩ _
      exact ⟨htpc, ht8, ht18, ht20, ht23, ht24, ht25, htH, hrt, hmt,
        by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩)).conseq (m₂ := 3155) (by omega) ?_
  rintro t root c ⟨s6, gEnd, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, hst1, hcy1⟩, _,
    ⟨htpc, ht8, ht18, ht20, ht23, ht24, ht25, htH, hrt, hmt, hst2, hcy2⟩, _, rfl⟩ _
  exact ⟨htpc, ht8, ht18, ht20, ht23, ht24, ht25, htH, hrt, hmt,
    by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩

/-! ### All `9` layers and the full FTS verify (`bgsVerifyFtsM`) -/

private theorem bgsVerifyLayersM_succ (gd : GoodDigest) (nodes : Fin TOTAL_NODES → Node) (rem : Nat)
    (cr : Option (BitVec 256)) (hrem : rem < BGS_R) :
    bgsVerifyLayersM gd nodes (rem + 1) cr =
      bgsVerifyLayerM gd.pos.toNat rem (layerOwner gd rem) (gd.leaves ⟨rem, hrem⟩).val
        (d180Unrank (gd.ranks ⟨rem, hrem⟩)) cr (sliceNodes nodes (bgsLayerSigBase rem) (BGS_L + 1)) >>=
      fun nr => bgsVerifyLayersM gd nodes rem (some nr) := by
  rw [bgsVerifyLayersM]
  simp only [hrem, ↓reduceDIte, layerOwner, layerCw, dite_eq_ite]

private theorem verBgsLayers_loop (ans : BitVec 256) (gd : GoodDigest) (hdec : decodeHMsg ans = some gd)
    (p : ParsedSig) :
    ∀ (rem : Nat) (childRoot : Option (BitVec 256)) (s : MachineState),
      1 ≤ rem → rem ≤ 9 →
      s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 37) →
      s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat →
      s.getReg .x8 = BitVec.ofNat 64 (rem - 1) →
      s.getReg .x20 = BitVec.ofNat 64 (14 + 5 * (rem - 1)) →
      s.getReg .x27 = hMsgW1 ans →
      (match childRoot with
        | none => rem = 9
        | some cr => rem < 9 ∧ s.getReg .x23 = nodeLo0 (merkleNodeOf cr) ∧
            s.getReg .x24 = nodeLo1 (merkleNodeOf cr) ∧
            s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf cr))) →
      NarrSigAt s p → CCapTableAt s → BgsDpTableAt s → RanksAt ans s →
      SimRun verifyImage s (bgsVerifyLayersM gd (bgsNodesOf p) rem childRoot) (3155 * rem)
        (fun t root c =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 180) ∧
          t.getReg .x18 = BitVec.ofNat 64 gd.uIdx.val ∧
          t.getReg .x23 = nodeLo0 (merkleNodeOf root) ∧
          t.getReg .x24 = nodeLo1 (merkleNodeOf root) ∧
          t.getReg .x25 = BitVec.ofNat 64 (nodeHiBit (merkleNodeOf root)) ∧
          HoutAt t root ∧
          RegsPreserved verBgsLayerClob s t ∧ MemEqOutside verBgsLayerMem s t ∧
          c.steps ≤ 3155 * rem ∧ c.cycles ≤ 12662 * rem) := by
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ r ih =>
    intro cr s _ hr9 hpc hx4 hx8 hx20 hx27 hchild hnarr hccap hdp hranks
    have hrl : r < BGS_R := by unfold BGS_R; omega
    rw [bgsVerifyLayersM_succ gd (bgsNodesOf p) r cr hrl]
    have hlayer := verBgsLayer_spec ans gd hdec p r hrl cr s hpc hx4 (by simpa using hx8) (by simpa using hx20)
      hx27 (by cases cr with
              | none => exact (show r = 8 by have : r + 1 = 9 := hchild; omega)
              | some c => obtain ⟨h9, h23, h24, h25⟩ := hchild; exact ⟨by omega, h23, h24, h25⟩)
      hnarr hccap hdp hranks
    cases r with
    | zero =>
      simp only [bgsVerifyLayersM, Option.getD_some, bind_pure]
      refine hlayer.conseq (by omega) ?_
      rintro t root c ⟨htpc, _, ht18, _, ht23, ht24, ht25, htH, hrt, hmt, hst, hcy⟩ _
      exact ⟨by simpa using htpc, by rw [ht18]; rfl, ht23, ht24, ht25, htH, hrt, hmt, by omega, by omega⟩
    | succ r' =>
      refine (SimRun.bind hlayer (fun s1 nr c₁ ⟨hs1_pc, hs1_8, _, hs1_20, hs1_23, hs1_24, hs1_25, _, hregs1,
          hmem1, _, _⟩ _ => by
        obtain ⟨hnarr1, hccap1, hdp1, hranks1⟩ := bgsInv_of_layerMem hmem1 hnarr hccap hdp hranks
        exact ih (some nr) s1 (by omega) (by omega)
          (by simpa using hs1_pc)
          (by rw [hregs1 .x4 (by decide), hx4])
          (by simpa using hs1_8)
          (by rw [hs1_20]; congr 1; omega)
          (by rw [hregs1 .x27 (by decide), hx27])
          ⟨by omega, hs1_23, hs1_24, hs1_25⟩ hnarr1 hccap1 hdp1 hranks1)).conseq
        (m₂ := 3155 * (r' + 1 + 1)) (by omega) ?_
      rintro t root c ⟨s1, nr, c₁, c₂, ⟨_, _, _, _, _, _, _, _, hregs1, hmem1, hst1, hcy1⟩, _,
        ⟨htpc, ht18, ht23, ht24, ht25, htH, hregs2, hmem2, hst2, hcy2⟩, _, rfl⟩ _
      exact ⟨htpc, ht18, ht23, ht24, ht25, htH, hregs1.trans hregs2 (fun _ h => h) (fun _ h => h),
        hmem1.trans hmem2, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega⟩

/-- Forest auth node `i` of `bgsNodesOf p` is `NARR[139 + i]`. -/
theorem forestAuth_getElem (p : ParsedSig) (i : Nat)
    (hi : i < (sliceNodes (bgsNodesOf p) BGS_OTREE_SIG_BASE BGS_U).length) :
    (sliceNodes (bgsNodesOf p) BGS_OTREE_SIG_BASE BGS_U)[i] = narrNodeOf p (139 + i) := by
  have hT : TOTAL_NODES = 179 := rfl
  have hB : BGS_OTREE_SIG_BASE = 54 := rfl
  have hU : BGS_U = 4 := rfl
  have hi4 : i < 4 := by have := hi; rw [sliceNodes_len, hU] at this; exact this
  rw [sliceNodes_getElem _ _ _ (by rw [hB, hU, hT]; decide) i hi]
  rw [← narrNodeOf_bgs p ⟨BGS_OTREE_SIG_BASE + i, by rw [hB, hT]; omega⟩ (by show BGS_OTREE_SIG_BASE + i < 58; rw [hB]; omega)]
  congr 1
  show narrOfBgs (BGS_OTREE_SIG_BASE + i) = 139 + i
  unfold narrOfBgs narrForestAuth
  rw [hB, if_neg (by omega)]; omega

/-- Exact BGS-phase bounds: `7 + 9·3155 + 2 + 3·66 + 27` steps, `7 + 9·12662 + 2 + 3·199 + 27` cycles. -/
def bgsFtsMaxSteps : Nat := 7 + 3155 * 9 + 2 + 66 * 3 + 27
def bgsFtsMaxCycles : Nat := 7 + 12662 * 9 + 2 + 199 * 3 + 27

theorem bgsFtsMax_eq : bgsFtsMaxSteps = 28629 ∧ bgsFtsMaxCycles = 114591 := by decide

/-- Memory written by the BGS phase: `HBUF[0..64)`, `HOUT`, `DIGITS[0..8)` and `CHILD`. -/
def verBgsFtsMem : List (Nat × Nat) := [(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1308), (0x2a40, 0x2a78)]

/-- **Inline BGS-CC FTS verify** (`_start` words `30..209`) ↔ `Scheme.bgsVerifyFtsM gd (bgsNodesOf p)`.

    Pre: `H_msg` answer `ans` (`decodeHMsg ans = some gd`) at `DIG`, its `D180` select-table ranks at `RANKS`,
    the unrank table, the cap table and all wire nodes of `p` in `NARR`. Post: PC = word `210` (`ver_ht_init`,
    `li gp, 0` of the HT loop), the merged forest root's ordered children at `CHILD` (`ChildAt`), `tp = pos`;
    only `HBUF`, `HOUT`, `DIGITS[0..8)` and `CHILD` were written. -/
theorem verBgsFts_spec (ans : BitVec 256) (gd : GoodDigest) (hdec : decodeHMsg ans = some gd)
    (p : ParsedSig) (s : MachineState)
    (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 30))
    (hd0 : s.getMem ADDR_DIG = hMsgW0 ans)
    (hd1 : s.getMem (ADDR_DIG + 8#64) = hMsgW1 ans)
    (hnarr : NarrSigAt s p) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s) (hranks : RanksAt ans s) :
    SimRun verifyImage s (bgsVerifyFtsM gd (bgsNodesOf p)) bgsFtsMaxSteps
      (fun t ch c =>
        t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 210) ∧
        ChildAt t ch ∧
        t.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat ∧
        RegsPreserved (.x4 :: .x27 :: verBgsLayerClob) s t ∧
        MemEqOutside verBgsFtsMem s t ∧
        c.steps ≤ bgsFtsMaxSteps ∧ c.cycles ≤ bgsFtsMaxCycles) := by
  have ⟨hf_pos, hf_u, _, _⟩ := decodeHMsg_fields hdec
  have hpos37 : gd.pos.toNat < 2 ^ 37 := gd.pos.isLt
  have hsubInit : CodeAt verifyImage (TP 30) vrBlkFtsInit :=
    CodeAt.sub codeAt_verifyTop 30 7 (by rw [verifyTopCode_len]; decide)
  have hsubUInit : CodeAt verifyImage (TP 180) vrBlkUInit :=
    CodeAt.sub codeAt_verifyTop 180 2 (by rw [verifyTopCode_len]; decide)
  have hmemLB : ∀ rng ∈ verBgsLayerMem, rng ∈ verBgsFtsMem := by
    intro rng h; simp only [verBgsLayerMem, verBgsFtsMem, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h <;> simp [h]
  -- [30..36] tp = pos, s11 = W1, s0 = 8, s4 = 54
  have hoblI : vrSymFtsInit.res.obligs s := by simp only [Result.obligs, vrSymFtsInit.res, Oblig.all]; try decide
  have hst0 : Steps verifyImage s 7 7 _ := symRun_reloc vrSymFtsInit vrIndepFtsInit hsubInit s hpc hoblI
  set s0 := vrSymFtsInit.res.st.toState s (vrSymFtsInit.res.pc.eval s + (TP 30 - 0x1000#64)) with hs0d
  have hpc0 : s0.pc = TP 37 := by simp only [hs0d, SymState.toState_pc, vrSymFtsInit.res, E.eval]; decide
  have hregs0 : RegsPreserved [.x4, .x5, .x6, .x8, .x20, .x27] s s0 := SymState.regsPreserved vrPresFtsInit s _
  have hmem0 : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil vrMemNilFtsInit s _
  have hs0_4 : s0.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat := by
    simp only [hs0d, SymState.toState_getReg, vrSymFtsInit.res, RegFile.get, E.eval, BinOp.eval]
    rw [show (4672#64 : Word) = ADDR_DIG from rfl, hd0, show (27#64 : Word).toNat % 64 = 27 from rfl,
      hMsgW0_shr27, hf_pos]
  have hs0_27 : s0.getReg .x27 = hMsgW1 ans := by
    simp only [hs0d, SymState.toState_getReg, vrSymFtsInit.res, RegFile.get, E.eval]
    rw [show (4680#64 : Word) = ADDR_DIG + 8#64 from rfl, hd1]
  have hs0_8 : s0.getReg .x8 = BitVec.ofNat 64 (9 - 1) := by simp [hs0d, vrSymFtsInit.res, RegFile.get, E.eval]
  have hs0_20 : s0.getReg .x20 = BitVec.ofNat 64 (14 + 5 * (9 - 1)) := by
    simp [hs0d, vrSymFtsInit.res, RegFile.get, E.eval]
  have hnarr0 : NarrSigAt s0 p := fun i hi => ⟨by rw [hmem0]; exact (hnarr i hi).1,
    by rw [hmem0]; exact (hnarr i hi).2.1, by rw [hmem0]; exact (hnarr i hi).2.2⟩
  have hccap0 : CCapTableAt s0 := fun j hj => by unfold MachineState.getByte; rw [hmem0]; exact hccap j hj
  have hdp0 : BgsDpTableAt s0 := fun m hm r hr => by unfold MachineState.getHalfword; rw [hmem0]; exact hdp m hm r hr
  have hranks0 : RanksAt ans s0 := fun idx => by unfold MachineState.getHalfword; rw [hmem0]; exact hranks idx
  have hlayers := verBgsLayers_loop ans gd hdec p 9 none s0 (by decide) le_rfl hpc0 hs0_4 hs0_8 hs0_20 hs0_27 rfl
    hnarr0 hccap0 hdp0 hranks0
  unfold bgsVerifyFtsM
  have hU4 : (sliceNodes (bgsNodesOf p) BGS_OTREE_SIG_BASE BGS_U).length = 4 := by rw [sliceNodes_len]; rfl
  set uAuth := sliceNodes (bgsNodesOf p) BGS_OTREE_SIG_BASE BGS_U with huAuth
  have hU1 : BGS_U - 1 = 3 := rfl
  let PU : MachineState → Node × Node → ExecCost → Prop := fun t ch c =>
    t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 210) ∧ ChildAt t ch ∧
    t.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat ∧
    RegsPreserved (.x4 :: .x27 :: verBgsLayerClob) s t ∧ MemEqOutside verBgsFtsMem s t ∧
    c.steps ≤ 2 + 66 * 3 + 27 ∧ c.cycles ≤ 2 + 199 * 3 + 27
  have hAll := SimRun.steps_then hst0 (SimRun.bind hlayers (m₂ := 2 + 66 * 3 + 27) (P₂ := fun _ _ _ => PU)
    (fun s1 r0 c₁ ⟨hs1_pc, hs1_18, hs1_23, hs1_24, hs1_25, hs1_H, hregs1, hmem1, _, _⟩ _ => by
      have hstU : Steps verifyImage s1 2 2 _ := symRun_reloc vrSymUInit vrIndepUInit hsubUInit s1 hs1_pc trivial
      set s2 := vrSymUInit.res.st.toState s1 (vrSymUInit.res.pc.eval s1 + (TP 180 - 0x1000#64)) with hs2d
      have hpc2 : s2.pc = TP 182 := by simp only [hs2d, SymState.toState_pc, vrSymUInit.res, E.eval]; decide
      have hregs2 : RegsPreserved [.x8, .x19] s1 s2 := SymState.regsPreserved vrPresUInit s1 _
      have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil vrMemNilUInit s1 _
      have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 0 := by simp [hs2d, vrSymUInit.res, RegFile.get, E.eval]
      have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 gd.uIdx.val := by
        simp only [hs2d, SymState.toState_getReg, vrSymUInit.res, RegFile.get, E.eval, hs1_18]
      have hs1_4 : s1.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat := by rw [hregs1 .x4 (by decide), hs0_4]
      have hnarr1 : NarrSigAt s1 p := (bgsInv_of_layerMem hmem1 hnarr0 hccap0 hdp0 hranks0).1
      have hnarr2 : ∀ i, i < 4 → NarrAt s2 (139 + i) (narrNodeOf p (139 + i)) := fun i hi => by
        have h0 := hnarr1 (139 + i) (by unfold N_NARR; omega)
        exact ⟨by rw [hmem2]; exact h0.1, by rw [hmem2]; exact h0.2.1, by rw [hmem2]; exact h0.2.2⟩
      have hloop := verU_loop gd.pos.toNat hpos37 (uAuth.take (BGS_U - 1)) 0
        gd.uIdx.val r0 s2 (by rw [List.length_take, hU4]; decide) (lt_of_lt_of_le gd.uIdx.isLt (by decide)) hpc2
        (by rw [hregs2 .x4 (by decide), hs1_4]) hs2_8 hs2_19
        (by rw [hregs2 .x23 (by decide), hs1_23]) (by rw [hregs2 .x24 (by decide), hs1_24])
        (by rw [hregs2 .x25 (by decide), hs1_25]) (HoutAt.of_memEq hmem2 hs1_H)
        (fun i hi => by
          have hi3 : i < 3 := by rw [List.length_take, hU4] at hi; simp at hi; omega
          rw [List.getElem_take, forestAuth_getElem p i (by rw [hU4]; omega), Nat.add_zero]
          exact hnarr2 i (by omega))
      have hlenT : (uAuth.take (BGS_U - 1)).length = 3 := by rw [List.length_take, hU4]; rfl
      rw [hlenT] at hloop
      have hStore := SimRun.then_exists (k := 27) (cyc := 27) hloop
        (Q := fun t top _ u =>
          u.pc = TP 210 ∧
          ChildAt u (mergedChildren (gd.uIdx.val / 2 ^ (BGS_U - 1)) top (uAuth.getD (BGS_U - 1) 0)) ∧
          RegsPreserved [.x1, .x5, .x6, .x10, .x14, .x15, .x16, .x28, .x29, .x30] t u ∧
          MemEqOutside childMem t u)
        (fun t top c ⟨htpc, htH, ht8, ht19, ht23, ht24, ht25, hregsT, hmemT, _, _⟩ _ => by
          have hsib : NarrAt t (139 + 3) (uAuth.getD (BGS_U - 1) 0) := by
            rw [hU1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hU4]; decide), Option.getD_some,
              forestAuth_getElem p 3 (by rw [hU4]; decide)]
            exact NarrAt.of_memEqOutside (by unfold N_NARR; omega) hmemT
              (by intro r hr; simp [hbhoMem] at hr; rcases hr with rfl | rfl <;> decide) (hnarr2 3 (by decide))
          obtain ⟨u, hst, hupc, hch, hregsU, hmemU⟩ :=
            verU_store (gd.uIdx.val / 2 ^ (BGS_U - 1)) (uAuth.getD (BGS_U - 1) 0) top
              (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le gd.uIdx.isLt (by decide))) t htpc
              (by simpa using ht8) (by rw [ht19, hU1]) ht23 ht24 ht25 hsib
          exact ⟨u, hst, hupc, hch, hregsU, hmemU⟩)
      have hAllU := SimRun.bind hStore
        (fun t top c _ _ => SimRun.of_steps_val
          (mergedChildren (gd.uIdx.val / 2 ^ (BGS_U - 1)) top (uAuth.getD (BGS_U - 1) 0)) (Steps.refl t))
      refine (SimRun.steps_then hstU hAllU).conseq (by omega) ?_
      rintro t ch c ⟨c', ⟨u, top, c₁', c₂', ⟨t', c'', ⟨_, _, _, _, _, _, _, hregsT, hmemT, hstT, hcyT⟩, _,
        ⟨hupc, hch, hregsS, hmemS⟩, rfl⟩, _, ⟨rfl, rfl, rfl⟩, _, rfl⟩, _, rfl⟩ _
      refine ⟨hupc, hch, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hregsS .x4 (by decide), hregsT .x4 (by decide), hregs2 .x4 (by decide), hs1_4]
      · refine RegsPreserved.trans_same ?_ (hregsS.mono (by decide))
        refine RegsPreserved.trans_same ?_ (hregsT.mono (by decide))
        refine RegsPreserved.trans_same ?_ (hregs2.mono (by decide))
        refine RegsPreserved.trans_same ?_ (hregs1.mono (by decide))
        exact hregs0.mono (by decide)
      · intro a ha
        have hin : ∀ rng ∈ hbhoMem, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
          intro rng hrng; apply ha
          simp only [hbhoMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
          rcases hrng with rfl | rfl <;> simp [verBgsFtsMem]
        have hinC : ∀ rng ∈ childMem, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat := by
          intro rng hrng; apply ha
          simp only [childMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
          subst hrng; simp [verBgsFtsMem]
        rw [hmemS a hinC, hmemT a hin, hmem2, hmem1 a (fun rng hr => ha rng (hmemLB rng hr)), hmem0]
      · simp only [ExecCost.add]; omega
      · simp only [ExecCost.add]; omega))
  refine hAll.conseq (by unfold bgsFtsMaxSteps; omega) ?_
  rintro t ch c ⟨c', ⟨s1, r0, c₁, c₂, ⟨_, _, _, _, _, _, _, _, hst1, hcy1⟩, _,
    ⟨htpc, htC, ht4, hrt, hmt, hst2, hcy2⟩, _, rfl⟩, _, rfl⟩ _
  exact ⟨htpc, htC, ht4, hrt, hmt, by simp only [ExecCost.add]; unfold bgsFtsMaxSteps; omega,
    by simp only [ExecCost.add]; unfold bgsFtsMaxCycles; omega⟩

end ShrincsGolfCandidate.Bgs4.Machine.BgsVerify
