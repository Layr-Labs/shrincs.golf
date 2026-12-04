import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
import ShrincsGolfCandidate.Bgs4.Machine.SigMem
import ShrincsGolfCandidate.Bgs4.Machine.CodebookHelpers
import ShrincsGolfCandidate.Bgs4.Machine.BgsTree
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwner
import ShrincsGolfCandidate.Bgs4.Machine.BuildTree

/-!
# RV64IM Signing Proof for `submission.run .sign` (`Bgs4_S1_H37_b0_2998`)

Top-level lockstep simulation (`sign_execSim`) relating
`Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign input)` to
`Scheme.signIdeal input`, and deriving all `Certificate` signing requirements:
- `sign_output`
- `sign_compressions`
- `sign_calls`
- `sign_termination` (`< CYCLE_LIMIT`)
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.SignProof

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
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable (calls calls_bind calls_pure)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false

/-! ============================================================================
    SECTION 1: Top-Level Code Slice (`245` words), `CodeAt`, Wire & BitVec Helpers
    ============================================================================ -/

/-- The 245 top-level RV64IM instructions of `signImage` (`0x1000..0x13d0`). -/
def signTopCode : List (BitVec 32) := [
  0x3d4000ef#32, 0x544000ef#32, 0x00001337#32, 0x00200293#32, 0x00533023#32, 0x00003383#32,
  0x00803e03#32, 0x00733423#32, 0x01c33823#32, 0x03003383#32, 0x00733c23#32, 0x03803383#32,
  0x02733023#32, 0x04003383#32, 0x02733423#32, 0x04803383#32, 0x02733823#32, 0x02033c23#32,
  0x00000293#32, 0x00001537#32, 0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32,
  0x000013b7#32, 0x20038393#32, 0x0003be03#32, 0x0083be83#32, 0x05c03823#32, 0x05d03c23#32,
  0x01c33423#32, 0x01d33823#32, 0x00000413#32, 0x040004b7#32, 0x00001937#32, 0x02041293#32,
  0x0032e293#32, 0x00593023#32, 0x00000293#32, 0x00090513#32, 0x04000593#32, 0x00001637#32,
  0x24060613#32, 0x00000073#32, 0x5b8000ef#32, 0x00051c63#32, 0x00140413#32, 0xfc9448e3#32,
  0x00100293#32, 0x00100513#32, 0x00000073#32, 0x000012b7#32, 0x35028293#32, 0x0082b023#32,
  0x624000ef#32, 0x000012b7#32, 0x24028293#32, 0x0002b303#32, 0x01b35213#32, 0x0082bd83#32,
  0x00700413#32, 0x00000913#32, 0x00002ab7#32, 0x00000a13#32, 0x000012b7#32, 0x33028293#32,
  0x00141313#32, 0x006282b3#32, 0x0002d503#32, 0x4d8000ef#32, 0x02040063#32, 0xfff40293#32,
  0x00600313#32, 0x026282b3#32, 0x005ddb33#32, 0x03fb7b13#32, 0x04000c13#32, 0x0100006f#32,
  0x030ddb13#32, 0x03fb7b13#32, 0x04000c13#32, 0x00600313#32, 0x026402b3#32, 0x005ddbb3#32,
  0x03fbfb93#32, 0x00000193#32, 0x03019493#32, 0x009264b3#32, 0xfff00993#32, 0x01619463#32,
  0x000b8993#32, 0x01d000ef#32, 0x00519293#32, 0x005a82b3#32, 0x00e2b023#32, 0x00f2b423#32,
  0x0102b823#32, 0x00118193#32, 0xfd81c8e3#32, 0x000a8913#32, 0x000022b7#32, 0x80028293#32,
  0x005a8663#32, 0x00028a93#32, 0x0080006f#32, 0x00002ab7#32, 0x007a0a13#32, 0xfff40413#32,
  0xf40458e3#32, 0x00000413#32, 0x04000493#32, 0x000b0993#32, 0x0019c293#32, 0x00529293#32,
  0x005902b3#32, 0x0002b703#32, 0x0082b783#32, 0x0102b803#32, 0x03840513#32, 0x6fc000ef#32,
  0x0014d493#32, 0x00000193#32, 0x00619293#32, 0x005902b3#32, 0x0002b383#32, 0x0082be03#32,
  0x0102be83#32, 0x0202bf03#32, 0x0282bf83#32, 0x0302b683#32, 0x00001337#32, 0x60000513#32,
  0x01019593#32, 0x00b56533#32, 0x01c41593#32, 0x00b56533#32, 0x028e9e93#32, 0x01d56533#32,
  0x02969693#32, 0x00d56533#32, 0x00a33023#32, 0x00433423#32, 0x00733823#32, 0x01c33c23#32,
  0x03e33023#32, 0x03f33423#32, 0x02033823#32, 0x02033c23#32, 0x00000293#32, 0x00001537#32,
  0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32, 0x00001337#32, 0x00147893#32,
  0x20033703#32, 0x20833783#32, 0x21033803#32, 0x01187833#32, 0x00519293#32, 0x005902b3#32,
  0x00e2b023#32, 0x00f2b423#32, 0x0102b823#32, 0x00118193#32, 0xf491c8e3#32, 0x0019d993#32,
  0x00140413#32, 0x00600293#32, 0xf0544ce3#32, 0x00093b83#32, 0x00893c03#32, 0x01093c83#32,
  0x00000193#32, 0x00719293#32, 0x00003337#32, 0xc0030313#32, 0x006282b3#32, 0x0002b983#32,
  0x0082bd03#32, 0x0102bd83#32, 0xfffd8d93#32, 0x0402ba83#32, 0x00100313#32, 0x01331333#32,
  0xfff30313#32, 0x00627a33#32, 0x01325933#32, 0x00001337#32, 0x01233423#32, 0x01733823#32,
  0x01833c23#32, 0x02033023#32, 0x02033423#32, 0x02033823#32, 0x02033c23#32, 0x00400493#32,
  0x00819393#32, 0x0074e4b3#32, 0x00ca1393#32, 0x0074e4b3#32, 0x030c9393#32, 0x0074e4b3#32,
  0x00000413#32, 0x01841293#32, 0x0054e2b3#32, 0x00001337#32, 0x00533023#32, 0x00000293#32,
  0x00001537#32, 0x04000593#32, 0x00001637#32, 0x20060613#32, 0x00000073#32, 0x00018513#32,
  0x454000ef#32, 0x00051863#32, 0x00140413#32, 0xfd5444e3#32, 0xd51ff06f#32, 0x000012b7#32,
  0x35028293#32, 0x00118313#32, 0x00331313#32, 0x006282b3#32, 0x0082b023#32, 0x00719293#32,
  0x00003337#32, 0xc0030313#32, 0x006282b3#32, 0x0482ba83#32, 0x00018493#32, 0x1a9000ef#32,
  0x00070b93#32, 0x00078c13#32, 0x00080c93#32, 0x00090213#32, 0x00118193#32, 0x00400293#32,
  0xee51cee3#32, 0x4b5000ef#32, 0x00100293#32, 0x00000513#32, 0x00000073#32
]

private theorem signTopCode_len : signTopCode.length = 245 := rfl

set_option maxRecDepth 8000 in
private theorem signTopCode_take_eq :
    (signImage.code.drop (((0x1000#64 : Word).toNat - 0x1000) / 4)).take signTopCode.length =
      signTopCode := by
  change (signCode.drop 0).take 245 = signTopCode
  rfl

private theorem codeAt_signTop : CodeAt signImage 0x1000#64 signTopCode :=
  CodeAt.of_take (by decide) (by decide) (by rw [signTopCode_len]; decide) signTopCode_take_eq

private theorem top_fetch_eq (idx : Nat) (w : BitVec 32) (hw : signTopCode[idx]? = some w)
    (s : MachineState) (hpc : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx)) :
    fetch signImage s = decodeInstruction w :=
  CodeAt.fetch_at codeAt_signTop idx w hw s hpc

private theorem mkQuery_congr {b : Nat} {hb : 1 ≤ b} {w₁ w₂ : Nat → Word}
    (h : ∀ j < 8 * b, w₁ j = w₂ j) : mkQuery b hb w₁ = mkQuery b hb w₂ := by
  unfold mkQuery packWords
  congr 3
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

private theorem nodeLo0_ansNode (ans : BitVec 256) :
    nodeLo0 (ansNode ans) = ans.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [nodeLo0, ansNode, hi, show i < 129 by omega]

private theorem nodeLo1_ansNode (ans : BitVec 256) :
    nodeLo1 (ansNode ans) = ans.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [nodeLo1, ansNode, hi, show 64 + i < 129 by omega]

private theorem nodeHiBit_eq_and1 (ans : BitVec 256) :
    (ans.extractLsb' 128 64 &&& 1#64) = BitVec.ofNat 64 (nodeHiBit (ansNode ans)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_extractLsb', BitVec.getLsbD_one,
    nodeHiBit, nodeHi, ansNode]
  by_cases hi0 : i = 0
  · subst hi0
    cases h128 : ans.getLsbD 128 <;> simp [h128]
  · cases h128 : ans.getLsbD 128 <;> simp [hi0, hi]

private theorem pack_wireHMsg_w0 (ctr : Nat) (hctr : ctr < 2 ^ 32) :
    (BitVec.ofNat 64 ctr <<< 32 ||| 3#64) =
      BitVec.ofNat 64 (TAG_H_MSG + (ctr % 2 ^ 32) * 2 ^ 32) := by
  rw [Nat.mod_eq_of_lt hctr, BitVec.or_comm, show (3#64 : Word) = BitVec.ofNat 64 TAG_H_MSG from rfl]
  exact bv_or_shift_eq_add (by decide) (by decide) (by omega)

private theorem pack_wireBgsMerkle_w0 (h idx : Nat) (left right : Node)
    (hh : h < 6) (hidx : idx < 32) :
    (((1536#64 ||| (BitVec.ofNat 64 idx <<< 16)) ||| (BitVec.ofNat 64 h <<< 28)) |||
        (BitVec.ofNat 64 (nodeHiBit left) <<< 40)) |||
      (BitVec.ofNat 64 (nodeHiBit right) <<< 41) =
    packHdr0 TAG_CIRCUIT KIND_BGS_MERKLE 0 idx h 0 (hiMaskOf [left, right]) := by
  have hnl : nodeHiBit left < 2 := by unfold nodeHiBit; split <;> decide
  have hnr : nodeHiBit right < 2 := by unfold nodeHiBit; split <;> decide
  have hhm : hiMaskOf [left, right] = nodeHiBit left + nodeHiBit right * 2 := by
    simp [hiMaskOf]
  have h1 : (1536#64 : Word) ||| (BitVec.ofNat 64 idx <<< 16) =
      BitVec.ofNat 64 (1536 + idx * 2 ^ 16) := by
    rw [show (1536#64 : Word) = BitVec.ofNat 64 1536 by rfl]
    exact bv_or_shift_eq_add (by decide) (by decide) (by omega)
  have h2 : BitVec.ofNat 64 (1536 + idx * 2 ^ 16) ||| (BitVec.ofNat 64 h <<< 28) =
      BitVec.ofNat 64 ((1536 + idx * 2 ^ 16) + h * 2 ^ 28) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  have h3 : BitVec.ofNat 64 ((1536 + idx * 2 ^ 16) + h * 2 ^ 28) |||
        (BitVec.ofNat 64 (nodeHiBit left) <<< 40) =
      BitVec.ofNat 64 (((1536 + idx * 2 ^ 16) + h * 2 ^ 28) + nodeHiBit left * 2 ^ 40) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  have h4 : BitVec.ofNat 64 (((1536 + idx * 2 ^ 16) + h * 2 ^ 28) + nodeHiBit left * 2 ^ 40) |||
        (BitVec.ofNat 64 (nodeHiBit right) <<< 41) =
      BitVec.ofNat 64 ((((1536 + idx * 2 ^ 16) + h * 2 ^ 28) + nodeHiBit left * 2 ^ 40) +
        nodeHiBit right * 2 ^ 41) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  rw [h1, h2, h3, h4, packHdr0, hhm]
  apply congrArg (BitVec.ofNat 64)
  rw [Nat.mod_eq_of_lt (by omega : idx < 4096), Nat.mod_eq_of_lt (by omega : h < 32),
      Nat.mod_eq_of_lt (by omega : nodeHiBit left + nodeHiBit right * 2 < 2 ^ 24)]
  simp [TAG_CIRCUIT, KIND_BGS_MERKLE]; ring

/-- Base header word 0 for `wireHWots` (`s1` inside `sign_ht_loop`, before ORing `ctr <<< 24`). -/
def packHWotsBase (layer leaf : Nat) (curRoot : Node) : Word :=
  BitVec.ofNat 64 (TAG_H_WOTS + layer * 2 ^ 8 + leaf * 2 ^ 12 + nodeHiBit curRoot * 2 ^ 48)

private theorem packHWotsBase_eq_or (layer leaf : Nat) (curRoot : Node)
    (hl : layer < 4) (hlf : leaf < 1024) :
    (((4#64 ||| (BitVec.ofNat 64 layer <<< 8)) ||| (BitVec.ofNat 64 leaf <<< 12)) |||
      (BitVec.ofNat 64 (nodeHiBit curRoot) <<< 48)) = packHWotsBase layer leaf curRoot := by
  have hnc : nodeHiBit curRoot < 2 := by unfold nodeHiBit; split <;> decide
  have h1 : (4#64 : Word) ||| (BitVec.ofNat 64 layer <<< 8) = BitVec.ofNat 64 (4 + layer * 2 ^ 8) := by
    rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl]
    exact bv_or_shift_eq_add (by decide) (by decide) (by omega)
  have h2 : BitVec.ofNat 64 (4 + layer * 2 ^ 8) ||| (BitVec.ofNat 64 leaf <<< 12) =
      BitVec.ofNat 64 ((4 + layer * 2 ^ 8) + leaf * 2 ^ 12) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  have h3 : BitVec.ofNat 64 ((4 + layer * 2 ^ 8) + leaf * 2 ^ 12) |||
        (BitVec.ofNat 64 (nodeHiBit curRoot) <<< 48) =
      BitVec.ofNat 64 (((4 + layer * 2 ^ 8) + leaf * 2 ^ 12) + nodeHiBit curRoot * 2 ^ 48) :=
    bv_or_shift_eq_add (by omega) (by decide) (by omega)
  rw [h1, h2, h3, packHWotsBase, TAG_H_WOTS]

private theorem pack_wireHWots_w0 (layer leaf ctr : Nat) (curRoot : Node)
    (hl : layer < 4) (hlf : leaf < 1024) (hctr : ctr < 2 ^ 24) :
    (packHWotsBase layer leaf curRoot ||| (BitVec.ofNat 64 ctr <<< 24)) =
      BitVec.ofNat 64 (TAG_H_WOTS + (layer % 16) * 2 ^ 8 + (leaf % 4096) * 2 ^ 12 +
        (ctr % 2 ^ 24) * 2 ^ 24 + nodeHiBit curRoot * 2 ^ 48) := by
  rw [Nat.mod_eq_of_lt (by omega : layer < 16), Nat.mod_eq_of_lt (by omega : leaf < 4096),
      Nat.mod_eq_of_lt hctr]
  unfold packHWotsBase
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
    hi, decide_true, Bool.true_and]
  have hlo : TAG_H_WOTS + layer * 2 ^ 8 + leaf * 2 ^ 12 < 2 ^ 24 := by unfold TAG_H_WOTS; omega
  have hsplit : ∀ (m : Nat), m < 2 ^ 24 →
      (TAG_H_WOTS + layer * 2 ^ 8 + leaf * 2 ^ 12 + m * 2 ^ 24 + nodeHiBit curRoot * 2 ^ 48).testBit i =
        if i < 24 then (TAG_H_WOTS + layer * 2 ^ 8 + leaf * 2 ^ 12).testBit i
        else if i < 48 then m.testBit (i - 24)
        else (nodeHiBit curRoot).testBit (i - 48) := by
    intro m hm
    have htb : ∀ {a b k j : Nat}, a < 2 ^ k →
        (a + b * 2 ^ k).testBit j = if j < k then a.testBit j else b.testBit (j - k) := by
      intro a b k j ha
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      by_cases hjk : j < k
      · rw [if_pos hjk]
        have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hjk)]
        rw [show a + b * 2 ^ k = a + (b * 2 ^ (k - j)) * 2 ^ j by rw [hpow]; ring,
            Nat.add_mul_div_right _ _ (by positivity)]
        have h2 : 2 ^ (k - j) = 2 * 2 ^ (k - j - 1) := by
          rw [← pow_succ', show k - j - 1 + 1 = k - j by omega]
        rw [h2, ← Nat.mul_assoc, Nat.mul_comm b 2, Nat.mul_assoc]; simp
      · rw [if_neg hjk]
        have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt ha, Nat.zero_add]
    have hsum48 : TAG_H_WOTS + layer * 2 ^ 8 + leaf * 2 ^ 12 + m * 2 ^ 24 < 2 ^ 48 := by omega
    rw [htb hsum48]
    by_cases h48 : i < 48
    · rw [if_pos h48, htb hlo]
      by_cases h24 : i < 24
      · simp [h24]
      · simp [h24, h48]
    · simp [h48, show ¬ (i < 24) by omega]
  have hL := hsplit 0 (by decide)
  have hR := hsplit ctr hctr
  simp only [Nat.zero_mul, Nat.add_zero, Nat.zero_testBit] at hL
  rw [hL, hR]
  by_cases h24 : i < 24
  · simp [h24, show ¬ (24 ≤ i) by omega]
  · by_cases h48 : i < 48
    · simp [h24, h48, show 24 ≤ i by omega, show i - 24 < 64 by omega]
    · have h0 : ctr.testBit (i - 24) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hctr (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h24, h48, show 24 ≤ i by omega, show i - 24 < 64 by omega, h0]

private theorem bgsWord1_eq_or (pos owner : Nat) (hpos : pos < 2 ^ 37) (hown : owner < 64) :
    (BitVec.ofNat 64 pos ||| (BitVec.ofNat 64 owner <<< 48)) =
      BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
  rw [bv_or_shift_eq_add (by omega) (by decide) (by omega)]
  unfold bgsWord1
  rw [Nat.mod_eq_of_lt (by omega : pos < 2 ^ 40), Nat.mod_eq_of_lt (by omega : owner < 2 ^ 16)]
  simp

private theorem hmsg_pos_extract (ans : BitVec 256) :
    (ans.extractLsb' 0 64 >>> 27) = BitVec.ofNat 64 (extractPos ans).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat,
    extractPos, hi, decide_true, Bool.true_and, Nat.zero_add]
  by_cases h37 : i < 37
  · have hlt : 27 + i < 64 := by omega
    have htb : (ans.extractLsb' 27 37).toNat.testBit i = (ans.extractLsb' 27 37).getLsbD i := rfl
    rw [htb, BitVec.getLsbD_extractLsb']; simp [h37, hlt]
  · have hlt : (ans.extractLsb' 27 37).toNat < 2 ^ i :=
      lt_of_lt_of_le (ans.extractLsb' 27 37).isLt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    rw [Nat.testBit_lt_two_pow hlt]; simp [show ¬ (27 + i < 64) by omega]

private theorem hmsg_leaf_extract (ans : BitVec 256) (s : Fin BGS_R) :
    ((ans.extractLsb' 64 64 >>> (6 * s.val)) &&& 63#64) =
      BitVec.ofNat 64 (extractLeaf ans s).val := by
  have hs := s.isLt
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ofNat, extractLeaf, hi, decide_true, Bool.true_and]
  by_cases h6 : i < 6
  · have h63 : Nat.testBit 63 i = true := by interval_cases i <;> decide
    have hlt64 : 6 * s.val + i < 64 := by unfold BGS_R at hs; omega
    have htb : (ans.extractLsb' (64 + 6 * s.val) 6).toNat.testBit i =
        (ans.extractLsb' (64 + 6 * s.val) 6).getLsbD i := rfl
    rw [h63, htb, BitVec.getLsbD_extractLsb']
    simp [hlt64, h6, show 64 + (6 * s.val + i) = 64 + 6 * s.val + i by omega]
  · have h63 : Nat.testBit 63 i = false := by
      have hdiv : 63 / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 63 < 2 ^ 6)
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)))
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    have hlt : (ans.extractLsb' (64 + 6 * s.val) 6).toNat < 2 ^ i :=
      lt_of_lt_of_le (ans.extractLsb' (64 + 6 * s.val) 6).isLt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    rw [h63, Nat.testBit_lt_two_pow hlt]; simp

private theorem hmsg_uIdx_extract (ans : BitVec 256) :
    ((ans.extractLsb' 64 64 >>> 48) &&& 63#64) =
      BitVec.ofNat 64 (extractUIdx ans).val := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_ofNat, extractUIdx, hi, decide_true, Bool.true_and]
  by_cases h6 : i < 6
  · have h63 : Nat.testBit 63 i = true := by interval_cases i <;> decide
    have htb : (ans.extractLsb' 112 6).toNat.testBit i = (ans.extractLsb' 112 6).getLsbD i := rfl
    rw [h63, htb, BitVec.getLsbD_extractLsb']
    simp [show 48 + i < 64 by omega, h6, show 64 + (48 + i) = 112 + i by omega]
  · have h63 : Nat.testBit 63 i = false := by
      have hdiv : 63 / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 63 < 2 ^ 6)
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)))
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
    have hlt : (ans.extractLsb' 112 6).toNat < 2 ^ i :=
      lt_of_lt_of_le (ans.extractLsb' 112 6).isLt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    rw [h63, Nat.testBit_lt_two_pow hlt]; simp

private theorem bv_ofNat_and_mask (x k : Nat) (hx : x < 2 ^ 64) (hk : k ≤ 10) :
    (BitVec.ofNat 64 x &&& ((1#64 <<< k) + 0xffffffffffffffff#64)) =
      BitVec.ofNat 64 (x % 2 ^ k) := by
  have h1 : (1#64 : Word) <<< k = BitVec.ofNat 64 (2 ^ k) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_shl, Nat.one_mul]
  have hpow_ge : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hpow_lt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h2 : BitVec.ofNat 64 (2 ^ k) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (2 ^ k - 1) := by
    have h := bv_ofNat_add_neg1 (n := 2 ^ k - 1) (by omega)
    rwa [Nat.sub_add_cancel hpow_ge] at h
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt (by omega),
      bv_ofNat_toNat_of_lt (lt_trans (Nat.mod_lt _ (by positivity)) hpow_lt)]
  exact Nat.and_two_pow_sub_one_eq_mod x k

/-! ### `initialState` Memory Facts for `submission.run .sign` -/

/-- Initial stack pointer (`MEMORY_BYTES = 0x1000000`). -/
def SP_INIT : Word := BitVec.ofNat 64 MEMORY_BYTES

private theorem initialState_sign_eq (sk : SecretKey) (msg : Message) :
    initialState submission .sign (sk, msg) =
      ((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 LAYOUT_SK) (bytes sk)).writeBytesAsWords
        (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).setReg .x2 SP_INIT := by
  unfold initialState submission inputBuffers
  change (((Riscv.initialMachine.writeBytesAsWords (BitVec.ofNat 64 (Riscv.dataBase signImage)) signImage.data).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_SK) (bytes sk)).writeBytesAsWords
    (BitVec.ofNat 64 LAYOUT_MSG) (bytes msg)).setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase signImage)) = _
  have hdb : Riscv.dataBase signImage = MEMORY_BYTES := by decide
  have hdata : signImage.data = [] := rfl
  have hnil : ∀ (s : MachineState) (a : Word), s.writeBytesAsWords a [] = s := fun s a => by
    unfold MachineState.writeBytesAsWords; rfl
  rw [hdb, hdata, hnil]; rfl

private theorem initialState_sign_pc (sk : SecretKey) (msg : Message) :
    (initialState submission .sign (sk, msg)).pc = 0x1000#64 := by
  rw [initialState_sign_eq]
  have hpc : ∀ (s : MachineState) (base : Word) (bs : List (BitVec 8)), (s.writeBytesAsWords base bs).pc = s.pc := by
    intro s base bs
    induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
    | h bs ih =>
      cases bs with
      | nil => unfold MachineState.writeBytesAsWords; rfl
      | cons b bs' =>
        rw [MachineState.writeBytesAsWords]
        exact ih _ (by change (List.drop 7 bs').length < (b :: bs').length; simp) _ _
  change ((Riscv.initialMachine.writeBytesAsWords _ _).writeBytesAsWords _ _).pc = _
  rw [hpc, hpc]; rfl

private theorem initialState_sign_sp (sk : SecretKey) (msg : Message) :
    (initialState submission .sign (sk, msg)).getReg .x2 = SP_INIT := by
  rw [initialState_sign_eq, MachineState.getReg_setReg_eq (by decide)]

private theorem initialState_sign_sk (sk : SecretKey) (msg : Message) (k : Nat) (hk : k < 4) :
    (initialState submission .sign (sk, msg)).getMem (BitVec.ofNat 64 (8 * k)) =
      sk.extractLsb' (64 * k) 64 := by
  rw [initialState_sign_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · have h0 : BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 LAYOUT_SK + BitVec.ofNat 64 (8 * k) := by
      simp [LAYOUT_SK]
    rw [h0]
    refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_SK) sk (by decide) (by decide) ?_ k (by omega)
    intro i hi
    exact getByte_writeBytesAsWords_bytes _ _ sk (by decide) (by decide) i hi
  · intro j hj
    simp only [bytes, List.length_map, List.length_range] at hj
    rw [bv_ofNat_add]
    intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_of_lt (by omega),
        bv_ofNat_toNat_of_lt (by simp [LAYOUT_MSG]; omega)] at h1
    simp [LAYOUT_MSG] at h1; omega

private theorem initialState_sign_skPrf (sk : SecretKey) (msg : Message) :
    (initialState submission .sign (sk, msg)).getMem 0#64 = (skPrfOf sk).extractLsb' 0 64 ∧
    (initialState submission .sign (sk, msg)).getMem 8#64 = (skPrfOf sk).extractLsb' 64 64 := by
  constructor
  · have h := initialState_sign_sk sk msg 0 (by decide)
    rw [show BitVec.ofNat 64 (8 * 0) = 0#64 by rfl] at h; rw [h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show i < 128 by omega]
  · have h := initialState_sign_sk sk msg 1 (by decide)
    rw [show BitVec.ofNat 64 (8 * 1) = 8#64 by rfl] at h; rw [h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skPrfOf, hi, show 64 + i < 128 by omega]

private theorem initialState_sign_skSeed (sk : SecretKey) (msg : Message) :
    (initialState submission .sign (sk, msg)).getMem 16#64 = (skSeedOf sk).extractLsb' 0 64 ∧
    (initialState submission .sign (sk, msg)).getMem 24#64 = (skSeedOf sk).extractLsb' 64 64 := by
  constructor
  · have h := initialState_sign_sk sk msg 2 (by decide)
    rw [show BitVec.ofNat 64 (8 * 2) = 16#64 by rfl] at h; rw [h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [skSeedOf, hi, show i < 128 by omega]
  · have h := initialState_sign_sk sk msg 3 (by decide)
    rw [show BitVec.ofNat 64 (8 * 3) = 24#64 by rfl] at h; rw [h]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [skSeedOf, hi, show 64 + i < 128 by omega, show 192 + i = 128 + (64 + i) by omega]

private theorem initialState_sign_msg (sk : SecretKey) (msg : Message) :
    ∀ j < 4, (initialState submission .sign (sk, msg)).getMem (BitVec.ofNat 64 (LAYOUT_MSG + 8 * j)) =
      msg.extractLsb' (64 * j) 64 := by
  intro j hj
  rw [initialState_sign_eq, MachineState.getMem_setReg]
  have haddr : BitVec.ofNat 64 (LAYOUT_MSG + 8 * j) = BitVec.ofNat 64 LAYOUT_MSG + BitVec.ofNat 64 (8 * j) :=
    (bv_ofNat_add LAYOUT_MSG (8 * j)).symm
  rw [haddr]
  refine getMem_of_getByte _ (BitVec.ofNat 64 LAYOUT_MSG) msg (by decide) (by decide) ?_ j (by omega)
  intro i hi
  exact getByte_writeBytesAsWords_bytes _ _ msg (by decide) (by decide) i hi

private theorem initialState_sign_zero (sk : SecretKey) (msg : Message) :
    ∀ a : Word, 80 ≤ a.toNat → (initialState submission .sign (sk, msg)).getMem a = 0#64 := by
  intro a ha
  rw [initialState_sign_eq, MachineState.getMem_setReg]
  rw [getMem_writeBytesAsWords_ne]
  · rw [getMem_writeBytesAsWords_ne]
    · rfl
    · intro k hk heq
      simp only [bytes, List.length_map, List.length_range] at hk
      rw [bv_ofNat_add] at heq
      have h1 := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SK]; omega)] at h1
      simp [LAYOUT_SK] at h1; omega
  · intro k hk heq
    simp only [bytes, List.length_map, List.length_range] at hk
    rw [bv_ofNat_add] at heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_MSG]; omega)] at h1
    simp [LAYOUT_MSG] at h1; omega

/-! ============================================================================
    SECTION 2: All Top-Level `signImage` Symbolic Blocks (`shrincs_block`)
    ============================================================================ -/

private def sgBlkPrfPre          : List (BitVec 32) := (signTopCode.drop 2).take 21
private def sgBlkPrfPost         : List (BitVec 32) := (signTopCode.drop 24).take 11
private def sgBlkHMsgPre         : List (BitVec 32) := (signTopCode.drop 35).take 8
private def sgBlkHMsgChk         : List (BitVec 32) := (signTopCode.drop 45).take 1
private def sgBlkHMsgNext        : List (BitVec 32) := (signTopCode.drop 46).take 2
private def sgBlkFail            : List (BitVec 32) := (signTopCode.drop 48).take 2
private def sgBlkHMsgOk0         : List (BitVec 32) := (signTopCode.drop 51).take 3
private def sgBlkHMsgOk1         : List (BitVec 32) := (signTopCode.drop 55).take 9
private def sgBlkBgsLayerAddr    : List (BitVec 32) := (signTopCode.drop 64).take 4
private def sgBlkBgsLayerBr      : List (BitVec 32) := (signTopCode.drop 70).take 1
private def sgBlkBgsLayerInner   : List (BitVec 32) := (signTopCode.drop 71).take 7
private def sgBlkBgsLayerTop     : List (BitVec 32) := (signTopCode.drop 78).take 3
private def sgBlkBgsLayerLf      : List (BitVec 32) := (signTopCode.drop 81).take 5
private def sgBlkBgsTauPre       : List (BitVec 32) := (signTopCode.drop 86).take 4
private def sgBlkBgsTauMv        : List (BitVec 32) := (signTopCode.drop 90).take 1
private def sgBlkBgsTauPost      : List (BitVec 32) := (signTopCode.drop 92).take 7
private def sgBlkBgsLayerSwap0   : List (BitVec 32) := (signTopCode.drop 99).take 4
private def sgBlkBgsLayerSwapNxt : List (BitVec 32) := (signTopCode.drop 103).take 2
private def sgBlkBgsLayerSwapCur : List (BitVec 32) := (signTopCode.drop 105).take 1
private def sgBlkBgsLayerNext    : List (BitVec 32) := (signTopCode.drop 106).take 3
private def sgBlkUInit           : List (BitVec 32) := (signTopCode.drop 109).take 3
private def sgBlkULvlPre         : List (BitVec 32) := (signTopCode.drop 112).take 7
private def sgBlkULvlMid         : List (BitVec 32) := (signTopCode.drop 120).take 2
private def sgBlkUPairPre        : List (BitVec 32) := (signTopCode.drop 122).take 31
private def sgBlkUPairPost       : List (BitVec 32) := (signTopCode.drop 154).take 13
private def sgBlkULvlNext        : List (BitVec 32) := (signTopCode.drop 167).take 4
private def sgBlkHtInit          : List (BitVec 32) := (signTopCode.drop 171).take 4
private def sgBlkHtPre           : List (BitVec 32) := (signTopCode.drop 175).take 30
private def sgBlkHWotsPre        : List (BitVec 32) := (signTopCode.drop 205).take 9
private def sgBlkHWotsArg        : List (BitVec 32) := (signTopCode.drop 215).take 1
private def sgBlkHWotsChk        : List (BitVec 32) := (signTopCode.drop 217).take 1
private def sgBlkHWotsNext       : List (BitVec 32) := (signTopCode.drop 218).take 2
private def sgBlkHWotsFail       : List (BitVec 32) := (signTopCode.drop 220).take 1
private def sgBlkHWotsOk0        : List (BitVec 32) := (signTopCode.drop 221).take 6
private def sgBlkHWotsOk1        : List (BitVec 32) := (signTopCode.drop 227).take 6
private def sgBlkHtNext          : List (BitVec 32) := (signTopCode.drop 234).take 7
private def sgBlkOk              : List (BitVec 32) := (signTopCode.drop 242).take 2

set_option maxRecDepth 16000 in
shrincs_block sgSymPrfPre          := symRun {} sgBlkPrfPre 0x1000#64 32
set_option maxRecDepth 8000 in
shrincs_block sgSymPrfPost         := symRun {} sgBlkPrfPost 0x1000#64 16
shrincs_block sgSymHMsgPre         := symRun {} sgBlkHMsgPre 0x1000#64 12
shrincs_block sgSymHMsgChk         := symRun {} sgBlkHMsgChk 0x1000#64 4
shrincs_block sgSymHMsgNext        := symRun {} sgBlkHMsgNext 0x1000#64 4
shrincs_block sgSymFail            := symRun {} sgBlkFail 0x1000#64 4
shrincs_block sgSymHMsgOk0         := symRun {} sgBlkHMsgOk0 0x1000#64 6
set_option maxRecDepth 8000 in
shrincs_block sgSymHMsgOk1         := symRun {} sgBlkHMsgOk1 0x1000#64 16
shrincs_block sgSymBgsLayerAddr    := symRun {} sgBlkBgsLayerAddr 0x1000#64 8
shrincs_block sgSymBgsLayerBr      := symRun {} sgBlkBgsLayerBr 0x1000#64 4
shrincs_block sgSymBgsLayerInner   := symRun {} sgBlkBgsLayerInner 0x1000#64 12
shrincs_block sgSymBgsLayerTop     := symRun {} sgBlkBgsLayerTop 0x1000#64 6
shrincs_block sgSymBgsLayerLf      := symRun {} sgBlkBgsLayerLf 0x1000#64 8
shrincs_block sgSymBgsTauPre       := symRun {} sgBlkBgsTauPre 0x1000#64 8
shrincs_block sgSymBgsTauMv        := symRun {} sgBlkBgsTauMv 0x1000#64 4
shrincs_block sgSymBgsTauPost      := symRun {} sgBlkBgsTauPost 0x1000#64 12
shrincs_block sgSymBgsLayerSwap0   := symRun {} sgBlkBgsLayerSwap0 0x1000#64 8
shrincs_block sgSymBgsLayerSwapNxt := symRun {} sgBlkBgsLayerSwapNxt 0x1000#64 4
shrincs_block sgSymBgsLayerSwapCur := symRun {} sgBlkBgsLayerSwapCur 0x1000#64 4
shrincs_block sgSymBgsLayerNext    := symRun {} sgBlkBgsLayerNext 0x1000#64 6
shrincs_block sgSymUInit           := symRun {} sgBlkUInit 0x1000#64 6
shrincs_block sgSymULvlPre         := symRun {} sgBlkULvlPre 0x1000#64 12
shrincs_block sgSymULvlMid         := symRun {} sgBlkULvlMid 0x1000#64 4
set_option maxRecDepth 24000 in
shrincs_block sgSymUPairPre        := symRun {} sgBlkUPairPre 0x1000#64 40
set_option maxRecDepth 16000 in
shrincs_block sgSymUPairPost       := symRun {} sgBlkUPairPost 0x1000#64 20
shrincs_block sgSymULvlNext        := symRun {} sgBlkULvlNext 0x1000#64 8
shrincs_block sgSymHtInit          := symRun {} sgBlkHtInit 0x1000#64 8
set_option maxRecDepth 24000 in
shrincs_block sgSymHtPre           := symRun {} sgBlkHtPre 0x1000#64 40
shrincs_block sgSymHWotsPre        := symRun {} sgBlkHWotsPre 0x1000#64 14
shrincs_block sgSymHWotsArg        := symRun {} sgBlkHWotsArg 0x1000#64 4
shrincs_block sgSymHWotsChk        := symRun {} sgBlkHWotsChk 0x1000#64 4
shrincs_block sgSymHWotsNext       := symRun {} sgBlkHWotsNext 0x1000#64 4
shrincs_block sgSymHWotsFail       := symRun {} sgBlkHWotsFail 0x1000#64 4
shrincs_block sgSymHWotsOk0        := symRun {} sgBlkHWotsOk0 0x1000#64 8
shrincs_block sgSymHWotsOk1        := symRun {} sgBlkHWotsOk1 0x1000#64 8
shrincs_block sgSymHtNext          := symRun {} sgBlkHtNext 0x1000#64 12
shrincs_block sgSymOk              := symRun {} sgBlkOk 0x1000#64 4

private theorem sgIndepPrfPre          : allPcIndep sgBlkPrfPre = true := rfl
private theorem sgIndepPrfPost         : allPcIndep sgBlkPrfPost = true := rfl
private theorem sgIndepHMsgPre         : allPcIndep sgBlkHMsgPre = true := rfl
private theorem sgIndepHMsgChk         : allPcIndep sgBlkHMsgChk = true := rfl
private theorem sgIndepHMsgNext        : allPcIndep sgBlkHMsgNext = true := rfl
private theorem sgIndepFail            : allPcIndep sgBlkFail = true := rfl
private theorem sgIndepHMsgOk0         : allPcIndep sgBlkHMsgOk0 = true := rfl
private theorem sgIndepHMsgOk1         : allPcIndep sgBlkHMsgOk1 = true := rfl
private theorem sgIndepBgsLayerAddr    : allPcIndep sgBlkBgsLayerAddr = true := rfl
private theorem sgIndepBgsLayerBr      : allPcIndep sgBlkBgsLayerBr = true := rfl
private theorem sgIndepBgsLayerInner   : allPcIndep sgBlkBgsLayerInner = true := rfl
private theorem sgIndepBgsLayerTop     : allPcIndep sgBlkBgsLayerTop = true := rfl
private theorem sgIndepBgsLayerLf      : allPcIndep sgBlkBgsLayerLf = true := rfl
private theorem sgIndepBgsTauPre       : allPcIndep sgBlkBgsTauPre = true := rfl
private theorem sgIndepBgsTauMv        : allPcIndep sgBlkBgsTauMv = true := rfl
private theorem sgIndepBgsTauPost      : allPcIndep sgBlkBgsTauPost = true := rfl
private theorem sgIndepBgsLayerSwap0   : allPcIndep sgBlkBgsLayerSwap0 = true := rfl
private theorem sgIndepBgsLayerSwapNxt : allPcIndep sgBlkBgsLayerSwapNxt = true := rfl
private theorem sgIndepBgsLayerSwapCur : allPcIndep sgBlkBgsLayerSwapCur = true := rfl
private theorem sgIndepBgsLayerNext    : allPcIndep sgBlkBgsLayerNext = true := rfl
private theorem sgIndepUInit           : allPcIndep sgBlkUInit = true := rfl
private theorem sgIndepULvlPre         : allPcIndep sgBlkULvlPre = true := rfl
private theorem sgIndepULvlMid         : allPcIndep sgBlkULvlMid = true := rfl
private theorem sgIndepUPairPre        : allPcIndep sgBlkUPairPre = true := rfl
private theorem sgIndepUPairPost       : allPcIndep sgBlkUPairPost = true := rfl
private theorem sgIndepULvlNext        : allPcIndep sgBlkULvlNext = true := rfl
private theorem sgIndepHtInit          : allPcIndep sgBlkHtInit = true := rfl
private theorem sgIndepHtPre           : allPcIndep sgBlkHtPre = true := rfl
private theorem sgIndepHWotsPre        : allPcIndep sgBlkHWotsPre = true := rfl
private theorem sgIndepHWotsArg        : allPcIndep sgBlkHWotsArg = true := rfl
private theorem sgIndepHWotsChk        : allPcIndep sgBlkHWotsChk = true := rfl
private theorem sgIndepHWotsNext       : allPcIndep sgBlkHWotsNext = true := rfl
private theorem sgIndepHWotsFail       : allPcIndep sgBlkHWotsFail = true := rfl
private theorem sgIndepHWotsOk0        : allPcIndep sgBlkHWotsOk0 = true := rfl
private theorem sgIndepHWotsOk1        : allPcIndep sgBlkHWotsOk1 = true := rfl
private theorem sgIndepHtNext          : allPcIndep sgBlkHtNext = true := rfl
private theorem sgIndepOk              : allPcIndep sgBlkOk = true := rfl

private theorem sgPresPrfPre          : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] sgSymPrfPre.res.st.regs = true := rfl
private theorem sgPresPrfPost         : regFilePreserved [.x7, .x8, .x9, .x18, .x28, .x29] sgSymPrfPost.res.st.regs = true := rfl
private theorem sgPresHMsgPre         : regFilePreserved [.x5, .x10, .x11, .x12] sgSymHMsgPre.res.st.regs = true := rfl
private theorem sgPresHMsgChk         : regFilePreserved [] sgSymHMsgChk.res.st.regs = true := rfl
private theorem sgPresHMsgNext        : regFilePreserved [.x8] sgSymHMsgNext.res.st.regs = true := rfl
private theorem sgPresFail            : regFilePreserved [.x5, .x10] sgSymFail.res.st.regs = true := rfl
private theorem sgPresHMsgOk0         : regFilePreserved [.x5] sgSymHMsgOk0.res.st.regs = true := rfl
private theorem sgPresHMsgOk1         : regFilePreserved [.x4, .x5, .x6, .x8, .x18, .x20, .x21, .x27] sgSymHMsgOk1.res.st.regs = true := rfl
private theorem sgPresBgsLayerAddr    : regFilePreserved [.x5, .x6] sgSymBgsLayerAddr.res.st.regs = true := rfl
private theorem sgPresBgsLayerBr      : regFilePreserved [] sgSymBgsLayerBr.res.st.regs = true := rfl
private theorem sgPresBgsLayerInner   : regFilePreserved [.x5, .x6, .x22, .x24] sgSymBgsLayerInner.res.st.regs = true := rfl
private theorem sgPresBgsLayerTop     : regFilePreserved [.x22, .x24] sgSymBgsLayerTop.res.st.regs = true := rfl
private theorem sgPresBgsLayerLf      : regFilePreserved [.x3, .x5, .x6, .x23] sgSymBgsLayerLf.res.st.regs = true := rfl
private theorem sgPresBgsTauPre       : regFilePreserved [.x9, .x19] sgSymBgsTauPre.res.st.regs = true := rfl
private theorem sgPresBgsTauMv        : regFilePreserved [.x19] sgSymBgsTauMv.res.st.regs = true := rfl
private theorem sgPresBgsTauPost      : regFilePreserved [.x3, .x5] sgSymBgsTauPost.res.st.regs = true := rfl
private theorem sgPresBgsLayerSwap0   : regFilePreserved [.x5, .x18] sgSymBgsLayerSwap0.res.st.regs = true := rfl
private theorem sgPresBgsLayerSwapNxt : regFilePreserved [.x21] sgSymBgsLayerSwapNxt.res.st.regs = true := rfl
private theorem sgPresBgsLayerSwapCur : regFilePreserved [.x21] sgSymBgsLayerSwapCur.res.st.regs = true := rfl
private theorem sgPresBgsLayerNext    : regFilePreserved [.x8, .x20] sgSymBgsLayerNext.res.st.regs = true := rfl
private theorem sgPresUInit           : regFilePreserved [.x8, .x9, .x19] sgSymUInit.res.st.regs = true := rfl
private theorem sgPresULvlPre         : regFilePreserved [.x5, .x10, .x14, .x15, .x16] sgSymULvlPre.res.st.regs = true := rfl
private theorem sgPresULvlMid         : regFilePreserved [.x3, .x9] sgSymULvlMid.res.st.regs = true := rfl
private theorem sgPresUPairPre        : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] sgSymUPairPre.res.st.regs = true := rfl
private theorem sgPresUPairPost       : regFilePreserved [.x3, .x5, .x6, .x14, .x15, .x16, .x17] sgSymUPairPost.res.st.regs = true := rfl
private theorem sgPresULvlNext        : regFilePreserved [.x5, .x8, .x19] sgSymULvlNext.res.st.regs = true := rfl
private theorem sgPresHtInit          : regFilePreserved [.x3, .x23, .x24, .x25] sgSymHtInit.res.st.regs = true := rfl
private theorem sgPresHtPre           : regFilePreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21, .x26, .x27] sgSymHtPre.res.st.regs = true := rfl
private theorem sgPresHWotsPre        : regFilePreserved [.x5, .x6, .x10, .x11, .x12] sgSymHWotsPre.res.st.regs = true := rfl
private theorem sgPresHWotsArg        : regFilePreserved [.x10] sgSymHWotsArg.res.st.regs = true := rfl
private theorem sgPresHWotsChk        : regFilePreserved [] sgSymHWotsChk.res.st.regs = true := rfl
private theorem sgPresHWotsNext       : regFilePreserved [.x8] sgSymHWotsNext.res.st.regs = true := rfl
private theorem sgPresHWotsFail       : regFilePreserved [] sgSymHWotsFail.res.st.regs = true := rfl
private theorem sgPresHWotsOk0        : regFilePreserved [.x5, .x6] sgSymHWotsOk0.res.st.regs = true := rfl
private theorem sgPresHWotsOk1        : regFilePreserved [.x5, .x6, .x9, .x21] sgSymHWotsOk1.res.st.regs = true := rfl
private theorem sgPresHtNext          : regFilePreserved [.x3, .x4, .x5, .x23, .x24, .x25] sgSymHtNext.res.st.regs = true := rfl
private theorem sgPresOk              : regFilePreserved [.x5, .x10] sgSymOk.res.st.regs = true := rfl

private theorem sgMemNilHMsgChk         : sgSymHMsgChk.res.st.mem = [] := rfl
private theorem sgMemNilHMsgNext        : sgSymHMsgNext.res.st.mem = [] := rfl
private theorem sgMemNilFail            : sgSymFail.res.st.mem = [] := rfl
private theorem sgMemNilHMsgOk1         : sgSymHMsgOk1.res.st.mem = [] := rfl
private theorem sgMemNilBgsLayerAddr    : sgSymBgsLayerAddr.res.st.mem = [] := rfl
private theorem sgMemNilBgsLayerBr      : sgSymBgsLayerBr.res.st.mem = [] := rfl
private theorem sgMemNilBgsLayerInner   : sgSymBgsLayerInner.res.st.mem = [] := rfl
private theorem sgMemNilBgsLayerTop     : sgSymBgsLayerTop.res.st.mem = [] := rfl
private theorem sgMemNilBgsLayerLf      : sgSymBgsLayerLf.res.st.mem = [] := rfl
private theorem sgMemNilBgsTauPre       : sgSymBgsTauPre.res.st.mem = [] := rfl
private theorem sgMemNilBgsTauMv        : sgSymBgsTauMv.res.st.mem = [] := rfl
private theorem sgMemNilBgsLayerSwap0   : sgSymBgsLayerSwap0.res.st.mem = [] := rfl
private theorem sgMemNilBgsLayerSwapNxt : sgSymBgsLayerSwapNxt.res.st.mem = [] := rfl
private theorem sgMemNilBgsLayerSwapCur : sgSymBgsLayerSwapCur.res.st.mem = [] := rfl
private theorem sgMemNilBgsLayerNext    : sgSymBgsLayerNext.res.st.mem = [] := rfl
private theorem sgMemNilUInit           : sgSymUInit.res.st.mem = [] := rfl
private theorem sgMemNilULvlPre         : sgSymULvlPre.res.st.mem = [] := rfl
private theorem sgMemNilULvlMid         : sgSymULvlMid.res.st.mem = [] := rfl
private theorem sgMemNilULvlNext        : sgSymULvlNext.res.st.mem = [] := rfl
private theorem sgMemNilHtInit          : sgSymHtInit.res.st.mem = [] := rfl
private theorem sgMemNilHWotsArg        : sgSymHWotsArg.res.st.mem = [] := rfl
private theorem sgMemNilHWotsChk        : sgSymHWotsChk.res.st.mem = [] := rfl
private theorem sgMemNilHWotsNext       : sgSymHWotsNext.res.st.mem = [] := rfl
private theorem sgMemNilHWotsFail       : sgSymHWotsFail.res.st.mem = [] := rfl
private theorem sgMemNilHWotsOk1        : sgSymHWotsOk1.res.st.mem = [] := rfl
private theorem sgMemNilHtNext          : sgSymHtNext.res.st.mem = [] := rfl
private theorem sgMemNilOk              : sgSymOk.res.st.mem = [] := rfl

private theorem decode_ecall           : decodeInstruction 0x00000073#32 = some (.base .ECALL) := rfl
private theorem decode_lhu_rank        : decodeInstruction 0x0002d503#32 = some (.base (.LHU .x10 .x5 0#12)) := rfl
private theorem decode_jal_init_tables : decodeInstruction 0x3d4000ef#32 = some (.base (.JAL .x1 0x3d4#21)) := rfl
private theorem decode_jal_build_dp    : decodeInstruction 0x544000ef#32 = some (.base (.JAL .x1 0x544#21)) := rfl
private theorem decode_jal_check_hmsg  : decodeInstruction 0x5b8000ef#32 = some (.base (.JAL .x1 0x5b8#21)) := rfl
private theorem decode_jal_ext_ranks   : decodeInstruction 0x624000ef#32 = some (.base (.JAL .x1 0x624#21)) := rfl
private theorem decode_jal_unrank      : decodeInstruction 0x4d8000ef#32 = some (.base (.JAL .x1 0x4d8#21)) := rfl
private theorem decode_jal_build_owner : decodeInstruction 0x01d000ef#32 = some (.base (.JAL .x1 0x81c#21)) := rfl
private theorem decode_jal_wsn_119     : decodeInstruction 0x6fc000ef#32 = some (.base (.JAL .x1 0x6fc#21)) := rfl
private theorem decode_jal_decode_wots : decodeInstruction 0x454000ef#32 = some (.base (.JAL .x1 0x454#21)) := rfl
private theorem decode_jal_build_tree  : decodeInstruction 0x1a9000ef#32 = some (.base (.JAL .x1 0x9a8#21)) := rfl
private theorem decode_jal_pack_ctrs   : decodeInstruction 0x4b5000ef#32 = some (.base (.JAL .x1 0xcb4#21)) := rfl

/-! ============================================================================
    SECTION 3: Memory & Prefix Invariants, `sign_fail` Helper
    ============================================================================ -/

/-- All words in `[0, 0x1000)` (`sk`, `pk`, `msg`, `LAYOUT_SIG[0..2995)`) agree between `s` and `t`. -/
def LowMemEq (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a

private theorem LowMemEq.refl (s : MachineState) : LowMemEq s s := fun _ _ => rfl

private theorem LowMemEq.trans {s t u : MachineState} (h1 : LowMemEq s t) (h2 : LowMemEq t u) :
    LowMemEq s u := fun a ha => (h2 a ha).trans (h1 a ha)

private theorem LowMemEq.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) (hhi : ∀ r ∈ ranges, 0x1000 ≤ r.1) : LowMemEq s t := by
  intro a ha
  exact h a fun r hr => Or.inl (lt_of_lt_of_le ha (hhi r hr))

/-- Signature prefix invariant: `skSeed` at `16..31`, `R` at `80..95`, first `n ≤ TOTAL_NODES` nodes
    written at `LAYOUT_SIG + OFF_NODES` + high bits at `LAYOUT_SIG + OFF_HI`, and all unwritten node
    high-bit slots `n ≤ idx < TOTAL_NODES` remain `false`. -/
structure SigPrefixInv (skSeed r : BitVec 128) (n : Nat) (nodes : List Node) (s : MachineState) : Prop where
  hn : n ≤ TOTAL_NODES
  hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64
  hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64
  hr0 : s.getMem (BitVec.ofNat 64 LAYOUT_SIG) = r.extractLsb' 0 64
  hr1 : s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = r.extractLsb' 64 64
  hhiZero : ∀ idx, n ≤ idx → idx < TOTAL_NODES → sigNarrow idx = false →
    (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) = false
  hlen : nodes.length = n
  hnodes : ∀ idx (h : idx < nodes.length), SigNodeAt s idx nodes[idx]

private theorem SigPrefixInv.of_lowMemEq {skSeed r : BitVec 128} {n : Nat} {nodes : List Node}
    {s t : MachineState} (h : SigPrefixInv skSeed r n nodes s) (hl : LowMemEq s t) :
    SigPrefixInv skSeed r n nodes t where
  hn := h.hn
  hsk0 := (hl 16#64 (by decide)).trans h.hsk0
  hsk1 := (hl 24#64 (by decide)).trans h.hsk1
  hr0 := (hl _ (by decide)).trans h.hr0
  hr1 := (hl _ (by decide)).trans h.hr1
  hhiZero := fun idx hlo hhi hw => by
    have hp := hiPos_le idx hhi
    unfold MachineState.getByte
    have hal : (alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).toNat < 0x1000 := by
      rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega)]
      simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega
    rw [hl _ hal]; exact h.hhiZero idx hlo hhi hw
  hlen := h.hlen
  hnodes := fun idx hidx => by
    have hlt : idx < TOTAL_NODES := by have := h.hn; rw [h.hlen] at hidx; omega
    have hp := hiPos_le idx hlt
    obtain ⟨h0, h1, hhi, hnn⟩ := h.hnodes idx hidx
    refine ⟨?_, ?_, fun hw => ?_, hnn⟩
    · rw [hl _ (by rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]
                   simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]
      exact h0
    · rw [hl _ (by rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]
                   simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega)]
      exact h1
    · unfold MachineState.getByte
      have hal : (alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).toNat < 0x1000 := by
        rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega)]
        simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega
      rw [hl _ hal]; exact hhi hw

private theorem getMem_eq_of_getByte_eq {s t : MachineState} {a : Word}
    (hal : a.toNat % 8 = 0) (ha : a.toNat + 8 < 2 ^ 64)
    (hb : ∀ j < 8, t.getByte (a + BitVec.ofNat 64 j) = s.getByte (a + BitVec.ofNat 64 j)) :
    t.getMem a = s.getMem a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hj : i / 8 < 8 := by omega
  have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq t a hal 0 (i / 8) hj (by omega)
  have h2 := getByte_aligned_eq s a hal 0 (i / 8) hj (by omega)
  have haddr : BitVec.ofNat 64 (a.toNat + (8 * 0 + i / 8)) = a + BitVec.ofNat 64 (i / 8) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have ha0 : a + BitVec.ofNat 64 (8 * 0) = a := by simp
  rw [haddr, ha0] at h1 h2
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h1.symm.trans ((hb (i / 8) hj).trans h2))
  rw [extractByte_getLsbD, extractByte_getLsbD] at hbit
  simpa [hr, show i / 8 * 8 + i % 8 = i by omega] using hbit

/-- Updating `SigPrefixInv` after one `writeSigNode_spec` call at index `n < TOTAL_NODES`. -/
private theorem SigPrefixInv.append_one {skSeed r : BitVec 128} {n : Nat} {nodes : List Node}
    {s t : MachineState} {nd : Node}
    (h : SigPrefixInv skSeed r n nodes s) (hn : n < TOTAL_NODES)
    (hnar : sigNarrow n = true → nodeHi nd = false)
    (hm0 : t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * n)) = nodeLo0 nd)
    (hm8 : t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * n + 8)) = nodeLo1 nd)
    (hbit : ∀ k < 8, (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos n / 8))).getLsbD k =
      if k = hiPos n % 8 then (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos n / 8))).getLsbD k || nodeHi nd
      else (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos n / 8))).getLsbD k)
    (hout : ∀ a : Word,
      (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * n ∨ LAYOUT_SIG + OFF_NODES + 16 * n + 16 ≤ a.toNat) →
      a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos n / 8) → t.getByte a = s.getByte a) :
    SigPrefixInv skSeed r (n + 1) (nodes ++ [nd]) t := by
  have hpn := hiPos_le n hn
  have hmem_other : ∀ addr : Nat, addr % 8 = 0 → addr + 8 ≤ LAYOUT_SIG + OFF_NODES + 16 * n →
      t.getMem (BitVec.ofNat 64 addr) = s.getMem (BitVec.ofNat 64 addr) := by
    intro addr hal hle
    have hlt64 : addr + 8 < 2 ^ 64 := by simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega
    apply getMem_eq_of_getByte_eq (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hal)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    intro j hj
    apply hout
    · left; rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
    · intro heq; have := congrArg BitVec.toNat heq
      rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega),
          bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega)] at this
      simp [LAYOUT_SIG, OFF_NODES, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega
  -- a hi byte other than node `n`'s is untouched
  have hbyte_other : ∀ m < TOTAL_NODES, hiPos m / 8 ≠ hiPos n / 8 →
      t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos m / 8)) =
        s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos m / 8)) := by
    intro m hm hdiv
    have hpm := hiPos_le m hm
    apply hout
    · right; rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega)]
      simp [LAYOUT_SIG, OFF_NODES, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega
    · intro heq; have := congrArg BitVec.toNat heq
      rw [bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega),
          bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega)] at this
      omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, by simp [h.hlen], ?_⟩
  · simpa using (hmem_other 16 (by decide) (by simp [LAYOUT_SIG, OFF_NODES]; omega)).trans h.hsk0
  · simpa using (hmem_other 24 (by decide) (by simp [LAYOUT_SIG, OFF_NODES]; omega)).trans h.hsk1
  · exact (hmem_other LAYOUT_SIG (by decide) (by simp [LAYOUT_SIG, OFF_NODES]; omega)).trans h.hr0
  · exact (hmem_other (LAYOUT_SIG + 8) (by decide) (by simp [LAYOUT_SIG, OFF_NODES])).trans h.hr1
  · intro idx hlo hhi hw
    by_cases hdiv : hiPos idx / 8 = hiPos n / 8
    · rw [hdiv, hbit (hiPos idx % 8) (Nat.mod_lt _ (by decide))]
      split_ifs with hm
      · cases hn' : sigNarrow n
        · have := hiPos_lt_of_wide (show n < idx by omega) hn'; omega
        · rw [hnar hn', Bool.or_false, ← hdiv]; exact h.hhiZero idx (by omega) hhi hw
      · rw [← hdiv]; exact h.hhiZero idx (by omega) hhi hw
    · rw [hbyte_other idx hhi hdiv]; exact h.hhiZero idx (by omega) hhi hw
  · intro idx hidx
    simp only [List.length_append, List.length_singleton, h.hlen] at hidx
    by_cases hlt : idx < n
    · have hget : (nodes ++ [nd])[idx]'(by simp [h.hlen]; omega) = nodes[idx]'(by rw [h.hlen]; exact hlt) :=
        List.getElem_append_left (by rw [h.hlen]; exact hlt)
      rw [hget]
      obtain ⟨h0, h1, hhi, hnn⟩ := h.hnodes idx (by rw [h.hlen]; exact hlt)
      refine ⟨(hmem_other _ (by simp [LAYOUT_SIG, OFF_NODES]; omega) (by omega)).trans h0,
              (hmem_other _ (by simp [LAYOUT_SIG, OFF_NODES]; omega) (by omega)).trans h1, fun hw => ?_, hnn⟩
      by_cases hdiv : hiPos idx / 8 = hiPos n / 8
      · rw [hdiv, hbit (hiPos idx % 8) (Nat.mod_lt _ (by decide))]
        have hlt' := hiPos_lt_of_wide hlt hw
        have hne : hiPos idx % 8 ≠ hiPos n % 8 := by omega
        rw [if_neg hne, ← hdiv]; exact hhi hw
      · rw [hbyte_other idx (by omega) hdiv]; exact hhi hw
    · have heq : idx = n := by omega
      subst heq
      have hget : (nodes ++ [nd])[idx]'(by simp [h.hlen]) = nd := by
        rw [List.getElem_append_right (by rw [h.hlen])]; simp [h.hlen]
      rw [hget]
      refine ⟨hm0, hm8, fun hw => ?_, hnar⟩
      rw [hbit (hiPos idx % 8) (Nat.mod_lt _ (by decide)), if_pos rfl, h.hhiZero idx le_rfl hn hw]
      simp

/-- Buffer `base` (`ADDR_RNEXT` or `ADDR_RCUR`, stride `32` bytes/slot) holds `roots : List Node`
    at slots `0 .. roots.length - 1`. -/
def RootBufAt (base : Word) (roots : List Node) (s : MachineState) : Prop :=
  roots.length ≤ 64 ∧
  ∀ i (hi : i < roots.length),
    s.getMem (base + BitVec.ofNat 64 (32 * i)) = nodeLo0 roots[i] ∧
    s.getMem (base + BitVec.ofNat 64 (32 * i + 8)) = nodeLo1 roots[i] ∧
    s.getMem (base + BitVec.ofNat 64 (32 * i + 16)) = BitVec.ofNat 64 (nodeHiBit roots[i])

/-- `HBUF + 8..56` holds `R` (`16` B) + `msg` (`32` B) + `0` (`8` B) for `sign_hmsg_loop`. -/
def HbufHMsgTail (r : BitVec 128) (msg : Message) (s : MachineState) : Prop :=
  s.getMem (ADDR_HBUF + 8#64) = r.extractLsb' 0 64 ∧
  s.getMem (ADDR_HBUF + 16#64) = r.extractLsb' 64 64 ∧
  s.getMem (ADDR_HBUF + 24#64) = msg.extractLsb' 0 64 ∧
  s.getMem (ADDR_HBUF + 32#64) = msg.extractLsb' 64 64 ∧
  s.getMem (ADDR_HBUF + 40#64) = msg.extractLsb' 128 64 ∧
  s.getMem (ADDR_HBUF + 48#64) = msg.extractLsb' 192 64 ∧
  s.getMem (ADDR_HBUF + 56#64) = 0#64

/-- `HBUF + 8..56` holds `tree` + `curRoot.{lo0,lo1}` + four zeros for `sign_hwots_loop`. -/
def HbufHWotsTail (tree : Nat) (curRoot : Node) (s : MachineState) : Prop :=
  s.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree ∧
  s.getMem (ADDR_HBUF + 16#64) = nodeLo0 curRoot ∧
  s.getMem (ADDR_HBUF + 24#64) = nodeLo1 curRoot ∧
  s.getMem (ADDR_HBUF + 32#64) = 0#64 ∧
  s.getMem (ADDR_HBUF + 40#64) = 0#64 ∧
  s.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
  s.getMem (ADDR_HBUF + 56#64) = 0#64

/-- `ADDR_CTRS` holds `ctrFts` at `+0` and the first `l` HT counters (`ctrs.reverse`) at `+8*(j+1)`. -/
structure CtrTableInv (ctrFts l : Nat) (ctrs : List (BitVec 24)) (s : MachineState) : Prop where
  hfts : s.getMem ADDR_CTRS = BitVec.ofNat 64 ctrFts
  hlen : ctrs.length = l
  hht : ∀ j (hj : j < l),
    (ctrs.reverse[j]'(by simp [hlen, hj])).toNat < htMaxCtr j ∧
    s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * (j + 1))) =
      BitVec.ofNat 64 (ctrs.reverse[j]'(by simp [hlen, hj])).toNat

/-- `sign_fail` (`0x10c0..0x10c8`): halts with `x5 = 1`, `x10 = 1` in 2 steps/cycles. -/
private theorem signFail_simRun {α : Type} (s : MachineState) (hpc : s.pc = SG_PC_sign_fail) :
    SimRun signImage s (pure (none : Option α)) 2
      (fun t res cost =>
        res = none ∧
        fetch signImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        t.getReg .x10 = 1#64 ∧
        cost = { steps := 2, cycles := 2, blocks := 0, calls := 0 }) := by
  have hsub : CodeAt signImage SG_PC_sign_fail sgBlkFail := by
    simpa [sgBlkFail, SG_PC_sign_fail] using
      CodeAt.sub codeAt_signTop 48 2 (by rw [signTopCode_len]; decide)
  have hecall : signTopCode[50]? = some 0x00000073#32 := rfl
  have hst : Steps signImage s 2 2 _ := symRun_reloc sgSymFail sgIndepFail hsub s hpc trivial
  set t := sgSymFail.res.st.toState s (sgSymFail.res.pc.eval s + (SG_PC_sign_fail - 0x1000#64))
  have hpct : t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 50) := by
    simp only [t, SymState.toState_pc, sgSymFail.res, E.eval]; decide
  refine (SimRun.of_steps_val (none : Option α) hst).conseq le_rfl ?_
  rintro u res c ⟨rfl, rfl, rfl⟩ _
  exact ⟨rfl, by rw [top_fetch_eq 50 _ hecall t hpct, decode_ecall],
    by simp [t, sgSymFail.res, RegFile.get, E.eval],
    by simp [t, sgSymFail.res, RegFile.get, E.eval], rfl⟩

/-! ============================================================================
    SECTION 4: Phase 4 — Layer-0 Owner Merkle Tree (`sign_u_pair` & `sign_u_level`)
    ============================================================================ -/

private def uPairMem : List (Nat × Nat) := [(0x1000, 0x1040), (0x1200, 0x1220), (0x1800, 0x2000)]

private def uPairClob : List Reg :=
  [.x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

private theorem uPair_accessValid (off : Nat) (hoff : off + 8 ≤ 0x800) (hal : off % 8 = 0) :
    accessValid (ADDR_RNEXT + BitVec.ofNat 64 off) 8 = true := by
  rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add]
  exact accessValid_of_nat _ 8
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

/-- Exact lockstep simulation of `sign_u_pair` (`idx 122..166`) against `bgsMerklePairM pos h`. -/
private theorem signUPair_loop (pos h half : Nat)
    (hpos : pos < 2 ^ 37) (hh : h < 6) (hhalf : 1 ≤ half ∧ half ≤ 32) :
    ∀ (rem gp : Nat) (rest acc : List Node) (s : MachineState),
      1 ≤ rem → gp + rem = half → (hacc : acc.length = gp) → rest.length = 2 * rem →
      s.pc = SG_PC_sign_u_pair →
      s.getReg .x4 = BitVec.ofNat 64 pos →
      s.getReg .x8 = BitVec.ofNat 64 h →
      s.getReg .x9 = BitVec.ofNat 64 half →
      s.getReg .x18 = ADDR_RNEXT →
      s.getReg .x3 = BitVec.ofNat 64 gp →
      (∀ k (hk : k < gp),
        let nd := acc.reverse[k]'(by simp [hacc, hk])
        s.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * k)) = nodeLo0 nd ∧
        s.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * k + 8)) = nodeLo1 nd ∧
        s.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * k + 16)) = BitVec.ofNat 64 (nodeHiBit nd)) →
      (∀ j (hj : j < rest.length),
        s.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * gp + j))) = nodeLo0 rest[j] ∧
        s.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * gp + j) + 8)) = nodeLo1 rest[j] ∧
        s.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * gp + j) + 16)) = BitVec.ofNat 64 (nodeHiBit rest[j])) →
      (∀ x ∈ acc, bgsMerkleNarrow (h + 1) = true → nodeHi x = false) →
      SimRun signImage s (bgsMerklePairM pos h gp rest acc) (45 * rem)
        (fun t nxt cost =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 167) ∧
          (nxt.length = half ∧ ∀ x ∈ nxt, bgsMerkleNarrow (h + 1) = true → nodeHi x = false) ∧
          RootBufAt ADDR_RNEXT nxt t ∧
          RegsPreserved uPairClob s t ∧
          MemEqOutside uPairMem s t ∧
          cost.steps = 45 * rem ∧
          cost.cycles = (44 + ORACLE_QUERY_RISCV_CYCLES) * rem) := by
  have hsubPre : CodeAt signImage SG_PC_sign_u_pair sgBlkUPairPre := by
    simpa [sgBlkUPairPre, SG_PC_sign_u_pair] using
      CodeAt.sub codeAt_signTop 122 31 (by rw [signTopCode_len]; decide)
  have hsubPost : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 154)) sgBlkUPairPost :=
    CodeAt.sub codeAt_signTop 154 13 (by rw [signTopCode_len]; decide)
  have hecall : signTopCode[153]? = some 0x00000073#32 := rfl
  have hsh6 : (6#64 : Word).toNat % 64 = 6 := rfl
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
  have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
  have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
  have hsh41 : (41#64 : Word).toNat % 64 = 41 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro gp rest acc s _ hgpr hacc hrest hpc hx4 hx8 hx9 hx18 hx3 hdone hrem hnzAcc
    cases rest with
    | nil => simp at hrest
    | cons a rest1 =>
      cases rest1 with
      | nil => simp at hrest; omega
      | cons b rest' =>
        have hgp_lt : gp < half := by omega
        have hbase_read : ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6) =
            ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * gp)) := by
          rw [bv_ofNat_shl]; congr 2; omega
        have hbase_off : ∀ c : Nat, (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6)) + BitVec.ofNat 64 c =
            ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * gp) + c) := fun c => by
          rw [hbase_read, BitVec.add_assoc, bv_ofNat_add]
        have hoblPre : sgSymUPairPre.res.obligs s := by
          have h0 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6)) 8 = true := by
            rw [hbase_read]; exact uPair_accessValid (32 * (2 * gp)) (by omega) (by omega)
          have h8 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6) + 8#64) 8 = true := by
            rw [hbase_off 8]; exact uPair_accessValid _ (by omega) (by omega)
          have h16 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6) + 16#64) 8 = true := by
            rw [hbase_off 16]; exact uPair_accessValid _ (by omega) (by omega)
          have h32 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6) + 32#64) 8 = true := by
            rw [hbase_off 32]; exact uPair_accessValid _ (by omega) (by omega)
          have h40 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6) + 40#64) 8 = true := by
            rw [hbase_off 40]; exact uPair_accessValid _ (by omega) (by omega)
          have h48 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 6) + 48#64) 8 = true := by
            rw [hbase_off 48]; exact uPair_accessValid _ (by omega) (by omega)
          simp only [Result.obligs, sgSymUPairPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            BinOp.eval, hx18, hx3, hsh6, BitVec.add_zero, h0, h8, h16, h32, h40, h48]
          decide
        have hstPre : Steps signImage s 31 31 _ :=
          symRun_reloc sgSymUPairPre sgIndepUPairPre hsubPre s hpc hoblPre
        set s1 := sgSymUPairPre.res.st.toState s
          (sgSymUPairPre.res.pc.eval s + (SG_PC_sign_u_pair - 0x1000#64))
        have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 153) := by
          simp only [s1, SymState.toState_pc, sgSymUPairPre.res, E.eval]
          exact bv_reloc_pc0 SG_PC_sign_u_pair 0x7c#64
        have hregs1 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s s1 :=
          SymState.regsPreserved sgPresUPairPre s _
        have hmem1 : MemEqOutside [(0x1000, 0x1040)] s s1 := by
          intro addr ha
          have h0 := ha (0x1000, 0x1040) (by simp)
          have hne : ∀ k ∈ ([0x1000#64, 0x1008#64, 0x1010#64, 0x1018#64, 0x1020#64, 0x1028#64, 0x1030#64, 0x1038#64] : List Word),
              addr ≠ k := by
            intro k hk heq
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
            rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [heq] at h0; simp at h0)
          simp only [s1, SymState.toState_getMem, sgSymUPairPre.res, memEval, Addr.eval, E.eval,
            hne 0x1000#64 (by simp), hne 0x1008#64 (by simp), hne 0x1010#64 (by simp),
            hne 0x1018#64 (by simp), hne 0x1020#64 (by simp), hne 0x1028#64 (by simp),
            hne 0x1030#64 (by simp), hne 0x1038#64 (by simp), ↓reduceIte]
        have hs1_x5 : s1.getReg .x5 = 0#64 := by simp [s1, sgSymUPairPre.res, RegFile.get, E.eval]
        have hs1_x10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, sgSymUPairPre.res, RegFile.get, E.eval, ADDR_HBUF]
        have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s1, sgSymUPairPre.res, RegFile.get, E.eval]
        have hs1_x12 : s1.getReg .x12 = ADDR_HOUT := by simp [s1, sgSymUPairPre.res, RegFile.get, E.eval, ADDR_HOUT]
        have hfEcall : fetch signImage s1 = some (.base .ECALL) := by
          rw [top_fetch_eq 153 _ hecall s1 hpc1, decode_ecall]
        have hvalid : hashArgumentsValid s1 = true :=
          hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_x10 hs1_x11 hs1_x12
            le_rfl (by decide) (by decide) (by decide) (by decide)
        have ha_mem := hrem 0 (by simp)
        have hb_mem := hrem 1 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at ha_mem hb_mem
        have hquery : hashInput s1 = wireBgsMerkle pos 0 h gp a b := by
          rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl hs1_x10 hs1_x11 (by decide) (by decide)]
          unfold wireBgsMerkle wireCircuit
          apply mkQuery_congr; intro j hj
          have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · simp only [s1, SymState.toState_getMem, sgSymUPairPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
              ADDR_HBUF, hx18, hx3, hx8, hsh6, hsh16, hsh28, hsh40, hsh41, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 0) = 0x1000#64 by decide,
              BitVec.reduceEq]
            rw [hbase_off 16, hbase_off 48, ha_mem.2.2,
                show 32 * (2 * gp) + 48 = 32 * (2 * gp + 1) + 16 by omega, hb_mem.2.2]
            exact pack_wireBgsMerkle_w0 h gp a b hh (by omega)
          · simp only [s1, SymState.toState_getMem, sgSymUPairPre.res, memEval, Addr.eval, E.eval,
              ADDR_HBUF, hx4, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide, BitVec.reduceEq]
            unfold bgsWord1; rw [Nat.mod_eq_of_lt (by omega : pos < 2 ^ 40)]; simp
          · simp only [s1, SymState.toState_getMem, sgSymUPairPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
              ADDR_HBUF, hx18, hx3, hsh6, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide, BitVec.reduceEq,
              nodesPayloadWord, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod]
            rw [hbase_read]; exact ha_mem.1
          · simp only [s1, SymState.toState_getMem, sgSymUPairPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
              ADDR_HBUF, hx18, hx3, hsh6, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide, BitVec.reduceEq,
              nodesPayloadWord, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod]
            rw [hbase_off 8]; exact ha_mem.2.1
          · simp only [s1, SymState.toState_getMem, sgSymUPairPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
              ADDR_HBUF, hx18, hx3, hsh6, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide, BitVec.reduceEq,
              nodesPayloadWord, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod]
            rw [hbase_off 32, show 32 * (2 * gp) + 32 = 32 * (2 * gp + 1) by omega]; exact hb_mem.1
          · simp only [s1, SymState.toState_getMem, sgSymUPairPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
              ADDR_HBUF, hx18, hx3, hsh6, ↓reduceIte,
              show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide, BitVec.reduceEq,
              nodesPayloadWord, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod]
            rw [hbase_off 40, show 32 * (2 * gp) + 40 = 32 * (2 * gp + 1) + 8 by omega]; exact hb_mem.2.1
          · simp [s1, sgSymUPairPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
          · simp [s1, sgSymUPairPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, nodesPayloadWord]
        have hPreHash := SimRun.steps_then hstPre (SimRun.of_hash hfEcall hs1_x5 hvalid hquery)
        unfold bgsMerklePairM
        refine (SimRun.bind hPreHash (m₂ := 13 + 45 * rem')
          (P₂ := fun _ _ _ (t : MachineState) (nxt : List Node) (c : ExecCost) =>
            t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 167) ∧
            (nxt.length = half ∧ ∀ x ∈ nxt, bgsMerkleNarrow (h + 1) = true → nodeHi x = false) ∧
            RootBufAt ADDR_RNEXT nxt t ∧
            RegsPreserved uPairClob s t ∧
            MemEqOutside uPairMem s t ∧
            c.steps = 13 + 45 * rem' ∧
            c.cycles = 13 + (44 + ORACLE_QUERY_RISCV_CYCLES) * rem')
          (fun sH ans c1 ⟨_, ⟨hsH, _⟩, _, _⟩ _ => by
            subst hsH
            have hpcH : (writeHash s1 ans).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 154) := by
              rw [writeHash_pc, hpc1, BitVec.add_assoc]; rfl
            have hwOut := writeHash_getMem_words s1 ans
            rw [hs1_x12] at hwOut
            have hsH_x18 : (writeHash s1 ans).getReg .x18 = ADDR_RNEXT := by
              rw [writeHash_getReg, hregs1 .x18 (by decide), hx18]
            have hsH_x3 : (writeHash s1 ans).getReg .x3 = BitVec.ofNat 64 gp := by
              rw [writeHash_getReg, hregs1 .x3 (by decide), hx3]
            have hsH_x9 : (writeHash s1 ans).getReg .x9 = BitVec.ofNat 64 half := by
              rw [writeHash_getReg, hregs1 .x9 (by decide), hx9]
            have hsH_x8 : (writeHash s1 ans).getReg .x8 = BitVec.ofNat 64 h := by
              rw [writeHash_getReg, hregs1 .x8 (by decide), hx8]
            have hwr_base : ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 5) =
                ADDR_RNEXT + BitVec.ofNat 64 (32 * gp) := by
              rw [bv_ofNat_shl]; congr 2; omega
            have hwr_off : ∀ c : Nat, (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 5)) + BitVec.ofNat 64 c =
                ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + c) := fun c => by
              rw [hwr_base, BitVec.add_assoc, bv_ofNat_add]
            have hoblPost : sgSymUPairPost.res.obligs (writeHash s1 ans) := by
              have hv0 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 5)) 8 = true := by
                rw [hwr_base]; exact uPair_accessValid _ (by omega) (by omega)
              have hv8 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 5) + 8#64) 8 = true := by
                rw [hwr_off 8]; exact uPair_accessValid _ (by omega) (by omega)
              have hv16 : accessValid (ADDR_RNEXT + (BitVec.ofNat 64 gp <<< 5) + 16#64) 8 = true := by
                rw [hwr_off 16]; exact uPair_accessValid _ (by omega) (by omega)
              simp only [Result.obligs, sgSymUPairPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
                BinOp.eval, hsH_x18, hsH_x3, hsh5, BitVec.add_zero, hv0, hv8, hv16]
              decide
            have hstPost : Steps signImage (writeHash s1 ans) 13 13 _ :=
              symRun_reloc sgSymUPairPost sgIndepUPairPost hsubPost (writeHash s1 ans) hpcH hoblPost
            set s2 := sgSymUPairPost.res.st.toState (writeHash s1 ans)
              (sgSymUPairPost.res.pc.eval (writeHash s1 ans) + (0x1000#64 + BitVec.ofNat 64 (4 * 154) - 0x1000#64))
            have hregsPost : RegsPreserved [.x3, .x5, .x6, .x14, .x15, .x16, .x17] (writeHash s1 ans) s2 :=
              SymState.regsPreserved sgPresUPairPost _ _
            have hregs_s_s2 : RegsPreserved uPairClob s s2 :=
              (hregs1.trans (writeHash_regsPreserved [] s1 ans) (fun _ h => h) (by simp)).trans
                hregsPost (by decide) (by decide)
            have hmemPost_ne : ∀ addr : Word,
                addr ≠ ADDR_RNEXT + BitVec.ofNat 64 (32 * gp) →
                addr ≠ ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 8) →
                addr ≠ ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 16) →
                s2.getMem addr = (writeHash s1 ans).getMem addr := fun addr h0 h8 h16 => by
              simp only [s2, SymState.toState_getMem, sgSymUPairPost.res, memEval, Addr.eval, E.eval,
                BinOp.eval, hsH_x18, hsH_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
                show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
                show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
                h0, h8, h16, ↓reduceIte]
            have hmem_s_s2 : MemEqOutside uPairMem s s2 := by
              intro addr ha
              have h0 := ha (0x1000, 0x1040) (by simp [uPairMem])
              have h1 := ha (0x1200, 0x1220) (by simp [uPairMem])
              have h2 := ha (0x1800, 0x2000) (by simp [uPairMem])
              have hne_wr : ∀ off : Nat, off < 0x800 → addr ≠ ADDR_RNEXT + BitVec.ofNat 64 off := fun off hoff heq => by
                rw [heq, show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega)] at h2; omega
              rw [hmemPost_ne addr (hne_wr _ (by omega)) (hne_wr _ (by omega)) (hne_wr _ (by omega)),
                  writeHash_getMem_ne s1 ans addr
                    (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
                    (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
                    (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
                    (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1),
                  hmem1 addr (fun r hr => by simp at hr; subst hr; exact h0)]
            have hmem_rnext_ne : ∀ off : Nat, off < 0x800 →
                off ≠ 32 * gp → off ≠ 32 * gp + 8 → off ≠ 32 * gp + 16 →
                s2.getMem (ADDR_RNEXT + BitVec.ofNat 64 off) = s.getMem (ADDR_RNEXT + BitVec.ofNat 64 off) := by
              intro off hoff h0 h8 h16
              have hne : ∀ c : Nat, c < 0x800 → off ≠ c →
                  ADDR_RNEXT + BitVec.ofNat 64 off ≠ ADDR_RNEXT + BitVec.ofNat 64 c := fun c hc hnc heq => by
                have := congrArg BitVec.toNat heq
                rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
              rw [hmemPost_ne _ (hne _ (by omega) h0) (hne _ (by omega) h8) (hne _ (by omega) h16),
                  writeHash_getMem_ne s1 ans _
                    (by rw [hs1_x12]; intro h; have := congrArg BitVec.toNat h
                        rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                            bv_ofNat_toNat_of_lt (by omega)] at this; simp [ADDR_HOUT] at this; omega)
                    (by rw [hs1_x12]; intro h; have := congrArg BitVec.toNat h
                        rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                            bv_ofNat_toNat_of_lt (by omega)] at this; simp [ADDR_HOUT] at this; omega)
                    (by rw [hs1_x12]; intro h; have := congrArg BitVec.toNat h
                        rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                            bv_ofNat_toNat_of_lt (by omega)] at this; simp [ADDR_HOUT] at this; omega)
                    (by rw [hs1_x12]; intro h; have := congrArg BitVec.toNat h
                        rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                            bv_ofNat_toNat_of_lt (by omega)] at this; simp [ADDR_HOUT] at this; omega),
                  hmem1 _ (fun r hr => by
                    simp at hr; subst hr; right
                    rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                        bv_ofNat_toNat_of_lt (by omega)]; omega)]
            have hwr_eq :
                s2.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * gp)) = nodeLo0 (nz (bgsMerkleNarrow (h + 1)) (ansNode ans)) ∧
                s2.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 8)) = nodeLo1 (nz (bgsMerkleNarrow (h + 1)) (ansNode ans)) ∧
                s2.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 16)) = BitVec.ofNat 64 (nodeHiBit (nz (bgsMerkleNarrow (h + 1)) (ansNode ans))) := by
              have hne08 : ADDR_RNEXT + BitVec.ofNat 64 (32 * gp) ≠ ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 8) := by
                intro h; have := congrArg BitVec.toNat h
                rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
              have hne016 : ADDR_RNEXT + BitVec.ofNat 64 (32 * gp) ≠ ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 16) := by
                intro h; have := congrArg BitVec.toNat h
                rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
              have hne816 : ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 8) ≠ ADDR_RNEXT + BitVec.ofNat 64 (32 * gp + 16) := by
                intro h; have := congrArg BitVec.toNat h
                rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this; omega
              refine ⟨?_, ?_, ?_⟩
              · simp only [s2, SymState.toState_getMem, sgSymUPairPost.res, memEval, Addr.eval, E.eval,
                  BinOp.eval, hsH_x18, hsH_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
                  show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
                  show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
                  hne08, hne016, ↓reduceIte, show (0x1200#64 : Word) = ADDR_HOUT from rfl]
                rw [nodeLo0_nz, hwOut.1, nodeLo0_ansNode]
              · simp only [s2, SymState.toState_getMem, sgSymUPairPost.res, memEval, Addr.eval, E.eval,
                  BinOp.eval, hsH_x18, hsH_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
                  show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
                  show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
                  hne816, ↓reduceIte, show (0x1208#64 : Word) = ADDR_HOUT + 8#64 from rfl]
                rw [nodeLo1_nz, hwOut.2.1, nodeLo1_ansNode]
              · simp only [s2, SymState.toState_getMem, sgSymUPairPost.res, memEval, Addr.eval, E.eval,
                  BinOp.eval, hsH_x18, hsH_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
                  show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
                  show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
                  ↓reduceIte, show (0x1210#64 : Word) = ADDR_HOUT + 16#64 from rfl, hsH_x8]
                rw [hwOut.2.2.1, hiMask_bgs h, nodeHiBit_nz_and]
            have hdone2 : ∀ k (hk : k < gp + 1),
                let nd := (nz (bgsMerkleNarrow (h + 1)) (ansNode ans) :: acc).reverse[k]'(by simp [hacc, hk])
                s2.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * k)) = nodeLo0 nd ∧
                s2.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * k + 8)) = nodeLo1 nd ∧
                s2.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * k + 16)) = BitVec.ofNat 64 (nodeHiBit nd) := by
              intro k hk
              by_cases hkl : k < gp
              · have hget : (nz (bgsMerkleNarrow (h + 1)) (ansNode ans) :: acc).reverse[k]'(by simp [hacc, hk]) =
                    acc.reverse[k]'(by simp [hacc, hkl]) := by
                  simp only [List.reverse_cons]
                  exact List.getElem_append_left (by simp [hacc, hkl])
                dsimp only; rw [hget]
                have hd := hdone k hkl
                exact ⟨(hmem_rnext_ne _ (by omega) (by omega) (by omega) (by omega)).trans hd.1,
                       (hmem_rnext_ne _ (by omega) (by omega) (by omega) (by omega)).trans hd.2.1,
                       (hmem_rnext_ne _ (by omega) (by omega) (by omega) (by omega)).trans hd.2.2⟩
              · have hkeq : k = gp := by omega
                subst hkeq
                have hget : (nz (bgsMerkleNarrow (h + 1)) (ansNode ans) :: acc).reverse[k]'(by simp [hacc]) = nz (bgsMerkleNarrow (h + 1)) (ansNode ans) := by
                  simp only [List.reverse_cons]
                  rw [List.getElem_append_right (by simp [hacc])]; simp [hacc]
                dsimp only; rw [hget]; exact hwr_eq
            have hslt : BitVec.slt (BitVec.ofNat 64 gp + 1#64) (BitVec.ofNat 64 half) =
                decide (gp + 1 < half) := by
              rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
              exact bv_ofNat_slt (by omega) (by omega)
            cases rem' with
            | zero =>
              have hrest_nil : rest' = [] := by
                cases rest' with | nil => rfl | cons _ _ => simp at hrest
              subst hrest_nil
              have hge : ¬ (gp + 1 < half) := by omega
              have hpc2 : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 167) := by
                simp only [s2, SymState.toState_pc, sgSymUPairPost.res, E.eval, CmpOp.eval, BinOp.eval,
                  hsH_x3, hsH_x9, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
                exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 154)) 0x34#64
              unfold bgsMerklePairM
              refine (SimRun.of_steps_val (nz (bgsMerkleNarrow (h + 1)) (ansNode ans) :: acc).reverse hstPost).conseq (by omega) ?_
              rintro t nxt c ⟨rfl, rfl, rfl⟩ _
              refine ⟨hpc2, ⟨by simp [hacc]; omega, fun x hx hn => ?_⟩, ⟨by simp [hacc]; omega, fun i hi => ?_⟩,
                hregs_s_s2, hmem_s_s2, by simp, by simp⟩
              · simp only [List.reverse_cons, List.mem_append, List.mem_reverse, List.mem_singleton] at hx
                rcases hx with hx | rfl
                · exact hnzAcc x hx hn
                · rw [nodeHi_nz, hn]; rfl
              · simpa using hdone2 i (by simp [hacc] at hi; omega)
            | succ rem'' =>
              have hlt : gp + 1 < half := by omega
              have hpc2 : s2.pc = SG_PC_sign_u_pair := by
                simp only [s2, SymState.toState_pc, sgSymUPairPost.res, E.eval, CmpOp.eval, BinOp.eval,
                  hsH_x3, hsH_x9, hslt, hlt, decide_true, ↓reduceIte]
                decide
              have hrec := ih (gp + 1) rest' (nz (bgsMerkleNarrow (h + 1)) (ansNode ans) :: acc) s2
                (by omega) (by omega) (by simp [hacc]) (by simp at hrest; omega) hpc2
                (by rw [hregs_s_s2 .x4 (by decide), hx4])
                (by rw [hregs_s_s2 .x8 (by decide), hx8])
                (by rw [hregs_s_s2 .x9 (by decide), hx9])
                (by rw [hregs_s_s2 .x18 (by decide), hx18])
                (by simp only [s2, SymState.toState_getReg, sgSymUPairPost.res, RegFile.get, E.eval, BinOp.eval,
                      hsH_x3, show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add])
                hdone2
                (fun j hj => by
                  have hprev := hrem (j + 2) (by simp; exact hj)
                  simp only [List.getElem_cons_succ] at hprev
                  rw [show 2 * (gp + 1) + j = 2 * gp + (j + 2) by omega]
                  exact ⟨(hmem_rnext_ne _ (by simp at hrest; omega) (by omega) (by omega) (by omega)).trans hprev.1,
                         (hmem_rnext_ne _ (by simp at hrest; omega) (by omega) (by omega) (by omega)).trans hprev.2.1,
                         (hmem_rnext_ne _ (by simp at hrest; omega) (by omega) (by omega) (by omega)).trans hprev.2.2⟩)
                (fun x hx hn => by
                  simp only [List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · rw [nodeHi_nz, hn]; rfl
                  · exact hnzAcc x hx hn)
              refine (SimRun.steps_then hstPost hrec).conseq (by omega) ?_
              rintro t nxt c ⟨c', ⟨htpc, htlen, hbuf, hregs', hmem', hst', hcy'⟩, _, rfl⟩ _
              exact ⟨htpc, htlen, hbuf,
                hregs_s_s2.trans hregs' (fun _ h => h) (fun _ h => h),
                hmem_s_s2.trans hmem',
                by simp [ExecCost.add, hst'],
                by simp [ExecCost.add, hcy']⟩)).conseq (by omega) ?_
        rintro t nxt cost ⟨sH, ans, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _,
          ⟨htpc, htlen, hbuf, hregs, hmem, hst2, hcy2⟩, _, rfl⟩ _
        refine ⟨htpc, htlen, hbuf, hregs, hmem, ?_, ?_⟩
        · simp only [ExecCost.add, hst2]; omega
        · simp only [ExecCost.add, hcy2, blocks_wireBgsMerkle, ORACLE_QUERY_RISCV_CYCLES, Nat.one_mul]; omega

private def uLvlClob : List Reg :=
  [.x1, .x3, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x28, .x29, .x30, .x31]

/-- Aligned memory agreement outside `ranges` (bridges `writeSigNode_spec`'s byte-level frame). -/
def MemAlignedEqOutside (ranges : List (Nat × Nat)) (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat % 8 = 0 → a.toNat + 8 < 2 ^ 64 →
    (∀ r ∈ ranges, a.toNat < r.1 ∨ r.2 ≤ a.toNat) → t.getMem a = s.getMem a

private theorem MemAlignedEqOutside.trans {ranges : List (Nat × Nat)} {s t u : MachineState}
    (h1 : MemAlignedEqOutside ranges s t) (h2 : MemAlignedEqOutside ranges t u) :
    MemAlignedEqOutside ranges s u := fun a hal hlt hout => (h2 a hal hlt hout).trans (h1 a hal hlt hout)

private theorem MemAlignedEqOutside.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) : MemAlignedEqOutside ranges s t := fun a _ _ hout => h a hout

private theorem MemAlignedEqOutside.of_writeSigNode {s t : MachineState} {idx : Nat}
    (hidx : idx < TOTAL_NODES)
    (hout : ∀ a : Word,
      (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨ LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ a.toNat) →
      a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8) → t.getByte a = s.getByte a) :
    MemAlignedEqOutside [(0x0050, 0x0c00)] s t := by
  have hp := hiPos_le idx hidx
  intro a hal hlt hr
  have h1 := hr (0x0050, 0x0c00) (by simp)
  apply getMem_eq_of_getByte_eq hal hlt
  intro j hj
  have hnat : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply hout
  · rcases h1 with hlo | hhi
    · left; rw [hnat]; simp [LAYOUT_SIG, OFF_NODES]; omega
    · right; rw [hnat]; simp [LAYOUT_SIG, OFF_NODES, TOTAL_NODES] at *; omega
  · intro heq; have := congrArg BitVec.toNat heq
    rw [hnat, bv_ofNat_toNat_of_lt (by simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega)] at this
    simp [LAYOUT_SIG, OFF_HI, HI_BITS, TOTAL_NODES] at *; omega

/-- Exact lockstep simulation of `sign_u_level` (`idx 112..170`) against `bgsMerkleReduceM pos`. -/
private theorem signULevel_loop (skSeed r : BitVec 128) (pos : Nat) (hpos : pos < 2 ^ 37) :
    ∀ (rem h idx : Nat) (cur auth prevSig : List Node) (s : MachineState),
      1 ≤ rem → h + rem = BGS_U → cur.length = 2 ^ rem → idx < 2 ^ rem →
      auth.length = h → prevSig.length = BGS_OTREE_SIG_BASE + h →
      s.pc = SG_PC_sign_u_level →
      s.getReg .x4 = BitVec.ofNat 64 pos →
      s.getReg .x8 = BitVec.ofNat 64 h →
      s.getReg .x9 = BitVec.ofNat 64 (2 ^ rem) →
      s.getReg .x18 = ADDR_RNEXT →
      s.getReg .x19 = BitVec.ofNat 64 idx →
      RootBufAt ADDR_RNEXT cur s →
      (∀ x ∈ cur, bgsMerkleNarrow h = true → nodeHi x = false) →
      TabsAt s →
      SigPrefixInv skSeed r (BGS_OTREE_SIG_BASE + h) prevSig s →
      SimRun signImage s (bgsMerkleReduceM pos rem h idx cur auth) (300 * rem + 45 * 2 ^ rem)
        (fun t res cost =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 171) ∧
          t.getMem ADDR_RNEXT = nodeLo0 res.1 ∧
          t.getMem (ADDR_RNEXT + 8#64) = nodeLo1 res.1 ∧
          t.getMem (ADDR_RNEXT + 16#64) = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          SigPrefixInv skSeed r FTS_NODES (prevSig ++ res.2.drop h) t ∧
          res.2.length = BGS_U ∧
          (∀ j < h, res.2[j]? = auth.reverse[j]?) ∧
          RegsPreserved uLvlClob s t ∧
          MemAlignedEqOutside ((0x0050, 0x0c00) :: uPairMem) s t ∧
          cost.steps ≤ 300 * rem + 45 * 2 ^ rem ∧
          cost.cycles ≤ 300 * rem + (45 + ORACLE_QUERY_RISCV_CYCLES) * 2 ^ rem) := by
  have hsubPre : CodeAt signImage SG_PC_sign_u_level sgBlkULvlPre := by
    simpa [sgBlkULvlPre, SG_PC_sign_u_level] using
      CodeAt.sub codeAt_signTop 112 7 (by rw [signTopCode_len]; decide)
  have hsubMid : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 120)) sgBlkULvlMid :=
    CodeAt.sub codeAt_signTop 120 2 (by rw [signTopCode_len]; decide)
  have hsubNext : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 167)) sgBlkULvlNext :=
    CodeAt.sub codeAt_signTop 167 4 (by rw [signTopCode_len]; decide)
  have hjal_wsn : signTopCode[119]? = some 0x6fc000ef#32 := rfl
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro h idx cur auth prevSig s _ hhr hcur hidx hauth hprev hpc hx4 hx8 hx9 hx18 hx19 hbuf hnzCur htab hsig
    have hpow_le : 2 ^ (rem' + 1) ≤ 64 := by
      have : rem' + 1 ≤ 6 := by unfold BGS_U at hhr; omega
      exact Nat.pow_le_pow_right (by decide) this
    have hpow_half : 2 ^ (rem' + 1) = 2 * 2 ^ rem' := by rw [pow_succ, Nat.mul_comm]
    have hhalf_ge : 1 ≤ 2 ^ rem' := Nat.one_le_pow rem' 2 (by decide)
    have hhalf_le : 2 ^ rem' ≤ 32 := by omega
    have hsib_lt : (idx ^^^ 1) < 2 ^ (rem' + 1) :=
      Nat.xor_lt_two_pow hidx (Nat.one_lt_pow (by omega) (by decide))
    have hsib_xor : (BitVec.ofNat 64 idx ^^^ 1#64) = BitVec.ofNat 64 (idx ^^^ 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_xor, bv_ofNat_toNat_of_lt (by omega), show (1#64 : Word).toNat = 1 from rfl,
          bv_ofNat_toNat_of_lt (by omega)]
    have hsib_addr : ADDR_RNEXT + ((BitVec.ofNat 64 idx ^^^ 1#64) <<< 5) =
        ADDR_RNEXT + BitVec.ofNat 64 (32 * (idx ^^^ 1)) := by
      rw [hsib_xor, bv_ofNat_shl]; congr 2; omega
    have hsib_off : ∀ c : Nat, (ADDR_RNEXT + ((BitVec.ofNat 64 idx ^^^ 1#64) <<< 5)) + BitVec.ofNat 64 c =
        ADDR_RNEXT + BitVec.ofNat 64 (32 * (idx ^^^ 1) + c) := fun c => by
      rw [hsib_addr, BitVec.add_assoc, bv_ofNat_add]
    -- 1. sgBlkULvlPre (7 steps)
    have hoblPre : sgSymULvlPre.res.obligs s := by
      have hv0 : accessValid (ADDR_RNEXT + ((BitVec.ofNat 64 idx ^^^ 1#64) <<< 5)) 8 = true := by
        rw [hsib_addr]; exact uPair_accessValid _ (by omega) (by omega)
      have hv8 : accessValid (ADDR_RNEXT + ((BitVec.ofNat 64 idx ^^^ 1#64) <<< 5) + 8#64) 8 = true := by
        rw [hsib_off 8]; exact uPair_accessValid _ (by omega) (by omega)
      have hv16 : accessValid (ADDR_RNEXT + ((BitVec.ofNat 64 idx ^^^ 1#64) <<< 5) + 16#64) 8 = true := by
        rw [hsib_off 16]; exact uPair_accessValid _ (by omega) (by omega)
      simp only [Result.obligs, sgSymULvlPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        BinOp.eval, hx18, hx19, hsh5, BitVec.add_zero, hv0, hv8, hv16]
      decide
    have hstPre : Steps signImage s 7 7 _ :=
      symRun_reloc sgSymULvlPre sgIndepULvlPre hsubPre s hpc hoblPre
    set s1 := sgSymULvlPre.res.st.toState s (sgSymULvlPre.res.pc.eval s + (SG_PC_sign_u_level - 0x1000#64))
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 119) := by
      simp only [s1, SymState.toState_pc, sgSymULvlPre.res, E.eval]
      exact bv_reloc_pc0 SG_PC_sign_u_level 0x1c#64
    have hregs1 : RegsPreserved [.x5, .x10, .x14, .x15, .x16] s s1 := SymState.regsPreserved sgPresULvlPre s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNilULvlPre s _
    -- 2. jal ra, write_sig_node (1 step) + writeSigNode_spec
    have hfJalW : fetch signImage s1 = some (.base (.JAL .x1 0x6fc#21)) := by
      rw [top_fetch_eq 119 _ hjal_wsn s1 hpc1, decode_jal_wsn_119]
    have hstJalW := Steps.of_jal_ra hfJalW
    set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x6fc#21)
    have hpc2 : s2.pc = SG_PC_write_sig_node := by
      change s1.pc + signExtend21 0x6fc#21 = _; rw [hpc1]; decide
    have hsib_nd : cur.getD (idx ^^^ 1) 0 = cur[idx ^^^ 1]'(by omega) := by
      simp [List.getElem?_eq_getElem (by omega : idx ^^^ 1 < cur.length)]
    set sib := cur.getD (idx ^^^ 1) 0
    have hsib_mem := hbuf.2 (idx ^^^ 1) (by omega)
    rw [← hsib_nd] at hsib_mem
    have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 (BGS_OTREE_SIG_BASE + h) := by
      dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp only [s1, SymState.toState_getReg, sgSymULvlPre.res, RegFile.get, E.eval, BinOp.eval, hx8,
        show (56#64 : Word) = BitVec.ofNat 64 BGS_OTREE_SIG_BASE by rfl, bv_ofNat_add, Nat.add_comm]
    have hs2_a4 : s2.getReg .x14 = nodeLo0 sib := by
      dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp only [s1, SymState.toState_getReg, sgSymULvlPre.res, RegFile.get, E.eval, BinOp.eval,
        hx18, hx19, hsh5, hsib_addr]
      exact hsib_mem.1
    have hs2_a5 : s2.getReg .x15 = nodeLo1 sib := by
      dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp only [s1, SymState.toState_getReg, sgSymULvlPre.res, RegFile.get, E.eval, BinOp.eval,
        hx18, hx19, hsh5, hsib_off 8]
      exact hsib_mem.2.1
    have hs2_a6 : s2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sib) := by
      dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
      simp only [s1, SymState.toState_getReg, sgSymULvlPre.res, RegFile.get, E.eval, BinOp.eval,
        hx18, hx19, hsh5, hsib_off 16]
      exact hsib_mem.2.2
    have hidx_lt_tot : BGS_OTREE_SIG_BASE + h < TOTAL_NODES := by
      unfold BGS_OTREE_SIG_BASE BGS_U TOTAL_NODES at *; omega
    have hmem_s_s2' : ∀ a, s2.getMem a = s.getMem a := fun a => by
      dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]
    have hnarSib : sigNarrow (BGS_OTREE_SIG_BASE + h) = true → nodeHi sib = false := fun hn => by
      rw [sigNarrow_uAuth h (by unfold BGS_U at hhr ⊢; omega)] at hn
      have hmem : sib ∈ cur := by
        rw [hsib_nd]; exact List.getElem_mem (show idx ^^^ 1 < cur.length by rw [hcur]; exact hsib_lt)
      exact hnzCur sib hmem hn
    obtain ⟨s3, hstW, hpc3, hregsW, hm3_0, hm3_8, hbit3, hout3⟩ :=
      writeSigNode_spec codeAt_writeSigNode_sign (BGS_OTREE_SIG_BASE + h) hidx_lt_tot sib s2 hpc2
        hs2_a0 hs2_a4 hs2_a5 hs2_a6 (TabsAt.of_eq hmem_s_s2' htab) hnarSib
    have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 120) := by
      rw [hpc3]; dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide
    have hmem_s_s2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]
    have hsig3 : SigPrefixInv skSeed r (BGS_OTREE_SIG_BASE + h + 1) (prevSig ++ [sib]) s3 :=
      (hsig.of_lowMemEq (fun a _ => hmem_s_s2 a)).append_one hidx_lt_tot hnarSib hm3_0 hm3_8 hbit3 hout3
    have hma_s_s3 : MemAlignedEqOutside [(0x0050, 0x0c00)] s s3 := fun a hal hlt hr =>
      (MemAlignedEqOutside.of_writeSigNode hidx_lt_tot hout3 a hal hlt hr).trans (hmem_s_s2 a)
    -- 3. sgBlkULvlMid (2 steps): s1 >>>= 1, gp = 0
    have hstMid : Steps signImage s3 2 2 _ :=
      symRun_reloc sgSymULvlMid sgIndepULvlMid hsubMid s3 hpc3' trivial
    set s4 := sgSymULvlMid.res.st.toState s3
      (sgSymULvlMid.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 120) - 0x1000#64))
    have hpc4 : s4.pc = SG_PC_sign_u_pair := by
      simp only [s4, SymState.toState_pc, sgSymULvlMid.res, E.eval]; decide
    have hregsMid : RegsPreserved [.x3, .x9] s3 s4 := SymState.regsPreserved sgPresULvlMid s3 _
    have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil sgMemNilULvlMid s3 _
    have hregs_s_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x14, .x15, .x16, .x28] s s3 := by
      have r2 : RegsPreserved [.x1] s1 s2 :=
        (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have r12 : RegsPreserved [.x1, .x5, .x10, .x14, .x15, .x16] s s2 :=
        hregs1.trans r2 (by decide) (by decide)
      exact r12.trans hregsW (by decide) (by decide)
    have hregs_s_s4_keep : RegsPreserved [.x1, .x3, .x5, .x6, .x7, .x9, .x10, .x14, .x15, .x16, .x28] s s4 :=
      hregs_s_s3.trans hregsMid (by decide) (by decide)
    have hregs_s_s4 : RegsPreserved uLvlClob s s4 :=
      hregs_s_s4_keep.mono (by decide)
    have hma_s_s4 : MemAlignedEqOutside ((0x0050, 0x0c00) :: uPairMem) s s4 := fun a hal hlt hr =>
      (hmem4 a).trans (hma_s_s3 a hal hlt (fun r' hr' => by simp at hr'; subst hr'; exact hr _ (by simp)))
    have hsig4 : SigPrefixInv skSeed r (BGS_OTREE_SIG_BASE + h + 1) (prevSig ++ [sib]) s4 :=
      hsig3.of_lowMemEq (fun a _ => hmem4 a)
    set kw := if nodeHi sib then 14 else 6
    have hkw_le : kw ≤ 16 := by dsimp only [kw]; split_ifs <;> omega
    have hStepPre : Steps signImage s (10 + kw) (10 + kw) s4 :=
      Steps.of_eq (((hstPre.trans hstJalW).trans hstW).trans hstMid) (by omega) (by omega)
    have hs4_x9 : s4.getReg .x9 = BitVec.ofNat 64 (2 ^ rem') := by
      simp only [s4, SymState.toState_getReg, sgSymULvlMid.res, RegFile.get, E.eval, BinOp.eval, hsh1]
      rw [hregs_s_s3 .x9 (by decide), hx9, bv_ofNat_shr (by omega), hpow_half]
      simp
    have hbuf4 : ∀ j (hj : j < cur.length),
        s4.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * 0 + j))) = nodeLo0 cur[j] ∧
        s4.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * 0 + j) + 8)) = nodeLo1 cur[j] ∧
        s4.getMem (ADDR_RNEXT + BitVec.ofNat 64 (32 * (2 * 0 + j) + 16)) = BitVec.ofNat 64 (nodeHiBit cur[j]) := by
      intro j hj
      have hkeep : ∀ off : Nat, off < 0x800 → off % 8 = 0 →
          s4.getMem (ADDR_RNEXT + BitVec.ofNat 64 off) = s.getMem (ADDR_RNEXT + BitVec.ofNat 64 off) := fun off hoff hal => by
        rw [hmem4]
        apply hma_s_s3
        · rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
        · rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
        · intro r' hr'; simp at hr'; subst hr'; right
          rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
      have hb := hbuf.2 j hj
      simp only [Nat.mul_zero, Nat.zero_add]
      exact ⟨(hkeep _ (by omega) (by omega)).trans hb.1,
             (hkeep _ (by omega) (by omega)).trans hb.2.1,
             (hkeep _ (by omega) (by omega)).trans hb.2.2⟩
    -- 4. signUPair_loop
    have hPairRun := SimRun.steps_then hStepPre
      (signUPair_loop pos h (2 ^ rem') hpos (by unfold BGS_U at hhr; omega) ⟨hhalf_ge, hhalf_le⟩
        (2 ^ rem') 0 cur [] s4 hhalf_ge (Nat.zero_add _) rfl (by omega) hpc4
        (by rw [hregs_s_s4_keep .x4 (by decide), hx4])
        (by rw [hregs_s_s4_keep .x8 (by decide), hx8])
        hs4_x9
        (by rw [hregs_s_s4_keep .x18 (by decide), hx18])
        (by simp [s4, sgSymULvlMid.res, RegFile.get, E.eval])
        (fun _ hk => by omega) hbuf4 (fun _ hx => by simp at hx))
    unfold bgsMerkleReduceM
    refine (SimRun.bind hPairRun
      (m₂ := 4 + (300 * rem' + 45 * 2 ^ rem'))
      (P₂ := fun _ _ _ (t : MachineState) (res : Node × List Node) (c : ExecCost) =>
        t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 171) ∧
        t.getMem ADDR_RNEXT = nodeLo0 res.1 ∧
        t.getMem (ADDR_RNEXT + 8#64) = nodeLo1 res.1 ∧
        t.getMem (ADDR_RNEXT + 16#64) = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        SigPrefixInv skSeed r FTS_NODES (prevSig ++ res.2.drop h) t ∧
        res.2.length = BGS_U ∧
        (∀ j < h, res.2[j]? = auth.reverse[j]?) ∧
        RegsPreserved uLvlClob s4 t ∧
        MemAlignedEqOutside ((0x0050, 0x0c00) :: uPairMem) s4 t ∧
        c.steps ≤ 4 + (300 * rem' + 45 * 2 ^ rem') ∧
        c.cycles ≤ 4 + (300 * rem' + (45 + ORACLE_QUERY_RISCV_CYCLES) * 2 ^ rem'))
      (fun s5 nxt cPair ⟨cP, ⟨hpc5, ⟨hlenNxt, hnzNxt⟩, hbuf5, hregs5, hmem5, hstP, hcyP⟩, _, _⟩ _ => by
        -- 5. sgBlkULvlNext (4 steps): s3 >>>= 1, s0++, blt s0, 6, sign_u_level
        have hstNext : Steps signImage s5 4 4 _ :=
          symRun_reloc sgSymULvlNext sgIndepULvlNext hsubNext s5 hpc5 trivial
        set s6 := sgSymULvlNext.res.st.toState s5
          (sgSymULvlNext.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 167) - 0x1000#64))
        have hregsNext : RegsPreserved [.x5, .x8, .x19] s5 s6 := SymState.regsPreserved sgPresULvlNext s5 _
        have hmem6 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil sgMemNilULvlNext s5 _
        have hs5_x8 : s5.getReg .x8 = BitVec.ofNat 64 h := by
          rw [hregs5 .x8 (by decide), hregs_s_s4_keep .x8 (by decide), hx8]
        have hs5_x19 : s5.getReg .x19 = BitVec.ofNat 64 idx := by
          rw [hregs5 .x19 (by decide), hregs_s_s4_keep .x19 (by decide), hx19]
        have hregs_s4_s6 : RegsPreserved uLvlClob s4 s6 :=
          hregs5.trans hregsNext (by decide) (by decide)
        have hlow_s4_s6 : LowMemEq s4 s6 := fun a ha =>
          (hmem6 a).trans (LowMemEq.of_memEqOutside hmem5 (fun r' hr' => by
            simp [uPairMem] at hr'; rcases hr' with rfl | rfl | rfl <;> decide) a ha)
        have hma_s4_s6 : MemAlignedEqOutside ((0x0050, 0x0c00) :: uPairMem) s4 s6 := fun a hal hlt hr =>
          (hmem6 a).trans (hmem5 a (fun r' hr' => hr r' (by simp [hr'])))
        have hsig6 : SigPrefixInv skSeed r (BGS_OTREE_SIG_BASE + h + 1) (prevSig ++ [sib]) s6 :=
          hsig4.of_lowMemEq hlow_s4_s6
        have hbuf6 : RootBufAt ADDR_RNEXT nxt s6 :=
          ⟨hbuf5.1, fun i hi => by
            have hb := hbuf5.2 i hi
            exact ⟨(hmem6 _).trans hb.1, (hmem6 _).trans hb.2.1, (hmem6 _).trans hb.2.2⟩⟩
        have hslt : BitVec.slt (BitVec.ofNat 64 h + 1#64) 6#64 = decide (h + 1 < 6) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add,
              show (6#64 : Word) = BitVec.ofNat 64 6 by rfl]
          exact bv_ofNat_slt (by unfold BGS_U at hhr; omega) (by decide)
        cases rem' with
        | zero =>
          have hge : ¬ (h + 1 < 6) := by unfold BGS_U at hhr; omega
          have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 171) := by
            simp only [s6, SymState.toState_pc, sgSymULvlNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs5_x8, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 167)) 0x10#64
          dsimp only [bgsMerkleReduceM]
          refine (SimRun.of_steps_val (nxt.headD 0, (sib :: auth).reverse) hstNext).conseq (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          have hnxt0 : nxt.headD 0 = nxt[0]'(by omega) := by cases nxt with | nil => simp at hlenNxt | cons _ _ => rfl
          have hbuf0 := hbuf6.2 0 (by omega)
          simp only [Nat.mul_zero, Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hbuf0
          have hdrop : (sib :: auth).reverse.drop h = [sib] := by
            simp [List.reverse_cons, hauth]
          have htot : BGS_OTREE_SIG_BASE + h + 1 = FTS_NODES := by
            unfold BGS_OTREE_SIG_BASE BGS_U FTS_NODES at *; omega
          refine ⟨hpc6,
            by rw [hnxt0]; exact hbuf0.1,
            by rw [hnxt0]; exact hbuf0.2.1,
            by rw [hnxt0]; exact hbuf0.2.2,
            by rw [hdrop, ← htot]; exact hsig6,
            by simp [hauth]; unfold BGS_U at hhr ⊢; omega,
            fun j hj => by
              rw [List.reverse_cons, List.getElem?_append_left (by simp [hauth]; exact hj)],
            hregs_s4_s6, hma_s4_s6, by simp, by simp⟩
        | succ rem'' =>
          have hlt : h + 1 < 6 := by unfold BGS_U at hhr; omega
          have hpc6 : s6.pc = SG_PC_sign_u_level := by
            simp only [s6, SymState.toState_pc, sgSymULvlNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs5_x8, hslt, hlt, decide_true, ↓reduceIte]
            decide
          have hs6_x8 : s6.getReg .x8 = BitVec.ofNat 64 (h + 1) := by
            simp only [s6, SymState.toState_getReg, sgSymULvlNext.res, RegFile.get, E.eval, BinOp.eval,
              hs5_x8, bv_ofNat_add]
          have hs6_x19 : s6.getReg .x19 = BitVec.ofNat 64 (idx / 2) := by
            simp only [s6, SymState.toState_getReg, sgSymULvlNext.res, RegFile.get, E.eval, BinOp.eval,
              hs5_x19, hsh1, bv_ofNat_shr (by omega : idx < 2 ^ 64)]
            simp
          have hrec := ih (h + 1) (idx / 2) nxt (sib :: auth) (prevSig ++ [sib]) s6
            (by omega) (by omega) hlenNxt (by rw [hpow_half] at hidx; omega)
            (by simp [hauth]) (by simp [hprev]; omega) hpc6
            (by rw [hregs_s4_s6 .x4 (by decide), hregs_s_s4_keep .x4 (by decide), hx4])
            hs6_x8
            (by rw [hregsNext .x9 (by decide), hregs5 .x9 (by decide), hs4_x9])
            (by rw [hregs_s4_s6 .x18 (by decide), hregs_s_s4_keep .x18 (by decide), hx18])
            hs6_x19 hbuf6 hnzNxt
            (TabsAt.of_getMem (fun a hal h1 h2 => by
              have hr : ∀ r' ∈ ((0x0050, 0x0c00) :: uPairMem), a.toNat < r'.1 ∨ r'.2 ≤ a.toNat := fun r' hr' => by
                simp only [uPairMem, List.mem_cons, List.not_mem_nil, or_false] at hr'
                rcases hr' with rfl | rfl | rfl | rfl <;> omega
              exact (hma_s4_s6 a hal (by omega) hr).trans (hma_s_s4 a hal (by omega) hr)) htab)
            (by simpa [Nat.add_assoc] using hsig6)
          refine (SimRun.steps_then hstNext hrec).conseq (by omega) ?_
          rintro t res c ⟨c', ⟨htpc, htr0, htr1, htr2, htsig, htlen, hta, hregs', hma', hst', hcy'⟩, _, rfl⟩ _
          have hdrop_eq : (prevSig ++ [sib]) ++ res.2.drop (h + 1) = prevSig ++ res.2.drop h := by
            have hgeth : res.2[h]'(by rw [htlen]; unfold BGS_U at hhr ⊢; omega) = sib := by
              have h1 := hta h (by omega)
              rw [List.getElem?_eq_getElem (by rw [htlen]; unfold BGS_U at hhr ⊢; omega),
                  List.reverse_cons, List.getElem?_append_right (by simp [hauth])] at h1
              simp [hauth] at h1
              exact h1
            rw [List.append_assoc]; congr 1
            have hcons : res.2[h]'(by rw [htlen]; unfold BGS_U at hhr ⊢; omega) :: res.2.drop (h + 1) = res.2.drop h :=
              List.cons_getElem_drop_succ
            rw [hgeth] at hcons
            simpa using hcons
          refine ⟨htpc, htr0, htr1, htr2, by rwa [← hdrop_eq], htlen, fun j hj => ?_,
            hregs_s4_s6.trans hregs' (fun _ h => h) (fun _ h => h),
            hma_s4_s6.trans hma',
            by simp [ExecCost.add]; omega,
            by simp [ExecCost.add]; omega⟩
          have h1 := hta j (by omega)
          rwa [List.reverse_cons, List.getElem?_append_left (by simp [hauth]; exact hj)] at h1)).conseq
            (by rw [hpow_half]; omega) ?_
    rintro t res cost ⟨s5, nxt, cPair, c2, ⟨cP, ⟨_, _, _, _, _, hstP, hcyP⟩, _, rfl⟩, _,
      ⟨htpc, htr0, htr1, htr2, htsig, htlen, hta, hregs2, hma2, hst2, hcy2⟩, _, rfl⟩ _
    refine ⟨htpc, htr0, htr1, htr2, htsig, htlen, hta,
      hregs_s_s4.trans hregs2 (fun _ h => h) (fun _ h => h),
      hma_s_s4.trans hma2,
      by simp only [ExecCost.add] at *; rw [hpow_half]; omega,
      by simp only [ExecCost.add, ORACLE_QUERY_RISCV_CYCLES] at *; rw [hpow_half]; omega⟩

/-! ============================================================================
    SECTION 5: Signature Block Update Bridge + `sign_hmsg_loop` + `sign_hwots_loop`
    ============================================================================ -/

/-- Unified signature preservation outside node slots `[lo, hi)` (directly implied by both
    `BgsTree.SigRegionPreserved` and `BuildTree.SigPreservedOutside`). -/
def SigOutsidePreserved (lo hi : Nat) (s t : MachineState) : Prop :=
  t.getMem 16#64 = s.getMem 16#64 ∧
  t.getMem 24#64 = s.getMem 24#64 ∧
  t.getMem (BitVec.ofNat 64 LAYOUT_SIG) = s.getMem (BitVec.ofNat 64 LAYOUT_SIG) ∧
  t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) = s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + 8)) ∧
  (∀ idx < TOTAL_NODES, (idx < lo ∨ hi ≤ idx) →
    t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx)) =
      s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx)) ∧
    t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8)) =
      s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8)) ∧
    (sigNarrow idx = false →
      (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) =
      (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8)))

private theorem SigPrefixInv.append_block {skSeed r : BitVec 128} {n k : Nat} {nodes extra : List Node}
    {s t : MachineState}
    (h : SigPrefixInv skSeed r n nodes s) (hnk : n + k ≤ TOTAL_NODES)
    (hlen : extra.length = k)
    (hpres : SigOutsidePreserved n (n + k) s t)
    (hextra : ∀ j (hj : j < extra.length), SigNodeAt t (n + j) extra[j]) :
    SigPrefixInv skSeed r (n + k) (nodes ++ extra) t := by
  refine ⟨hnk, hpres.1.trans h.hsk0, hpres.2.1.trans h.hsk1,
    hpres.2.2.1.trans h.hr0, hpres.2.2.2.1.trans h.hr1, ?_, by simp [h.hlen, hlen], ?_⟩
  · intro idx hlo hhi hw
    rw [(hpres.2.2.2.2 idx hhi (Or.inr hlo)).2.2 hw]
    exact h.hhiZero idx (by omega) hhi hw
  · intro idx hidx
    simp only [List.length_append, h.hlen, hlen] at hidx
    by_cases hlt : idx < n
    · have hget : (nodes ++ extra)[idx]'(by simp [h.hlen, hlen]; omega) =
          nodes[idx]'(by rw [h.hlen]; exact hlt) :=
        List.getElem_append_left (by rw [h.hlen]; exact hlt)
      rw [hget]
      have hp := hpres.2.2.2.2 idx (by omega) (Or.inl hlt)
      have ho := h.hnodes idx (by rw [h.hlen]; exact hlt)
      exact ⟨hp.1.trans ho.1, hp.2.1.trans ho.2.1, fun hw => (hp.2.2 hw).trans (ho.2.2.1 hw), ho.2.2.2⟩
    · have hget : (nodes ++ extra)[idx]'(by simp [h.hlen, hlen]; omega) =
          extra[idx - n]'(by omega) := by
        rw [List.getElem_append_right (by rw [h.hlen]; omega)]; simp [h.hlen]
      rw [hget]
      simpa [show n + (idx - n) = idx by omega] using hextra (idx - n) (by omega)

private theorem searchLoop_succ {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (fuel ctr : Nat) :
    searchLoop inputs decode (fuel + 1) ctr =
      (do
        let ans ← hQuery (inputs ctr)
        match decode ans with
        | some v => pure (some (ctr, v))
        | none => searchLoop inputs decode fuel (ctr + 1)) := rfl

private theorem searchLoop_zero {β : Type} (inputs : Nat → Query) (decode : BitVec 256 → Option β)
    (ctr : Nat) :
    searchLoop inputs decode 0 ctr = pure none := rfl

private def hmsgLoopClob : List Reg := [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12]

private def hmsgLoopMem : List (Nat × Nat) := [(0x1000, 0x1008), (0x1240, 0x1260)]

/-- Exact lockstep simulation of `sign_hmsg_loop` (`idx 35..47`) against
    `searchLoop (fun c => wireHMsg c r msg) decodeHMsg fuel ctr`. -/
private theorem signHMsg_loop
    (hCheckHMsg : ∀ (ans : BitVec 256) (s : MachineState),
      s.pc = SG_PC_bgs_check_hmsg →
      s.getMem ADDR_DIG = hMsgW0 ans →
      s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans →
      s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 35 ∧ c ≤ 35 ∧ Steps signImage s k c t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = (if (decodeHMsg ans).isSome then 1#64 else 0#64) ∧
        RegsPreserved [.x5, .x6, .x7, .x10] s t ∧ (∀ a, t.getMem a = s.getMem a))
    (r : BitVec 128) (msg : Message) :
    ∀ (fuel ctr : Nat) (s : MachineState),
      1 ≤ fuel → ctr + fuel = M_FTS →
      s.pc = SG_PC_sign_hmsg_loop →
      s.getReg .x8 = BitVec.ofNat 64 ctr →
      s.getReg .x9 = BitVec.ofNat 64 M_FTS →
      s.getReg .x18 = ADDR_HBUF →
      HbufHMsgTail r msg s →
      SimRun signImage s (searchLoop (fun c => wireHMsg c r msg) decodeHMsg fuel ctr) (50 * fuel)
        (fun t res cost =>
          cost.steps ≤ 50 * fuel ∧
          cost.cycles ≤ 180 * fuel ∧
          match res with
          | none => t.pc = SG_PC_sign_fail
          | some (ctrFts, gd) =>
              ∃ ans : BitVec 256,
                decodeHMsg ans = some gd ∧
                ctrFts < M_FTS ∧
                t.pc = SG_PC_sign_hmsg_ok ∧
                t.getReg .x8 = BitVec.ofNat 64 ctrFts ∧
                (∀ k < 4, t.getMem (ADDR_DIG + BitVec.ofNat 64 (8 * k)) = ans.extractLsb' (64 * k) 64) ∧
                RegsPreserved hmsgLoopClob s t ∧
                MemEqOutside hmsgLoopMem s t) := by
  have hsubPre : CodeAt signImage SG_PC_sign_hmsg_loop sgBlkHMsgPre := by
    simpa [sgBlkHMsgPre, SG_PC_sign_hmsg_loop] using
      CodeAt.sub codeAt_signTop 35 8 (by rw [signTopCode_len]; decide)
  have hsubChk : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 45)) sgBlkHMsgChk :=
    CodeAt.sub codeAt_signTop 45 1 (by rw [signTopCode_len]; decide)
  have hsubNext : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 46)) sgBlkHMsgNext :=
    CodeAt.sub codeAt_signTop 46 2 (by rw [signTopCode_len]; decide)
  have hecall : signTopCode[43]? = some 0x00000073#32 := rfl
  have hjal_chk : signTopCode[44]? = some 0x5b8000ef#32 := rfl
  have hsh32 : (32#64 : Word).toNat % 64 = 32 := rfl
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel' ih =>
    intro ctr s _ hcf hpc hx8 hx9 hx18 htail
    have hctr_lt : ctr < M_FTS := by omega
    have hctr_u32 : ctr < 2 ^ 32 := lt_trans hctr_lt (by unfold M_FTS FTS_CTR_BITS; decide)
    -- 1. sgBlkHMsgPre (8 steps)
    have hoblPre : sgSymHMsgPre.res.obligs s := by
      simp only [Result.obligs, sgSymHMsgPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
        hx18, BitVec.add_zero]
      decide
    have hstPre : Steps signImage s 8 8 _ :=
      symRun_reloc sgSymHMsgPre sgIndepHMsgPre hsubPre s hpc hoblPre
    set s1 := sgSymHMsgPre.res.st.toState s
      (sgSymHMsgPre.res.pc.eval s + (SG_PC_sign_hmsg_loop - 0x1000#64))
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 43) := by
      simp only [s1, SymState.toState_pc, sgSymHMsgPre.res, E.eval]
      exact bv_reloc_pc0 SG_PC_sign_hmsg_loop 0x20#64
    have hregs1 : RegsPreserved [.x5, .x10, .x11, .x12] s s1 := SymState.regsPreserved sgPresHMsgPre s _
    have hmem1_ne : ∀ a : Word, a ≠ ADDR_HBUF → s1.getMem a = s.getMem a := fun a hne => by
      simp only [s1, SymState.toState_getMem, sgSymHMsgPre.res, memEval, Addr.eval, E.eval,
        hx18, BitVec.add_zero, hne, ↓reduceIte]
    have hs1_x5 : s1.getReg .x5 = 0#64 := by simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval]
    have hs1_x10 : s1.getReg .x10 = ADDR_HBUF := by
      simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval, hx18]
    have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval]
    have hs1_x12 : s1.getReg .x12 = ADDR_DIG := by simp [s1, sgSymHMsgPre.res, RegFile.get, E.eval, ADDR_DIG]
    have hfEcall : fetch signImage s1 = some (.base .ECALL) := by
      rw [top_fetch_eq 43 _ hecall s1 hpc1, decode_ecall]
    have hvalid : hashArgumentsValid s1 = true :=
      hashArgumentsValid_of s1 ADDR_HBUF ADDR_DIG 1 hs1_x10 hs1_x11 hs1_x12
        le_rfl (by decide) (by decide) (by decide) (by decide)
    have hquery : hashInput s1 = wireHMsg ctr r msg := by
      rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl hs1_x10 hs1_x11 (by decide) (by decide)]
      unfold wireHMsg
      apply mkQuery_congr; intro j hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [s1, SymState.toState_getMem, sgSymHMsgPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hx18, hx8, hsh32, BitVec.add_zero, Nat.mul_zero,
          show BitVec.ofNat 64 0 = 0#64 from rfl, ↓reduceIte]
        exact pack_wireHMsg_w0 ctr hctr_u32
      · rw [hmem1_ne _ (by decide)]; exact htail.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.2.2
    have hPreHash := SimRun.steps_then hstPre (SimRun.of_hash hfEcall hs1_x5 hvalid hquery)
    rw [searchLoop_succ]
    refine (SimRun.bind hPreHash
      (m₂ := 40 + 50 * fuel')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Nat × GoodDigest)) (c : ExecCost) =>
        c.steps ≤ 40 + 50 * fuel' ∧
        c.cycles ≤ 40 + 180 * fuel' ∧
        match res with
        | none => t.pc = SG_PC_sign_fail
        | some (ctrFts, gd) =>
            ∃ ans : BitVec 256,
              decodeHMsg ans = some gd ∧
              ctrFts < M_FTS ∧
              t.pc = SG_PC_sign_hmsg_ok ∧
              t.getReg .x8 = BitVec.ofNat 64 ctrFts ∧
              (∀ k < 4, t.getMem (ADDR_DIG + BitVec.ofNat 64 (8 * k)) = ans.extractLsb' (64 * k) 64) ∧
              RegsPreserved hmsgLoopClob s t ∧
              MemEqOutside hmsgLoopMem s t)
      (fun sH ans c1 ⟨_, ⟨hsH, _⟩, _, _⟩ _ => by
        subst hsH
        have hpcH : (writeHash s1 ans).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 44) := by
          rw [writeHash_pc, hpc1, BitVec.add_assoc]; rfl
        have hwOut := writeHash_getMem_words s1 ans
        rw [hs1_x12] at hwOut
        -- 2. jal ra, bgs_check_hmsg (1 step) + hCheckHMsg
        have hfJal : fetch signImage (writeHash s1 ans) = some (.base (.JAL .x1 0x5b8#21)) := by
          rw [top_fetch_eq 44 _ hjal_chk _ hpcH, decode_jal_check_hmsg]
        have hstJal := Steps.of_jal_ra hfJal
        set s2 := ((writeHash s1 ans).setReg .x1 ((writeHash s1 ans).pc + 4#64)).setPC
          ((writeHash s1 ans).pc + signExtend21 0x5b8#21)
        have hpc2 : s2.pc = SG_PC_bgs_check_hmsg := by
          change (writeHash s1 ans).pc + signExtend21 0x5b8#21 = _; rw [hpcH]; decide
        have hs2_ra : s2.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 45) := by
          dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpcH]; decide
        have hs2_mem : ∀ a, s2.getMem a = (writeHash s1 ans).getMem a := fun a => by
          dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
        obtain ⟨kC, cC, s3, hkC, hcC, hstC, hpc3, hs3_10, hregs3, hmem3⟩ :=
          hCheckHMsg ans s2 hpc2
            (by rw [hs2_mem, hwOut.1]; rfl)
            (by rw [hs2_mem, hwOut.2.2.1]; rfl)
            (by rw [hs2_mem, hwOut.2.2.2]; rfl)
        have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 45) := by
          rw [hpc3, hs2_ra]; decide
        -- 3. sgBlkHMsgChk (1 step)
        have hstChk : Steps signImage s3 1 1 _ :=
          symRun_reloc sgSymHMsgChk sgIndepHMsgChk hsubChk s3 hpc3' trivial
        set s4 := sgSymHMsgChk.res.st.toState s3
          (sgSymHMsgChk.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 45) - 0x1000#64))
        have hregs4 : RegsPreserved [] s3 s4 := SymState.regsPreserved sgPresHMsgChk s3 _
        have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil sgMemNilHMsgChk s3 _
        have hregs_s_s4 : RegsPreserved hmsgLoopClob s s4 := by
          have r1 : RegsPreserved [.x5, .x10, .x11, .x12] s (writeHash s1 ans) :=
            hregs1.trans (writeHash_regsPreserved [] s1 ans) (fun _ h => h) (by simp)
          have r2 : RegsPreserved [.x1] (writeHash s1 ans) s2 :=
            (setReg_regsPreserved (by decide) _ _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          have r12 : RegsPreserved [.x1, .x5, .x10, .x11, .x12] s s2 :=
            r1.trans r2 (by decide) (by decide)
          have r13 : RegsPreserved hmsgLoopClob s s3 := r12.trans hregs3 (by decide) (by decide)
          exact r13.trans hregs4 (fun _ h => h) (by simp)
        have hmem_s_s4 : MemEqOutside hmsgLoopMem s s4 := by
          intro a ha
          have h0 := ha (0x1000, 0x1008) (by simp [hmsgLoopMem])
          have h1 := ha (0x1240, 0x1260) (by simp [hmsgLoopMem])
          rw [hmem4 a, hmem3 a, hs2_mem a,
              writeHash_getMem_ne s1 ans a
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_DIG] at h1)
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_DIG] at h1)
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_DIG] at h1)
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_DIG] at h1),
              hmem1_ne a (by intro h; rw [h] at h0; simp [ADDR_HBUF] at h0)]
        have hStepChk : Steps signImage (writeHash s1 ans) (1 + kC + 1) (1 + cC + 1) s4 :=
          Steps.of_eq ((hstJal.trans hstC).trans hstChk) (by omega) (by omega)
        have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 ctr := by
          rw [hregs3 .x8 (by decide)]
          dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            writeHash_getReg, hregs1 .x8 (by decide), hx8]
        have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 ctr := by rw [hregs4 .x8 (by simp), hs3_8]
        cases hdec : decodeHMsg ans with
        | some gd =>
          rw [hdec] at hs3_10
          have hs3_10' : s3.getReg .x10 = 1#64 := by simpa using hs3_10
          have hpc4 : s4.pc = SG_PC_sign_hmsg_ok := by
            simp only [s4, SymState.toState_pc, sgSymHMsgChk.res, E.eval, CmpOp.eval, hs3_10',
              show (1#64 != 0#64) = true by decide, ↓reduceIte]
            decide
          refine (SimRun.of_steps_val (some (ctr, gd)) hStepChk).conseq (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          refine ⟨by dsimp; omega, by dsimp; omega, ans, hdec, hctr_lt, hpc4, hs4_8, ?_,
            hregs_s_s4, hmem_s_s4⟩
          intro k hk
          rw [hmem4, hmem3, hs2_mem]
          interval_cases k
          · simpa using hwOut.1
          · exact hwOut.2.1
          · exact hwOut.2.2.1
          · exact hwOut.2.2.2
        | none =>
          rw [hdec] at hs3_10
          have hs3_10' : s3.getReg .x10 = 0#64 := by simpa using hs3_10
          have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 46) := by
            simp only [s4, SymState.toState_pc, sgSymHMsgChk.res, E.eval, CmpOp.eval, hs3_10',
              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 45)) 4#64
          -- 4. sgBlkHMsgNext (2 steps)
          have hstNext : Steps signImage s4 2 2 _ :=
            symRun_reloc sgSymHMsgNext sgIndepHMsgNext hsubNext s4 hpc4 trivial
          set s5 := sgSymHMsgNext.res.st.toState s4
            (sgSymHMsgNext.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
          have hregs5 : RegsPreserved [.x8] s4 s5 := SymState.regsPreserved sgPresHMsgNext s4 _
          have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil sgMemNilHMsgNext s4 _
          have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 M_FTS := by rw [hregs_s_s4 .x9 (by decide), hx9]
          have hslt : BitVec.slt (BitVec.ofNat 64 ctr + 1#64) (BitVec.ofNat 64 M_FTS) =
              decide (ctr + 1 < M_FTS) := by
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
            exact bv_ofNat_slt (by unfold M_FTS FTS_CTR_BITS at hcf; omega)
              (by unfold M_FTS FTS_CTR_BITS; decide)
          have hStepNext : Steps signImage (writeHash s1 ans) (1 + kC + 1 + 2) (1 + cC + 1 + 2) s5 :=
            Steps.of_eq (hStepChk.trans hstNext) (by omega) (by omega)
          cases fuel' with
          | zero =>
            have hge : ¬ (ctr + 1 < M_FTS) := by omega
            have hpc5 : s5.pc = SG_PC_sign_fail := by
              simp only [s5, SymState.toState_pc, sgSymHMsgNext.res, E.eval, CmpOp.eval, BinOp.eval,
                hs4_8, hs4_9, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
              decide
            rw [searchLoop_zero]
            refine (SimRun.of_steps_val none hStepNext).conseq (by omega) ?_
            rintro t res c ⟨rfl, rfl, rfl⟩ _
            exact ⟨by dsimp; omega, by dsimp; omega, hpc5⟩
          | succ fuel'' =>
            have hlt : ctr + 1 < M_FTS := by omega
            have hpc5 : s5.pc = SG_PC_sign_hmsg_loop := by
              simp only [s5, SymState.toState_pc, sgSymHMsgNext.res, E.eval, CmpOp.eval, BinOp.eval,
                hs4_8, hs4_9, hslt, hlt, decide_true, ↓reduceIte]
              decide
            have hregs_s_s5 : RegsPreserved hmsgLoopClob s s5 :=
              hregs_s_s4.trans hregs5 (fun _ h => h) (by decide)
            have hmem_s_s5 : MemEqOutside hmsgLoopMem s s5 :=
              hmem_s_s4.trans (fun a _ => hmem5 a)
            have hkeep_hbuf : ∀ off ∈ ([8#64, 16#64, 24#64, 32#64, 40#64, 48#64, 56#64] : List Word),
                s5.getMem (ADDR_HBUF + off) = s.getMem (ADDR_HBUF + off) := fun off hoff => by
              apply hmem_s_s5
              intro rng hrng
              simp only [List.mem_cons, List.not_mem_nil, or_false, hmsgLoopMem] at hoff hrng
              rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (rcases hrng with rfl | rfl <;> simp [ADDR_HBUF])
            have htail5 : HbufHMsgTail r msg s5 :=
              ⟨by rw [hkeep_hbuf 8#64 (by simp)]; exact htail.1,
               by rw [hkeep_hbuf 16#64 (by simp)]; exact htail.2.1,
               by rw [hkeep_hbuf 24#64 (by simp)]; exact htail.2.2.1,
               by rw [hkeep_hbuf 32#64 (by simp)]; exact htail.2.2.2.1,
               by rw [hkeep_hbuf 40#64 (by simp)]; exact htail.2.2.2.2.1,
               by rw [hkeep_hbuf 48#64 (by simp)]; exact htail.2.2.2.2.2.1,
               by rw [hkeep_hbuf 56#64 (by simp)]; exact htail.2.2.2.2.2.2⟩
            have hrec := ih (ctr + 1) s5 (by omega) (by omega) hpc5
              (by simp only [s5, SymState.toState_getReg, sgSymHMsgNext.res, RegFile.get, E.eval, BinOp.eval,
                    hs4_8, bv_ofNat_add])
              (by rw [hregs_s_s5 .x9 (by decide), hx9])
              (by rw [hregs_s_s5 .x18 (by decide), hx18])
              htail5
            refine (SimRun.steps_then hStepNext hrec).conseq (by omega) ?_
            rintro t res c ⟨c', ⟨hst', hcy', hmatch⟩, _, rfl⟩ _
            refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, ?_⟩
            cases res with
            | none => exact hmatch
            | some p =>
              rcases hmatch with ⟨ans', hdec', hlt', hpc', ht8, hdig', hregs', hmem'⟩
              exact ⟨ans', hdec', hlt', hpc', ht8, hdig',
                hregs_s_s5.trans hregs' (fun _ h => h) (fun _ h => h),
                hmem_s_s5.trans hmem'⟩)).conseq (by omega) ?_
    rintro t res cost ⟨sH, ans, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨?_, ?_, hmatch⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, blocks_wireHMsg, ORACLE_QUERY_RISCV_CYCLES, Nat.one_mul] at *; omega

private def hwotsLoopClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x8, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31]

private def hwotsLoopMem : List (Nat × Nat) := [(0x1000, 0x1008), (0x1200, 0x1220), (0x1300, 0x1318)]

/-- Exact lockstep simulation of `sign_hwots_loop` (`idx 205..220`) against
    `searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) fuel ctr`. -/
private theorem signHWots_loop
    (hDecodeWots : ∀ (l : Nat) (_hl : l < D_LAYERS) (ans : BitVec 256) (s : MachineState),
      s.pc = SG_PC_decode_wots →
      s.getReg .x10 = BitVec.ofNat 64 l →
      HtParamsTableAt s →
      s.getMem ADDR_HOUT = ans.extractLsb' 0 64 →
      s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 186 ∧ c ≤ 324 ∧ Steps signImage s k c t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        (match decodeWots l ans with
         | some v => t.getReg .x10 = 1#64 ∧
             ∀ i : Fin 23, i.val < htL l →
               (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (v i).val
         | none => t.getReg .x10 = 0#64) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(0x1300, 0x1318)] s t)
    (l tree leaf : Nat) (curRoot : Node)
    (hl : l < D_LAYERS) (hlf : leaf < 1024) :
    ∀ (fuel ctr : Nat) (s : MachineState),
      1 ≤ fuel → ctr + fuel = htMaxCtr l →
      s.pc = SG_PC_sign_hwots_loop →
      s.getReg .x3 = BitVec.ofNat 64 l →
      s.getReg .x8 = BitVec.ofNat 64 ctr →
      s.getReg .x9 = packHWotsBase l leaf curRoot →
      s.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) →
      HtParamsTableAt s →
      HbufHWotsTail tree curRoot s →
      SimRun signImage s
        (searchLoop (fun c => wireHWots l tree leaf c curRoot) (decodeWots l) fuel ctr)
        (210 * fuel)
        (fun t res cost =>
          cost.steps ≤ 210 * fuel ∧
          cost.cycles ≤ 480 * fuel ∧
          match res with
          | none => t.pc = SG_PC_sign_fail
          | some (ctrL, vHt) =>
              ctrL < htMaxCtr l ∧
              t.pc = SG_PC_sign_hwots_ok ∧
              t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
              RegsPreserved hwotsLoopClob s t ∧
              MemEqOutside hwotsLoopMem s t ∧
              (∀ ci < htL l, htVf vHt ci ≤ htW l - 1) ∧
              (∀ i : Fin 23, i.val < htL l →
                (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (vHt i).val)) := by
  have hsubPre : CodeAt signImage SG_PC_sign_hwots_loop sgBlkHWotsPre := by
    simpa [sgBlkHWotsPre, SG_PC_sign_hwots_loop] using
      CodeAt.sub codeAt_signTop 205 9 (by rw [signTopCode_len]; decide)
  have hsubArg : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 215)) sgBlkHWotsArg :=
    CodeAt.sub codeAt_signTop 215 1 (by rw [signTopCode_len]; decide)
  have hsubChk : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 217)) sgBlkHWotsChk :=
    CodeAt.sub codeAt_signTop 217 1 (by rw [signTopCode_len]; decide)
  have hsubNext : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 218)) sgBlkHWotsNext :=
    CodeAt.sub codeAt_signTop 218 2 (by rw [signTopCode_len]; decide)
  have hsubFail : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 220)) sgBlkHWotsFail :=
    CodeAt.sub codeAt_signTop 220 1 (by rw [signTopCode_len]; decide)
  have hecall : signTopCode[214]? = some 0x00000073#32 := rfl
  have hjal_dw : signTopCode[216]? = some 0x454000ef#32 := rfl
  have hsh24 : (24#64 : Word).toNat % 64 = 24 := rfl
  have hmax_le : htMaxCtr l ≤ 2 ^ 24 := by
    unfold htMaxCtr htCtrBits; decide
  intro fuel
  induction fuel with
  | zero => intro _ _ h1; omega
  | succ fuel' ih =>
    intro ctr s _ hcf hpc hx3 hx8 hx9 hx21 hht htail
    have hctr_lt : ctr < htMaxCtr l := by omega
    have hctr_u24 : ctr < 2 ^ 24 := lt_of_lt_of_le hctr_lt hmax_le
    -- 1. sgBlkHWotsPre (9 steps)
    have hstPre : Steps signImage s 9 9 _ :=
      symRun_reloc sgSymHWotsPre sgIndepHWotsPre hsubPre s hpc trivial
    set s1 := sgSymHWotsPre.res.st.toState s
      (sgSymHWotsPre.res.pc.eval s + (SG_PC_sign_hwots_loop - 0x1000#64))
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 214) := by
      simp only [s1, SymState.toState_pc, sgSymHWotsPre.res, E.eval]
      exact bv_reloc_pc0 SG_PC_sign_hwots_loop 0x24#64
    have hregs1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s1 := SymState.regsPreserved sgPresHWotsPre s _
    have hmem1_ne : ∀ a : Word, a ≠ ADDR_HBUF → s1.getMem a = s.getMem a := fun a hne => by
      simp only [s1, SymState.toState_getMem, sgSymHWotsPre.res, memEval, Addr.eval, E.eval,
        show (0x1000#64 : Word) = ADDR_HBUF from rfl, hne, ↓reduceIte]
    have hs1_x5 : s1.getReg .x5 = 0#64 := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval]
    have hs1_x10 : s1.getReg .x10 = ADDR_HBUF := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval, ADDR_HBUF]
    have hs1_x11 : s1.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval]
    have hs1_x12 : s1.getReg .x12 = ADDR_HOUT := by simp [s1, sgSymHWotsPre.res, RegFile.get, E.eval, ADDR_HOUT]
    have hfEcall : fetch signImage s1 = some (.base .ECALL) := by
      rw [top_fetch_eq 214 _ hecall s1 hpc1, decode_ecall]
    have hvalid : hashArgumentsValid s1 = true :=
      hashArgumentsValid_of s1 ADDR_HBUF ADDR_HOUT 1 hs1_x10 hs1_x11 hs1_x12
        le_rfl (by decide) (by decide) (by decide) (by decide)
    have hquery : hashInput s1 = wireHWots l tree leaf ctr curRoot := by
      rw [hashInput_eq_mkQuery s1 ADDR_HBUF 1 le_rfl hs1_x10 hs1_x11 (by decide) (by decide)]
      unfold wireHWots
      apply mkQuery_congr; intro j hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [s1, SymState.toState_getMem, sgSymHWotsPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
          hx8, hx9, hsh24, ADDR_HBUF, BitVec.add_zero, Nat.mul_zero, ↓reduceIte]
        exact pack_wireHWots_w0 l leaf ctr curRoot hl hlf hctr_u24
      · rw [hmem1_ne _ (by decide)]; exact htail.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.2.1
      · rw [hmem1_ne _ (by decide)]; exact htail.2.2.2.2.2.2
    have hPreHash := SimRun.steps_then hstPre (SimRun.of_hash hfEcall hs1_x5 hvalid hquery)
    rw [searchLoop_succ]
    refine (SimRun.bind hPreHash
      (m₂ := 196 + 210 * fuel')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Nat × WotsDigits)) (c : ExecCost) =>
        c.steps ≤ 196 + 210 * fuel' ∧
        c.cycles ≤ 334 + 480 * fuel' ∧
        match res with
        | none => t.pc = SG_PC_sign_fail
        | some (ctrL, vHt) =>
            ctrL < htMaxCtr l ∧
            t.pc = SG_PC_sign_hwots_ok ∧
            t.getReg .x8 = BitVec.ofNat 64 ctrL ∧
            RegsPreserved hwotsLoopClob s t ∧
            MemEqOutside hwotsLoopMem s t ∧
            (∀ ci < htL l, htVf vHt ci ≤ htW l - 1) ∧
            (∀ i : Fin 23, i.val < htL l →
              (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (vHt i).val))
      (fun sH wAns c1 ⟨_, ⟨hsH, _⟩, _, _⟩ _ => by
        subst hsH
        have hpcH : (writeHash s1 wAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 215) := by
          rw [writeHash_pc, hpc1, BitVec.add_assoc]; rfl
        have hwOut := writeHash_getMem_words s1 wAns
        rw [hs1_x12] at hwOut
        -- 2. sgBlkHWotsArg (1 step): mv a0, gp
        have hstArg : Steps signImage (writeHash s1 wAns) 1 1 _ :=
          symRun_reloc sgSymHWotsArg sgIndepHWotsArg hsubArg (writeHash s1 wAns) hpcH trivial
        set s2a := sgSymHWotsArg.res.st.toState (writeHash s1 wAns)
          (sgSymHWotsArg.res.pc.eval (writeHash s1 wAns) + (0x1000#64 + BitVec.ofNat 64 (4 * 215) - 0x1000#64))
        have hpc2a : s2a.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 216) := by
          simp only [s2a, SymState.toState_pc, sgSymHWotsArg.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 215)) 4#64
        have hregs2a : RegsPreserved [.x10] (writeHash s1 wAns) s2a := SymState.regsPreserved sgPresHWotsArg _ _
        have hmem2a : ∀ a, s2a.getMem a = (writeHash s1 wAns).getMem a := SymState.memEq_of_nil sgMemNilHWotsArg _ _
        have hs2a_a0 : s2a.getReg .x10 = BitVec.ofNat 64 l := by
          simp only [s2a, SymState.toState_getReg, sgSymHWotsArg.res, RegFile.get, E.eval]
          rw [writeHash_getReg, hregs1 .x3 (by decide), hx3]
        -- 3. jal ra, decode_wots (1 step) + hDecodeWots
        have hfJal : fetch signImage s2a = some (.base (.JAL .x1 0x454#21)) := by
          rw [top_fetch_eq 216 _ hjal_dw s2a hpc2a, decode_jal_decode_wots]
        have hstJal := Steps.of_jal_ra hfJal
        set s2 := (s2a.setReg .x1 (s2a.pc + 4#64)).setPC (s2a.pc + signExtend21 0x454#21)
        have hpc2 : s2.pc = SG_PC_decode_wots := by
          change s2a.pc + signExtend21 0x454#21 = _; rw [hpc2a]; decide
        have hs2_ra : s2.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 217) := by
          dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc2a]; decide
        have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 l := by
          dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2a_a0]
        have hs2_mem : ∀ a, s2.getMem a = (writeHash s1 wAns).getMem a := fun a => by
          dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2a a]
        have hht2 : HtParamsTableAt s2 := by
          have hkeep_ht : ∀ a : Word, 0x2c00 ≤ a.toNat → s2.getMem a = s.getMem a := fun a ha => by
            rw [hs2_mem a,
                writeHash_getMem_ne s1 wAns a
                  (by rw [hs1_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha)
                  (by rw [hs1_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha)
                  (by rw [hs1_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha)
                  (by rw [hs1_x12]; intro h; rw [h] at ha; simp [ADDR_HOUT] at ha),
                hmem1_ne a (by intro h; rw [h] at ha; simp [ADDR_HBUF] at ha)]
          intro j hj
          have hbase_ge : ∀ off : Nat, off ≤ 72 →
              0x2c00 ≤ (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 off).toNat := fun off hoff => by
            rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_of_lt (by omega)]; omega
          have horig := hht j hj
          have h0 : 0x2c00 ≤ (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * j)).toNat := by
            simpa using hbase_ge 0 (by decide)
          exact ⟨(hkeep_ht _ h0).trans horig.1,
                 (hkeep_ht _ (hbase_ge 8 (by decide))).trans horig.2.1,
                 (hkeep_ht _ (hbase_ge 16 (by decide))).trans horig.2.2.1,
                 (hkeep_ht _ (hbase_ge 24 (by decide))).trans horig.2.2.2.1,
                 (hkeep_ht _ (hbase_ge 32 (by decide))).trans horig.2.2.2.2.1,
                 (hkeep_ht _ (hbase_ge 40 (by decide))).trans horig.2.2.2.2.2.1,
                 (hkeep_ht _ (hbase_ge 48 (by decide))).trans horig.2.2.2.2.2.2.1,
                 (hkeep_ht _ (hbase_ge 56 (by decide))).trans horig.2.2.2.2.2.2.2.1,
                 (hkeep_ht _ (hbase_ge 64 (by decide))).trans horig.2.2.2.2.2.2.2.2.1,
                 (hkeep_ht _ (hbase_ge 72 (by decide))).trans horig.2.2.2.2.2.2.2.2.2⟩
        obtain ⟨kDw, cDw, s3, hkDw, hcDw, hstDw, hpc3, hdec3, hregs3, hmem3⟩ :=
          hDecodeWots l hl wAns s2 hpc2 hs2_a0 hht2
            (by rw [hs2_mem, hwOut.1]) (by rw [hs2_mem, hwOut.2.1])
        have hpc3' : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 217) := by
          rw [hpc3, hs2_ra]; decide
        -- 4. sgBlkHWotsChk (1 step)
        have hstChk : Steps signImage s3 1 1 _ :=
          symRun_reloc sgSymHWotsChk sgIndepHWotsChk hsubChk s3 hpc3' trivial
        set s4 := sgSymHWotsChk.res.st.toState s3
          (sgSymHWotsChk.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 217) - 0x1000#64))
        have hregs4 : RegsPreserved [] s3 s4 := SymState.regsPreserved sgPresHWotsChk s3 _
        have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil sgMemNilHWotsChk s3 _
        have hregs_s_s4 : RegsPreserved hwotsLoopClob s s4 := by
          have r1 : RegsPreserved [.x5, .x6, .x10, .x11, .x12] s s2a :=
            (hregs1.trans (writeHash_regsPreserved [] s1 wAns) (fun _ h => h) (by simp)).trans
              hregs2a (fun _ h => h) (by decide)
          have r2 : RegsPreserved [.x1] s2a s2 :=
            (setReg_regsPreserved (by decide) s2a _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
          have r12 : RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12] s s2 :=
            r1.trans r2 (by decide) (by decide)
          exact (r12.trans hregs3 (by decide) (by decide)).trans hregs4 (fun _ h => h) (by simp)
        have hmem_s_s4 : MemEqOutside hwotsLoopMem s s4 := by
          intro a ha
          have h0 := ha (0x1000, 0x1008) (by simp [hwotsLoopMem])
          have h1 := ha (0x1200, 0x1220) (by simp [hwotsLoopMem])
          have h2 := ha (0x1300, 0x1318) (by simp [hwotsLoopMem])
          rw [hmem4 a, hmem3 a (fun rng hrng => by simp at hrng; subst hrng; exact h2), hs2_mem a,
              writeHash_getMem_ne s1 wAns a
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1)
                (by rw [hs1_x12]; intro h; rw [h] at h1; simp [ADDR_HOUT] at h1),
              hmem1_ne a (by intro h; rw [h] at h0; simp [ADDR_HBUF] at h0)]
        have hStepDwChk : Steps signImage (writeHash s1 wAns) (1 + 1 + kDw + 1) (1 + 1 + cDw + 1) s4 :=
          Steps.of_eq (((hstArg.trans hstJal).trans hstDw).trans hstChk) (by omega) (by omega)
        have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 ctr := by
          rw [hregs3 .x8 (by decide)]
          dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
            hregs2a .x8 (by decide), writeHash_getReg, hregs1 .x8 (by decide), hx8]
        have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 ctr := by rw [hregs4 .x8 (by simp), hs3_8]
        cases hdw : decodeWots l wAns with
        | some vHt =>
          rw [hdw] at hdec3
          rcases hdec3 with ⟨hs3_10, hdig3⟩
          have hpc4 : s4.pc = SG_PC_sign_hwots_ok := by
            simp only [s4, SymState.toState_pc, sgSymHWotsChk.res, E.eval, CmpOp.eval, hs3_10,
              show (1#64 != 0#64) = true by decide, ↓reduceIte]
            decide
          refine (SimRun.of_steps_val (some (ctr, vHt)) hStepDwChk).conseq (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          refine ⟨by dsimp; omega, by dsimp; omega, hctr_lt, hpc4, hs4_8, hregs_s_s4, hmem_s_s4,
            fun ci hci => ?_, fun i hi => by unfold MachineState.getByte; rw [hmem4]; exact hdig3 i hi⟩
          have hci23 : ci < 23 := lt_of_lt_of_le hci (by unfold D_LAYERS at hl; interval_cases l <;> decide)
          simp only [htVf, hci23, ↓reduceDIte]
          have hd_lt := (decodeWots_valid hdw).1 ⟨ci, hci23⟩
          omega
        | none =>
          rw [hdw] at hdec3
          have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 218) := by
            simp only [s4, SymState.toState_pc, sgSymHWotsChk.res, E.eval, CmpOp.eval, hdec3,
              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 217)) 4#64
          -- 5. sgBlkHWotsNext (2 steps)
          have hstNext : Steps signImage s4 2 2 _ :=
            symRun_reloc sgSymHWotsNext sgIndepHWotsNext hsubNext s4 hpc4 trivial
          set s5 := sgSymHWotsNext.res.st.toState s4
            (sgSymHWotsNext.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 218) - 0x1000#64))
          have hregs5 : RegsPreserved [.x8] s4 s5 := SymState.regsPreserved sgPresHWotsNext s4 _
          have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil sgMemNilHWotsNext s4 _
          have hs4_21 : s4.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) := by
            rw [hregs_s_s4 .x21 (by decide), hx21]
          have hslt : BitVec.slt (BitVec.ofNat 64 ctr + 1#64) (BitVec.ofNat 64 (htMaxCtr l)) =
              decide (ctr + 1 < htMaxCtr l) := by
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
            exact bv_ofNat_slt (by omega) (by omega)
          cases fuel' with
          | zero =>
            have hge : ¬ (ctr + 1 < htMaxCtr l) := by omega
            have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 220) := by
              simp only [s5, SymState.toState_pc, sgSymHWotsNext.res, E.eval, CmpOp.eval, BinOp.eval,
                hs4_8, hs4_21, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 218)) 8#64
            have hstFailJ : Steps signImage s5 1 1 _ :=
              symRun_reloc sgSymHWotsFail sgIndepHWotsFail hsubFail s5 hpc5 trivial
            set s6 := sgSymHWotsFail.res.st.toState s5
              (sgSymHWotsFail.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 220) - 0x1000#64))
            have hpc6 : s6.pc = SG_PC_sign_fail := by
              simp only [s6, SymState.toState_pc, sgSymHWotsFail.res, E.eval]; decide
            have hStepFail : Steps signImage (writeHash s1 wAns) (1 + 1 + kDw + 1 + 2 + 1) (1 + 1 + cDw + 1 + 2 + 1) s6 :=
              Steps.of_eq ((hStepDwChk.trans hstNext).trans hstFailJ) (by omega) (by omega)
            rw [searchLoop_zero]
            refine (SimRun.of_steps_val none hStepFail).conseq (by omega) ?_
            rintro t res c ⟨rfl, rfl, rfl⟩ _
            exact ⟨by dsimp; omega, by dsimp; omega, hpc6⟩
          | succ fuel'' =>
            have hlt : ctr + 1 < htMaxCtr l := by omega
            have hpc5 : s5.pc = SG_PC_sign_hwots_loop := by
              simp only [s5, SymState.toState_pc, sgSymHWotsNext.res, E.eval, CmpOp.eval, BinOp.eval,
                hs4_8, hs4_21, hslt, hlt, decide_true, ↓reduceIte]
              decide
            have hregs_s_s5 : RegsPreserved hwotsLoopClob s s5 :=
              hregs_s_s4.trans hregs5 (fun _ h => h) (by decide)
            have hmem_s_s5 : MemEqOutside hwotsLoopMem s s5 :=
              hmem_s_s4.trans (fun a _ => hmem5 a)
            have hht5 : HtParamsTableAt s5 := by
              have hkeep_ht : ∀ a : Word, 0x2c00 ≤ a.toNat → s5.getMem a = s.getMem a := fun a ha =>
                hmem_s_s5 a (fun r' hr' => by
                  simp [hwotsLoopMem] at hr'; rcases hr' with rfl | rfl | rfl <;> (right; omega))
              intro j hj
              have hbase_ge : ∀ off : Nat, off ≤ 72 →
                  0x2c00 ≤ (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 off).toNat := fun off hoff => by
                rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 by rfl, bv_ofNat_add, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega)]; omega
              have horig := hht j hj
              have h0 : 0x2c00 ≤ (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * j)).toNat := by
                simpa using hbase_ge 0 (by decide)
              exact ⟨(hkeep_ht _ h0).trans horig.1,
                     (hkeep_ht _ (hbase_ge 8 (by decide))).trans horig.2.1,
                     (hkeep_ht _ (hbase_ge 16 (by decide))).trans horig.2.2.1,
                     (hkeep_ht _ (hbase_ge 24 (by decide))).trans horig.2.2.2.1,
                     (hkeep_ht _ (hbase_ge 32 (by decide))).trans horig.2.2.2.2.1,
                     (hkeep_ht _ (hbase_ge 40 (by decide))).trans horig.2.2.2.2.2.1,
                     (hkeep_ht _ (hbase_ge 48 (by decide))).trans horig.2.2.2.2.2.2.1,
                     (hkeep_ht _ (hbase_ge 56 (by decide))).trans horig.2.2.2.2.2.2.2.1,
                     (hkeep_ht _ (hbase_ge 64 (by decide))).trans horig.2.2.2.2.2.2.2.2.1,
                     (hkeep_ht _ (hbase_ge 72 (by decide))).trans horig.2.2.2.2.2.2.2.2.2⟩
            have hkeep_hbuf : ∀ off ∈ ([8#64, 16#64, 24#64, 32#64, 40#64, 48#64, 56#64] : List Word),
                s5.getMem (ADDR_HBUF + off) = s.getMem (ADDR_HBUF + off) := fun off hoff => by
              apply hmem_s_s5
              intro rng hrng
              simp only [List.mem_cons, List.not_mem_nil, or_false, hwotsLoopMem] at hoff hrng
              rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (rcases hrng with rfl | rfl | rfl <;> simp [ADDR_HBUF])
            have htail5 : HbufHWotsTail tree curRoot s5 :=
              ⟨by rw [hkeep_hbuf 8#64 (by simp)]; exact htail.1,
               by rw [hkeep_hbuf 16#64 (by simp)]; exact htail.2.1,
               by rw [hkeep_hbuf 24#64 (by simp)]; exact htail.2.2.1,
               by rw [hkeep_hbuf 32#64 (by simp)]; exact htail.2.2.2.1,
               by rw [hkeep_hbuf 40#64 (by simp)]; exact htail.2.2.2.2.1,
               by rw [hkeep_hbuf 48#64 (by simp)]; exact htail.2.2.2.2.2.1,
               by rw [hkeep_hbuf 56#64 (by simp)]; exact htail.2.2.2.2.2.2⟩
            have hStepNext : Steps signImage (writeHash s1 wAns) (1 + 1 + kDw + 1 + 2) (1 + 1 + cDw + 1 + 2) s5 :=
              Steps.of_eq (hStepDwChk.trans hstNext) (by omega) (by omega)
            have hrec := ih (ctr + 1) s5 (by omega) (by omega) hpc5
              (by rw [hregs_s_s5 .x3 (by decide), hx3])
              (by simp only [s5, SymState.toState_getReg, sgSymHWotsNext.res, RegFile.get, E.eval, BinOp.eval,
                    hs4_8, bv_ofNat_add])
              (by rw [hregs_s_s5 .x9 (by decide), hx9])
              (by rw [hregs_s_s5 .x21 (by decide), hx21])
              hht5 htail5
            refine (SimRun.steps_then hStepNext hrec).conseq (by omega) ?_
            rintro t res c ⟨c', ⟨hst', hcy', hmatch⟩, _, rfl⟩ _
            refine ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, ?_⟩
            cases res with
            | none => exact hmatch
            | some p =>
              rcases hmatch with ⟨hplt, hpc_t, ht8, hregs_t, hmem_t, hlt_t, hdig_t⟩
              exact ⟨hplt, hpc_t, ht8,
                hregs_s_s5.trans hregs_t (fun _ h => h) (fun _ h => h),
                hmem_s_s5.trans hmem_t, hlt_t, hdig_t⟩)).conseq (by omega) ?_
    rintro t res cost ⟨sH, wAns, c1, c2, ⟨cH, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch⟩, _, rfl⟩ _
    refine ⟨?_, ?_, hmatch⟩
    · simp only [ExecCost.add] at *; omega
    · simp only [ExecCost.add, blocks_wireHWots, ORACLE_QUERY_RISCV_CYCLES, Nat.one_mul] at *; omega

/-! ============================================================================
    SECTION 6: Phase 3 — BGS-CC 8-Layer Owner Tree Signing (`sign_bgs_tau` & `sign_bgs_layer`)
    ============================================================================ -/

private def bgsBuildOwnerClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

private def bgsBuildOwnerMem : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1200, 0x1220), (0x1600, 0x1740), (0x2a00, 0x2a10),
   (MEMORY_BYTES - 128, MEMORY_BYTES)]

private def bgsCurPtr (s : Nat) : Word :=
  if s % 2 = 1 then ADDR_RCUR else ADDR_RNEXT

private def bgsNextPtr (s : Nat) : Word :=
  if s = 7 then 0#64 else if s % 2 = 1 then ADDR_RNEXT else ADDR_RCUR

private def bgsCurRange (s : Nat) : Nat × Nat :=
  if s % 2 = 1 then (0x2000, 0x2800) else (0x1800, 0x2000)

private def bgsTauClob : List Reg :=
  [.x1, .x3, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x28, .x29, .x30, .x31]

private def bgsLayerClob : List Reg :=
  [.x1, .x3, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x28, .x29, .x30, .x31]

private def bgsLayerMem : List (Nat × Nat) :=
  (0x0050, 0x0c00) :: (0x1300, 0x1308) :: (0x1800, 0x2800) :: bgsBuildOwnerMem

private def RanksTableAt (ans : BitVec 256) (s : MachineState) : Prop :=
  ∀ idx : Fin BGS_R,
    (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val))).toNat = (extractRank ans idx).val

private theorem aligned_preserves_getByte {s t : MachineState} {ranges : List (Nat × Nat)}
    (h : MemAlignedEqOutside ranges s t)
    (hal_r : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (a : Word) (ha_lt : a.toNat + 8 < 2 ^ 64)
    (hout : ∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    t.getByte a = s.getByte a := by
  unfold MachineState.getByte
  have hdw := alignToDword_toNat a
  rw [h (alignToDword a) (by omega) (by omega)]
  intro rng hrng
  have h1 := hout rng hrng
  have h2 := hal_r rng hrng
  omega

private theorem aligned_preserves_getHalfword {s t : MachineState} {ranges : List (Nat × Nat)}
    (h : MemAlignedEqOutside ranges s t)
    (hal_r : ∀ rng ∈ ranges, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0)
    (a : Word) (ha2 : a.toNat % 2 = 0) (ha_lt : a.toNat + 8 < 2 ^ 64)
    (hout : ∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) :
    t.getHalfword a = s.getHalfword a := by
  unfold MachineState.getHalfword
  have hdw := alignToDword_toNat a
  rw [h (alignToDword a) (by omega) (by omega)]
  intro rng hrng
  have h1 := hout rng hrng
  have h2 := hal_r rng hrng
  omega

private theorem MemAlignedEqOutside.mono {r1 r2 : List (Nat × Nat)} {s t : MachineState}
    (h : MemAlignedEqOutside r1 s t)
    (hsub : ∀ rng1 ∈ r1, ∀ a : Word, (∀ rng2 ∈ r2, a.toNat < rng2.1 ∨ rng2.2 ≤ a.toNat) →
      a.toNat < rng1.1 ∨ rng1.2 ≤ a.toNat) :
    MemAlignedEqOutside r2 s t :=
  fun a hal hlt hout => h a hal hlt (fun rng1 hr1 => hsub rng1 hr1 a hout)

private theorem bgsCurPtr_accessValid (layer : Nat) (off : Nat) (hoff : off + 8 ≤ 0x800) (hal : off % 8 = 0) :
    accessValid (bgsCurPtr layer + BitVec.ofNat 64 off) 8 = true := by
  unfold bgsCurPtr
  split_ifs
  · rw [show ADDR_RCUR = BitVec.ofNat 64 0x2000 by rfl, bv_ofNat_add]
    exact accessValid_of_nat _ 8
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
  · rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add]
    exact accessValid_of_nat _ 8
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; simp [MEMORY_BYTES]; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)

private theorem bgsCurPtr_toNat_range (layer off : Nat) (hoff : off < 0x800) :
    (bgsCurRange layer).1 ≤ (bgsCurPtr layer + BitVec.ofNat 64 off).toNat ∧
    (bgsCurPtr layer + BitVec.ofNat 64 off).toNat < (bgsCurRange layer).2 := by
  unfold bgsCurPtr bgsCurRange
  split_ifs
  · rw [show ADDR_RCUR = BitVec.ofNat 64 0x2000 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact ⟨by omega, by omega⟩
  · rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact ⟨by omega, by omega⟩

private theorem bgsNextPtr_disj_curRange (layer : Nat) (h : layer < 7) (off : Nat) (hoff : off < 0x800) :
    (bgsNextPtr layer + BitVec.ofNat 64 off).toNat < (bgsCurRange layer).1 ∨
    (bgsCurRange layer).2 ≤ (bgsNextPtr layer + BitVec.ofNat 64 off).toNat := by
  unfold bgsNextPtr bgsCurRange
  rw [if_neg (by omega)]
  split_ifs
  · left; rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
  · right; rw [show ADDR_RCUR = BitVec.ofNat 64 0x2000 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega

/-- Exact lockstep simulation of `sign_bgs_tau` (`idx 86..98`) against
    `bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw rem roots saved`. -/
private theorem signBgsTau_loop
    (ownerSteps ownerCycles : Nat)
    (hBuildOwner : ∀ (skSeed : BitVec 128) (pos layer owner sigBase : Nat)
        (rNext : Option (List Node)) (targetLeaf : Option Nat) (cw : Option BgsDigits)
        (rNextPtr : Word) (s : MachineState),
      pos < 2 ^ 37 → layer < BGS_R → owner < BGS_T →
      (∀ rs, rNext = some rs → rs.length = BGS_T ∧ RootBufAt rNextPtr rs s ∧
        (rNextPtr = ADDR_RNEXT ∨ rNextPtr = ADDR_RCUR)) →
      (rNext = none → rNextPtr = 0#64) →
      (∀ tl, targetLeaf = some tl → tl < BGS_T ∧ sigBase + 7 ≤ TOTAL_NODES ∧
        (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧
          ∀ j : Fin 7, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (d j).val) ∧
        (∀ idx, sigBase ≤ idx → idx < sigBase + 7 →
          sigNarrow idx = false ∧ (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) = false)) →
      s.pc = SG_PC_bgs_build_owner →
      s.getReg .x2 = SP_INIT →
      s.getReg .x8 = BitVec.ofNat 64 layer →
      s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) →
      s.getReg .x18 = rNextPtr →
      s.getReg .x19 = (match targetLeaf with | none => 0xffffffffffffffff#64 | some tl => BitVec.ofNat 64 tl) →
      s.getReg .x20 = BitVec.ofNat 64 sigBase →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      CCapTableAt s →
      SimRun signImage s (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw) ownerSteps
        (fun t res cost =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getReg .x14 = nodeLo0 res.1 ∧
          t.getReg .x15 = nodeLo1 res.1 ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          RegsPreserved bgsBuildOwnerClob s t ∧
          MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsBuildOwnerMem) s t ∧
          (targetLeaf = none → SigOutsidePreserved 0 0 s t) ∧
          (∀ tl, targetLeaf = some tl →
            res.2.length = 7 ∧
            SigOutsidePreserved sigBase (sigBase + 7) s t ∧
            (∀ j (hj : j < res.2.length), SigNodeAt t (sigBase + j) res.2[j])) ∧
          cost.steps ≤ ownerSteps ∧ cost.cycles ≤ ownerCycles))
    (skSeed r : BitVec 128) (pos layer openOwner targetLeaf : Nat)
    (cw : BgsDigits) (rNext : Option (List Node)) (prevSig : List Node)
    (hpos : pos < 2 ^ 37) (hlayer : layer < BGS_R)
    (hopen : openOwner < BGS_T) (htlf : targetLeaf < BGS_T)
    (hcw_cap : ∀ j : Fin 7, (cw j).val ≤ bgsCap j.val)
    (hrNext_none : layer = 7 ↔ rNext = none) :
    ∀ (rem gp : Nat) (roots saved : List Node) (s : MachineState),
      1 ≤ rem → gp + rem = BGS_T → (hroots : roots.length = gp) →
      (if openOwner < gp then saved.length = 7 else saved = []) →
      s.pc = SG_PC_sign_bgs_tau →
      s.getReg .x2 = SP_INIT →
      s.getReg .x3 = BitVec.ofNat 64 gp →
      s.getReg .x4 = BitVec.ofNat 64 pos →
      s.getReg .x8 = BitVec.ofNat 64 layer →
      s.getReg .x18 = bgsNextPtr layer →
      s.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase layer) →
      s.getReg .x21 = bgsCurPtr layer →
      s.getReg .x22 = BitVec.ofNat 64 openOwner →
      s.getReg .x23 = BitVec.ofNat 64 targetLeaf →
      s.getReg .x24 = BitVec.ofNat 64 BGS_T →
      CCapTableAt s →
      (∀ j : Fin 7, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val) →
      (∀ rs, rNext = some rs → rs.length = BGS_T ∧ RootBufAt (bgsNextPtr layer) rs s) →
      (∀ k (hk : k < gp),
        let nd := roots.reverse[k]'(by simp [hroots, hk])
        s.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k)) = nodeLo0 nd ∧
        s.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k + 8)) = nodeLo1 nd ∧
        s.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k + 16)) = BitVec.ofNat 64 (nodeHiBit nd)) →
      SigPrefixInv skSeed r (bgsLayerSigBase layer + (if openOwner < gp then 7 else 0))
        (if openOwner < gp then prevSig ++ saved else prevSig) s →
      SimRun signImage s
        (bgsBuildLayerOwnersM skSeed pos layer rNext openOwner targetLeaf cw rem roots saved)
        ((ownerSteps + 15) * rem)
        (fun t res cost =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 99) ∧
          res.1.length = BGS_T ∧
          res.2.length = 7 ∧
          RootBufAt (bgsCurPtr layer) res.1 t ∧
          SigPrefixInv skSeed r (bgsLayerSigBase layer + 7) (prevSig ++ res.2) t ∧
          RegsPreserved bgsTauClob s t ∧
          MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsCurRange layer :: bgsBuildOwnerMem) s t ∧
          cost.steps ≤ (ownerSteps + 15) * rem ∧
          cost.cycles ≤ (ownerCycles + 15) * rem) := by
  have hsubPre : CodeAt signImage SG_PC_sign_bgs_tau sgBlkBgsTauPre := by
    simpa [sgBlkBgsTauPre, SG_PC_sign_bgs_tau] using
      CodeAt.sub codeAt_signTop 86 4 (by rw [signTopCode_len]; decide)
  have hsubMv : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 90)) sgBlkBgsTauMv :=
    CodeAt.sub codeAt_signTop 90 1 (by rw [signTopCode_len]; decide)
  have hsubPost : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 92)) sgBlkBgsTauPost :=
    CodeAt.sub codeAt_signTop 92 7 (by rw [signTopCode_len]; decide)
  have hjal_bo : signTopCode[91]? = some 0x01d000ef#32 := rfl
  have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hsb_le : bgsLayerSigBase layer + 7 ≤ TOTAL_NODES := by
    unfold BGS_R at hlayer; unfold bgsLayerSigBase BGS_R BGS_L TOTAL_NODES; omega
  have hbo_al : ∀ rng ∈ ((0x0050, 0x0c00) :: bgsBuildOwnerMem), rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
    intro rng hrng
    simp only [bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ rem' ih =>
    intro gp roots saved s _ hrem hroots hsaved_inv hpc hsp hgp htp hlay hs2 hs4 hs5 hs6 hs7 hs8
      hccap hdig hrNext hdone hsig
    have howner_eq : BGS_T - (rem' + 1) = gp := by omega
    have hgp_lt : gp < BGS_T := by omega
    -- 1. sgBlkBgsTauPre (4 steps) + optional sgBlkBgsTauMv (1 step) + jal ra, bgs_build_owner (1 step)
    have hstPre : Steps signImage s 4 4 _ :=
      symRun_reloc sgSymBgsTauPre sgIndepBgsTauPre hsubPre s hpc trivial
    set s1 := sgSymBgsTauPre.res.st.toState s
      (sgSymBgsTauPre.res.pc.eval s + (SG_PC_sign_bgs_tau - 0x1000#64))
    have hregs1 : RegsPreserved [.x9, .x19] s s1 := SymState.regsPreserved sgPresBgsTauPre s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNilBgsTauPre s _
    have hs1_x9 : s1.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 gp) := by
      simp only [s1, SymState.toState_getReg, sgSymBgsTauPre.res, RegFile.get, E.eval, BinOp.eval,
        hgp, htp, hsh48]
      exact bgsWord1_eq_or pos gp hpos hgp_lt
    have hSetup : ∃ (kPre : Nat) (s2 : MachineState),
        kPre ≤ 6 ∧ Steps signImage s kPre kPre s2 ∧
        s2.pc = SG_PC_bgs_build_owner ∧
        s2.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 92) ∧
        s2.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 gp) ∧
        s2.getReg .x19 = (if gp = openOwner then BitVec.ofNat 64 targetLeaf else 0xffffffffffffffff#64) ∧
        RegsPreserved [.x1, .x9, .x19] s s2 ∧
        (∀ a, s2.getMem a = s.getMem a) := by
      by_cases hmatch : gp = openOwner
      · have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 90) := by
          simp only [s1, SymState.toState_pc, sgSymBgsTauPre.res, E.eval, CmpOp.eval, hgp, hs6,
            hmatch, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sign_bgs_tau 0x10#64
        have hstMv : Steps signImage s1 1 1 _ :=
          symRun_reloc sgSymBgsTauMv sgIndepBgsTauMv hsubMv s1 hpc1 trivial
        set s1b := sgSymBgsTauMv.res.st.toState s1
          (sgSymBgsTauMv.res.pc.eval s1 + (0x1000#64 + BitVec.ofNat 64 (4 * 90) - 0x1000#64))
        have hpc1b : s1b.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 91) := by
          simp only [s1b, SymState.toState_pc, sgSymBgsTauMv.res, E.eval]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 90)) 4#64
        have hregs1b : RegsPreserved [.x19] s1 s1b := SymState.regsPreserved sgPresBgsTauMv s1 _
        have hmem1b : ∀ a, s1b.getMem a = s1.getMem a := SymState.memEq_of_nil sgMemNilBgsTauMv s1 _
        have hfJal : fetch signImage s1b = some (.base (.JAL .x1 0x81c#21)) := by
          rw [top_fetch_eq 91 _ hjal_bo s1b hpc1b, decode_jal_build_owner]
        have hstJal := Steps.of_jal_ra hfJal
        set s2 := (s1b.setReg .x1 (s1b.pc + 4#64)).setPC (s1b.pc + signExtend21 0x81c#21)
        refine ⟨6, s2, by omega, Steps.of_eq ((hstPre.trans hstMv).trans hstJal) rfl rfl,
          by change s1b.pc + signExtend21 0x81c#21 = _; rw [hpc1b]; decide,
          by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1b]; decide,
          by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
               hregs1b .x9 (by decide), hs1_x9],
          by rw [if_pos hmatch]; dsimp only [s2]
             rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
             simp only [s1b, SymState.toState_getReg, sgSymBgsTauMv.res, RegFile.get, E.eval,
               hregs1 .x23 (by decide), hs7],
          (hregs1.trans hregs1b (fun _ h => h) (by decide)).trans
            ((setReg_regsPreserved (clob := [.x1]) (by decide) s1b _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
            (by decide) (by decide),
          fun a => by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1b a, hmem1 a]⟩
      · have hne : BitVec.ofNat 64 gp ≠ BitVec.ofNat 64 openOwner := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by unfold BGS_T at hgp_lt; omega),
              bv_ofNat_toNat_of_lt (by unfold BGS_T at hopen; omega)] at this; exact hmatch this
        have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 91) := by
          simp only [s1, SymState.toState_pc, sgSymBgsTauPre.res, E.eval, CmpOp.eval, hgp, hs6,
            bne_iff_ne.mpr hne, ↓reduceIte]
          exact bv_reloc_pc0 SG_PC_sign_bgs_tau 0x14#64
        have hfJal : fetch signImage s1 = some (.base (.JAL .x1 0x81c#21)) := by
          rw [top_fetch_eq 91 _ hjal_bo s1 hpc1, decode_jal_build_owner]
        have hstJal := Steps.of_jal_ra hfJal
        set s2 := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x81c#21)
        refine ⟨5, s2, by omega, Steps.of_eq (hstPre.trans hstJal) rfl rfl,
          by change s1.pc + signExtend21 0x81c#21 = _; rw [hpc1]; decide,
          by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide,
          by dsimp only [s2]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs1_x9],
          by rw [if_neg hmatch]; dsimp only [s2]
             rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
             simp [s1, sgSymBgsTauPre.res, RegFile.get, E.eval],
          hregs1.trans
            ((setReg_regsPreserved (clob := [.x1]) (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
            (by decide) (by decide),
          fun a => by dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]⟩
    obtain ⟨kPre, s2, hkPre, hstSetup, hpc2, hs2_ra, hs2_x9, hs2_x19, hregs_s_s2, hmem_s_s2⟩ := hSetup
    have hs2_byte : ∀ a, s2.getByte a = s.getByte a := fun a => by
      unfold MachineState.getByte; rw [hmem_s_s2]
    -- 2. Call bgs_build_owner
    have hBO := hBuildOwner skSeed pos layer gp (bgsLayerSigBase layer) rNext
      (if gp = openOwner then some targetLeaf else none)
      (if gp = openOwner then some cw else none)
      (bgsNextPtr layer) s2 hpos hlayer hgp_lt
      (fun rs hrs => by
        obtain ⟨hrslen, hrbuf⟩ := hrNext rs hrs
        refine ⟨hrslen, ⟨hrbuf.1, fun i hi => ?_⟩, ?_⟩
        · have hb := hrbuf.2 i hi
          rw [hmem_s_s2, hmem_s_s2, hmem_s_s2]; exact hb
        · have hne7 : layer ≠ 7 := fun h7 => by have h0 := hrNext_none.mp h7; rw [h0] at hrs; cases hrs
          unfold bgsNextPtr; rw [if_neg hne7]; split_ifs <;> simp)
      (fun hnone => by
        have h7 : layer = 7 := hrNext_none.mpr hnone
        simp [bgsNextPtr, h7])
      (fun tl htl => by
        by_cases hmatch : gp = openOwner
        · rw [if_pos hmatch] at htl; injection htl with htleq; subst htleq
          refine ⟨htlf, hsb_le, ⟨cw, by rw [if_pos hmatch], hcw_cap, fun j => by rw [hs2_byte]; exact hdig j⟩, ?_⟩
          intro idx hlo hhi
          rw [hs2_byte]
          have hnotlt : ¬ openOwner < gp := by omega
          simp only [hnotlt, ↓reduceIte, Nat.add_zero] at hsig
          have hw : sigNarrow idx = false :=
            sigNarrow_lt56 idx (by unfold bgsLayerSigBase BGS_R BGS_L at hhi; omega)
          exact ⟨hw, hsig.hhiZero idx (by omega) (by omega) hw⟩
        · rw [if_neg hmatch] at htl; cases htl)
      hpc2
      (by rw [hregs_s_s2 .x2 (by decide), hsp])
      (by rw [hregs_s_s2 .x8 (by decide), hlay])
      hs2_x9
      (by rw [hregs_s_s2 .x18 (by decide), hs2])
      (by by_cases hmatch : gp = openOwner <;> simp [hmatch, hs2_x19])
      (by rw [hregs_s_s2 .x20 (by decide), hs4])
      (by rw [hmem_s_s2, hsig.hsk0])
      (by rw [hmem_s_s2, hsig.hsk1])
      ⟨fun j hj => by rw [hs2_byte]; exact hccap.1 j hj, TabsAt.of_getByte (fun a _ _ => hs2_byte a) hccap.2⟩
    have hRunBO := SimRun.steps_then hstSetup hBO
    unfold bgsBuildLayerOwnersM
    simp only [howner_eq]
    refine (SimRun.bind hRunBO
      (m₂ := 7 + (ownerSteps + 15) * rem')
      (P₂ := fun _ _ _ (t : MachineState) (res : List Node × List Node) (c : ExecCost) =>
        t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 99) ∧
        res.1.length = BGS_T ∧
        res.2.length = 7 ∧
        RootBufAt (bgsCurPtr layer) res.1 t ∧
        SigPrefixInv skSeed r (bgsLayerSigBase layer + 7) (prevSig ++ res.2) t ∧
        RegsPreserved bgsTauClob s t ∧
        MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsCurRange layer :: bgsBuildOwnerMem) s t ∧
        c.steps ≤ 7 + (ownerSteps + 15) * rem' ∧
        c.cycles ≤ 7 + (ownerCycles + 15) * rem')
      (fun s3 boRes c1 ⟨_, ⟨hs3_pc, hs3_14, hs3_15, hs3_16, hregsBO, hmaBO, hsigNone, hsigSome, _, _⟩, _, _⟩ _ => by
        have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 92) := by
          rw [hs3_pc, hs2_ra]; decide
        have hregs_s_s3 : RegsPreserved (.x1 :: .x9 :: .x19 :: bgsBuildOwnerClob) s s3 :=
          hregs_s_s2.trans hregsBO (by decide) (by decide)
        have hs3_x3 : s3.getReg .x3 = BitVec.ofNat 64 gp := by rw [hregs_s_s3 .x3 (by decide), hgp]
        have hs3_x21 : s3.getReg .x21 = bgsCurPtr layer := by rw [hregs_s_s3 .x21 (by decide), hs5]
        have hs3_x24 : s3.getReg .x24 = BitVec.ofNat 64 BGS_T := by rw [hregs_s_s3 .x24 (by decide), hs8]
        -- 3. sgBlkBgsTauPost (7 steps): store root at s5 + 32*gp, gp += 1, blt gp, s8
        have hwr_base : bgsCurPtr layer + (BitVec.ofNat 64 gp <<< 5) =
            bgsCurPtr layer + BitVec.ofNat 64 (32 * gp) := by
          rw [bv_ofNat_shl]; congr 2; omega
        have hwr_off : ∀ off : Nat, (bgsCurPtr layer + (BitVec.ofNat 64 gp <<< 5)) + BitVec.ofNat 64 off =
            bgsCurPtr layer + BitVec.ofNat 64 (32 * gp + off) := fun off => by
          rw [hwr_base, BitVec.add_assoc, bv_ofNat_add]
        have hoblPost : sgSymBgsTauPost.res.obligs s3 := by
          have hv0 : accessValid (bgsCurPtr layer + (BitVec.ofNat 64 gp <<< 5)) 8 = true := by
            rw [hwr_base]; exact bgsCurPtr_accessValid layer (32 * gp) (by unfold BGS_T at hgp_lt; omega) (by omega)
          have hv8 : accessValid (bgsCurPtr layer + (BitVec.ofNat 64 gp <<< 5) + 8#64) 8 = true := by
            rw [hwr_off 8]; exact bgsCurPtr_accessValid layer _ (by unfold BGS_T at hgp_lt; omega) (by omega)
          have hv16 : accessValid (bgsCurPtr layer + (BitVec.ofNat 64 gp <<< 5) + 16#64) 8 = true := by
            rw [hwr_off 16]; exact bgsCurPtr_accessValid layer _ (by unfold BGS_T at hgp_lt; omega) (by omega)
          simp only [Result.obligs, sgSymBgsTauPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
            BinOp.eval, hs3_x21, hs3_x3, hsh5, BitVec.add_zero, hv0, hv8, hv16]
          decide
        have hstPost : Steps signImage s3 7 7 _ :=
          symRun_reloc sgSymBgsTauPost sgIndepBgsTauPost hsubPost s3 hpc3 hoblPost
        set s4 := sgSymBgsTauPost.res.st.toState s3
          (sgSymBgsTauPost.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 92) - 0x1000#64))
        have hregsPost : RegsPreserved [.x3, .x5] s3 s4 := SymState.regsPreserved sgPresBgsTauPost s3 _
        have hregs_s_s4 : RegsPreserved bgsTauClob s s4 :=
          hregs_s_s3.trans hregsPost (by decide) (by decide)
        have hmemPost_ne : ∀ a : Word,
            a ≠ bgsCurPtr layer + BitVec.ofNat 64 (32 * gp) →
            a ≠ bgsCurPtr layer + BitVec.ofNat 64 (32 * gp + 8) →
            a ≠ bgsCurPtr layer + BitVec.ofNat 64 (32 * gp + 16) →
            s4.getMem a = s3.getMem a := fun a h0 h8 h16 => by
          simp only [s4, SymState.toState_getMem, sgSymBgsTauPost.res, memEval, Addr.eval, E.eval,
            BinOp.eval, hs3_x21, hs3_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
            bv_ofNat_add, h0, h8, h16, ↓reduceIte]
        have hmemPost_out : MemEqOutside [bgsCurRange layer] s3 s4 := by
          intro a ha
          have h1 := ha (bgsCurRange layer) (by simp)
          apply hmemPost_ne
          · intro h; rw [h] at h1; have hr := bgsCurPtr_toNat_range layer (32 * gp) (by unfold BGS_T at hgp_lt; omega); omega
          · intro h; rw [h] at h1; have hr := bgsCurPtr_toNat_range layer (32 * gp + 8) (by unfold BGS_T at hgp_lt; omega); omega
          · intro h; rw [h] at h1; have hr := bgsCurPtr_toNat_range layer (32 * gp + 16) (by unfold BGS_T at hgp_lt; omega); omega
        have hma_s_s3 : MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsBuildOwnerMem) s s3 :=
          fun a hal hlt hr => (hmaBO a hal hlt hr).trans (hmem_s_s2 a)
        have hma_s_s4 : MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsCurRange layer :: bgsBuildOwnerMem) s s4 := by
          have m1 : MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsCurRange layer :: bgsBuildOwnerMem) s s3 :=
            hma_s_s3.mono (fun r' hr' a ha => by
              simp only [List.mem_cons] at hr'
              rcases hr' with rfl | hr'
              · exact ha _ (by simp)
              · exact ha _ (by simp [hr']))
          have m2 : MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsCurRange layer :: bgsBuildOwnerMem) s3 s4 :=
            (MemAlignedEqOutside.of_memEqOutside hmemPost_out).mono (fun r' hr' a ha => by
              simp at hr'; subst hr'; exact ha _ (by simp))
          exact m1.trans m2
        have hlowPost : LowMemEq s3 s4 := LowMemEq.of_memEqOutside hmemPost_out (fun r' hr' => by
          simp [bgsCurRange] at hr'; subst hr'; split_ifs <;> decide)
        -- Updated signature invariant at s4
        set saved' := if gp = openOwner then boRes.2 else saved
        have hsaved'_inv : (if openOwner < gp + 1 then saved'.length = 7 else saved' = []) := by
          by_cases hmatch : gp = openOwner
          · subst hmatch
            have hlt1 : gp < gp + 1 := by omega
            simp only [saved', ↓reduceIte, hlt1]
            exact (hsigSome targetLeaf (by simp)).1
          · have hiff : (openOwner < gp + 1) ↔ (openOwner < gp) := by omega
            simp only [saved', hmatch, ↓reduceIte, hiff]
            exact hsaved_inv
        have hsig4 : SigPrefixInv skSeed r (bgsLayerSigBase layer + (if openOwner < gp + 1 then 7 else 0))
            (if openOwner < gp + 1 then prevSig ++ saved' else prevSig) s4 := by
          apply SigPrefixInv.of_lowMemEq _ hlowPost
          by_cases hmatch : gp = openOwner
          · subst hmatch
            have hnotlt : ¬ gp < gp := Nat.lt_irrefl gp
            have hlt1 : gp < gp + 1 := by omega
            simp only [hnotlt, ↓reduceIte, Nat.add_zero] at hsig
            simp only [saved', ↓reduceIte, hlt1]
            obtain ⟨hlen7, hpres, hnodes7⟩ := hsigSome targetLeaf (by simp)
            have hsig2 := hsig.of_lowMemEq (fun a _ => hmem_s_s2 a)
            exact hsig2.append_block hsb_le hlen7 hpres hnodes7
          · have hiff : (openOwner < gp + 1) ↔ (openOwner < gp) := by omega
            simp only [saved', hmatch, ↓reduceIte, hiff]
            have hpres0 : SigOutsidePreserved 0 0 s2 s3 := hsigNone (by simp [hmatch])
            have hsig2 := hsig.of_lowMemEq (fun a _ => hmem_s_s2 a)
            have hpres_n : SigOutsidePreserved (bgsLayerSigBase layer + if openOwner < gp then 7 else 0)
                (bgsLayerSigBase layer + (if openOwner < gp then 7 else 0) + 0) s2 s3 :=
              ⟨hpres0.1, hpres0.2.1, hpres0.2.2.1, hpres0.2.2.2.1,
               fun idx hidx _ => hpres0.2.2.2.2 idx hidx (Or.inr (Nat.zero_le _))⟩
            simpa using hsig2.append_block (k := 0) (extra := []) (by have := hsig2.hn; omega) rfl hpres_n (fun _ hj => nomatch hj)
        -- Updated root-buffer invariant at s4
        have hcur_ne_off : ∀ (k1 o1 k2 o2 : Nat), k1 < BGS_T → k2 < BGS_T → o1 < 24 → o2 < 24 →
            32 * k1 + o1 ≠ 32 * k2 + o2 →
            bgsCurPtr layer + BitVec.ofNat 64 (32 * k1 + o1) ≠ bgsCurPtr layer + BitVec.ofNat 64 (32 * k2 + o2) := by
          intro k1 o1 k2 o2 hk1 hk2 ho1 ho2 hne heq
          have h1 := congrArg BitVec.toNat heq
          unfold bgsCurPtr at h1
          split_ifs at h1
          · rw [show ADDR_RCUR = BitVec.ofNat 64 0x2000 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_of_lt (by unfold BGS_T at hk1; omega),
                bv_ofNat_toNat_of_lt (by unfold BGS_T at hk2; omega)] at h1; omega
          · rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add, bv_ofNat_add,
                bv_ofNat_toNat_of_lt (by unfold BGS_T at hk1; omega),
                bv_ofNat_toNat_of_lt (by unfold BGS_T at hk2; omega)] at h1; omega
        have hwr_eq :
            s4.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * gp)) = nodeLo0 boRes.1 ∧
            s4.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * gp + 8)) = nodeLo1 boRes.1 ∧
            s4.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * gp + 16)) = BitVec.ofNat 64 (nodeHiBit boRes.1) := by
          have h08 := hcur_ne_off gp 0 gp 8 hgp_lt hgp_lt (by omega) (by omega) (by omega)
          have h016 := hcur_ne_off gp 0 gp 16 hgp_lt hgp_lt (by omega) (by omega) (by omega)
          have h816 := hcur_ne_off gp 8 gp 16 hgp_lt hgp_lt (by omega) (by omega) (by omega)
          simp only [Nat.add_zero] at h08 h016
          refine ⟨?_, ?_, ?_⟩
          · simp only [s4, SymState.toState_getMem, sgSymBgsTauPost.res, memEval, Addr.eval, E.eval,
              BinOp.eval, hs3_x21, hs3_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
              show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
              h08, h016, ↓reduceIte, hs3_14]
          · simp only [s4, SymState.toState_getMem, sgSymBgsTauPost.res, memEval, Addr.eval, E.eval,
              BinOp.eval, hs3_x21, hs3_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
              show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
              h816, ↓reduceIte, hs3_15]
          · simp only [s4, SymState.toState_getMem, sgSymBgsTauPost.res, memEval, Addr.eval, E.eval,
              BinOp.eval, hs3_x21, hs3_x3, hsh5, BitVec.add_zero, hwr_base, BitVec.add_assoc,
              show (8#64 : Word) = BitVec.ofNat 64 8 from rfl,
              show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add,
              ↓reduceIte, hs3_16]
        have hdone4 : ∀ k (hk : k < gp + 1),
            let nd := (boRes.1 :: roots).reverse[k]'(by simp [hroots, hk])
            s4.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k)) = nodeLo0 nd ∧
            s4.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k + 8)) = nodeLo1 nd ∧
            s4.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k + 16)) = BitVec.ofNat 64 (nodeHiBit nd) := by
          intro k hk
          by_cases hkl : k < gp
          · have hget : (boRes.1 :: roots).reverse[k]'(by simp [hroots, hk]) =
                roots.reverse[k]'(by simp [hroots, hkl]) := by
              simp only [List.reverse_cons]; exact List.getElem_append_left (by simp [hroots, hkl])
            dsimp only; rw [hget]
            have hkeep_cur : ∀ off : Nat, off < 24 → off % 8 = 0 →
                s4.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k + off)) =
                  s.getMem (bgsCurPtr layer + BitVec.ofNat 64 (32 * k + off)) := fun off hoff hal => by
              rw [hmemPost_ne _
                (by simpa using hcur_ne_off k off gp 0 (by omega) hgp_lt hoff (by omega) (by omega))
                (hcur_ne_off k off gp 8 (by omega) hgp_lt hoff (by omega) (by omega))
                (hcur_ne_off k off gp 16 (by omega) hgp_lt hoff (by omega) (by omega))]
              have hr := bgsCurPtr_toNat_range layer (32 * k + off) (by unfold BGS_T at hgp_lt; omega)
              apply hma_s_s3
              · unfold bgsCurPtr; split_ifs
                · rw [show ADDR_RCUR = BitVec.ofNat 64 0x2000 by rfl, bv_ofNat_add,
                      bv_ofNat_toNat_of_lt (by unfold BGS_T at hgp_lt; omega)]; omega
                · rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                      bv_ofNat_toNat_of_lt (by unfold BGS_T at hgp_lt; omega)]; omega
              · unfold bgsCurRange at hr; split_ifs at hr <;> omega
              · intro r' hr'
                simp only [bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                unfold bgsCurRange at hr
                rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> (split_ifs at hr <;> omega)
            have hd := hdone k hkl
            have h0 := hkeep_cur 0 (by omega) rfl
            simp only [Nat.add_zero] at h0
            exact ⟨h0.trans hd.1, (hkeep_cur 8 (by omega) rfl).trans hd.2.1, (hkeep_cur 16 (by omega) rfl).trans hd.2.2⟩
          · have hkeq : k = gp := by omega
            subst hkeq
            have hget : (boRes.1 :: roots).reverse[k]'(by simp [hroots]) = boRes.1 := by
              simp only [List.reverse_cons]; rw [List.getElem_append_right (by simp [hroots])]; simp [hroots]
            dsimp only; rw [hget]; exact hwr_eq
        have hslt : BitVec.slt (BitVec.ofNat 64 gp + 1#64) (BitVec.ofNat 64 BGS_T) =
            decide (gp + 1 < BGS_T) := by
          rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
          exact bv_ofNat_slt (by unfold BGS_T at hgp_lt; omega) (by unfold BGS_T; decide)
        cases rem' with
        | zero =>
          have hge : ¬ (gp + 1 < BGS_T) := by omega
          have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 99) := by
            simp only [s4, SymState.toState_pc, sgSymBgsTauPost.res, E.eval, CmpOp.eval, BinOp.eval,
              hs3_x3, hs3_x24, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 92)) 0x1c#64
          have hopen_lt : openOwner < gp + 1 := by omega
          simp only [hopen_lt, ↓reduceIte] at hsaved'_inv hsig4
          unfold bgsBuildLayerOwnersM
          refine (SimRun.of_steps_val ((boRes.1 :: roots).reverse, saved') hstPost).conseq (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          refine ⟨hpc4, by simp [hroots]; omega, hsaved'_inv,
            ⟨by simp [hroots]; unfold BGS_T at hrem; omega, fun i hi => by simpa using hdone4 i (by simp [hroots] at hi; omega)⟩,
            hsig4, hregs_s_s4, hma_s_s4, by dsimp; omega, by dsimp; omega⟩
        | succ rem'' =>
          have hlt : gp + 1 < BGS_T := by omega
          have hpc4 : s4.pc = SG_PC_sign_bgs_tau := by
            simp only [s4, SymState.toState_pc, sgSymBgsTauPost.res, E.eval, CmpOp.eval, BinOp.eval,
              hs3_x3, hs3_x24, hslt, hlt, decide_true, ↓reduceIte]
            decide
          have hkeep_low_tbl : ∀ a : Word, 0x1300 ≤ a.toNat → a.toNat < 0x1380 → s4.getByte a = s.getByte a := by
            intro a ha1 ha2
            have hb4 : s4.getByte a = s3.getByte a := by
              unfold MachineState.getByte
              rw [hmemPost_out (alignToDword a) (fun r' hr' => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'
                left; rw [alignToDword_toNat]; unfold bgsCurRange; split_ifs <;> omega)]
            rw [hb4]
            exact aligned_preserves_getByte hma_s_s3 hbo_al a (by omega) (fun r' hr' => by
              simp only [bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          have hkeep_tabs : ∀ a : Word, 0x2a40 ≤ a.toNat → a.toNat < 0x2bb8 → s4.getByte a = s.getByte a := by
            intro a ha1 ha2
            have hb4 : s4.getByte a = s3.getByte a := by
              unfold MachineState.getByte
              rw [hmemPost_out (alignToDword a) (fun r' hr' => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'; subst hr'
                rw [alignToDword_toNat]; unfold bgsCurRange; split_ifs <;> omega)]
            rw [hb4]
            exact aligned_preserves_getByte hma_s_s3 hbo_al a (by omega) (fun r' hr' => by
              simp only [bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          have hccap4 : CCapTableAt s4 := ⟨fun j hj => by
            rw [hkeep_low_tbl _
              (by rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
              (by rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)]
            exact hccap.1 j hj, TabsAt.of_getByte hkeep_tabs hccap.2⟩
          have hdig4 : ∀ j : Fin 7, (s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (cw j).val := fun j => by
            rw [hkeep_low_tbl _
              (by rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
              (by rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)]
            exact hdig j
          have hrNext4 : ∀ rs, rNext = some rs → rs.length = BGS_T ∧ RootBufAt (bgsNextPtr layer) rs s4 := by
            intro rs hrs
            have hne7 : layer ≠ 7 := fun h7 => by have h0 := hrNext_none.mp h7; rw [h0] at hrs; cases hrs
            have hlt7 : layer < 7 := by unfold BGS_R at hlayer; omega
            obtain ⟨hrslen, hrbuf⟩ := hrNext rs hrs
            refine ⟨hrslen, ⟨hrbuf.1, fun i hi => ?_⟩⟩
            have hkeep_rn : ∀ off : Nat, off < 24 → off % 8 = 0 →
                s4.getMem (bgsNextPtr layer + BitVec.ofNat 64 (32 * i + off)) =
                  s.getMem (bgsNextPtr layer + BitVec.ofNat 64 (32 * i + off)) := fun off hoff hal => by
              have hdisj := bgsNextPtr_disj_curRange layer hlt7 (32 * i + off) (by unfold BGS_T at hrslen; omega)
              have htoNat : (bgsNextPtr layer + BitVec.ofNat 64 (32 * i + off)).toNat % 8 = 0 ∧
                  0x1800 ≤ (bgsNextPtr layer + BitVec.ofNat 64 (32 * i + off)).toNat ∧
                  (bgsNextPtr layer + BitVec.ofNat 64 (32 * i + off)).toNat < 0x2800 := by
                unfold bgsNextPtr; rw [if_neg hne7]; split_ifs
                · rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                      bv_ofNat_toNat_of_lt (by unfold BGS_T at hrslen; omega)]
                  exact ⟨by omega, by omega, by unfold BGS_T at hrslen; omega⟩
                · rw [show ADDR_RCUR = BitVec.ofNat 64 0x2000 by rfl, bv_ofNat_add,
                      bv_ofNat_toNat_of_lt (by unfold BGS_T at hrslen; omega)]
                  exact ⟨by omega, by omega, by unfold BGS_T at hrslen; omega⟩
              exact hma_s_s4 _ htoNat.1 (by omega) (fun r' hr' => by
                simp only [bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · right; omega
                · exact hdisj
                · right; omega
                · right; omega
                · right; omega
                · left; omega
                · left; omega)
            have hb := hrbuf.2 i hi
            have h0 := hkeep_rn 0 (by omega) rfl
            simp only [Nat.add_zero] at h0
            exact ⟨h0.trans hb.1, (hkeep_rn 8 (by omega) rfl).trans hb.2.1, (hkeep_rn 16 (by omega) rfl).trans hb.2.2⟩
          have hrec := ih (gp + 1) (boRes.1 :: roots) saved' s4
            (by omega) (by omega) (by simp [hroots]) hsaved'_inv hpc4
            (by rw [hregs_s_s4 .x2 (by decide), hsp])
            (by simp only [s4, SymState.toState_getReg, sgSymBgsTauPost.res, RegFile.get, E.eval, BinOp.eval,
                  hs3_x3, bv_ofNat_add])
            (by rw [hregs_s_s4 .x4 (by decide), htp])
            (by rw [hregs_s_s4 .x8 (by decide), hlay])
            (by rw [hregs_s_s4 .x18 (by decide), hs2])
            (by rw [hregs_s_s4 .x20 (by decide), hs4])
            (by rw [hregs_s_s4 .x21 (by decide), hs5])
            (by rw [hregs_s_s4 .x22 (by decide), hs6])
            (by rw [hregs_s_s4 .x23 (by decide), hs7])
            (by rw [hregs_s_s4 .x24 (by decide), hs8])
            hccap4 hdig4 hrNext4 hdone4 hsig4
          refine (SimRun.steps_then hstPost hrec).conseq (by omega) ?_
          rintro t res c ⟨c', ⟨htpc, ht1, ht2, hrb, htsig, hregs', hma', hst', hcy'⟩, _, rfl⟩ _
          exact ⟨htpc, ht1, ht2, hrb, htsig,
            hregs_s_s4.trans hregs' (fun _ h => h) (fun _ h => h),
            hma_s_s4.trans hma',
            by simp [ExecCost.add]; omega,
            by simp [ExecCost.add]; omega⟩)).conseq (by rw [Nat.mul_succ]; omega) ?_
    rintro t res cost ⟨s3, boRes, c1, c2, ⟨cBO, ⟨_, _, _, _, _, _, _, _, hstBO, hcyBO⟩, _, rfl⟩, _,
      ⟨htpc, ht1, ht2, hrb, htsig, hregs, hma, hst2, hcy2⟩, _, rfl⟩ _
    exact ⟨htpc, ht1, ht2, hrb, htsig, hregs, hma,
      by simp only [ExecCost.add]; rw [Nat.mul_succ]; omega,
      by simp only [ExecCost.add]; rw [Nat.mul_succ]; omega⟩

/-- Exact lockstep simulation of `sign_bgs_layer` (`idx 64..108`) against
    `bgsSignLayersM skSeed gd rem rNext sigNodes`. -/
private theorem signBgsLayer_loop
    (BgsDpAt : MachineState → Prop)
    (hDp_frame : ∀ s t,
      (∀ a : Word, a.toNat % 8 = 0 → 0x1400 ≤ a.toNat → a.toNat < 0x1500 → t.getMem a = s.getMem a) →
      BgsDpAt s → BgsDpAt t)
    (hUnrank : ∀ (rank : Fin BGS_N) (s : MachineState),
      s.pc = SG_PC_bgs_unrank →
      s.getReg .x10 = BitVec.ofNat 64 rank.val →
      BgsDpAt s →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 500 ∧ c ≤ 500 ∧ Steps signImage s k c t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        (∀ j : Fin 7, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (bgsUnrank rank j).val) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(0x1300, 0x1308)] s t)
    (ownerSteps ownerCycles : Nat)
    (hBuildOwner : ∀ (skSeed : BitVec 128) (pos layer owner sigBase : Nat)
        (rNext : Option (List Node)) (targetLeaf : Option Nat) (cw : Option BgsDigits)
        (rNextPtr : Word) (s : MachineState),
      pos < 2 ^ 37 → layer < BGS_R → owner < BGS_T →
      (∀ rs, rNext = some rs → rs.length = BGS_T ∧ RootBufAt rNextPtr rs s ∧
        (rNextPtr = ADDR_RNEXT ∨ rNextPtr = ADDR_RCUR)) →
      (rNext = none → rNextPtr = 0#64) →
      (∀ tl, targetLeaf = some tl → tl < BGS_T ∧ sigBase + 7 ≤ TOTAL_NODES ∧
        (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧
          ∀ j : Fin 7, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (d j).val) ∧
        (∀ idx, sigBase ≤ idx → idx < sigBase + 7 →
          sigNarrow idx = false ∧ (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) = false)) →
      s.pc = SG_PC_bgs_build_owner →
      s.getReg .x2 = SP_INIT →
      s.getReg .x8 = BitVec.ofNat 64 layer →
      s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) →
      s.getReg .x18 = rNextPtr →
      s.getReg .x19 = (match targetLeaf with | none => 0xffffffffffffffff#64 | some tl => BitVec.ofNat 64 tl) →
      s.getReg .x20 = BitVec.ofNat 64 sigBase →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      CCapTableAt s →
      SimRun signImage s (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw) ownerSteps
        (fun t res cost =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          t.getReg .x14 = nodeLo0 res.1 ∧
          t.getReg .x15 = nodeLo1 res.1 ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          RegsPreserved bgsBuildOwnerClob s t ∧
          MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsBuildOwnerMem) s t ∧
          (targetLeaf = none → SigOutsidePreserved 0 0 s t) ∧
          (∀ tl, targetLeaf = some tl →
            res.2.length = 7 ∧
            SigOutsidePreserved sigBase (sigBase + 7) s t ∧
            (∀ j (hj : j < res.2.length), SigNodeAt t (sigBase + j) res.2[j])) ∧
          cost.steps ≤ ownerSteps ∧ cost.cycles ≤ ownerCycles))
    (skSeed r : BitVec 128) (ans : BitVec 256) (gd : GoodDigest)
    (hdec : decodeHMsg ans = some gd) :
    ∀ (rem : Nat) (rNext : Option (List Node)) (sigNodes : List Node) (s : MachineState),
      1 ≤ rem → rem ≤ BGS_R →
      (rem = BGS_R ↔ rNext = none) →
      s.pc = SG_PC_sign_bgs_layer →
      s.getReg .x2 = SP_INIT →
      s.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat →
      s.getReg .x8 = BitVec.ofNat 64 (rem - 1) →
      s.getReg .x18 = bgsNextPtr (rem - 1) →
      s.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase (rem - 1)) →
      s.getReg .x21 = bgsCurPtr (rem - 1) →
      s.getReg .x27 = hMsgW1 ans →
      CCapTableAt s →
      BgsDpAt s →
      RanksTableAt ans s →
      (∀ rs, rNext = some rs → rs.length = BGS_T ∧ RootBufAt (bgsNextPtr (rem - 1)) rs s) →
      SigPrefixInv skSeed r (bgsLayerSigBase (rem - 1)) sigNodes s →
      SimRun signImage s (bgsSignLayersM skSeed gd rem rNext sigNodes)
        ((BGS_T * (ownerSteps + 15) + 550) * rem)
        (fun t res cost =>
          t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 109) ∧
          t.getReg .x18 = ADDR_RNEXT ∧
          t.getReg .x22 = BitVec.ofNat 64 gd.uIdx.val ∧
          res.1.length = BGS_T ∧
          RootBufAt ADDR_RNEXT res.1 t ∧
          SigPrefixInv skSeed r BGS_OTREE_SIG_BASE res.2 t ∧
          RegsPreserved bgsLayerClob s t ∧
          MemAlignedEqOutside bgsLayerMem s t ∧
          cost.steps ≤ (BGS_T * (ownerSteps + 15) + 550) * rem ∧
          cost.cycles ≤ (BGS_T * (ownerCycles + 15) + 550) * rem) := by
  have hsubAddr : CodeAt signImage SG_PC_sign_bgs_layer sgBlkBgsLayerAddr := by
    simpa [sgBlkBgsLayerAddr, SG_PC_sign_bgs_layer] using
      CodeAt.sub codeAt_signTop 64 4 (by rw [signTopCode_len]; decide)
  have hsubBr : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 70)) sgBlkBgsLayerBr :=
    CodeAt.sub codeAt_signTop 70 1 (by rw [signTopCode_len]; decide)
  have hsubInner : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 71)) sgBlkBgsLayerInner :=
    CodeAt.sub codeAt_signTop 71 7 (by rw [signTopCode_len]; decide)
  have hsubTop : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 78)) sgBlkBgsLayerTop :=
    CodeAt.sub codeAt_signTop 78 3 (by rw [signTopCode_len]; decide)
  have hsubLf : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 81)) sgBlkBgsLayerLf :=
    CodeAt.sub codeAt_signTop 81 5 (by rw [signTopCode_len]; decide)
  have hsubSwap0 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 99)) sgBlkBgsLayerSwap0 :=
    CodeAt.sub codeAt_signTop 99 4 (by rw [signTopCode_len]; decide)
  have hsubSwapNxt : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 103)) sgBlkBgsLayerSwapNxt :=
    CodeAt.sub codeAt_signTop 103 2 (by rw [signTopCode_len]; decide)
  have hsubSwapCur : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 105)) sgBlkBgsLayerSwapCur :=
    CodeAt.sub codeAt_signTop 105 1 (by rw [signTopCode_len]; decide)
  have hsubNext : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 106)) sgBlkBgsLayerNext :=
    CodeAt.sub codeAt_signTop 106 3 (by rw [signTopCode_len]; decide)
  have hlhu_code : signTopCode[68]? = some 0x0002d503#32 := rfl
  have hjal_unr : signTopCode[69]? = some 0x4d8000ef#32 := rfl
  have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
  have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
  have hpos_lt : gd.pos.toNat < 2 ^ 37 := gd.pos.isLt
  have hgd_fields : gd.pos = extractPos ans ∧ gd.uIdx = extractUIdx ans ∧
      gd.leaves = extractLeaf ans ∧ gd.ranks = extractRank ans := by
    unfold decodeHMsg at hdec; split_ifs at hdec
    injection hdec with h; rw [← h]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hlm_al : ∀ rng ∈ bgsLayerMem, rng.1 % 8 = 0 ∧ rng.2 % 8 = 0 := by
    intro rng hrng
    simp only [bgsLayerMem, bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  intro rem
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
    intro rNext sigNodes s _ hrem_le hrn_none hpc hsp htp hs0 hs2 hs4 hs5 hs11 hccap hdp hranks hrNext hsig
    have hrem_sub : rem' + 1 - 1 = rem' := Nat.add_sub_cancel rem' 1
    rw [hrem_sub] at hs0 hs2 hs4 hs5 hrNext hsig
    have hs_lt : rem' < BGS_R := by omega
    -- 1. sgBlkBgsLayerAddr (4) + lhu a0, 0(t0) (1) + jal bgs_unrank (1) + hUnrank (≤500)
    have hstAddr : Steps signImage s 4 4 _ :=
      symRun_reloc sgSymBgsLayerAddr sgIndepBgsLayerAddr hsubAddr s hpc trivial
    set s1 := sgSymBgsLayerAddr.res.st.toState s
      (sgSymBgsLayerAddr.res.pc.eval s + (SG_PC_sign_bgs_layer - 0x1000#64))
    have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 68) := by
      simp only [s1, SymState.toState_pc, sgSymBgsLayerAddr.res, E.eval]
      exact bv_reloc_pc0 SG_PC_sign_bgs_layer 0x10#64
    have hregs1 : RegsPreserved [.x5, .x6] s s1 := SymState.regsPreserved sgPresBgsLayerAddr s _
    have hmem1 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil sgMemNilBgsLayerAddr s _
    have hs1_x5 : s1.getReg .x5 = ADDR_RANKS + BitVec.ofNat 64 (2 * rem') := by
      simp only [s1, SymState.toState_getReg, sgSymBgsLayerAddr.res, RegFile.get, E.eval, BinOp.eval,
        hs0, hsh1, bv_ofNat_shl]
      apply BitVec.eq_of_toNat_eq
      simp only [ADDR_RANKS, BitVec.toNat_add,
        bv_ofNat_toNat_of_lt (by unfold BGS_R at hs_lt; omega : rem' * 2 ^ 1 < 2 ^ 64),
        bv_ofNat_toNat_of_lt (by unfold BGS_R at hs_lt; omega : 2 * rem' < 2 ^ 64)]
      simp only [BitVec.toNat_ofNat]
      omega
    have hfLhu : fetch signImage s1 = some (.base (.LHU .x10 .x5 0#12)) := by
      rw [top_fetch_eq 68 _ hlhu_code s1 hpc1, decode_lhu_rank]
    have hvLhu : accessValid (s1.getReg .x5 + signExtend12 0#12) 2 = true := by
      rw [hs1_x5, show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero,
          show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add]
      exact accessValid_of_nat _ 2
        (by rw [bv_ofNat_toNat_of_lt (by unfold BGS_R at hs_lt; omega)]; unfold BGS_R at hs_lt; simp [MEMORY_BYTES]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by unfold BGS_R at hs_lt; omega)]; omega)
    have hstLhu := Steps.of_lhu hfLhu hvLhu
    set s2 := (s1.setReg .x10 ((s1.getHalfword (s1.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC
      (s1.pc + 4#64)
    have hpc2 : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 69) := by
      change s1.pc + 4#64 = _; rw [hpc1]; decide
    have hs2_a0 : s2.getReg .x10 = BitVec.ofNat 64 (gd.ranks ⟨rem', hs_lt⟩).val := by
      dsimp only [s2]
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1_x5,
          show signExtend12 0#12 = 0#64 by rfl, BitVec.add_zero]
      have hhw : s1.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * rem')) =
          s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * rem')) := by
        unfold MachineState.getHalfword; rw [hmem1]
      rw [hhw, hgd_fields.2.2.2]
      apply BitVec.eq_of_toNat_eq
      change (BitVec.setWidth 64 (s.getHalfword (ADDR_RANKS + BitVec.ofNat 64 (2 * rem')))).toNat = _
      rw [BitVec.toNat_setWidth, hranks ⟨rem', hs_lt⟩,
          bv_ofNat_toNat_of_lt (lt_trans (extractRank ans ⟨rem', hs_lt⟩).isLt (by unfold BGS_N; decide)),
          Nat.mod_eq_of_lt (lt_trans (extractRank ans ⟨rem', hs_lt⟩).isLt (by unfold BGS_N; decide))]
    have hmem2 : ∀ a, s2.getMem a = s.getMem a := fun a => by
      dsimp only [s2]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem1 a]
    have hfJalU : fetch signImage s2 = some (.base (.JAL .x1 0x4d8#21)) := by
      rw [top_fetch_eq 69 _ hjal_unr s2 hpc2, decode_jal_unrank]
    have hstJalU := Steps.of_jal_ra hfJalU
    set s3 := (s2.setReg .x1 (s2.pc + 4#64)).setPC (s2.pc + signExtend21 0x4d8#21)
    have hpc3 : s3.pc = SG_PC_bgs_unrank := by
      change s2.pc + signExtend21 0x4d8#21 = _; rw [hpc2]; decide
    have hs3_ra : s3.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 70) := by
      dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc2]; decide
    have hmem3 : ∀ a, s3.getMem a = s.getMem a := fun a => by
      dsimp only [s3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmem2 a]
    obtain ⟨kU, cU, s4, hkU, hcU, hstU, hpc4, hdig4, hregsU, hmemU⟩ :=
      hUnrank (gd.ranks ⟨rem', hs_lt⟩) s3 hpc3
        (by dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs2_a0])
        (hDp_frame s s3 (fun a _ _ _ => hmem3 a) hdp)
    have hpc4' : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 70) := by rw [hpc4, hs3_ra]; decide
    have hregs_s_s4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s s4 := by
      have r12 : RegsPreserved [.x5, .x6, .x10] s s2 :=
        hregs1.trans ((setReg_regsPreserved (clob := [.x10]) (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
          (by decide) (by decide)
      have r13 : RegsPreserved [.x1, .x5, .x6, .x10] s s3 :=
        r12.trans ((setReg_regsPreserved (clob := [.x1]) (by decide) s2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
          (by decide) (by decide)
      exact r13.trans hregsU (by decide) (by decide)
    have hmem_s_s4 : MemEqOutside [(0x1300, 0x1308)] s s4 := fun a ha => (hmemU a ha).trans (hmem3 a)
    -- 2. Branch on s0 == 0 (sgBlkBgsLayerBr + sgBlkBgsLayerTop/Inner + sgBlkBgsLayerLf)
    set openOwner :=
      if _ : rem' = 0 then gd.uIdx.val
      else if hlt : rem' - 1 < BGS_R then (gd.leaves ⟨rem' - 1, hlt⟩).val
      else 0
    have hopen_lt : openOwner < BGS_T := by
      dsimp only [openOwner]
      split_ifs with h0 h1
      · exact gd.uIdx.isLt
      · exact (gd.leaves ⟨rem' - 1, h1⟩).isLt
      · unfold BGS_T; decide
    have hstBr : Steps signImage s4 1 1 _ :=
      symRun_reloc sgSymBgsLayerBr sgIndepBgsLayerBr hsubBr s4 hpc4' trivial
    set s5 := sgSymBgsLayerBr.res.st.toState s4
      (sgSymBgsLayerBr.res.pc.eval s4 + (0x1000#64 + BitVec.ofNat 64 (4 * 70) - 0x1000#64))
    have hregs5 : RegsPreserved [] s4 s5 := SymState.regsPreserved sgPresBgsLayerBr s4 _
    have hmem5 : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil sgMemNilBgsLayerBr s4 _
    have hs4_s0 : s4.getReg .x8 = BitVec.ofNat 64 rem' := by rw [hregs_s_s4 .x8 (by decide), hs0]
    have hs4_s11 : s4.getReg .x27 = hMsgW1 ans := by rw [hregs_s_s4 .x27 (by decide), hs11]
    have hMid : ∃ (kM cM : Nat) (s6 : MachineState),
        kM ≤ 8 ∧ cM ≤ 11 ∧ Steps signImage s4 kM cM s6 ∧
        s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 81) ∧
        s6.getReg .x22 = BitVec.ofNat 64 openOwner ∧
        s6.getReg .x24 = BitVec.ofNat 64 BGS_T ∧
        RegsPreserved [.x5, .x6, .x22, .x24] s4 s6 ∧
        (∀ a, s6.getMem a = s4.getMem a) := by
      by_cases hr0 : rem' = 0
      · have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 78) := by
          simp only [s5, SymState.toState_pc, sgSymBgsLayerBr.res, E.eval, CmpOp.eval, hs4_s0, hr0,
            beq_self_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 70)) 0x20#64
        have hstTop : Steps signImage s5 3 3 _ :=
          symRun_reloc sgSymBgsLayerTop sgIndepBgsLayerTop hsubTop s5 hpc5 trivial
        set s6 := sgSymBgsLayerTop.res.st.toState s5
          (sgSymBgsLayerTop.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 78) - 0x1000#64))
        refine ⟨4, 4, s6, by omega, by omega, Steps.of_eq (hstBr.trans hstTop) rfl rfl,
          by simp only [s6, SymState.toState_pc, sgSymBgsLayerTop.res, E.eval]
             exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 78)) 0xc#64,
          by simp only [openOwner, hr0, ↓reduceDIte]
             simp only [s6, SymState.toState_getReg, sgSymBgsLayerTop.res, RegFile.get, E.eval, BinOp.eval,
               hregs5 .x27 (by simp), hs4_s11, hsh48, hgd_fields.2.1]
             exact hmsg_uIdx_extract ans,
          by simp [s6, sgSymBgsLayerTop.res, RegFile.get, E.eval, BGS_T],
          hregs5.trans (SymState.regsPreserved sgPresBgsLayerTop s5 _) (by simp) (by decide),
          fun a => by rw [SymState.memEq_of_nil sgMemNilBgsLayerTop s5 _ a, hmem5 a]⟩
      · have hne0 : BitVec.ofNat 64 rem' ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [bv_ofNat_toNat_of_lt (by unfold BGS_R at hs_lt; omega)] at this; exact hr0 this
        have hpc5 : s5.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 71) := by
          simp only [s5, SymState.toState_pc, sgSymBgsLayerBr.res, E.eval, CmpOp.eval, hs4_s0,
            beq_iff_eq.not.mpr hne0, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 70)) 4#64
        have hstIn : Steps signImage s5 7 10 _ :=
          symRun_reloc sgSymBgsLayerInner sgIndepBgsLayerInner hsubInner s5 hpc5 trivial
        set s6 := sgSymBgsLayerInner.res.st.toState s5
          (sgSymBgsLayerInner.res.pc.eval s5 + (0x1000#64 + BitVec.ofNat 64 (4 * 71) - 0x1000#64))
        have hlt1 : rem' - 1 < BGS_R := by omega
        have hsub1 : BitVec.ofNat 64 rem' + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rem' - 1) := by
          have h := bv_ofNat_add_neg1 (n := rem' - 1) (by unfold BGS_R at hs_lt; omega)
          rwa [Nat.sub_add_cancel (by omega)] at h
        have hmul6 : (BitVec.ofNat 64 (rem' - 1) * 6#64).toNat % 64 = 6 * (rem' - 1) := by
          rw [show (6#64 : Word) = BitVec.ofNat 64 6 from rfl, BitVec.toNat_mul,
              bv_ofNat_toNat_of_lt (by unfold BGS_R at hs_lt; omega),
              bv_ofNat_toNat_of_lt (by decide),
              Nat.mod_eq_of_lt (by unfold BGS_R at hs_lt; omega : (rem' - 1) * 6 < 2 ^ 64),
              Nat.mod_eq_of_lt (by unfold BGS_R at hs_lt; omega : (rem' - 1) * 6 < 64)]
          omega
        refine ⟨8, 11, s6, by omega, by omega, Steps.of_eq (hstBr.trans hstIn) rfl rfl,
          by simp only [s6, SymState.toState_pc, sgSymBgsLayerInner.res, E.eval]
             exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 71)) 0x28#64,
          by simp only [openOwner, hr0, hlt1, ↓reduceDIte]
             simp only [s6, SymState.toState_getReg, sgSymBgsLayerInner.res, RegFile.get, E.eval, BinOp.eval,
               hregs5 .x8 (by simp), hregs5 .x27 (by simp), hs4_s0, hs4_s11, hsub1, hmul6, hgd_fields.2.2.1]
             exact hmsg_leaf_extract ans ⟨rem' - 1, hlt1⟩,
          by simp [s6, sgSymBgsLayerInner.res, RegFile.get, E.eval, BGS_T],
          hregs5.trans (SymState.regsPreserved sgPresBgsLayerInner s5 _) (by simp) (by decide),
          fun a => by rw [SymState.memEq_of_nil sgMemNilBgsLayerInner s5 _ a, hmem5 a]⟩
    obtain ⟨kM, cM, s6, hkM, hcM, hstMid, hpc6, hs6_22, hs6_24, hregs46, hmem46⟩ := hMid
    -- 3. sgBlkBgsLayerLf (5 steps, 8 cycles due to `mul`): s7 = leaves[rem'], gp = 0
    have hstLf : Steps signImage s6 5 8 _ :=
      symRun_reloc sgSymBgsLayerLf sgIndepBgsLayerLf hsubLf s6 hpc6 trivial
    set s7 := sgSymBgsLayerLf.res.st.toState s6
      (sgSymBgsLayerLf.res.pc.eval s6 + (0x1000#64 + BitVec.ofNat 64 (4 * 81) - 0x1000#64))
    have hpc7 : s7.pc = SG_PC_sign_bgs_tau := by
      simp only [s7, SymState.toState_pc, sgSymBgsLayerLf.res, E.eval]; decide
    have hregs67 : RegsPreserved [.x3, .x5, .x6, .x23] s6 s7 := SymState.regsPreserved sgPresBgsLayerLf s6 _
    have hmem67 : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil sgMemNilBgsLayerLf s6 _
    have hs7_x23 : s7.getReg .x23 = BitVec.ofNat 64 (gd.leaves ⟨rem', hs_lt⟩).val := by
      have hmul6 : (BitVec.ofNat 64 rem' * 6#64).toNat % 64 = 6 * rem' := by
        rw [show (6#64 : Word) = BitVec.ofNat 64 6 from rfl, BitVec.toNat_mul,
            bv_ofNat_toNat_of_lt (by unfold BGS_R at hs_lt; omega),
            bv_ofNat_toNat_of_lt (by decide),
            Nat.mod_eq_of_lt (by unfold BGS_R at hs_lt; omega : rem' * 6 < 2 ^ 64),
            Nat.mod_eq_of_lt (by unfold BGS_R at hs_lt; omega : rem' * 6 < 64)]
        omega
      simp only [s7, SymState.toState_getReg, sgSymBgsLayerLf.res, RegFile.get, E.eval, BinOp.eval,
        hregs46 .x8 (by decide), hregs46 .x27 (by decide), hs4_s0, hs4_s11, hmul6, hgd_fields.2.2.1]
      exact hmsg_leaf_extract ans ⟨rem', hs_lt⟩
    have hs7_x3 : s7.getReg .x3 = 0#64 := by simp [s7, sgSymBgsLayerLf.res, RegFile.get, E.eval]
    have hregs_s_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x22, .x24, .x28, .x29, .x30, .x31] s s6 :=
      hregs_s_s4.trans hregs46 (by decide) (by decide)
    have hregs_s_s7 : RegsPreserved [.x1, .x3, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x22, .x23, .x24, .x28, .x29, .x30, .x31] s s7 :=
      hregs_s_s6.trans hregs67 (by decide) (by decide)
    have hmem_s_s7 : MemEqOutside [(0x1300, 0x1308)] s s7 := fun a ha => by
      rw [hmem67 a, hmem46 a, hmem_s_s4 a ha]
    have hStepPre : Steps signImage s (4 + 1 + 1 + kU + kM + 5) (4 + 1 + 1 + cU + cM + 8) s7 :=
      Steps.of_eq (((((hstAddr.trans hstLhu).trans hstJalU).trans hstU).trans hstMid).trans hstLf) (by omega) (by omega)
    -- 4. Call signBgsTau_loop (64 owners)
    have hTau := signBgsTau_loop ownerSteps ownerCycles hBuildOwner skSeed r gd.pos.toNat rem'
      openOwner (gd.leaves ⟨rem', hs_lt⟩).val (bgsUnrank (gd.ranks ⟨rem', hs_lt⟩)) rNext sigNodes
      hpos_lt hs_lt hopen_lt (gd.leaves ⟨rem', hs_lt⟩).isLt
      (bgsUnrank_cap (gd.ranks ⟨rem', hs_lt⟩))
      (by constructor
          · intro h7; exact hrn_none.mp (by unfold BGS_R; omega)
          · intro hn; have := hrn_none.mpr hn; unfold BGS_R at this; omega)
      BGS_T 0 [] [] s7 (by unfold BGS_T; decide) (by simp) rfl (by simp) hpc7
      (by rw [hregs_s_s7 .x2 (by decide), hsp])
      hs7_x3
      (by rw [hregs_s_s7 .x4 (by decide), htp])
      (by rw [hregs_s_s7 .x8 (by decide), hs0])
      (by rw [hregs_s_s7 .x18 (by decide), hs2])
      (by rw [hregs_s_s7 .x20 (by decide), hs4])
      (by rw [hregs_s_s7 .x21 (by decide), hs5])
      (by rw [hregs67 .x22 (by decide), hs6_22])
      hs7_x23
      (by rw [hregs67 .x24 (by decide), hs6_24])
      ⟨fun j hj => by
        unfold MachineState.getByte
        rw [hmem_s_s7 _ (fun r' hr' => by
          simp at hr'; subst hr'; right
          rw [alignToDword_toNat, show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
              bv_ofNat_toNat_of_lt (by omega)]; omega)]
        exact hccap.1 j hj,
       TabsAt.of_memEqOutside hmem_s_s7 (by intro r hr; simp at hr; subst hr; decide) hccap.2⟩
      (fun j => by unfold MachineState.getByte; rw [hmem67, hmem46]; exact hdig4 j)
      (fun rs hrs => by
        obtain ⟨hrslen, hrbuf⟩ := hrNext rs hrs
        refine ⟨hrslen, ⟨hrbuf.1, fun i hi => ?_⟩⟩
        have hne7 : rem' ≠ 7 := fun h7 => by have h0 := hrn_none.mp (by unfold BGS_R; omega); rw [h0] at hrs; cases hrs
        have hkeep : ∀ off : Nat, off < 24 →
            s7.getMem (bgsNextPtr rem' + BitVec.ofNat 64 (32 * i + off)) =
              s.getMem (bgsNextPtr rem' + BitVec.ofNat 64 (32 * i + off)) := fun off hoff =>
          hmem_s_s7 _ (fun r' hr' => by
            simp at hr'; subst hr'; right
            unfold bgsNextPtr; rw [if_neg hne7]; split_ifs
            · rw [show ADDR_RNEXT = BitVec.ofNat 64 0x1800 by rfl, bv_ofNat_add,
                  bv_ofNat_toNat_of_lt (by unfold BGS_T at hrslen; omega)]; omega
            · rw [show ADDR_RCUR = BitVec.ofNat 64 0x2000 by rfl, bv_ofNat_add,
                  bv_ofNat_toNat_of_lt (by unfold BGS_T at hrslen; omega)]; omega)
        have hb := hrbuf.2 i hi
        have h0 := hkeep 0 (by omega); simp only [Nat.add_zero] at h0
        exact ⟨h0.trans hb.1, (hkeep 8 (by omega)).trans hb.2.1, (hkeep 16 (by omega)).trans hb.2.2⟩)
      (fun k hk => by omega)
      (by simpa using hsig.of_lowMemEq (LowMemEq.of_memEqOutside hmem_s_s7 (fun r' hr' => by simp at hr'; subst hr'; decide)))
    have hRunTau := SimRun.steps_then hStepPre hTau
    unfold bgsSignLayersM
    simp only [hs_lt, ↓reduceDIte]
    refine (SimRun.bind hRunTau
      (m₂ := 9 + (BGS_T * (ownerSteps + 15) + 550) * rem')
      (P₂ := fun _ _ _ (t : MachineState) (res : List Node × List Node) (c : ExecCost) =>
        t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 109) ∧
        t.getReg .x18 = ADDR_RNEXT ∧
        t.getReg .x22 = BitVec.ofNat 64 gd.uIdx.val ∧
        res.1.length = BGS_T ∧
        RootBufAt ADDR_RNEXT res.1 t ∧
        SigPrefixInv skSeed r BGS_OTREE_SIG_BASE res.2 t ∧
        RegsPreserved bgsLayerClob s t ∧
        MemAlignedEqOutside bgsLayerMem s t ∧
        c.steps ≤ 9 + (BGS_T * (ownerSteps + 15) + 550) * rem' ∧
        c.cycles ≤ 9 + (BGS_T * (ownerCycles + 15) + 550) * rem')
      (fun s8 tauRes c1 ⟨_, ⟨hs8_pc, htau1, htau2, htauBuf, htauSig, hregsTau, hmaTau, _, _⟩, _, _⟩ _ => by
        -- 5. Swap buffers (sgBlkBgsLayerSwap0 + Nxt/Cur + Next)
        have hregs_s_s8 : RegsPreserved [.x1, .x3, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x19, .x22, .x23, .x24, .x28, .x29, .x30, .x31] s s8 :=
          hregs_s_s7.trans hregsTau (by decide) (by decide)
        have hs8_s0 : s8.getReg .x8 = BitVec.ofNat 64 rem' := by rw [hregs_s_s8 .x8 (by decide), hs0]
        have hs8_s4 : s8.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase rem') := by rw [hregs_s_s8 .x20 (by decide), hs4]
        have hs8_s5 : s8.getReg .x21 = bgsCurPtr rem' := by rw [hregs_s_s8 .x21 (by decide), hs5]
        have hs8_s6 : s8.getReg .x22 = BitVec.ofNat 64 openOwner := by rw [hregsTau .x22 (by decide), hregs67 .x22 (by decide), hs6_22]
        have hstSw0 : Steps signImage s8 4 4 _ :=
          symRun_reloc sgSymBgsLayerSwap0 sgIndepBgsLayerSwap0 hsubSwap0 s8 hs8_pc trivial
        set s9 := sgSymBgsLayerSwap0.res.st.toState s8
          (sgSymBgsLayerSwap0.res.pc.eval s8 + (0x1000#64 + BitVec.ofNat 64 (4 * 99) - 0x1000#64))
        have hregs9 : RegsPreserved [.x5, .x18] s8 s9 := SymState.regsPreserved sgPresBgsLayerSwap0 s8 _
        have hmem9 : ∀ a, s9.getMem a = s8.getMem a := SymState.memEq_of_nil sgMemNilBgsLayerSwap0 s8 _
        have hs9_s2 : s9.getReg .x18 = bgsCurPtr rem' := by
          simp [s9, sgSymBgsLayerSwap0.res, RegFile.get, E.eval, hs8_s5]
        have hSwap : ∃ (kSw : Nat) (s10 : MachineState),
            kSw ≤ 6 ∧ Steps signImage s8 kSw kSw s10 ∧
            s10.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 106) ∧
            s10.getReg .x18 = bgsCurPtr rem' ∧
            s10.getReg .x21 = (if rem' % 2 = 1 then ADDR_RNEXT else ADDR_RCUR) ∧
            RegsPreserved [.x5, .x18, .x21] s8 s10 ∧
            (∀ a, s10.getMem a = s8.getMem a) := by
          by_cases hodd : rem' % 2 = 1
          · have hcur : bgsCurPtr rem' = ADDR_RCUR := by simp [bgsCurPtr, hodd]
            have hpc9 : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 103) := by
              simp only [s9, SymState.toState_pc, sgSymBgsLayerSwap0.res, E.eval, CmpOp.eval,
                hs8_s5, hcur, ADDR_RCUR,
                show ((0x2000#64 : Word) == 0x1800#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 99)) 0x10#64
            have hstNxt : Steps signImage s9 2 2 _ :=
              symRun_reloc sgSymBgsLayerSwapNxt sgIndepBgsLayerSwapNxt hsubSwapNxt s9 hpc9 trivial
            set s10 := sgSymBgsLayerSwapNxt.res.st.toState s9
              (sgSymBgsLayerSwapNxt.res.pc.eval s9 + (0x1000#64 + BitVec.ofNat 64 (4 * 103) - 0x1000#64))
            refine ⟨6, s10, by omega, Steps.of_eq (hstSw0.trans hstNxt) rfl rfl,
              by simp only [s10, SymState.toState_pc, sgSymBgsLayerSwapNxt.res, E.eval]
                 exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 103)) 0xc#64,
              by rw [SymState.regsPreserved sgPresBgsLayerSwapNxt s9 _ .x18 (by decide), hs9_s2],
              by rw [if_pos hodd]
                 simp only [s10, SymState.toState_getReg, sgSymBgsLayerSwapNxt.res, RegFile.get, E.eval,
                   s9, sgSymBgsLayerSwap0.res, ADDR_RNEXT],
              hregs9.trans (SymState.regsPreserved sgPresBgsLayerSwapNxt s9 _) (by decide) (by decide),
              fun a => by rw [SymState.memEq_of_nil sgMemNilBgsLayerSwapNxt s9 _ a, hmem9 a]⟩
          · have hcur : bgsCurPtr rem' = ADDR_RNEXT := by simp [bgsCurPtr, hodd]
            have hpc9 : s9.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 105) := by
              simp only [s9, SymState.toState_pc, sgSymBgsLayerSwap0.res, E.eval, CmpOp.eval,
                hs8_s5, hcur, ADDR_RNEXT,
                beq_self_eq_true, ↓reduceIte]
              exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 99)) 0x18#64
            have hstCur : Steps signImage s9 1 1 _ :=
              symRun_reloc sgSymBgsLayerSwapCur sgIndepBgsLayerSwapCur hsubSwapCur s9 hpc9 trivial
            set s10 := sgSymBgsLayerSwapCur.res.st.toState s9
              (sgSymBgsLayerSwapCur.res.pc.eval s9 + (0x1000#64 + BitVec.ofNat 64 (4 * 105) - 0x1000#64))
            refine ⟨5, s10, by omega, Steps.of_eq (hstSw0.trans hstCur) rfl rfl,
              by simp only [s10, SymState.toState_pc, sgSymBgsLayerSwapCur.res, E.eval]
                 exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 105)) 4#64,
              by rw [SymState.regsPreserved sgPresBgsLayerSwapCur s9 _ .x18 (by decide), hs9_s2],
              by rw [if_neg hodd]; simp [s10, sgSymBgsLayerSwapCur.res, RegFile.get, E.eval, ADDR_RCUR],
              hregs9.trans (SymState.regsPreserved sgPresBgsLayerSwapCur s9 _) (by decide) (by decide),
              fun a => by rw [SymState.memEq_of_nil sgMemNilBgsLayerSwapCur s9 _ a, hmem9 a]⟩
        obtain ⟨kSw, s10, hkSw, hstSwap, hpc10, hs10_18, hs10_21, hregs810, hmem810⟩ := hSwap
        have hstNext : Steps signImage s10 3 3 _ :=
          symRun_reloc sgSymBgsLayerNext sgIndepBgsLayerNext hsubNext s10 hpc10 trivial
        set s11 := sgSymBgsLayerNext.res.st.toState s10
          (sgSymBgsLayerNext.res.pc.eval s10 + (0x1000#64 + BitVec.ofNat 64 (4 * 106) - 0x1000#64))
        have hregs11 : RegsPreserved [.x8, .x20] s10 s11 := SymState.regsPreserved sgPresBgsLayerNext s10 _
        have hmem11 : ∀ a, s11.getMem a = s10.getMem a := SymState.memEq_of_nil sgMemNilBgsLayerNext s10 _
        have hregs_s_s10 : RegsPreserved [.x1, .x3, .x5, .x6, .x7, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x18, .x19, .x21, .x22, .x23, .x24, .x28, .x29, .x30, .x31] s s10 :=
          hregs_s_s8.trans hregs810 (by decide) (by decide)
        have hregs_s_s11 : RegsPreserved bgsLayerClob s s11 :=
          hregs_s_s10.trans hregs11 (by decide) (by decide)
        have hma_s_s11 : MemAlignedEqOutside bgsLayerMem s s11 := by
          have m1 : MemAlignedEqOutside bgsLayerMem s s7 :=
            (MemAlignedEqOutside.of_memEqOutside hmem_s_s7).mono (fun r' hr' a ha => by
              simp at hr'; subst hr'; exact ha _ (by simp [bgsLayerMem]))
          have m2 : MemAlignedEqOutside bgsLayerMem s7 s8 :=
            hmaTau.mono (fun r' hr' a ha => by
              simp only [List.mem_cons] at hr'
              rcases hr' with rfl | rfl | hr'
              · exact ha _ (by simp [bgsLayerMem])
              · have h1 := ha (0x1800, 0x2800) (by simp [bgsLayerMem])
                unfold bgsCurRange; split_ifs <;> omega
              · exact ha _ (by simp [bgsLayerMem, hr']))
          exact (m1.trans m2).trans (fun a _ _ _ => by rw [hmem11 a, hmem810 a])
        have hStepEnd : Steps signImage s8 (kSw + 3) (kSw + 3) s11 :=
          Steps.of_eq (hstSwap.trans hstNext) rfl rfl
        have hs10_s0 : s10.getReg .x8 = BitVec.ofNat 64 rem' := by rw [hregs810 .x8 (by decide), hs8_s0]
        have hs10_s4 : s10.getReg .x20 = BitVec.ofNat 64 (bgsLayerSigBase rem') := by rw [hregs810 .x20 (by decide), hs8_s4]
        cases rem' with
        | zero =>
          have hpc11 : s11.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 109) := by
            simp only [s11, SymState.toState_pc, sgSymBgsLayerNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs10_s0, show (BitVec.ofNat 64 0 + 0xffffffffffffffff#64 : Word) = 0xffffffffffffffff#64 by decide,
              show (!(0xffffffffffffffff#64 : Word).slt 0#64) = false by decide,
              Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 106)) 0xc#64
          unfold bgsSignLayersM
          refine (SimRun.of_steps_val (tauRes.1, sigNodes ++ tauRes.2) hStepEnd).conseq (by omega) ?_
          rintro t res c ⟨rfl, rfl, rfl⟩ _
          have hcur0 : bgsCurPtr 0 = ADDR_RNEXT := by decide
          refine ⟨hpc11,
            by rw [hregs11 .x18 (by decide), hs10_18, hcur0],
            by rw [hregs11 .x22 (by decide), hregs810 .x22 (by decide), hs8_s6]; simp [openOwner],
            htau1,
            by rw [hcur0] at htauBuf
               exact ⟨htauBuf.1, fun i hi => by rw [hmem11, hmem810, hmem11, hmem810, hmem11, hmem810]; exact htauBuf.2 i hi⟩,
            by have hsig11 := htauSig.of_lowMemEq (fun a _ => by rw [hmem11 a, hmem810 a])
               simpa [bgsLayerSigBase, BGS_R, BGS_L, BGS_OTREE_SIG_BASE] using hsig11,
            hregs_s_s11, hma_s_s11, by dsimp; omega, by dsimp; omega⟩
        | succ rem'' =>
          have hsub1 : BitVec.ofNat 64 (rem'' + 1) + 0xffffffffffffffff#64 = BitVec.ofNat 64 rem'' :=
            bv_ofNat_add_neg1 (by unfold BGS_R at hs_lt; omega)
          have hsge : (!(BitVec.ofNat 64 rem'').slt 0#64) = true := by
            rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl,
                bv_ofNat_slt (by unfold BGS_R at hs_lt; omega) (by decide)]
            simp
          have hpc11 : s11.pc = SG_PC_sign_bgs_layer := by
            simp only [s11, SymState.toState_pc, sgSymBgsLayerNext.res, E.eval, CmpOp.eval, BinOp.eval,
              hs10_s0, hsub1, hsge, ↓reduceIte]
            decide
          have hsb_next : bgsLayerSigBase (rem'' + 1) + 7 = bgsLayerSigBase rem'' := by
            unfold BGS_R at hs_lt; unfold bgsLayerSigBase BGS_R BGS_L; omega
          have hptr_eq1 : bgsCurPtr (rem'' + 1) = bgsNextPtr rem'' := by
            unfold bgsCurPtr bgsNextPtr
            have hne7 : rem'' ≠ 7 := by unfold BGS_R at hs_lt; omega
            simp only [hne7, ↓reduceIte]
            by_cases hpar : rem'' % 2 = 1 <;>
              simp [hpar, show (rem'' + 1) % 2 = 1 ↔ rem'' % 2 ≠ 1 by omega]
          have hptr_eq2 : (if (rem'' + 1) % 2 = 1 then ADDR_RNEXT else ADDR_RCUR) = bgsCurPtr rem'' := by
            unfold bgsCurPtr
            by_cases hpar : rem'' % 2 = 1
            · rw [if_neg (by omega), if_pos hpar]
            · rw [if_pos (by omega), if_neg hpar]
          have hrec := ih (some tauRes.1) (sigNodes ++ tauRes.2) s11
            (by omega) (by omega)
            (by constructor
                · intro h; unfold BGS_R at hs_lt h; omega
                · intro h; cases h)
            hpc11
            (by rw [hregs_s_s11 .x2 (by decide), hsp])
            (by rw [hregs_s_s11 .x4 (by decide), htp])
            (by simp only [Nat.add_sub_cancel, s11, SymState.toState_getReg, sgSymBgsLayerNext.res,
                  RegFile.get, E.eval, BinOp.eval, hs10_s0, hsub1])
            (by simp only [Nat.add_sub_cancel]; rw [hregs11 .x18 (by decide), hs10_18, hptr_eq1])
            (by simp only [Nat.add_sub_cancel, s11, SymState.toState_getReg, sgSymBgsLayerNext.res,
                  RegFile.get, E.eval, BinOp.eval, hs10_s4, bv_ofNat_add, hsb_next])
            (by simp only [Nat.add_sub_cancel]; rw [hregs11 .x21 (by decide), hs10_21, hptr_eq2])
            (by rw [hregs_s_s11 .x27 (by decide), hs11])
            ⟨fun j hj => by
              rw [aligned_preserves_getByte hma_s_s11 hlm_al _
                (by rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
                (fun r' hr' => by
                  simp only [bgsLayerMem, bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                  rw [show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
                  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]
              exact hccap.1 j hj,
             TabsAt.of_getMem (fun a hal h1 h2 => hma_s_s11 a hal (by omega) (fun r' hr' => by
              simp only [bgsLayerMem, bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)) hccap.2⟩
            (hDp_frame s s11 (fun a hal h1 h2 => hma_s_s11 a hal (by omega) (fun r' hr' => by
              simp only [bgsLayerMem, bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
              rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)) hdp)
            (fun idx => by
              have ha_nat : (ADDR_RANKS + BitVec.ofNat 64 (2 * idx.val)).toNat = 0x1330 + 2 * idx.val := by
                rw [show ADDR_RANKS = BitVec.ofNat 64 0x1330 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by have := idx.isLt; unfold BGS_R at this; omega)]
              rw [aligned_preserves_getHalfword hma_s_s11 hlm_al _
                (by rw [ha_nat]; omega) (by rw [ha_nat]; have := idx.isLt; unfold BGS_R at this; omega)
                (fun r' hr' => by
                  simp only [bgsLayerMem, bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                  rw [ha_nat]; have := idx.isLt; unfold BGS_R at this
                  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]
              exact hranks idx)
            (fun rs hrs => by
              injection hrs with hrs'; subst hrs'
              simp only [Nat.add_sub_cancel]
              rw [← hptr_eq1]
              exact ⟨htau1, ⟨htauBuf.1, fun i hi => by
                rw [hmem11, hmem810, hmem11, hmem810, hmem11, hmem810]; exact htauBuf.2 i hi⟩⟩)
            (by simp only [Nat.add_sub_cancel]
                rw [← hsb_next]
                exact htauSig.of_lowMemEq (fun a _ => by rw [hmem11 a, hmem810 a]))
          refine (SimRun.steps_then hStepEnd hrec).conseq (by omega) ?_
          rintro t res c ⟨c', ⟨htpc, ht18, ht22, ht1, htrb, htsig, hregs', hma', hst', hcy'⟩, _, rfl⟩ _
          exact ⟨htpc, ht18, ht22, ht1, htrb, htsig,
            hregs_s_s11.trans hregs' (fun _ h => h) (fun _ h => h),
            hma_s_s11.trans hma',
            by simp [ExecCost.add]; omega,
            by simp [ExecCost.add]; omega⟩)).conseq (by rw [Nat.mul_succ _ rem', Nat.mul_comm (ownerSteps + 15) BGS_T]; omega) ?_
    rintro t res cost ⟨s8, tauRes, c1, c2, ⟨cT, ⟨_, _, _, _, _, _, _, hstT, hcyT⟩, _, rfl⟩, _,
      ⟨htpc, ht18, ht22, ht1, htrb, htsig, hregs, hma, hst2, hcy2⟩, _, rfl⟩ _
    exact ⟨htpc, ht18, ht22, ht1, htrb, htsig, hregs, hma,
      by simp only [ExecCost.add]; rw [Nat.mul_succ _ rem']; rw [Nat.mul_comm (ownerSteps + 15) BGS_T] at hstT; omega,
      by simp only [ExecCost.add]; rw [Nat.mul_succ _ rem']; rw [Nat.mul_comm (ownerCycles + 15) BGS_T] at hcyT; omega⟩

/-! ============================================================================
    SECTION 7: Phase 5 — Hypertree 4-Layer Signing Loop (`sign_ht_loop`)
    ============================================================================ -/

private def htBuildTreeClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

private def htBuildTreeMem : List (Nat × Nat) :=
  [(0x1000, 0x1180), (0x1200, 0x1220), (0x1600, 0x1740), (0x2800, 0x2970), (0x2a00, 0x2a10),
   (MEMORY_BYTES - 48, MEMORY_BYTES)]

private theorem htSigBase_step (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + htL l + htHeight l = htSigBase (l + 1) := by
  unfold D_LAYERS at hl; interval_cases l <;> decide

private theorem htSigBase_le_total (l : Nat) (hl : l < D_LAYERS) :
    htSigBase l + htL l + htHeight l ≤ TOTAL_NODES := by
  unfold D_LAYERS at hl; interval_cases l <;> decide

private theorem htMaxCtr_le_24 (l : Nat) : htMaxCtr l ≤ 2 ^ 24 := by
  unfold htMaxCtr htCtrBits; decide

private theorem htHeight_le_10 (l : Nat) : htHeight l ≤ 10 := by
  unfold htHeight; rcases l with _ | _ | _ | _ <;> simp

private theorem ctrTable_of_aligned {ctrFts l : Nat} {ctrs : List (BitVec 24)} {s t : MachineState}
    {ranges : List (Nat × Nat)}
    (hl : l ≤ D_LAYERS)
    (h : CtrTableInv ctrFts l ctrs s)
    (hma : MemAlignedEqOutside ranges s t)
    (hout : ∀ rng ∈ ranges, 0x1378 ≤ rng.1 ∨ rng.2 ≤ 0x1350) :
    CtrTableInv ctrFts l ctrs t := by
  have hkeep : ∀ off : Nat, off < 40 → off % 8 = 0 →
      t.getMem (ADDR_CTRS + BitVec.ofNat 64 off) = s.getMem (ADDR_CTRS + BitVec.ofNat 64 off) := fun off hoff hal => by
    have hnat : (ADDR_CTRS + BitVec.ofNat 64 off).toNat = 0x1350 + off := by
      rw [show ADDR_CTRS = BitVec.ofNat 64 0x1350 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact hma _ (by rw [hnat]; omega) (by rw [hnat]; omega) (fun r' hr' => by
      have := hout r' hr'; rw [hnat]; omega)
  have h0 := hkeep 0 (by omega) rfl
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  refine ⟨h0.trans h.hfts, h.hlen, fun j hj => ?_⟩
  have hjl : j < 4 := by unfold D_LAYERS at hl; omega
  exact ⟨(h.hht j hj).1, (hkeep (8 * (j + 1)) (by omega) (by omega)).trans (h.hht j hj).2⟩

private theorem htParams_of_aligned {s t : MachineState} {ranges : List (Nat × Nat)}
    (h : HtParamsTableAt s)
    (hma : MemAlignedEqOutside ranges s t)
    (hout : ∀ rng ∈ ranges, 0x2e00 ≤ rng.1 ∨ rng.2 ≤ 0x2c00) :
    HtParamsTableAt t := by
  intro j hj
  have hkeep : ∀ off : Nat, off ≤ 72 → off % 8 = 0 →
      t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 off) =
        s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 off) := fun off hoff hal => by
    have hnat : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 off).toNat = 0x2c00 + 128 * j + off := by
      rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 by rfl, bv_ofNat_add, bv_ofNat_add,
          bv_ofNat_toNat_of_lt (by omega)]
    exact hma _ (by rw [hnat]; omega) (by rw [hnat]; omega) (fun r' hr' => by
      have := hout r' hr'; rw [hnat]; omega)
  have horig := h j hj
  have h0 := hkeep 0 (by omega) rfl
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact ⟨h0.trans horig.1,
         (hkeep 8 (by omega) rfl).trans horig.2.1,
         (hkeep 16 (by omega) rfl).trans horig.2.2.1,
         (hkeep 24 (by omega) rfl).trans horig.2.2.2.1,
         (hkeep 32 (by omega) rfl).trans horig.2.2.2.2.1,
         (hkeep 40 (by omega) rfl).trans horig.2.2.2.2.2.1,
         (hkeep 48 (by omega) rfl).trans horig.2.2.2.2.2.2.1,
         (hkeep 56 (by omega) rfl).trans horig.2.2.2.2.2.2.2.1,
         (hkeep 64 (by omega) rfl).trans horig.2.2.2.2.2.2.2.2.1,
         (hkeep 72 (by omega) rfl).trans horig.2.2.2.2.2.2.2.2.2⟩

private def HighMemEqOutside (ranges : List (Nat × Nat)) (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat % 8 = 0 → 0x1000 ≤ a.toNat → a.toNat + 8 ≤ MEMORY_BYTES →
    (∀ r ∈ ranges, a.toNat < r.1 ∨ r.2 ≤ a.toNat) → t.getMem a = s.getMem a

private theorem ctrTable_of_high {ctrFts l : Nat} {ctrs : List (BitVec 24)} {s t : MachineState}
    {ranges : List (Nat × Nat)}
    (hl : l ≤ D_LAYERS)
    (h : CtrTableInv ctrFts l ctrs s)
    (hma : HighMemEqOutside ranges s t)
    (hout : ∀ rng ∈ ranges, 0x1378 ≤ rng.1 ∨ rng.2 ≤ 0x1350) :
    CtrTableInv ctrFts l ctrs t := by
  have hkeep : ∀ off : Nat, off < 40 → off % 8 = 0 →
      t.getMem (ADDR_CTRS + BitVec.ofNat 64 off) = s.getMem (ADDR_CTRS + BitVec.ofNat 64 off) := fun off hoff hal => by
    have hnat : (ADDR_CTRS + BitVec.ofNat 64 off).toNat = 0x1350 + off := by
      rw [show ADDR_CTRS = BitVec.ofNat 64 0x1350 by rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    exact hma _ (by rw [hnat]; omega) (by rw [hnat]; omega) (by rw [hnat]; unfold MEMORY_BYTES; omega) (fun r' hr' => by
      have := hout r' hr'; rw [hnat]; omega)
  have h0 := hkeep 0 (by omega) rfl
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  refine ⟨h0.trans h.hfts, h.hlen, fun j hj => ?_⟩
  have hjl : j < 4 := by unfold D_LAYERS at hl; omega
  exact ⟨(h.hht j hj).1, (hkeep (8 * (j + 1)) (by omega) (by omega)).trans (h.hht j hj).2⟩

private theorem htParams_of_high {s t : MachineState} {ranges : List (Nat × Nat)}
    (h : HtParamsTableAt s)
    (hma : HighMemEqOutside ranges s t)
    (hout : ∀ rng ∈ ranges, 0x2e00 ≤ rng.1 ∨ rng.2 ≤ 0x2c00) :
    HtParamsTableAt t := by
  intro j hj
  have hkeep : ∀ off : Nat, off ≤ 72 → off % 8 = 0 →
      t.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 off) =
        s.getMem (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 off) := fun off hoff hal => by
    have hnat : (ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * j) + BitVec.ofNat 64 off).toNat = 0x2c00 + 128 * j + off := by
      rw [show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 by rfl, bv_ofNat_add, bv_ofNat_add,
          bv_ofNat_toNat_of_lt (by omega)]
    exact hma _ (by rw [hnat]; omega) (by rw [hnat]; omega) (by rw [hnat]; unfold MEMORY_BYTES; omega) (fun r' hr' => by
      have := hout r' hr'; rw [hnat]; omega)
  have horig := h j hj
  have h0 := hkeep 0 (by omega) rfl
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  exact ⟨h0.trans horig.1,
         (hkeep 8 (by omega) rfl).trans horig.2.1,
         (hkeep 16 (by omega) rfl).trans horig.2.2.1,
         (hkeep 24 (by omega) rfl).trans horig.2.2.2.1,
         (hkeep 32 (by omega) rfl).trans horig.2.2.2.2.1,
         (hkeep 40 (by omega) rfl).trans horig.2.2.2.2.2.1,
         (hkeep 48 (by omega) rfl).trans horig.2.2.2.2.2.2.1,
         (hkeep 56 (by omega) rfl).trans horig.2.2.2.2.2.2.2.1,
         (hkeep 64 (by omega) rfl).trans horig.2.2.2.2.2.2.2.2.1,
         (hkeep 72 (by omega) rfl).trans horig.2.2.2.2.2.2.2.2.2⟩

/-- Exact lockstep simulation of `sign_ht_loop` (`idx 175..240`) against
    `signHtLoop skSeed rem remPos curRoot sigNodes ctrs`.
    On failure (`none`), runs `sign_fail` up to the halt ECALL (`x5 = 1, x10 = 1`);
    on success (`some`), lands at `0x1000 + 4 * 241` (`jal ra, pack_ctrs`) with full `SigPrefixInv`
    (all 184 nodes) and all 5 counters in `ADDR_CTRS`. -/
private theorem tabs_of_aligned {s t : MachineState} {ranges : List (Nat × Nat)}
    (h : TabsAt s) (hma : MemAlignedEqOutside ranges s t)
    (hout : ∀ rng ∈ ranges, 0x2bb8 ≤ rng.1 ∨ rng.2 ≤ 0x2a40) : TabsAt t :=
  TabsAt.of_getMem (fun a hal h1 h2 => hma a hal (by omega) (fun r hr => by
    rcases hout r hr with h3 | h3 <;> omega)) h

private theorem tabs_of_high {s t : MachineState} {ranges : List (Nat × Nat)}
    (h : TabsAt s) (hma : HighMemEqOutside ranges s t)
    (hout : ∀ rng ∈ ranges, 0x2bb8 ≤ rng.1 ∨ rng.2 ≤ 0x2a40) : TabsAt t :=
  TabsAt.of_getMem (fun a hal h1 h2 => hma a hal (by omega) (by unfold MEMORY_BYTES; omega) (fun r hr => by
    rcases hout r hr with h3 | h3 <;> omega)) h

private theorem signHt_loop
    (hDecodeWots : ∀ (l : Nat) (_hl : l < D_LAYERS) (ans : BitVec 256) (s : MachineState),
      s.pc = SG_PC_decode_wots →
      s.getReg .x10 = BitVec.ofNat 64 l →
      HtParamsTableAt s →
      s.getMem ADDR_HOUT = ans.extractLsb' 0 64 →
      s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 →
      ∃ (k c : Nat) (t : MachineState),
        k ≤ 186 ∧ c ≤ 324 ∧ Steps signImage s k c t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        (match decodeWots l ans with
         | some v => t.getReg .x10 = 1#64 ∧
             ∀ i : Fin 23, i.val < htL l →
               (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (v i).val
         | none => t.getReg .x10 = 0#64) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31] s t ∧
        MemEqOutside [(0x1300, 0x1318)] s t)
    (htTreeSteps htTreeCycles : Nat)
    (hBuildTree : ∀ (skSeed : BitVec 128) (l tree leaf sigBase : Nat) (vf : Nat → Nat) (s : MachineState),
      l < D_LAYERS → leaf < 2 ^ htHeight l → sigBase + htL l + htHeight l ≤ TOTAL_NODES →
      s.pc = SG_PC_ht_build_tree →
      s.getReg .x2 = SP_INIT →
      s.getReg .x9 = BitVec.ofNat 64 l →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x19 = BitVec.ofNat 64 (htHeight l) →
      s.getReg .x20 = BitVec.ofNat 64 leaf →
      s.getReg .x21 = BitVec.ofNat 64 sigBase →
      s.getReg .x26 = BitVec.ofNat 64 (htL l) →
      s.getReg .x27 = BitVec.ofNat 64 (htW l - 1) →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      (∀ ci < htL l, vf ci ≤ htW l - 1 ∧ (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) →
      (∀ idx, sigBase ≤ idx → idx < sigBase + htL l + htHeight l →
        sigNarrow idx = false → (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) = false) →
      TabsAt s → sigBase = htSigBase l →
      SimRun signImage s (treehashM skSeed l tree (some leaf) (some vf) (htHeight l) 0) htTreeSteps
        (fun t res cost =>
          t.pc = s.getReg .x1 &&& ~~~1#64 ∧
          res.2.1.length = htHeight l ∧
          res.2.2.length = htL l ∧
          t.getReg .x14 = nodeLo0 res.1 ∧
          t.getReg .x15 = nodeLo1 res.1 ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
          RegsPreserved htBuildTreeClob s t ∧
          HighMemEqOutside htBuildTreeMem s t ∧
          SigOutsidePreserved sigBase (sigBase + htL l + htHeight l) s t ∧
          (∀ j (hj : j < res.2.2.length), SigNodeAt t (sigBase + j) res.2.2[j]) ∧
          (∀ j (hj : j < res.2.1.length), SigNodeAt t (sigBase + htL l + j) res.2.1[j]) ∧
          cost.steps ≤ htTreeSteps ∧ cost.cycles ≤ htTreeCycles))
    (skSeed r : BitVec 128) (ctrFts : Nat) :
    ∀ (rem remPos : Nat) (curRoot : Node) (sigNodes : List Node) (ctrs : List (BitVec 24)) (s : MachineState),
      1 ≤ rem → rem ≤ D_LAYERS → remPos < 2 ^ 37 →
      s.pc = SG_PC_sign_ht_loop →
      s.getReg .x2 = SP_INIT →
      s.getReg .x3 = BitVec.ofNat 64 (D_LAYERS - rem) →
      s.getReg .x4 = BitVec.ofNat 64 remPos →
      s.getReg .x23 = nodeLo0 curRoot →
      s.getReg .x24 = nodeLo1 curRoot →
      s.getReg .x25 = BitVec.ofNat 64 (nodeHiBit curRoot) →
      HtParamsTableAt s →
      TabsAt s →
      SigPrefixInv skSeed r (htSigBase (D_LAYERS - rem)) sigNodes s →
      CtrTableInv ctrFts (D_LAYERS - rem) ctrs s →
      SimRun signImage s (signHtLoop skSeed rem remPos curRoot sigNodes ctrs)
        ((210 * 2 ^ 24 + htTreeSteps + 60) * rem)
        (fun t res cost =>
          cost.steps ≤ (210 * 2 ^ 24 + htTreeSteps + 60) * rem ∧
          cost.cycles ≤ (480 * 2 ^ 24 + htTreeCycles + 60) * rem ∧
          match res with
          | none =>
              fetch signImage t = some (.base .ECALL) ∧
              t.getReg .x5 = 1#64 ∧
              t.getReg .x10 = 1#64
          | some (allNodes, ctrsHt) =>
              t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 241) ∧
              t.getReg .x2 = SP_INIT ∧
              SigPrefixInv skSeed r TOTAL_NODES allNodes t ∧
              (∃ hlen : ctrsHt.length = D_LAYERS,
                t.getMem ADDR_CTRS = BitVec.ofNat 64 ctrFts ∧
                ∀ j (hj : j < D_LAYERS),
                  (ctrsHt[j]'(by omega)).toNat < htMaxCtr j ∧
                  t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * (j + 1))) =
                    BitVec.ofNat 64 (ctrsHt[j]'(by omega)).toNat)) := by
  have hsubPre : CodeAt signImage SG_PC_sign_ht_loop sgBlkHtPre := by
    simpa [sgBlkHtPre, SG_PC_sign_ht_loop] using
      CodeAt.sub codeAt_signTop 175 30 (by rw [signTopCode_len]; decide)
  have hsubOk0 : CodeAt signImage SG_PC_sign_hwots_ok sgBlkHWotsOk0 := by
    simpa [sgBlkHWotsOk0, SG_PC_sign_hwots_ok] using
      CodeAt.sub codeAt_signTop 221 6 (by rw [signTopCode_len]; decide)
  have hsubOk1 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 227)) sgBlkHWotsOk1 :=
    CodeAt.sub codeAt_signTop 227 6 (by rw [signTopCode_len]; decide)
  have hsubNext : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 234)) sgBlkHtNext :=
    CodeAt.sub codeAt_signTop 234 7 (by rw [signTopCode_len]; decide)
  have hjal_hbt : signTopCode[233]? = some 0x1a9000ef#32 := rfl
  have hsh7 : (7#64 : Word).toNat % 64 = 7 := rfl
  have hsh8 : (8#64 : Word).toNat % 64 = 8 := rfl
  have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
  have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
  have hsh3 : (3#64 : Word).toNat % 64 = 3 := rfl
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ h1; omega
  | succ rem' ih =>
    intro remPos curRoot sigNodes ctrs s _ hrem_le hpos hpc hsp hgp htp hs7 hs8 hs9 hht htab hsig hctr
    set l := D_LAYERS - (rem' + 1)
    have hl : l < D_LAYERS := by dsimp [l]; unfold D_LAYERS at hrem_le ⊢; omega
    have hctrs_len : ctrs.length = l := hctr.hlen
    have hhl_le : htHeight l ≤ 10 := htHeight_le_10 l
    have hpow_le : 2 ^ htHeight l ≤ 1024 := Nat.pow_le_pow_right (by decide) hhl_le
    set leaf := remPos % 2 ^ htHeight l
    set tree := remPos / 2 ^ htHeight l
    have hleaf_lt_pow : leaf < 2 ^ htHeight l := Nat.mod_lt _ (by positivity)
    have hleaf_lt : leaf < 1024 := lt_of_lt_of_le hleaf_lt_pow hpow_le
    have htree_lt : tree < 2 ^ 37 := lt_of_le_of_lt (Nat.div_le_self _ _) hpos
    -- 1. sgBlkHtPre (30 steps)
    have hbase_ht_off : ∀ off : Nat,
        (BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (0x2c00 + off) =
          ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + BitVec.ofNat 64 off := fun off => by
      rw [bv_ofNat_shl, show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl,
          bv_ofNat_add, bv_ofNat_add, bv_ofNat_add]
      congr 1; omega
    have hht0 : (BitVec.ofNat 64 l <<< 7) + 0x2c00#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) := by
      have h := hbase_ht_off 0
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
    have hht8 : (BitVec.ofNat 64 l <<< 7) + 0x2c08#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 8#64 :=
      hbase_ht_off 8
    have hht16 : (BitVec.ofNat 64 l <<< 7) + 0x2c10#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 16#64 :=
      hbase_ht_off 16
    have hht64 : (BitVec.ofNat 64 l <<< 7) + 0x2c40#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 64#64 :=
      hbase_ht_off 64
    have hht72 : (BitVec.ofNat 64 l <<< 7) + 0x2c48#64 = ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * l) + 72#64 :=
      hbase_ht_off 72
    have hht_av : ∀ off : Nat, off ≤ 72 → off % 8 = 0 →
        accessValid ((BitVec.ofNat 64 l <<< 7) + BitVec.ofNat 64 (0x2c00 + off)) 8 = true := fun off hoff hal => by
      rw [hbase_ht_off off, show ADDR_HT_PARAMS = BitVec.ofNat 64 0x2c00 from rfl, bv_ofNat_add, bv_ofNat_add]
      exact accessValid_of_nat _ 8
        (by rw [bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)]; unfold D_LAYERS at hl; simp [MEMORY_BYTES]; omega)
        (by rw [bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)]; omega)
    have hv0 : accessValid ((BitVec.ofNat 64 l <<< 7) + 0x2c00#64) 8 = true := hht_av 0 (by omega) rfl
    have hv8 : accessValid ((BitVec.ofNat 64 l <<< 7) + 0x2c08#64) 8 = true := hht_av 8 (by omega) rfl
    have hv16 : accessValid ((BitVec.ofNat 64 l <<< 7) + 0x2c10#64) 8 = true := hht_av 16 (by omega) rfl
    have hv64 : accessValid ((BitVec.ofNat 64 l <<< 7) + 0x2c40#64) 8 = true := hht_av 64 (by omega) rfl
    have hv72 : accessValid ((BitVec.ofNat 64 l <<< 7) + 0x2c48#64) 8 = true := hht_av 72 (by omega) rfl
    have hoblPre : sgSymHtPre.res.obligs s := by
      simp only [Result.obligs, sgSymHtPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hgp, hsh7, hv0, hv8, hv16, hv64]
      decide
    have hstPre : Steps signImage s 30 30 _ :=
      symRun_reloc sgSymHtPre sgIndepHtPre hsubPre s hpc hoblPre
    set s1 := sgSymHtPre.res.st.toState s
      (sgSymHtPre.res.pc.eval s + (SG_PC_sign_ht_loop - 0x1000#64))
    have hpc1 : s1.pc = SG_PC_sign_hwots_loop := by
      simp only [s1, SymState.toState_pc, sgSymHtPre.res, E.eval]; decide
    have hregsPre : RegsPreserved [.x5, .x6, .x7, .x8, .x9, .x18, .x19, .x20, .x21, .x26, .x27] s s1 :=
      SymState.regsPreserved sgPresHtPre s _
    have hmemPre : MemEqOutside [(0x1008, 0x1040)] s s1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h1 := ha (0x1008, 0x1040) (by simp)
      simp only [sgSymHtPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [Addr.eval]; intro heq; rw [heq] at h1; revert h1; decide)
    have hht_l := hht l hl
    have hhl_mod : (BitVec.ofNat 64 (htHeight l)).toNat % 64 = htHeight l := by
      rw [bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hs1_s3 : s1.getReg .x19 = BitVec.ofNat 64 (htHeight l) := by
      simp only [s1, SymState.toState_getReg, sgSymHtPre.res, RegFile.get, E.eval, BinOp.eval, hgp, hsh7, hht0]
      exact hht_l.1
    have hs1_s10 : s1.getReg .x26 = BitVec.ofNat 64 (htL l) := by
      simp only [s1, SymState.toState_getReg, sgSymHtPre.res, RegFile.get, E.eval, BinOp.eval, hgp, hsh7, hht8]
      exact hht_l.2.1
    have hs1_s11 : s1.getReg .x27 = BitVec.ofNat 64 (htW l - 1) := by
      have hw_pos : 1 ≤ htW l := by unfold D_LAYERS at hl; interval_cases l <;> decide
      have hw_lt : htW l < 2 ^ 64 := by unfold D_LAYERS at hl; interval_cases l <;> decide
      simp only [s1, SymState.toState_getReg, sgSymHtPre.res, RegFile.get, E.eval, BinOp.eval, hgp, hsh7, hht16,
        hht_l.2.2.1]
      have h := bv_ofNat_add_neg1 (n := htW l - 1) (by omega)
      rwa [Nat.sub_add_cancel hw_pos] at h
    have hs1_s5 : s1.getReg .x21 = BitVec.ofNat 64 (htMaxCtr l) := by
      simp only [s1, SymState.toState_getReg, sgSymHtPre.res, RegFile.get, E.eval, BinOp.eval, hgp, hsh7, hht64]
      exact hht_l.2.2.2.2.2.2.2.2.1
    have hs1_s4 : s1.getReg .x20 = BitVec.ofNat 64 leaf := by
      simp only [s1, SymState.toState_getReg, sgSymHtPre.res, RegFile.get, E.eval, BinOp.eval, hgp, htp, hsh7,
        hht0, hht_l.1, hhl_mod]
      exact bv_ofNat_and_mask remPos (htHeight l) (by omega) hhl_le
    have hs1_s2 : s1.getReg .x18 = BitVec.ofNat 64 tree := by
      simp only [s1, SymState.toState_getReg, sgSymHtPre.res, RegFile.get, E.eval, BinOp.eval, hgp, htp, hsh7,
        hht0, hht_l.1, hhl_mod]
      exact bv_ofNat_shr (by omega)
    have hs1_s1 : s1.getReg .x9 = packHWotsBase l leaf curRoot := by
      simp only [s1, SymState.toState_getReg, sgSymHtPre.res, RegFile.get, E.eval, BinOp.eval,
        hgp, htp, hs9, hsh7, hsh8, hsh12, hsh48, hht0, hht_l.1, hhl_mod]
      rw [bv_ofNat_and_mask remPos (htHeight l) (by omega) hhl_le]
      exact packHWotsBase_eq_or l leaf curRoot (by unfold D_LAYERS at hl; exact hl) hleaf_lt
    have hs1_s0 : s1.getReg .x8 = 0#64 := by simp [s1, sgSymHtPre.res, RegFile.get, E.eval]
    have htail1 : HbufHWotsTail tree curRoot s1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [s1, SymState.toState_getMem, sgSymHtPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
          ADDR_HBUF, hgp, htp, hsh7, hht0, hht_l.1, hhl_mod]
        exact bv_ofNat_shr (by omega)
      · simp [s1, sgSymHtPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hs7]
      · simp [s1, sgSymHtPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, hs8]
      · simp [s1, sgSymHtPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
      · simp [s1, sgSymHtPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
      · simp [s1, sgSymHtPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
      · simp [s1, sgSymHtPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
    have hht1 : HtParamsTableAt s1 :=
      htParams_of_aligned hht (MemAlignedEqOutside.of_memEqOutside hmemPre) (fun r' hr' => by simp at hr'; subst hr'; right; omega)
    -- 2. signHWots_loop
    have hmax_pos : 1 ≤ htMaxCtr l := by unfold htMaxCtr htCtrBits; decide
    have hmax_le : htMaxCtr l ≤ 2 ^ 24 := htMaxCtr_le_24 l
    have hWots := signHWots_loop hDecodeWots l tree leaf curRoot hl hleaf_lt (htMaxCtr l) 0 s1
      hmax_pos (Nat.zero_add _) hpc1
      (by rw [hregsPre .x3 (by decide), hgp])
      hs1_s0 hs1_s1 hs1_s5 hht1 htail1
    have hRunWots := SimRun.steps_then hstPre hWots
    unfold signHtLoop
    dsimp only
    refine (SimRun.bind hRunWots
      (m₂ := htTreeSteps + 25 + (210 * 2 ^ 24 + htTreeSteps + 60) * rem')
      (P₂ := fun _ _ _ (t : MachineState) (res : Option (List Node × List (BitVec 24))) (c : ExecCost) =>
        c.steps ≤ htTreeSteps + 25 + (210 * 2 ^ 24 + htTreeSteps + 60) * rem' ∧
        c.cycles ≤ htTreeCycles + 25 + (480 * 2 ^ 24 + htTreeCycles + 60) * rem' ∧
        match res with
        | none =>
            fetch signImage t = some (.base .ECALL) ∧
            t.getReg .x5 = 1#64 ∧
            t.getReg .x10 = 1#64
        | some (allNodes, ctrsHt) =>
            t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 241) ∧
            t.getReg .x2 = SP_INIT ∧
            SigPrefixInv skSeed r TOTAL_NODES allNodes t ∧
            (∃ hlen : ctrsHt.length = D_LAYERS,
              t.getMem ADDR_CTRS = BitVec.ofNat 64 ctrFts ∧
              ∀ j (hj : j < D_LAYERS),
                (ctrsHt[j]'(by omega)).toNat < htMaxCtr j ∧
                t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * (j + 1))) =
                  BitVec.ofNat 64 (ctrsHt[j]'(by omega)).toNat))
      (fun s2 found c1 ⟨_, ⟨_, _, hmatch⟩, _, _⟩ _ => by
        cases found with
        | none =>
          dsimp only at hmatch ⊢
          refine (signFail_simRun s2 hmatch).conseq (by omega) ?_
          rintro t res c ⟨rfl, hfe, hx5, hx10, rfl⟩ _
          exact ⟨by dsimp; omega, by dsimp; omega, hfe, hx5, hx10⟩
        | some pair =>
          rcases pair with ⟨ctrL, vHt⟩
          rcases hmatch with ⟨hctr_lt, hpc2, hs2_8, hregsW, hmemW, hvf_le, hdig2⟩
          have hregs_s_s2 : RegsPreserved [.x1, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14,
              .x18, .x19, .x20, .x21, .x26, .x27, .x28, .x29, .x30, .x31] s s2 :=
            hregsPre.trans hregsW (by decide) (by decide)
          have hmem_s_s2 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1318)] s s2 := fun a ha => by
            have h0 := ha (0x1000, 0x1040) (by simp)
            have h1 := ha (0x1200, 0x1220) (by simp)
            have h2 := ha (0x1300, 0x1318) (by simp)
            rw [hmemW a (fun r' hr' => by simp [hwotsLoopMem] at hr'; rcases hr' with rfl | rfl | rfl <;> omega),
                hmemPre a (fun r' hr' => by simp at hr'; subst hr'; omega)]
          have hs2_gp : s2.getReg .x3 = BitVec.ofNat 64 l := by rw [hregs_s_s2 .x3 (by decide), hgp]
          -- 3. sgBlkHWotsOk0 (6 steps): store ctrL at ADDR_CTRS + 8 * (l + 1)
          have hctr_addr : ((BitVec.ofNat 64 l + 1#64) <<< 3) + 0x1350#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * (l + 1)) := by
            rw [show (0x1350#64 : Word) = ADDR_CTRS from rfl, BitVec.add_comm,
                show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add, bv_ofNat_shl,
                show (l + 1) * 2 ^ 3 = 8 * (l + 1) by omega]
          have hoblOk0 : sgSymHWotsOk0.res.obligs s2 := by
            have hv : accessValid (((BitVec.ofNat 64 l + 1#64) <<< 3) + 0x1350#64) 8 = true := by
              rw [hctr_addr, show ADDR_CTRS = BitVec.ofNat 64 0x1350 by rfl, bv_ofNat_add]
              exact accessValid_of_nat _ 8
                (by rw [bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)]; unfold D_LAYERS at hl; simp [MEMORY_BYTES]; omega)
                (by rw [bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)]; omega)
            simp only [Result.obligs, sgSymHWotsOk0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hs2_gp, hsh3, hv]
          have hstOk0 : Steps signImage s2 6 6 _ :=
            symRun_reloc sgSymHWotsOk0 sgIndepHWotsOk0 hsubOk0 s2 hpc2 hoblOk0
          set s3 := sgSymHWotsOk0.res.st.toState s2
            (sgSymHWotsOk0.res.pc.eval s2 + (SG_PC_sign_hwots_ok - 0x1000#64))
          have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 227) := by
            simp only [s3, SymState.toState_pc, sgSymHWotsOk0.res, E.eval]
            exact bv_reloc_pc0 SG_PC_sign_hwots_ok 0x18#64
          have hregsOk0 : RegsPreserved [.x5, .x6] s2 s3 := SymState.regsPreserved sgPresHWotsOk0 s2 _
          have hmemOk0_ne : ∀ a : Word, a ≠ ADDR_CTRS + BitVec.ofNat 64 (8 * (l + 1)) → s3.getMem a = s2.getMem a :=
            fun a hne => by
              simp only [s3, SymState.toState_getMem, sgSymHWotsOk0.res, memEval, Addr.eval, E.eval, BinOp.eval,
                hs2_gp, hsh3, hctr_addr, hne, ↓reduceIte]
          have hmemOk0_eq : s3.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * (l + 1))) = BitVec.ofNat 64 ctrL := by
            simp only [s3, SymState.toState_getMem, sgSymHWotsOk0.res, memEval, Addr.eval, E.eval, BinOp.eval,
              hs2_gp, hsh3, hctr_addr, ↓reduceIte, hs2_8]
          -- Updated CtrTableInv at s3
          have hctr3 : CtrTableInv ctrFts (l + 1) (BitVec.ofNat 24 ctrL :: ctrs) s3 := by
            have hctr2 : CtrTableInv ctrFts l ctrs s2 :=
              ctrTable_of_aligned (by omega) hctr (MemAlignedEqOutside.of_memEqOutside hmem_s_s2)
                (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl <;> right <;> omega)
            have haddr_ne : ∀ off : Nat, off < 40 → off ≠ 8 * (l + 1) →
                ADDR_CTRS + BitVec.ofNat 64 off ≠ ADDR_CTRS + BitVec.ofNat 64 (8 * (l + 1)) := fun off hoff hne heq => by
              have h1 := congrArg BitVec.toNat heq
              rw [show ADDR_CTRS = BitVec.ofNat 64 0x1350 by rfl, bv_ofNat_add, bv_ofNat_add,
                  bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)] at h1
              omega
            refine ⟨by rw [hmemOk0_ne _ (by simpa using haddr_ne 0 (by omega) (by omega))]; exact hctr2.hfts,
              by simp [hctrs_len], ?_⟩
            intro j hj
            by_cases hjl : j < l
            · have hget : (BitVec.ofNat 24 ctrL :: ctrs).reverse[j]'(by simp [hctrs_len]; omega) =
                  ctrs.reverse[j]'(by simp [hctrs_len]; exact hjl) := by
                simp only [List.reverse_cons]; exact List.getElem_append_left (by simp [hctrs_len]; exact hjl)
              rw [hget, hmemOk0_ne _ (haddr_ne (8 * (j + 1)) (by unfold D_LAYERS at hl; omega) (by omega))]
              exact hctr2.hht j hjl
            · have hjeq : j = l := by omega
              subst hjeq
              have hget : (BitVec.ofNat 24 ctrL :: ctrs).reverse[l]'(by simp [hctrs_len]) = BitVec.ofNat 24 ctrL := by
                simp only [List.reverse_cons]; rw [List.getElem_append_right (by simp [hctrs_len])]; simp [hctrs_len]
              rw [hget, hmemOk0_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_lt_of_le hctr_lt hmax_le)]
              exact ⟨hctr_lt, rfl⟩
          -- 4. sgBlkHWotsOk1 (6 steps) + jal ht_build_tree (1 step)
          have hs3_gp : s3.getReg .x3 = BitVec.ofNat 64 l := by rw [hregsOk0 .x3 (by decide), hs2_gp]
          have hoblOk1 : sgSymHWotsOk1.res.obligs s3 := by
            simp only [Result.obligs, sgSymHWotsOk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hs3_gp, hsh7, hv72]
          have hstOk1 : Steps signImage s3 6 6 _ :=
            symRun_reloc sgSymHWotsOk1 sgIndepHWotsOk1 hsubOk1 s3 hpc3 hoblOk1
          set s4 := sgSymHWotsOk1.res.st.toState s3
            (sgSymHWotsOk1.res.pc.eval s3 + (0x1000#64 + BitVec.ofNat 64 (4 * 227) - 0x1000#64))
          have hpc4 : s4.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 233) := by
            simp only [s4, SymState.toState_pc, sgSymHWotsOk1.res, E.eval]
            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 227)) 0x18#64
          have hregsOk1 : RegsPreserved [.x5, .x6, .x9, .x21] s3 s4 := SymState.regsPreserved sgPresHWotsOk1 s3 _
          have hmemOk1 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil sgMemNilHWotsOk1 s3 _
          have hht3 : HtParamsTableAt s3 :=
            htParams_of_aligned
              (ranges := [(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1318), (0x1350, 0x1378)])
              hht
              (MemAlignedEqOutside.of_memEqOutside (fun a ha => by
                rw [hmemOk0_ne a (by
                  have h1 := ha (0x1350, 0x1378) (by simp)
                  intro h; rw [h, show ADDR_CTRS = BitVec.ofNat 64 0x1350 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)] at h1
                  unfold D_LAYERS at hl; omega)]
                exact hmem_s_s2 a (fun r' hr' => by
                  simp at hr'; rcases hr' with rfl | rfl | rfl
                  · exact ha (0x1000, 0x1040) (by simp)
                  · exact ha (0x1200, 0x1220) (by simp)
                  · exact ha (0x1300, 0x1318) (by simp))))
              (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl | rfl <;> right <;> omega)
          have htab3 : TabsAt s3 :=
            tabs_of_aligned
              (ranges := [(0x1000, 0x1040), (0x1200, 0x1220), (0x1300, 0x1318), (0x1350, 0x1378)])
              htab
              (MemAlignedEqOutside.of_memEqOutside (fun a ha => by
                rw [hmemOk0_ne a (by
                  have h1 := ha (0x1350, 0x1378) (by simp)
                  intro h; rw [h, show ADDR_CTRS = BitVec.ofNat 64 0x1350 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)] at h1
                  unfold D_LAYERS at hl; omega)]
                exact hmem_s_s2 a (fun r' hr' => by
                  simp at hr'; rcases hr' with rfl | rfl | rfl
                  · exact ha (0x1000, 0x1040) (by simp)
                  · exact ha (0x1200, 0x1220) (by simp)
                  · exact ha (0x1300, 0x1318) (by simp))))
              (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl | rfl <;> right <;> omega)
          have hfJalHbt : fetch signImage s4 = some (.base (.JAL .x1 0x9a8#21)) := by
            rw [top_fetch_eq 233 _ hjal_hbt s4 hpc4, decode_jal_build_tree]
          have hstJalHbt := Steps.of_jal_ra hfJalHbt
          set s5 := (s4.setReg .x1 (s4.pc + 4#64)).setPC (s4.pc + signExtend21 0x9a8#21)
          have hpc5 : s5.pc = SG_PC_ht_build_tree := by
            change s4.pc + signExtend21 0x9a8#21 = _; rw [hpc4]; decide
          have hs5_ra : s5.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 234) := by
            dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc4]; decide
          have hmem45 : ∀ a, s5.getMem a = s3.getMem a := fun a => by
            dsimp only [s5]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemOk1 a]
          have hregs_s2_s4 : RegsPreserved [.x5, .x6, .x9, .x21] s2 s4 :=
            hregsOk0.trans hregsOk1 (by decide) (by decide)
          have hregs_s2_s5 : RegsPreserved [.x1, .x5, .x6, .x9, .x21] s2 s5 :=
            hregs_s2_s4.trans
              ((setReg_regsPreserved (clob := [.x1]) (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp))
              (by decide) (by decide)
          have hlow_s_s5 : LowMemEq s s5 := fun a ha => by
            rw [hmem45 a, hmemOk0_ne a (by
              intro h; rw [h, show ADDR_CTRS = BitVec.ofNat 64 0x1350 by rfl, bv_ofNat_add,
                bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)] at ha; omega)]
            exact hmem_s_s2 a (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl <;> left <;> omega)
          have hsig5 : SigPrefixInv skSeed r (htSigBase l) sigNodes s5 := hsig.of_lowMemEq hlow_s_s5
          have hStepOk : Steps signImage s2 13 13 s5 :=
            Steps.of_eq ((hstOk0.trans hstOk1).trans hstJalHbt) rfl rfl
          -- 5. Call ht_build_tree
          have hBT := hBuildTree skSeed l tree leaf (htSigBase l) (htVf vHt) s5
            hl hleaf_lt_pow (htSigBase_le_total l hl) hpc5
            (by rw [hregs_s2_s5 .x2 (by decide), hregs_s_s2 .x2 (by decide), hsp])
            (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
                simp [s4, sgSymHWotsOk1.res, RegFile.get, E.eval, hs3_gp])
            (by rw [hregs_s2_s5 .x18 (by decide), hregsW .x18 (by decide), hs1_s2])
            (by rw [hregs_s2_s5 .x19 (by decide), hregsW .x19 (by decide), hs1_s3])
            (by rw [hregs_s2_s5 .x20 (by decide), hregsW .x20 (by decide), hs1_s4])
            (by dsimp only [s5]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
                simp only [s4, SymState.toState_getReg, sgSymHWotsOk1.res, RegFile.get, E.eval, BinOp.eval,
                  hs3_gp, hsh7, hht72]
                exact (hht3 l hl).2.2.2.2.2.2.2.2.2)
            (by rw [hregs_s2_s5 .x26 (by decide), hregsW .x26 (by decide), hs1_s10])
            (by rw [hregs_s2_s5 .x27 (by decide), hregsW .x27 (by decide), hs1_s11])
            hsig5.hsk0 hsig5.hsk1
            (fun ci hci => by
              have hci23 : ci < 23 := lt_of_lt_of_le hci (by unfold D_LAYERS at hl; interval_cases l <;> decide)
              refine ⟨hvf_le ci hci, ?_⟩
              unfold MachineState.getByte
              rw [hmem45, hmemOk0_ne _ (by
                intro h; have := congrArg BitVec.toNat h
                rw [alignToDword_toNat, show ADDR_DIGITS = BitVec.ofNat 64 0x1300 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega), show ADDR_CTRS = BitVec.ofNat 64 0x1350 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by unfold D_LAYERS at hl; omega)] at this; omega)]
              change (s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = _
              simpa [htVf, hci23] using hdig2 ⟨ci, hci23⟩ hci)
            (fun idx hlo hhi => hsig5.hhiZero idx hlo (lt_of_lt_of_le hhi (htSigBase_le_total l hl)))
            (TabsAt.of_eq hmem45 htab3) rfl
          have hRunBT := SimRun.steps_then hStepOk hBT
          refine (SimRun.bind hRunBT
            (m₂ := 7 + (210 * 2 ^ 24 + htTreeSteps + 60) * rem')
            (P₂ := fun _ _ _ (t : MachineState) (res : Option (List Node × List (BitVec 24))) (c : ExecCost) =>
              c.steps ≤ 7 + (210 * 2 ^ 24 + htTreeSteps + 60) * rem' ∧
              c.cycles ≤ 7 + (480 * 2 ^ 24 + htTreeCycles + 60) * rem' ∧
              match res with
              | none =>
                  fetch signImage t = some (.base .ECALL) ∧
                  t.getReg .x5 = 1#64 ∧
                  t.getReg .x10 = 1#64
              | some (allNodes, ctrsHt) =>
                  t.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 241) ∧
                  t.getReg .x2 = SP_INIT ∧
                  SigPrefixInv skSeed r TOTAL_NODES allNodes t ∧
                  (∃ hlen : ctrsHt.length = D_LAYERS,
                    t.getMem ADDR_CTRS = BitVec.ofNat 64 ctrFts ∧
                    ∀ j (hj : j < D_LAYERS),
                      (ctrsHt[j]'(by omega)).toNat < htMaxCtr j ∧
                      t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * (j + 1))) =
                        BitVec.ofNat 64 (ctrsHt[j]'(by omega)).toNat))
            (fun s6 btRes c2 ⟨_, ⟨hs6_pc, hauth_len, hch_len, hs6_14, hs6_15, hs6_16, hregsBT, hmaBT, hsigPres, hchAt, hauthAt, _, _⟩, _, _⟩ _ => by
              have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 234) := by rw [hs6_pc, hs5_ra]; decide
              -- 6. sgBlkHtNext (7 steps)
              have hstNext : Steps signImage s6 7 7 _ :=
                symRun_reloc sgSymHtNext sgIndepHtNext hsubNext s6 hpc6 trivial
              set s7 := sgSymHtNext.res.st.toState s6
                (sgSymHtNext.res.pc.eval s6 + (0x1000#64 + BitVec.ofNat 64 (4 * 234) - 0x1000#64))
              have hregsNext : RegsPreserved [.x3, .x4, .x5, .x23, .x24, .x25] s6 s7 :=
                SymState.regsPreserved sgPresHtNext s6 _
              have hmemNext : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil sgMemNilHtNext s6 _
              -- Updated SigPrefixInv (appending chainsL ++ authL)
              have hsig6 : SigPrefixInv skSeed r (htSigBase (l + 1)) (sigNodes ++ btRes.2.2 ++ btRes.2.1) s6 := by
                rw [List.append_assoc, ← htSigBase_step l hl, Nat.add_assoc]
                refine hsig5.append_block (k := htL l + htHeight l) (extra := btRes.2.2 ++ btRes.2.1)
                  (by rw [← Nat.add_assoc]; exact htSigBase_le_total l hl)
                  (by simp [hch_len, hauth_len])
                  (by rw [← Nat.add_assoc]; exact hsigPres) ?_
                intro j hj
                simp only [List.length_append, hch_len, hauth_len] at hj
                by_cases hjl : j < htL l
                · rw [List.getElem_append_left (by rw [hch_len]; exact hjl)]
                  exact hchAt j (by rw [hch_len]; exact hjl)
                · rw [List.getElem_append_right (by rw [hch_len]; omega)]
                  simpa [hch_len, show htSigBase l + htL l + (j - htL l) = htSigBase l + j by omega] using
                    hauthAt (j - htL l) (by rw [hauth_len]; omega)
              have hsig7 : SigPrefixInv skSeed r (htSigBase (l + 1)) (sigNodes ++ btRes.2.2 ++ btRes.2.1) s7 :=
                hsig6.of_lowMemEq (fun a _ => hmemNext a)
              have hctr7 : CtrTableInv ctrFts (l + 1) (BitVec.ofNat 24 ctrL :: ctrs) s7 :=
                ctrTable_of_high (by omega) hctr3
                  (fun a hal hge hle hr => (hmemNext a).trans ((hmaBT a hal hge hle hr).trans (hmem45 a)))
                  (fun r' hr' => by
                    simp only [htBuildTreeMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
              have hht7 : HtParamsTableAt s7 :=
                htParams_of_high hht3
                  (fun a hal hge hle hr => (hmemNext a).trans ((hmaBT a hal hge hle hr).trans (hmem45 a)))
                  (fun r' hr' => by
                    simp only [htBuildTreeMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
              have htab7 : TabsAt s7 :=
                tabs_of_high htab3
                  (fun a hal hge hle hr => (hmemNext a).trans ((hmaBT a hal hge hle hr).trans (hmem45 a)))
                  (fun r' hr' => by
                    simp only [htBuildTreeMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
              have hs6_gp : s6.getReg .x3 = BitVec.ofNat 64 l := by
                rw [hregsBT .x3 (by decide), hregs_s2_s5 .x3 (by decide), hs2_gp]
              have hs6_sp : s6.getReg .x2 = SP_INIT := by
                rw [hregsBT .x2 (by decide), hregs_s2_s5 .x2 (by decide), hregs_s_s2 .x2 (by decide), hsp]
              have hs6_s2 : s6.getReg .x18 = BitVec.ofNat 64 tree := by
                rw [hregsBT .x18 (by decide), hregs_s2_s5 .x18 (by decide), hregsW .x18 (by decide), hs1_s2]
              have hslt : BitVec.slt (BitVec.ofNat 64 l + 1#64) 4#64 = decide (l + 1 < D_LAYERS) := by
                rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
                    show (4#64 : Word) = BitVec.ofNat 64 D_LAYERS from rfl]
                exact bv_ofNat_slt (by unfold D_LAYERS at hl; omega) (by unfold D_LAYERS; decide)
              cases rem' with
              | zero =>
                have hl3 : l = 3 := by dsimp [l]; unfold D_LAYERS; omega
                have hge : ¬ (l + 1 < D_LAYERS) := by unfold D_LAYERS; omega
                have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 241) := by
                  simp only [s7, SymState.toState_pc, sgSymHtNext.res, E.eval, CmpOp.eval, BinOp.eval,
                    hs6_gp, hslt, hge, decide_false, Bool.false_eq_true, ↓reduceIte]
                  exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 234)) 0x1c#64
                unfold signHtLoop
                refine (SimRun.of_steps_val (some (sigNodes ++ btRes.2.2 ++ btRes.2.1,
                    (BitVec.ofNat 24 ctrL :: ctrs).reverse)) hstNext).conseq (by omega) ?_
                rintro t res c ⟨rfl, rfl, rfl⟩ _
                refine ⟨by dsimp; omega, by dsimp; omega, hpc7,
                  by rw [hregsNext .x2 (by decide), hs6_sp],
                  by simpa [hl3, htSigBase, TOTAL_NODES] using hsig7,
                  ⟨by simp [hctrs_len, hl3, D_LAYERS], hctr7.hfts, fun j hj => by
                    exact hctr7.hht j (by rw [hl3]; unfold D_LAYERS at hj; omega)⟩⟩
              | succ rem'' =>
                have hlt : l + 1 < D_LAYERS := by dsimp [l]; unfold D_LAYERS at hrem_le ⊢; omega
                have hl_next : D_LAYERS - (rem'' + 1) = l + 1 := by dsimp [l]; unfold D_LAYERS at hrem_le ⊢; omega
                have hpc7 : s7.pc = SG_PC_sign_ht_loop := by
                  simp only [s7, SymState.toState_pc, sgSymHtNext.res, E.eval, CmpOp.eval, BinOp.eval,
                    hs6_gp, hslt, hlt, decide_true, ↓reduceIte]
                  decide
                have hrec := ih tree btRes.1 (sigNodes ++ btRes.2.2 ++ btRes.2.1) (BitVec.ofNat 24 ctrL :: ctrs) s7
                  (by omega) (by omega) htree_lt hpc7
                  (by rw [hregsNext .x2 (by decide), hs6_sp])
                  (by rw [hl_next]
                      simp only [s7, SymState.toState_getReg, sgSymHtNext.res, RegFile.get, E.eval, BinOp.eval,
                        hs6_gp, bv_ofNat_add])
                  (by simp [s7, sgSymHtNext.res, RegFile.get, E.eval, hs6_s2])
                  (by simp [s7, sgSymHtNext.res, RegFile.get, E.eval, hs6_14])
                  (by simp [s7, sgSymHtNext.res, RegFile.get, E.eval, hs6_15])
                  (by simp [s7, sgSymHtNext.res, RegFile.get, E.eval, hs6_16])
                  hht7 htab7 (by rwa [hl_next]) (by rwa [hl_next])
                refine (SimRun.steps_then hstNext hrec).conseq (by omega) ?_
                rintro t res c ⟨c', ⟨hst', hcy', hmatch'⟩, _, rfl⟩ _
                exact ⟨by simp [ExecCost.add]; omega, by simp [ExecCost.add]; omega, hmatch'⟩)).conseq (by omega) ?_
          rintro t res c ⟨s6, btRes, c2a, c2b, ⟨cB, ⟨_, _, _, _, _, _, _, _, _, _, _, hstB, hcyB⟩, _, rfl⟩, _,
            ⟨hst2, hcy2, hmatch2⟩, _, rfl⟩ _
          exact ⟨by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, hmatch2⟩)).conseq (by rw [Nat.mul_succ _ rem']; omega) ?_
    rintro t res cost ⟨s2, found, c1, c2, ⟨cW, ⟨hstW, hcyW, _⟩, _, rfl⟩, _, ⟨hst2, hcy2, hmatch2⟩, _, rfl⟩ _
    exact ⟨by simp only [ExecCost.add]; rw [Nat.mul_succ _ rem']; omega,
      by simp only [ExecCost.add]; rw [Nat.mul_succ _ rem']; omega, hmatch2⟩

/-! ============================================================================
    SECTION 8: Master `sign` Composition (`sign_simRun_of_specs` & Certificate Theorems)
    ============================================================================ -/

/-- Exact subroutine contract consumed by top-level `sign` (`CodebookHelpers`, `BgsOwner`, `BuildTree`). -/
structure SignSubSpecs where
  BgsDpAt : MachineState → Prop
  hDp_frame : ∀ s t,
    (∀ a : Word, a.toNat % 8 = 0 → 0x1400 ≤ a.toNat → a.toNat < 0x1500 → t.getMem a = s.getMem a) →
    BgsDpAt s → BgsDpAt t
  hBuildDp : ∀ (s : MachineState),
    s.pc = SG_PC_bgs_build_dp → CCapTableAt s →
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 6500 ∧ c ≤ 6500 ∧ Steps signImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧ BgsDpAt t ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x1400, 0x1500)] s t
  hCheckHMsg : ∀ (ans : BitVec 256) (s : MachineState),
    s.pc = SG_PC_bgs_check_hmsg →
    s.getMem ADDR_DIG = hMsgW0 ans →
    s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans →
    s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans →
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 35 ∧ c ≤ 35 ∧ Steps signImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if (decodeHMsg ans).isSome then 1#64 else 0#64) ∧
      RegsPreserved [.x5, .x6, .x7, .x10] s t ∧ (∀ a, t.getMem a = s.getMem a)
  hExtractRanks : ∀ (ans : BitVec 256) (s : MachineState),
    s.pc = SG_PC_bgs_extract_ranks →
    s.getMem (ADDR_DIG + 16#64) = hMsgW2 ans →
    s.getMem (ADDR_DIG + 24#64) = hMsgW3 ans →
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 100 ∧ c ≤ 200 ∧ Steps signImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      RanksTableAt ans t ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x1330, 0x1340)] s t
  hUnrank : ∀ (rank : Fin BGS_N) (s : MachineState),
    s.pc = SG_PC_bgs_unrank →
    s.getReg .x10 = BitVec.ofNat 64 rank.val →
    BgsDpAt s →
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 500 ∧ c ≤ 500 ∧ Steps signImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (∀ j : Fin 7, (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (bgsUnrank rank j).val) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x1300, 0x1308)] s t
  hDecodeWots : ∀ (l : Nat) (_hl : l < D_LAYERS) (ans : BitVec 256) (s : MachineState),
    s.pc = SG_PC_decode_wots →
    s.getReg .x10 = BitVec.ofNat 64 l →
    HtParamsTableAt s →
    s.getMem ADDR_HOUT = ans.extractLsb' 0 64 →
    s.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 →
    ∃ (k c : Nat) (t : MachineState),
      k ≤ 186 ∧ c ≤ 324 ∧ Steps signImage s k c t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (match decodeWots l ans with
       | some v => t.getReg .x10 = 1#64 ∧
           ∀ i : Fin 23, i.val < htL l →
             (t.getByte (ADDR_DIGITS + BitVec.ofNat 64 i.val)).toNat = (v i).val
       | none => t.getReg .x10 = 0#64) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x30, .x31] s t ∧
      MemEqOutside [(0x1300, 0x1318)] s t
  ownerSteps : Nat
  ownerCycles : Nat
  hOwnerSteps : ownerSteps ≤ 1_000_000
  hOwnerCycles : ownerCycles ≤ 5_000_000
  hBuildOwner : ∀ (skSeed : BitVec 128) (pos layer owner sigBase : Nat)
      (rNext : Option (List Node)) (targetLeaf : Option Nat) (cw : Option BgsDigits)
      (rNextPtr : Word) (s : MachineState),
    pos < 2 ^ 37 → layer < BGS_R → owner < BGS_T →
    (∀ rs, rNext = some rs → rs.length = BGS_T ∧ RootBufAt rNextPtr rs s ∧
      (rNextPtr = ADDR_RNEXT ∨ rNextPtr = ADDR_RCUR)) →
    (rNext = none → rNextPtr = 0#64) →
    (∀ tl, targetLeaf = some tl → tl < BGS_T ∧ sigBase + 7 ≤ TOTAL_NODES ∧
      (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧
        ∀ j : Fin 7, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (d j).val) ∧
      (∀ idx, sigBase ≤ idx → idx < sigBase + 7 →
        sigNarrow idx = false ∧ (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) = false)) →
    s.pc = SG_PC_bgs_build_owner →
    s.getReg .x2 = SP_INIT →
    s.getReg .x8 = BitVec.ofNat 64 layer →
    s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) →
    s.getReg .x18 = rNextPtr →
    s.getReg .x19 = (match targetLeaf with | none => 0xffffffffffffffff#64 | some tl => BitVec.ofNat 64 tl) →
    s.getReg .x20 = BitVec.ofNat 64 sigBase →
    s.getMem 16#64 = skSeed.extractLsb' 0 64 →
    s.getMem 24#64 = skSeed.extractLsb' 64 64 →
    CCapTableAt s →
    SimRun signImage s (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw) ownerSteps
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved bgsBuildOwnerClob s t ∧
        MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsBuildOwnerMem) s t ∧
        (targetLeaf = none → SigOutsidePreserved 0 0 s t) ∧
        (∀ tl, targetLeaf = some tl →
          res.2.length = 7 ∧
          SigOutsidePreserved sigBase (sigBase + 7) s t ∧
          (∀ j (hj : j < res.2.length), SigNodeAt t (sigBase + j) res.2[j])) ∧
        cost.steps ≤ ownerSteps ∧ cost.cycles ≤ ownerCycles)
  htTreeSteps : Nat
  htTreeCycles : Nat
  hHtTreeSteps : htTreeSteps ≤ 200_000_000
  hHtTreeCycles : htTreeCycles ≤ 1_000_000_000
  hBuildTree : ∀ (skSeed : BitVec 128) (l tree leaf sigBase : Nat) (vf : Nat → Nat) (s : MachineState),
    l < D_LAYERS → leaf < 2 ^ htHeight l → sigBase + htL l + htHeight l ≤ TOTAL_NODES →
    s.pc = SG_PC_ht_build_tree →
    s.getReg .x2 = SP_INIT →
    s.getReg .x9 = BitVec.ofNat 64 l →
    s.getReg .x18 = BitVec.ofNat 64 tree →
    s.getReg .x19 = BitVec.ofNat 64 (htHeight l) →
    s.getReg .x20 = BitVec.ofNat 64 leaf →
    s.getReg .x21 = BitVec.ofNat 64 sigBase →
    s.getReg .x26 = BitVec.ofNat 64 (htL l) →
    s.getReg .x27 = BitVec.ofNat 64 (htW l - 1) →
    s.getMem 16#64 = skSeed.extractLsb' 0 64 →
    s.getMem 24#64 = skSeed.extractLsb' 64 64 →
    (∀ ci < htL l, vf ci ≤ htW l - 1 ∧ (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) →
    (∀ idx, sigBase ≤ idx → idx < sigBase + htL l + htHeight l →
      sigNarrow idx = false → (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) = false) →
      TabsAt s → sigBase = htSigBase l →
    SimRun signImage s (treehashM skSeed l tree (some leaf) (some vf) (htHeight l) 0) htTreeSteps
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        res.2.1.length = htHeight l ∧
        res.2.2.length = htL l ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved htBuildTreeClob s t ∧
        HighMemEqOutside htBuildTreeMem s t ∧
        SigOutsidePreserved sigBase (sigBase + htL l + htHeight l) s t ∧
        (∀ j (hj : j < res.2.2.length), SigNodeAt t (sigBase + j) res.2.2[j]) ∧
        (∀ j (hj : j < res.2.1.length), SigNodeAt t (sigBase + htL l + j) res.2.1[j]) ∧
        cost.steps ≤ htTreeSteps ∧ cost.cycles ≤ htTreeCycles)

private def SIGN_MAX_STEPS : Nat := 20_000_000_000
private def SIGN_MAX_CYCLES : Nat := 60_000_000_000

/-- Master lockstep `SimRun` of `signImage` from `initialState submission .sign (sk, msg)`
    against `signIdeal (sk, msg)` up to the final halt `ECALL`. -/
private theorem sign_simRun_of_specs (specs : SignSubSpecs) (sk : SecretKey) (msg : Message) :
    SimRun signImage (initialState submission .sign (sk, msg)) (signIdeal (sk, msg)) SIGN_MAX_STEPS
      (fun t res cost =>
        fetch signImage t = some (.base .ECALL) ∧
        t.getReg .x5 = 1#64 ∧
        cost.steps ≤ SIGN_MAX_STEPS ∧
        cost.cycles ≤ SIGN_MAX_CYCLES ∧
        match res with
        | none => t.getReg .x10 = 1#64
        | some sig =>
            t.getReg .x10 = 0#64 ∧
            readBuffer t LAYOUT_SIG S_BYTES = sig) := by
  have hsubPrfPre : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 2)) sgBlkPrfPre :=
    CodeAt.sub codeAt_signTop 2 21 (by rw [signTopCode_len]; decide)
  have hsubPrfPost : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 24)) sgBlkPrfPost :=
    CodeAt.sub codeAt_signTop 24 11 (by rw [signTopCode_len]; decide)
  have hsubOk0 : CodeAt signImage SG_PC_sign_hmsg_ok sgBlkHMsgOk0 := by
    simpa [sgBlkHMsgOk0, SG_PC_sign_hmsg_ok] using
      CodeAt.sub codeAt_signTop 51 3 (by rw [signTopCode_len]; decide)
  have hsubOk1 : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 55)) sgBlkHMsgOk1 :=
    CodeAt.sub codeAt_signTop 55 9 (by rw [signTopCode_len]; decide)
  have hsubUInit : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 109)) sgBlkUInit :=
    CodeAt.sub codeAt_signTop 109 3 (by rw [signTopCode_len]; decide)
  have hsubHtInit : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 171)) sgBlkHtInit :=
    CodeAt.sub codeAt_signTop 171 4 (by rw [signTopCode_len]; decide)
  have hsubOk : CodeAt signImage (0x1000#64 + BitVec.ofNat 64 (4 * 242)) sgBlkOk :=
    CodeAt.sub codeAt_signTop 242 2 (by rw [signTopCode_len]; decide)
  have hjal_it  : signTopCode[0]?   = some 0x3d4000ef#32 := rfl
  have hjal_dp  : signTopCode[1]?   = some 0x544000ef#32 := rfl
  have hecall23 : signTopCode[23]?  = some 0x00000073#32 := rfl
  have hjal_er  : signTopCode[54]?  = some 0x624000ef#32 := rfl
  have hjal_pc  : signTopCode[241]? = some 0x4b5000ef#32 := rfl
  have hecall244 : signTopCode[244]? = some 0x00000073#32 := rfl
  have hsh27 : (27#64 : Word).toNat % 64 = 27 := rfl
  set s0 := initialState submission .sign (sk, msg)
  set skPrf := skPrfOf sk
  set skSeed := skSeedOf sk
  have hs0_pc : s0.pc = 0x1000#64 := initialState_sign_pc sk msg
  have hs0_sp : s0.getReg .x2 = SP_INIT := initialState_sign_sp sk msg
  have hs0_skPrf := initialState_sign_skPrf sk msg
  have hs0_skSeed := initialState_sign_skSeed sk msg
  have hs0_msg := initialState_sign_msg sk msg
  have hs0_zero := initialState_sign_zero sk msg
  -- 1. [0] jal init_tables + initTables_spec
  have hfJalIt : fetch signImage s0 = some (.base (.JAL .x1 0x3d4#21)) := by
    rw [top_fetch_eq 0 _ hjal_it s0 (by simpa using hs0_pc), decode_jal_init_tables]
  have hstJalIt := Steps.of_jal_ra hfJalIt
  set s0a := (s0.setReg .x1 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 0x3d4#21)
  have hpc0a : s0a.pc = SG_PC_init_tables := by
    change s0.pc + signExtend21 0x3d4#21 = _; rw [hs0_pc]; decide
  have hs0a_ra : s0a.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs0_pc]
  have hs0a_mem : ∀ a, s0a.getMem a = s0.getMem a := fun a => by
    dsimp only [s0a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨s1, hstIt, hs1_pc, hccap1, hht1, hregsIt, hmemIt⟩ :=
    initTables_spec codeAt_initTables_sign initJmp_sign codeAt_tabInit_sign s0a hpc0a
  have hpc1 : s1.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 1) := by rw [hs1_pc, hs0a_ra]; decide
  -- 2. [1] jal bgs_build_dp + hBuildDp
  have hfJalDp : fetch signImage s1 = some (.base (.JAL .x1 0x544#21)) := by
    rw [top_fetch_eq 1 _ hjal_dp s1 hpc1, decode_jal_build_dp]
  have hstJalDp := Steps.of_jal_ra hfJalDp
  set s1a := (s1.setReg .x1 (s1.pc + 4#64)).setPC (s1.pc + signExtend21 0x544#21)
  have hpc1a : s1a.pc = SG_PC_bgs_build_dp := by
    change s1.pc + signExtend21 0x544#21 = _; rw [hpc1]; decide
  have hs1a_ra : s1a.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by
    dsimp only [s1a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc1]; decide
  have hs1a_mem : ∀ a, s1a.getMem a = s1.getMem a := fun a => by
    dsimp only [s1a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  obtain ⟨kDp, cDp, s2, hkDp, hcDp, hstDp, hs2_pc, hdp2, hregsDp, hmemDp⟩ :=
    specs.hBuildDp s1a hpc1a ⟨fun j hj => by unfold MachineState.getByte; rw [hs1a_mem]; exact hccap1.1 j hj,
      TabsAt.of_eq hs1a_mem hccap1.2⟩
  have hpc2 : s2.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 2) := by rw [hs2_pc, hs1a_ra]; decide
  have hs2_sp : s2.getReg .x2 = SP_INIT := by
    rw [hregsDp .x2 (by decide)]
    dsimp only [s1a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
      hregsIt .x2 (by decide)]
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0_sp]
  have hmem_s0_s2 : MemEqOutside [(0x1320, 0x1328), (0x1400, 0x1500), (0x2c00, 0x2e00), (0x2a40, 0x2bb8)] s0 s2 := fun a ha => by
    rw [hmemDp a (fun r' hr' => by simp at hr'; subst hr'; exact ha (0x1400, 0x1500) (by simp)),
        hs1a_mem a,
        hmemIt a (fun r' hr' => by
          simp [initTablesMem] at hr'; rcases hr' with rfl | rfl | rfl
          · exact ha (0x1320, 0x1328) (by simp)
          · exact ha (0x2c00, 0x2e00) (by simp)
          · exact ha (0x2a40, 0x2bb8) (by simp)),
        hs0a_mem a]
  have hlow_s0_s2 : LowMemEq s0 s2 :=
    LowMemEq.of_memEqOutside hmem_s0_s2 (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl | rfl <;> decide)
  -- 3. [2..22] sgBlkPrfPre + [23] ecall (wirePrfMsg skPrf msg)
  have hstPrfPre : Steps signImage s2 21 21 _ :=
    symRun_reloc sgSymPrfPre sgIndepPrfPre hsubPrfPre s2 hpc2 trivial
  set s3 := sgSymPrfPre.res.st.toState s2
    (sgSymPrfPre.res.pc.eval s2 + (0x1000#64 + BitVec.ofNat 64 (4 * 2) - 0x1000#64))
  have hpc3 : s3.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 23) := by
    simp only [s3, SymState.toState_pc, sgSymPrfPre.res, E.eval]
    exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 2)) 0x54#64
  have hregs3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s2 s3 :=
    SymState.regsPreserved sgPresPrfPre s2 _
  have hmem3_out : MemEqOutside [(0x1000, 0x1040)] s2 s3 := by
    apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [sgSymPrfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval]; intro heq; rw [heq] at h1; revert h1; decide)
  have hs3_x5 : s3.getReg .x5 = 0#64 := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval]
  have hs3_x6 : s3.getReg .x6 = ADDR_HBUF := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs3_x10 : s3.getReg .x10 = ADDR_HBUF := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval]
  have hs3_x12 : s3.getReg .x12 = ADDR_HOUT := by simp [s3, sgSymPrfPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hfEc23 : fetch signImage s3 = some (.base .ECALL) := by
    rw [top_fetch_eq 23 _ hecall23 s3 hpc3, decode_ecall]
  have hval23 : hashArgumentsValid s3 = true :=
    hashArgumentsValid_of s3 ADDR_HBUF ADDR_HOUT 1 hs3_x10 hs3_x11 hs3_x12
      le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq23 : hashInput s3 = wirePrfMsg skPrf msg := by
    rw [hashInput_eq_mkQuery s3 ADDR_HBUF 1 le_rfl hs3_x10 hs3_x11 (by decide) (by decide)]
    unfold wirePrfMsg
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [s3, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF, TAG_PRF_MSG]
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 1) = 0x1008#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 0#64 (by decide)]; exact hs0_skPrf.1
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 2) = 0x1010#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 8#64 (by decide)]; exact hs0_skPrf.2
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 3) = 0x1018#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 48#64 (by decide)]; simpa [LAYOUT_MSG] using hs0_msg 0 (by decide)
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 4) = 0x1020#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 56#64 (by decide)]; simpa [LAYOUT_MSG] using hs0_msg 1 (by decide)
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 5) = 0x1028#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 64#64 (by decide)]; simpa [LAYOUT_MSG] using hs0_msg 2 (by decide)
    · simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
        ADDR_HBUF, show (0x1000#64 : Word) + BitVec.ofNat 64 (8 * 6) = 0x1030#64 by decide,
        BitVec.reduceEq, ↓reduceIte]
      rw [hlow_s0_s2 72#64 (by decide)]; simpa [LAYOUT_MSG] using hs0_msg 3 (by decide)
    · simp [s3, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
  have hStepInit : Steps signImage s0 (1 + 493 + 1 + kDp + 21) (1 + 538 + 1 + cDp + 21) s3 :=
    Steps.of_eq ((((hstJalIt.trans hstIt).trans hstJalDp).trans hstDp).trans hstPrfPre) (by omega) (by omega)
  have hRunPrf := SimRun.steps_then hStepInit (SimRun.of_hash hfEc23 hs3_x5 hval23 hq23)
  unfold signIdeal
  dsimp only
  refine (SimRun.bind hRunPrf
    (m₂ := 19_990_000_000)
    (P₂ := fun _ _ _ (t : MachineState) (res : Option (Bytes S_BYTES)) (c : ExecCost) =>
      fetch signImage t = some (.base .ECALL) ∧
      t.getReg .x5 = 1#64 ∧
      c.steps ≤ 19_990_000_000 ∧
      c.cycles ≤ 59_990_000_000 ∧
      match res with
      | none => t.getReg .x10 = 1#64
      | some sig =>
          t.getReg .x10 = 0#64 ∧
          readBuffer t LAYOUT_SIG S_BYTES = sig)
    (fun sH rAns c1 ⟨_, ⟨hsH, _⟩, _, _⟩ _ => by
      subst hsH
      set r := rAns.extractLsb' 0 128
      have hpcH : (writeHash s3 rAns).pc = 0x1000#64 + BitVec.ofNat 64 (4 * 24) := by
        rw [writeHash_pc, hpc3, BitVec.add_assoc]; rfl
      have hwOut := writeHash_getMem_words s3 rAns
      rw [hs3_x12] at hwOut
      have hr_lo0 : rAns.extractLsb' 0 64 = r.extractLsb' 0 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [r, hi]
      have hr_lo1 : rAns.extractLsb' 64 64 = r.extractLsb' 64 64 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [r, hi]
      -- 4. [24..34] sgBlkPrfPost (11 steps)
      have hsH_x6 : (writeHash s3 rAns).getReg .x6 = ADDR_HBUF := by rw [writeHash_getReg, hs3_x6]
      have hoblPost : sgSymPrfPost.res.obligs (writeHash s3 rAns) := by
        simp only [Result.obligs, sgSymPrfPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hsH_x6]
        decide
      have hstPrfPost : Steps signImage (writeHash s3 rAns) 11 11 _ :=
        symRun_reloc sgSymPrfPost sgIndepPrfPost hsubPrfPost (writeHash s3 rAns) hpcH hoblPost
      set s4 := sgSymPrfPost.res.st.toState (writeHash s3 rAns)
        (sgSymPrfPost.res.pc.eval (writeHash s3 rAns) + (0x1000#64 + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
      have hpc4 : s4.pc = SG_PC_sign_hmsg_loop := by
        simp only [s4, SymState.toState_pc, sgSymPrfPost.res, E.eval]; decide
      have hregs4 : RegsPreserved [.x7, .x8, .x9, .x18, .x28, .x29] (writeHash s3 rAns) s4 :=
        SymState.regsPreserved sgPresPrfPost _ _
      have hmem4_out : MemEqOutside [(0x0050, 0x0060), (0x1008, 0x1018)] (writeHash s3 rAns) s4 := by
        apply SymState.memEqOutside _ _
        intro kv hkv a ha
        have h1 := ha (0x0050, 0x0060) (by simp)
        have h2 := ha (0x1008, 0x1018) (by simp)
        simp only [sgSymPrfPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl | rfl | rfl <;>
          (simp only [Addr.eval, E.eval, hsH_x6]; intro heq; rw [heq] at h1 h2; revert h1 h2; decide)
      have hmem_s2_s4 : MemEqOutside [(0x0050, 0x0060), (0x1000, 0x1040), (0x1200, 0x1220)] s2 s4 := fun a ha => by
        have h0 := ha (0x0050, 0x0060) (by simp)
        have h1 := ha (0x1000, 0x1040) (by simp)
        have h2 := ha (0x1200, 0x1220) (by simp)
        rw [hmem4_out a (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl <;> omega),
            writeHash_getMem_ne s3 rAns a
              (by rw [hs3_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
              (by rw [hs3_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
              (by rw [hs3_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
              (by rw [hs3_x12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2),
            hmem3_out a (fun r' hr' => by simp at hr'; subst hr'; omega)]
      have htail4 : HbufHMsgTail r msg s4 := by
        have hkeep_hbuf : ∀ (a : Word), 0x1018 ≤ a.toNat → a.toNat < 0x1040 → s4.getMem a = s3.getMem a := fun a ha1 ha2 => by
          rw [hmem4_out a (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl <;> omega),
              writeHash_getMem_ne s3 rAns a
                (by rw [hs3_x12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
                (by rw [hs3_x12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
                (by rw [hs3_x12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
                (by rw [hs3_x12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
            hsH_x6, ADDR_HBUF, show (0x1000#64 : Word) + 8#64 = 0x1008#64 by decide,
            show (0x1000#64 : Word) + 16#64 = 0x1010#64 by decide, BitVec.reduceEq, ↓reduceIte,
            show (0x1200#64 : Word) = ADDR_HOUT from rfl, hwOut.1, hr_lo0]
        · simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
            hsH_x6, ADDR_HBUF, show (0x1000#64 : Word) + 16#64 = 0x1010#64 by decide,
            ↓reduceIte,
            show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, hwOut.2.1, hr_lo1]
        · rw [hkeep_hbuf _ (by decide) (by decide)]
          simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
            ADDR_HBUF, hlow_s0_s2 48#64 (by decide)]
          simpa [LAYOUT_MSG] using hs0_msg 0 (by decide)
        · rw [hkeep_hbuf _ (by decide) (by decide)]
          simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
            ADDR_HBUF, hlow_s0_s2 56#64 (by decide)]
          simpa [LAYOUT_MSG] using hs0_msg 1 (by decide)
        · rw [hkeep_hbuf _ (by decide) (by decide)]
          simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
            ADDR_HBUF, hlow_s0_s2 64#64 (by decide)]
          simpa [LAYOUT_MSG] using hs0_msg 2 (by decide)
        · rw [hkeep_hbuf _ (by decide) (by decide)]
          simp only [s3, SymState.toState_getMem, sgSymPrfPre.res, memEval, Addr.eval, E.eval,
            ADDR_HBUF, hlow_s0_s2 72#64 (by decide)]
          simpa [LAYOUT_MSG] using hs0_msg 3 (by decide)
        · rw [hkeep_hbuf _ (by decide) (by decide)]
          simp [s3, sgSymPrfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
      have hsig4 : SigPrefixInv skSeed r 0 [] s4 := by
        refine ⟨by decide,
          by rw [hmem_s2_s4 16#64 (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl <;> left <;> decide),
                 hlow_s0_s2 16#64 (by decide)]; exact hs0_skSeed.1,
          by rw [hmem_s2_s4 24#64 (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl <;> left <;> decide),
                 hlow_s0_s2 24#64 (by decide)]; exact hs0_skSeed.2,
          by simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
               hsH_x6, LAYOUT_SIG, ADDR_HBUF, show (0x1000#64 : Word) + 8#64 = 0x1008#64 by decide,
               show (0x1000#64 : Word) + 16#64 = 0x1010#64 by decide, BitVec.reduceEq, ↓reduceIte,
               show (0x1200#64 : Word) = ADDR_HOUT from rfl, hwOut.1, hr_lo0],
          by simp only [s4, SymState.toState_getMem, sgSymPrfPost.res, memEval, Addr.eval, E.eval,
               hsH_x6, LAYOUT_SIG, ADDR_HBUF, show BitVec.ofNat 64 (80 + 8) = 88#64 by decide,
               show (0x1000#64 : Word) + 8#64 = 0x1008#64 by decide,
               show (0x1000#64 : Word) + 16#64 = 0x1010#64 by decide, BitVec.reduceEq, ↓reduceIte,
               show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, hwOut.2.1, hr_lo1],
          fun idx _ hhi _ => by
            have hp := hiPos_le idx hhi
            unfold MachineState.getByte
            have hdw : (alignToDword (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).toNat =
                (LAYOUT_SIG + OFF_HI + hiPos idx / 8) / 8 * 8 := by
              rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold HI_BITS at hp; unfold LAYOUT_SIG OFF_HI; omega)]
              omega
            rw [hmem_s2_s4 _ (fun r' hr' => by
                  simp at hr'; rw [hdw]; unfold HI_BITS at hp; unfold LAYOUT_SIG OFF_HI
                  rcases hr' with rfl | rfl | rfl <;> omega),
                hlow_s0_s2 _ (by rw [hdw]; unfold HI_BITS at hp; unfold LAYOUT_SIG OFF_HI; omega),
                hs0_zero _ (by rw [hdw]; unfold HI_BITS at hp; unfold LAYOUT_SIG OFF_HI; omega)]
            simp [extractByte],
          rfl, fun _ h => nomatch h⟩
      -- 5. signHMsg_loop
      have hHMsg := signHMsg_loop specs.hCheckHMsg r msg M_FTS 0 s4
        (by unfold M_FTS FTS_CTR_BITS; decide) (Nat.zero_add _) hpc4
        (by simp [s4, sgSymPrfPost.res, RegFile.get, E.eval])
        (by simp [s4, sgSymPrfPost.res, RegFile.get, E.eval, M_FTS, FTS_CTR_BITS])
        (by simp [s4, sgSymPrfPost.res, RegFile.get, E.eval, ADDR_HBUF])
        htail4
      have hRunHMsg := SimRun.steps_then hstPrfPost hHMsg
      refine (SimRun.bind hRunHMsg
        (m₂ := 16_000_000_000)
        (P₂ := fun _ _ _ (t : MachineState) (res : Option (Bytes S_BYTES)) (c : ExecCost) =>
          fetch signImage t = some (.base .ECALL) ∧
          t.getReg .x5 = 1#64 ∧
          c.steps ≤ 16_000_000_000 ∧
          c.cycles ≤ 45_000_000_000 ∧
          match res with
          | none => t.getReg .x10 = 1#64
          | some sig =>
              t.getReg .x10 = 0#64 ∧
              readBuffer t LAYOUT_SIG S_BYTES = sig)
        (fun s5 found c2 ⟨_, ⟨_, _, hmatch⟩, _, _⟩ _ => by
          cases found with
          | none =>
            dsimp only at hmatch ⊢
            refine (signFail_simRun s5 hmatch).conseq (by omega) ?_
            rintro t res c ⟨rfl, hfe, hx5, hx10, rfl⟩ _
            exact ⟨hfe, hx5, by dsimp; omega, by dsimp; omega, hx10⟩
          | some pair =>
            rcases pair with ⟨ctrFts, gd⟩
            rcases hmatch with ⟨ans, hdec, hctrFts_lt, hpc5, hs5_x8, hdig5, hregs5, hmem5⟩
            have hs5_sp : s5.getReg .x2 = SP_INIT := by
              rw [hregs5 .x2 (by decide), hregs4 .x2 (by decide), writeHash_getReg, hregs3 .x2 (by decide), hs2_sp]
            -- 6. [51..53] sgBlkHMsgOk0 + [54] jal bgs_extract_ranks + hExtractRanks + [55..63] sgBlkHMsgOk1
            have hstOk0 : Steps signImage s5 3 3 _ :=
              symRun_reloc sgSymHMsgOk0 sgIndepHMsgOk0 hsubOk0 s5 hpc5 trivial
            set s6 := sgSymHMsgOk0.res.st.toState s5
              (sgSymHMsgOk0.res.pc.eval s5 + (SG_PC_sign_hmsg_ok - 0x1000#64))
            have hpc6 : s6.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 54) := by
              simp only [s6, SymState.toState_pc, sgSymHMsgOk0.res, E.eval]
              exact bv_reloc_pc0 SG_PC_sign_hmsg_ok 0xc#64
            have hregs6 : RegsPreserved [.x5] s5 s6 := SymState.regsPreserved sgPresHMsgOk0 s5 _
            have hmem6_ne : ∀ a : Word, a ≠ ADDR_CTRS → s6.getMem a = s5.getMem a := fun a hne => by
              simp only [s6, SymState.toState_getMem, sgSymHMsgOk0.res, memEval, Addr.eval, E.eval,
                show (0x1350#64 : Word) = ADDR_CTRS from rfl, hne, ↓reduceIte]
            have hmem6_ctr : s6.getMem ADDR_CTRS = BitVec.ofNat 64 ctrFts := by
              simp only [s6, SymState.toState_getMem, sgSymHMsgOk0.res, memEval, Addr.eval, E.eval,
                show (0x1350#64 : Word) = ADDR_CTRS from rfl, ↓reduceIte, hs5_x8]
            have hfJalEr : fetch signImage s6 = some (.base (.JAL .x1 0x624#21)) := by
              rw [top_fetch_eq 54 _ hjal_er s6 hpc6, decode_jal_ext_ranks]
            have hstJalEr := Steps.of_jal_ra hfJalEr
            set s6a := (s6.setReg .x1 (s6.pc + 4#64)).setPC (s6.pc + signExtend21 0x624#21)
            have hpc6a : s6a.pc = SG_PC_bgs_extract_ranks := by
              change s6.pc + signExtend21 0x624#21 = _; rw [hpc6]; decide
            have hs6a_ra : s6a.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 55) := by
              dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc6]; decide
            have hs6a_mem : ∀ a, s6a.getMem a = s6.getMem a := fun a => by
              dsimp only [s6a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
            obtain ⟨kEr, cEr, s7, hkEr, hcEr, hstEr, hs7_pc, hranks7, hregsEr, hmemEr⟩ :=
              specs.hExtractRanks ans s6a hpc6a
                (by rw [hs6a_mem, hmem6_ne _ (by decide)]; exact hdig5 2 (by decide))
                (by rw [hs6a_mem, hmem6_ne _ (by decide)]; exact hdig5 3 (by decide))
            have hpc7 : s7.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 55) := by rw [hs7_pc, hs6a_ra]; decide
            have hstOk1 : Steps signImage s7 9 9 _ :=
              symRun_reloc sgSymHMsgOk1 sgIndepHMsgOk1 hsubOk1 s7 hpc7 trivial
            set s8 := sgSymHMsgOk1.res.st.toState s7
              (sgSymHMsgOk1.res.pc.eval s7 + (0x1000#64 + BitVec.ofNat 64 (4 * 55) - 0x1000#64))
            have hpc8 : s8.pc = SG_PC_sign_bgs_layer := by
              simp only [s8, SymState.toState_pc, sgSymHMsgOk1.res, E.eval]; decide
            have hregs8 : RegsPreserved [.x4, .x5, .x6, .x8, .x18, .x20, .x21, .x27] s7 s8 :=
              SymState.regsPreserved sgPresHMsgOk1 s7 _
            have hmem8 : ∀ a, s8.getMem a = s7.getMem a := SymState.memEq_of_nil sgMemNilHMsgOk1 s7 _
            have hStepOk : Steps signImage s5 (3 + 1 + kEr + 9) (3 + 1 + cEr + 9) s8 :=
              Steps.of_eq (((hstOk0.trans hstJalEr).trans hstEr).trans hstOk1) (by omega) (by omega)
            have hmem_s4_s8 : MemEqOutside [(0x1000, 0x1008), (0x1240, 0x1260), (0x1330, 0x1340), (0x1350, 0x1358)] s4 s8 := fun a ha => by
              rw [hmem8 a, hmemEr a (fun r' hr' => by simp at hr'; subst hr'; exact ha (0x1330, 0x1340) (by simp)),
                  hs6a_mem a,
                  hmem6_ne a (by have h := ha (0x1350, 0x1358) (by simp); intro heq; rw [heq] at h; simp [ADDR_CTRS] at h),
                  hmem5 a (fun r' hr' => by
                    simp [hmsgLoopMem] at hr'; rcases hr' with rfl | rfl
                    · exact ha (0x1000, 0x1008) (by simp)
                    · exact ha (0x1240, 0x1260) (by simp))]
            have hmem_s2_s8 : MemEqOutside [(0x0050, 0x0060), (0x1000, 0x1040), (0x1200, 0x1220),
                (0x1240, 0x1260), (0x1330, 0x1340), (0x1350, 0x1358)] s2 s8 := fun a ha => by
              rw [hmem_s4_s8 a (fun r' hr' => by
                    simp at hr'; rcases hr' with rfl | rfl | rfl | rfl
                    · have h := ha (0x1000, 0x1040) (by simp); omega
                    · exact ha (0x1240, 0x1260) (by simp)
                    · exact ha (0x1330, 0x1340) (by simp)
                    · exact ha (0x1350, 0x1358) (by simp)),
                  hmem_s2_s4 a (fun r' hr' => by
                    simp at hr'; rcases hr' with rfl | rfl | rfl
                    · exact ha (0x0050, 0x0060) (by simp)
                    · exact ha (0x1000, 0x1040) (by simp)
                    · exact ha (0x1200, 0x1220) (by simp))]
            have hs8_sp : s8.getReg .x2 = SP_INIT := by
              rw [hregs8 .x2 (by decide), hregsEr .x2 (by decide)]
              dsimp only [s6a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
                hregs6 .x2 (by decide), hs5_sp]
            have hgd_pos : gd.pos = extractPos ans := by
              unfold decodeHMsg at hdec; split_ifs at hdec; injection hdec with h; rw [← h]
            have hs7_dig0 : s7.getMem ADDR_DIG = ans.extractLsb' 0 64 := by
              rw [hmemEr _ (fun r' hr' => by simp at hr'; subst hr'; left; decide),
                  hs6a_mem, hmem6_ne _ (by decide)]; simpa using hdig5 0 (by decide)
            have hs7_dig8 : s7.getMem (ADDR_DIG + 8#64) = hMsgW1 ans := by
              rw [hmemEr _ (fun r' hr' => by simp at hr'; subst hr'; left; decide),
                  hs6a_mem, hmem6_ne _ (by decide)]; exact hdig5 1 (by decide)
            have hs8_tp : s8.getReg .x4 = BitVec.ofNat 64 gd.pos.toNat := by
              simp only [s8, SymState.toState_getReg, sgSymHMsgOk1.res, RegFile.get, E.eval, BinOp.eval,
                hsh27, show (0x1240#64 : Word) = ADDR_DIG from rfl, hs7_dig0, hgd_pos]
              exact hmsg_pos_extract ans
            have hs8_s11 : s8.getReg .x27 = hMsgW1 ans := by
              simp only [s8, SymState.toState_getReg, sgSymHMsgOk1.res, RegFile.get, E.eval,
                show (0x1248#64 : Word) = ADDR_DIG + 8#64 by decide, hs7_dig8]
            have hccap8 : CCapTableAt s8 := ⟨fun j hj => by
              unfold MachineState.getByte
              have hdw : (alignToDword (ADDR_CCAP + BitVec.ofNat 64 j)).toNat = 0x1320 := by
                rw [alignToDword_toNat, show ADDR_CCAP = BitVec.ofNat 64 0x1320 by rfl, bv_ofNat_add,
                    bv_ofNat_toNat_of_lt (by omega)]; omega
              rw [hmem_s2_s8 _ (fun r' hr' => by simp at hr'; rw [hdw]; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega),
                  hmemDp _ (fun r' hr' => by simp at hr'; subst hr'; rw [hdw]; left; omega),
                  hs1a_mem]
              exact hccap1.1 j hj,
             TabsAt.of_getMem (fun a hal h1 h2 => by
              rw [hmem_s2_s8 _ (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega),
                  hmemDp _ (fun r' hr' => by simp at hr'; subst hr'; omega),
                  hs1a_mem]) hccap1.2⟩
            have hdp8 : specs.BgsDpAt s8 :=
              specs.hDp_frame s2 s8 (fun a _ h1 h2 => hmem_s2_s8 a (fun r' hr' => by
                simp at hr'; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)) hdp2
            have hranks8 : RanksTableAt ans s8 := fun idx => by
              unfold MachineState.getHalfword; rw [hmem8]; exact hranks7 idx
            have hht8 : HtParamsTableAt s8 :=
              htParams_of_aligned
                (ranges := [(0x0050, 0x0060), (0x1000, 0x1040), (0x1200, 0x1220),
                  (0x1240, 0x1260), (0x1330, 0x1340), (0x1350, 0x1358), (0x1400, 0x1500)])
                hht1
                (fun a _ _ ha => by
                  rw [hmem_s2_s8 a (fun r' hr' => by
                        simp at hr'; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
                        · exact ha (0x0050, 0x0060) (by simp)
                        · exact ha (0x1000, 0x1040) (by simp)
                        · exact ha (0x1200, 0x1220) (by simp)
                        · exact ha (0x1240, 0x1260) (by simp)
                        · exact ha (0x1330, 0x1340) (by simp)
                        · exact ha (0x1350, 0x1358) (by simp)),
                      hmemDp a (fun r' hr' => by simp at hr'; subst hr'; exact ha (0x1400, 0x1500) (by simp)),
                      hs1a_mem a])
                (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> right <;> omega)
            have hsig8 : SigPrefixInv skSeed r 0 [] s8 :=
              hsig4.of_lowMemEq (LowMemEq.of_memEqOutside hmem_s4_s8
                (fun r' hr' => by simp at hr'; rcases hr' with rfl | rfl | rfl | rfl <;> decide))
            have hctr8 : CtrTableInv ctrFts 0 [] s8 :=
              ⟨by rw [hmem8, hmemEr _ (fun r' hr' => by simp at hr'; subst hr'; right; decide),
                      hs6a_mem, hmem6_ctr],
               rfl, fun _ hj => nomatch hj⟩
            -- 7. bgsSignFtsM = signBgsLayer_loop (rem=8) >>= signULevel_loop (rem=6)
            have hLayers := signBgsLayer_loop specs.BgsDpAt specs.hDp_frame specs.hUnrank
              specs.ownerSteps specs.ownerCycles specs.hBuildOwner skSeed r ans gd hdec
              BGS_R none [] s8 (by unfold BGS_R; decide) le_rfl (by simp) hpc8 hs8_sp hs8_tp
              (by simp [s8, sgSymHMsgOk1.res, RegFile.get, E.eval, BGS_R])
              (by simp [s8, sgSymHMsgOk1.res, RegFile.get, E.eval, bgsNextPtr, BGS_R])
              (by simp [s8, sgSymHMsgOk1.res, RegFile.get, E.eval, bgsLayerSigBase, BGS_R, BGS_L])
              (by simp [s8, sgSymHMsgOk1.res, RegFile.get, E.eval, bgsCurPtr, BGS_R, ADDR_RCUR])
              hs8_s11 hccap8 hdp8 hranks8 (fun _ h => nomatch h)
              (by simpa [bgsLayerSigBase, BGS_R, BGS_L] using hsig8)
            have hRunLayers := SimRun.steps_then hStepOk hLayers
            dsimp only
            unfold bgsSignFtsM
            rw [bind_assoc]
            refine (SimRun.bind hRunLayers
              (m₂ := 15_000_000_000)
              (P₂ := fun _ _ _ (t : MachineState) (res : Option (Bytes S_BYTES)) (c : ExecCost) =>
                fetch signImage t = some (.base .ECALL) ∧
                t.getReg .x5 = 1#64 ∧
                c.steps ≤ 15_000_000_000 ∧
                c.cycles ≤ 40_000_000_000 ∧
                match res with
                | none => t.getReg .x10 = 1#64
                | some sig =>
                    t.getReg .x10 = 0#64 ∧
                    readBuffer t LAYOUT_SIG S_BYTES = sig)
              (fun s9 layRes c3 ⟨_, ⟨hs9_pc, hs9_18, hs9_22, hlayLen, hlayBuf, hlaySig, hregsLay, hmaLay, _, _⟩, _, _⟩ _ => by
                rcases layRes with ⟨layer0Roots, layerSigNodes⟩
                dsimp only
                -- 8. [109..111] sgBlkUInit (3 steps) + signULevel_loop (rem=6)
                have hstUInit : Steps signImage s9 3 3 _ :=
                  symRun_reloc sgSymUInit sgIndepUInit hsubUInit s9 hs9_pc trivial
                set s10 := sgSymUInit.res.st.toState s9
                  (sgSymUInit.res.pc.eval s9 + (0x1000#64 + BitVec.ofNat 64 (4 * 109) - 0x1000#64))
                have hpc10 : s10.pc = SG_PC_sign_u_level := by
                  simp only [s10, SymState.toState_pc, sgSymUInit.res, E.eval]; decide
                have hregsUInit : RegsPreserved [.x8, .x9, .x19] s9 s10 := SymState.regsPreserved sgPresUInit s9 _
                have hmemUInit : ∀ a, s10.getMem a = s9.getMem a := SymState.memEq_of_nil sgMemNilUInit s9 _
                have htab9 : TabsAt s9 := tabs_of_aligned hccap8.2 hmaLay (fun r' hr' => by
                  simp only [bgsLayerMem, bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
                have htab10 : TabsAt s10 := TabsAt.of_eq hmemUInit htab9
                have hULvl := signULevel_loop skSeed r gd.pos.toNat gd.pos.isLt
                  BGS_U 0 gd.uIdx.val layer0Roots [] layerSigNodes s10
                  (by unfold BGS_U; decide) (by unfold BGS_U; decide)
                  (by simpa [BGS_U, BGS_T] using hlayLen)
                  (by simpa [BGS_U, BGS_O] using gd.uIdx.isLt)
                  rfl (by simpa using hlaySig.hlen) hpc10
                  (by rw [hregsUInit .x4 (by decide), hregsLay .x4 (by decide), hs8_tp])
                  (by simp [s10, sgSymUInit.res, RegFile.get, E.eval])
                  (by simp [s10, sgSymUInit.res, RegFile.get, E.eval, BGS_U])
                  (by rw [hregsUInit .x18 (by decide), hs9_18])
                  (by simp [s10, sgSymUInit.res, RegFile.get, E.eval, hs9_22])
                  ⟨hlayBuf.1, fun i hi => by rw [hmemUInit, hmemUInit, hmemUInit]; exact hlayBuf.2 i hi⟩
                  (fun _ _ h => absurd h (by decide)) htab10
                  (by simpa using hlaySig.of_lowMemEq (fun a _ => hmemUInit a))
                have hRunULvl := SimRun.steps_then hstUInit hULvl
                rw [bind_assoc]
                refine (SimRun.bind hRunULvl
                  (m₂ := 14_990_000_000)
                  (P₂ := fun _ _ _ (t : MachineState) (res : Option (Bytes S_BYTES)) (c : ExecCost) =>
                    fetch signImage t = some (.base .ECALL) ∧
                    t.getReg .x5 = 1#64 ∧
                    c.steps ≤ 14_990_000_000 ∧
                    c.cycles ≤ 39_990_000_000 ∧
                    match res with
                    | none => t.getReg .x10 = 1#64
                    | some sig =>
                        t.getReg .x10 = 0#64 ∧
                        readBuffer t LAYOUT_SIG S_BYTES = sig)
                  (fun s11 uRes c4 ⟨_, ⟨hs11_pc, hs11_f0, hs11_f1, hs11_f2, huSig, _, _, hregsU, hmaU, _, _⟩, _, _⟩ _ => by
                    rcases uRes with ⟨forestRoot, uAuth⟩
                    dsimp only
                    rw [pure_bind]
                    dsimp only
                    -- 9. [171..174] sgBlkHtInit (4 steps) + signHt_loop (rem=4)
                    have hs11_x18 : s11.getReg .x18 = ADDR_RNEXT := by
                      rw [hregsU .x18 (by decide), hregsUInit .x18 (by decide), hs9_18]
                    have hoblHtInit : sgSymHtInit.res.obligs s11 := by
                      simp only [Result.obligs, sgSymHtInit.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
                        hs11_x18, BitVec.add_zero]
                      decide
                    have hstHtInit : Steps signImage s11 4 4 _ :=
                      symRun_reloc sgSymHtInit sgIndepHtInit hsubHtInit s11 hs11_pc hoblHtInit
                    set s12 := sgSymHtInit.res.st.toState s11
                      (sgSymHtInit.res.pc.eval s11 + (0x1000#64 + BitVec.ofNat 64 (4 * 171) - 0x1000#64))
                    have hpc12 : s12.pc = SG_PC_sign_ht_loop := by
                      simp only [s12, SymState.toState_pc, sgSymHtInit.res, E.eval]; decide
                    have hregsHtInit : RegsPreserved [.x3, .x23, .x24, .x25] s11 s12 :=
                      SymState.regsPreserved sgPresHtInit s11 _
                    have hmemHtInit : ∀ a, s12.getMem a = s11.getMem a := SymState.memEq_of_nil sgMemNilHtInit s11 _
                    have hht12 : HtParamsTableAt s12 := by
                      have hht9 : HtParamsTableAt s9 := htParams_of_aligned hht8 hmaLay (fun r' hr' => by
                        simp only [bgsLayerMem, bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                        rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
                      exact htParams_of_aligned hht9
                        (fun a hal hlt hr => (hmemHtInit a).trans ((hmaU a hal hlt hr).trans (hmemUInit a)))
                        (fun r' hr' => by
                          simp only [uPairMem, List.mem_cons, List.not_mem_nil, or_false] at hr'
                          rcases hr' with rfl | rfl | rfl | rfl <;> omega)
                    have hctr12 : CtrTableInv ctrFts 0 [] s12 := by
                      have hctr9 : CtrTableInv ctrFts 0 [] s9 := ctrTable_of_aligned (by decide) hctr8 hmaLay (fun r' hr' => by
                        simp only [bgsLayerMem, bgsBuildOwnerMem, MEMORY_BYTES, List.mem_cons, List.not_mem_nil, or_false] at hr'
                        rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
                      exact ctrTable_of_aligned (by decide) hctr9
                        (fun a hal hlt hr => (hmemHtInit a).trans ((hmaU a hal hlt hr).trans (hmemUInit a)))
                        (fun r' hr' => by
                          simp only [uPairMem, List.mem_cons, List.not_mem_nil, or_false] at hr'
                          rcases hr' with rfl | rfl | rfl | rfl <;> omega)
                    have hHt := signHt_loop specs.hDecodeWots specs.htTreeSteps specs.htTreeCycles specs.hBuildTree
                      skSeed r ctrFts D_LAYERS gd.pos.toNat forestRoot (layerSigNodes ++ uAuth) [] s12
                      (by unfold D_LAYERS; decide) le_rfl gd.pos.isLt hpc12
                      (by rw [hregsHtInit .x2 (by decide), hregsU .x2 (by decide), hregsUInit .x2 (by decide),
                              hregsLay .x2 (by decide), hs8_sp])
                      (by simp [s12, sgSymHtInit.res, RegFile.get, E.eval])
                      (by rw [hregsHtInit .x4 (by decide), hregsU .x4 (by decide), hregsUInit .x4 (by decide),
                              hregsLay .x4 (by decide), hs8_tp])
                      (by simp [s12, sgSymHtInit.res, RegFile.get, E.eval, hs11_x18, hs11_f0])
                      (by simp [s12, sgSymHtInit.res, RegFile.get, E.eval, BinOp.eval, hs11_x18, hs11_f1])
                      (by simp [s12, sgSymHtInit.res, RegFile.get, E.eval, BinOp.eval, hs11_x18, hs11_f2])
                      hht12
                      (tabs_of_aligned htab9
                        (fun a hal hlt hr => (hmemHtInit a).trans ((hmaU a hal hlt hr).trans (hmemUInit a)))
                        (fun r' hr' => by
                          simp only [uPairMem, List.mem_cons, List.not_mem_nil, or_false] at hr'
                          rcases hr' with rfl | rfl | rfl | rfl <;> omega))
                      (by simpa [htSigBase, FTS_NODES] using huSig.of_lowMemEq (fun a _ => hmemHtInit a))
                      (by simpa using hctr12)
                    have hRunHt := SimRun.steps_then hstHtInit hHt
                    refine (SimRun.bind hRunHt
                      (m₂ := 120)
                      (P₂ := fun _ _ _ (t : MachineState) (res : Option (Bytes S_BYTES)) (c : ExecCost) =>
                        fetch signImage t = some (.base .ECALL) ∧
                        t.getReg .x5 = 1#64 ∧
                        c.steps ≤ 120 ∧
                        c.cycles ≤ 120 ∧
                        match res with
                        | none => t.getReg .x10 = 1#64
                        | some sig =>
                            t.getReg .x10 = 0#64 ∧
                            readBuffer t LAYOUT_SIG S_BYTES = sig)
                      (fun s13 htRes c5 ⟨_, ⟨_, _, hmatchHt⟩, _, _⟩ _ => by
                        cases htRes with
                        | none =>
                          dsimp only
                          rcases hmatchHt with ⟨hfe, hx5, hx10⟩
                          refine (SimRun.of_steps_val (none : Option (Bytes S_BYTES)) (Steps.refl s13)).conseq (by omega) ?_
                          rintro t res c ⟨rfl, rfl, rfl⟩ _
                          exact ⟨hfe, hx5, by dsimp; omega, by dsimp; omega, hx10⟩
                        | some pairHt =>
                          rcases pairHt with ⟨allNodes, ctrsHt⟩
                          dsimp only
                          rcases hmatchHt with ⟨hpc13, _, hsig13, hclen, hctrF, hctrHt⟩
                          -- 10. [241] jal pack_ctrs + packCtrs_spec (100) + [242..243] sgBlkOk (2)
                          have hfJalPc : fetch signImage s13 = some (.base (.JAL .x1 0xcb4#21)) := by
                            rw [top_fetch_eq 241 _ hjal_pc s13 hpc13, decode_jal_pack_ctrs]
                          have hstJalPc := Steps.of_jal_ra hfJalPc
                          set s13a := (s13.setReg .x1 (s13.pc + 4#64)).setPC (s13.pc + signExtend21 0xcb4#21)
                          have hpc13a : s13a.pc = SG_PC_pack_ctrs := by
                            change s13.pc + signExtend21 0xcb4#21 = _; rw [hpc13]; decide
                          have hs13a_ra : s13a.getReg .x1 = 0x1000#64 + BitVec.ofNat 64 (4 * 242) := by
                            dsimp only [s13a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc13]; decide
                          have hs13a_mem : ∀ a, s13a.getMem a = s13.getMem a := fun a => by
                            dsimp only [s13a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
                          have hc0 := hctrHt 0 (by unfold D_LAYERS; decide)
                          have hc1 := hctrHt 1 (by unfold D_LAYERS; decide)
                          have hc2 := hctrHt 2 (by unfold D_LAYERS; decide)
                          have hc3 := hctrHt 3 (by unfold D_LAYERS; decide)
                          obtain ⟨s14, hstPc, hs14_pc, hregsPc, hbytesPc, houtPc⟩ :=
                            packCtrs_spec codeAt_packCtrs_sign ctrFts
                              (ctrsHt[0]'(by unfold D_LAYERS at hclen; omega)).toNat
                              (ctrsHt[1]'(by unfold D_LAYERS at hclen; omega)).toNat
                              (ctrsHt[2]'(by unfold D_LAYERS at hclen; omega)).toNat
                              (ctrsHt[3]'(by unfold D_LAYERS at hclen; omega)).toNat
                              (by unfold M_FTS FTS_CTR_BITS at hctrFts_lt; exact hctrFts_lt)
                              (by simpa [htMaxCtr, htCtrBits] using hc0.1)
                              (by simpa [htMaxCtr, htCtrBits] using hc1.1)
                              (by simpa [htMaxCtr, htCtrBits] using hc2.1)
                              (by simpa [htMaxCtr, htCtrBits] using hc3.1)
                              s13a hpc13a
                              (by rw [hs13a_mem]; exact hctrF)
                              (by rw [hs13a_mem]; exact hc0.2)
                              (by rw [hs13a_mem]; exact hc1.2)
                              (by rw [hs13a_mem]; exact hc2.2)
                              (by rw [hs13a_mem]; exact hc3.2)
                          have hpc14 : s14.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 242) := by rw [hs14_pc, hs13a_ra]; decide
                          have hstOk : Steps signImage s14 2 2 _ :=
                            symRun_reloc sgSymOk sgIndepOk hsubOk s14 hpc14 trivial
                          set s15 := sgSymOk.res.st.toState s14
                            (sgSymOk.res.pc.eval s14 + (0x1000#64 + BitVec.ofNat 64 (4 * 242) - 0x1000#64))
                          have hpc15 : s15.pc = 0x1000#64 + BitVec.ofNat 64 (4 * 244) := by
                            simp only [s15, SymState.toState_pc, sgSymOk.res, E.eval]
                            exact bv_reloc_pc 0x1000#64 (BitVec.ofNat 64 (4 * 242)) 8#64
                          have hmem15 : ∀ a, s15.getMem a = s14.getMem a := SymState.memEq_of_nil sgMemNilOk s14 _
                          have hbyte15 : ∀ a, s15.getByte a = s14.getByte a := fun a => by
                            unfold MachineState.getByte; rw [hmem15]
                          have hStepFin : Steps signImage s13 103 103 s15 :=
                            Steps.of_eq ((hstJalPc.trans hstPc).trans hstOk) rfl rfl
                          set p : ParsedSig := {
                            r := r
                            nodes := fun k => allNodes.getD k.val 0
                            ctrFts := BitVec.ofNat 26 ctrFts
                            ctrsHt := fun l => ctrsHt.getD l.val 0
                          }
                          have hp_enc : Scheme.Encodable p := by
                            intro j
                            have hjlt : j.val < D_LAYERS := j.isLt
                            have hget : p.ctrsHt j = ctrsHt[j.val]'(by omega) := by
                              dsimp only [p]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
                            rw [hget]; exact (hctrHt j.val hjlt).1
                          have hkeep_lt_ctr : ∀ addr : Nat, addr % 8 = 0 → addr + 8 ≤ LAYOUT_SIG + OFF_CTR →
                              s15.getMem (BitVec.ofNat 64 addr) = s13.getMem (BitVec.ofNat 64 addr) := fun addr hal hle => by
                            rw [hmem15]
                            have hlt64 : addr + 8 < 2 ^ 64 := by unfold LAYOUT_SIG OFF_CTR at hle; omega
                            have h14 := getMem_eq_of_getByte_eq (s := s13a) (t := s14) (a := BitVec.ofNat 64 addr)
                              (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hal)
                              (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
                              (fun j hj => houtPc _ (Or.inl (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)))
                            rw [h14, hs13a_mem]
                          have hrb : readBuffer s15 LAYOUT_SIG S_BYTES = encodeSig p := by
                            refine readBuffer_eq_encodeSig_packed s15 p hp_enc ?_ ?_ ?_
                              ((s13a.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_CTR))).toNat % 4) (Nat.mod_lt _ (by decide)) ?_
                            · exact (hkeep_lt_ctr LAYOUT_SIG (by decide) (by decide)).trans hsig13.hr0
                            · exact (hkeep_lt_ctr (LAYOUT_SIG + 8) (by decide) (by decide)).trans hsig13.hr1
                            · intro k
                              have hklt : k.val < allNodes.length := by rw [hsig13.hlen]; exact k.isLt
                              have hget : p.nodes k = allNodes[k.val]'hklt := by
                                dsimp only [p]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklt]; rfl
                              rw [hget]
                              have hnd := hsig13.hnodes k.val hklt
                              refine ⟨(hkeep_lt_ctr (LAYOUT_SIG + OFF_NODES + 16 * k.val)
                                        (by unfold LAYOUT_SIG OFF_NODES; omega)
                                        (by have hk := k.isLt; unfold TOTAL_NODES at hk; unfold LAYOUT_SIG OFF_NODES OFF_CTR; omega)).trans hnd.1,
                                      (hkeep_lt_ctr (LAYOUT_SIG + OFF_NODES + 16 * k.val + 8)
                                        (by unfold LAYOUT_SIG OFF_NODES; omega)
                                        (by have hk := k.isLt; unfold TOTAL_NODES at hk; unfold LAYOUT_SIG OFF_NODES OFF_CTR; omega)).trans hnd.2.1,
                                      fun hw => ?_, hnd.2.2.2⟩
                              have hw' := (hiPos_wide k.val k.isLt hw).1
                              rw [hbyte15]
                              by_cases h20 : hiPos k.val / 8 < 20
                              · rw [houtPc _ (Or.inl (by
                                    rw [bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_HI; omega)]
                                    unfold LAYOUT_SIG OFF_HI OFF_CTR; omega))]
                                unfold MachineState.getByte; rw [hs13a_mem]; exact hnd.2.2.1 hw
                              · have hq : LAYOUT_SIG + OFF_HI + hiPos k.val / 8 = LAYOUT_SIG + OFF_CTR + 0 := by
                                  unfold HI_BITS at hw'; unfold LAYOUT_SIG OFF_HI OFF_CTR; omega
                                have hr2 : hiPos k.val % 8 < 2 := by unfold HI_BITS at hw'; omega
                                rw [hq, hbytesPc 0 (by decide), Nat.mul_zero,
                                  packCtrs120_lo_bit _ _ _ _ _ _
                                    (by unfold M_FTS FTS_CTR_BITS at hctrFts_lt; exact hctrFts_lt)
                                    (by simpa [htMaxCtr, htCtrBits] using hc0.1)
                                    (by simpa [htMaxCtr, htCtrBits] using hc1.1)
                                    (by simpa [htMaxCtr, htCtrBits] using hc2.1)
                                    (by simpa [htMaxCtr, htCtrBits] using hc3.1) _ hr2,
                                  ← hnd.2.2.1 hw, hq, Nat.add_zero]
                                unfold MachineState.getByte; rw [hs13a_mem]
                            · intro j hj
                              rw [hbyte15, hbytesPc j hj]
                              have hgetD : ∀ (i : Nat) (hi : i < D_LAYERS),
                                  (p.ctrsHt ⟨i, hi⟩).toNat = (ctrsHt[i]'(by omega)).toNat := fun i hi => by
                                dsimp only [p]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
                              have hfts_toNat : p.ctrFts.toNat = ctrFts := by
                                dsimp only [p]
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold M_FTS FTS_CTR_BITS at hctrFts_lt; exact hctrFts_lt)]
                              rw [hfts_toNat, hgetD 0 (by decide), hgetD 1 (by decide), hgetD 2 (by decide), hgetD 3 (by decide)]
                              rfl
                          refine (SimRun.of_steps_val (some (encodeSig p)) hStepFin).conseq (by omega) ?_
                          rintro t res c ⟨rfl, rfl, rfl⟩ _
                          exact ⟨by rw [top_fetch_eq 244 _ hecall244 s15 hpc15, decode_ecall],
                            by simp [s15, sgSymOk.res, RegFile.get, E.eval],
                            by dsimp; omega, by dsimp; omega,
                            by simp [s15, sgSymOk.res, RegFile.get, E.eval], hrb⟩)).conseq (by
                      have := specs.hHtTreeSteps; unfold D_LAYERS; omega) ?_
                    rintro t res c ⟨s13, htRes, c5, c6, ⟨cH, ⟨hstH, hcyH, _⟩, _, rfl⟩, _, ⟨hfe, hx5, hst6, hcy6, hm6⟩, _, rfl⟩ _
                    have := specs.hHtTreeSteps; have := specs.hHtTreeCycles; unfold D_LAYERS at hstH hcyH
                    exact ⟨hfe, hx5, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, hm6⟩)).conseq (by
                  unfold BGS_U; omega) ?_
                rintro t res c ⟨s11, uRes, c4, c5, ⟨cU, ⟨_, _, _, _, _, _, _, _, _, hstU, hcyU⟩, _, rfl⟩, _, ⟨hfe, hx5, hst5, hcy5, hm5⟩, _, rfl⟩ _
                unfold BGS_U at hstU hcyU
                unfold ORACLE_QUERY_RISCV_CYCLES at hcyU
                exact ⟨hfe, hx5, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, hm5⟩)).conseq (by
              have := specs.hOwnerSteps; unfold BGS_R BGS_T; omega) ?_
            rintro t res c ⟨s9, layRes, c3, c4, ⟨cL, ⟨_, _, _, _, _, _, _, _, hstL, hcyL⟩, _, rfl⟩, _, ⟨hfe, hx5, hst4, hcy4, hm4⟩, _, rfl⟩ _
            have := specs.hOwnerSteps; have := specs.hOwnerCycles; unfold BGS_R BGS_T at hstL hcyL
            exact ⟨hfe, hx5, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, hm4⟩)).conseq (by
          unfold M_FTS FTS_CTR_BITS; omega) ?_
      rintro t res c ⟨s5, found, c2, c3, ⟨cM, ⟨hstM, hcyM, _⟩, _, rfl⟩, _, ⟨hfe, hx5, hst3, hcy3, hm3⟩, _, rfl⟩ _
      unfold M_FTS FTS_CTR_BITS at hstM hcyM
      exact ⟨hfe, hx5, by simp only [ExecCost.add]; omega, by simp only [ExecCost.add]; omega, hm3⟩)).conseq (by
    unfold SIGN_MAX_STEPS; omega) ?_
  rintro t res cost ⟨sH, rAns, c1, c2, ⟨cP, ⟨_, rfl⟩, _, rfl⟩, _, ⟨hfe, hx5, hst2, hcy2, hm2⟩, _, rfl⟩ _
  refine ⟨hfe, hx5, ?_, ?_, hm2⟩
  · simp only [ExecCost.add, SIGN_MAX_STEPS] at *; omega
  · simp only [ExecCost.add, SIGN_MAX_CYCLES, blocks_wirePrfMsg, ORACLE_QUERY_RISCV_CYCLES] at *; omega

private theorem sign_execSim_of_specs (specs : SignSubSpecs) (input : Input submission.sizes .sign) :
    ExecSim
      (fun e idealOut blks _ =>
        e.cycles < CYCLE_LIMIT ∧
        e.compressions = blks ∧
        (if e.exit = .success then some (readOutput bgs4Sizes bgs4Layout .sign e.state) else none) =
          idealOut)
      (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign input))
      (signIdeal input) := by
  rcases input with ⟨sk, msg⟩
  refine SimRun.halt (sign_simRun_of_specs specs sk msg)
    (by unfold SIGN_MAX_STEPS CYCLE_LIMIT; decide) ?_
  intro t a c ⟨hfe, hx5, _, hcy, hmatch⟩ _
  refine ⟨hfe, hx5, ?_, rfl, ?_⟩
  · dsimp only
    have hlim : SIGN_MAX_CYCLES + 1 < CYCLE_LIMIT := by unfold SIGN_MAX_CYCLES CYCLE_LIMIT; decide
    omega
  · cases a with
    | none =>
      dsimp only at hmatch ⊢
      simp [hmatch]
    | some sig =>
      rcases hmatch with ⟨hx10, hrb⟩
      dsimp only
      simp [hx10, readOutput, bgs4Layout, bgs4Sizes, hrb]

private theorem sign_output_of_specs (specs : SignSubSpecs) (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output =
      evalWithAnswerFn h (idealProgram .sign input) := by
  have hev := (sign_execSim_of_specs specs input).eval h
  obtain ⟨_, _, hout⟩ := hev
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact hout

private theorem sign_compressions_of_specs (specs : SignSubSpecs) (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions =
      compBlocks h (idealProgram .sign input) := by
  have hev := (sign_execSim_of_specs specs input).eval h
  obtain ⟨_, hcomp, _⟩ := hev
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact hcomp

private theorem calls_eq_hashCalls_sign {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    calls h p = hashCalls h p := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q k ih =>
    change 1 + calls h (k (h q)) = 1 + hashCalls h (k (h q))
    rw [ih (h q)]

private theorem sign_calls_of_specs (specs : SignSubSpecs) (h : Hash) (input : Input submission.sizes .sign) :
    calls h (idealProgram .sign input) ≤ calls h (submission.run .sign input) := by
  have heq := (sign_execSim_of_specs specs input).hashCalls_eq h
  have hcalls_run : calls h (submission.run .sign input) =
      hashCalls h (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign input)) := by
    unfold Submission.run
    rw [calls_bind, calls_pure, Nat.add_zero]
    exact calls_eq_hashCalls_sign h (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign input))
  rw [hcalls_run, heq]
  exact le_of_eq (calls_eq_hashCalls_sign h (idealProgram .sign input))

private theorem sign_termination_of_specs (specs : SignSubSpecs) (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT := by
  have hev := (sign_execSim_of_specs specs input).eval h
  obtain ⟨hcyc, _, _⟩ := hev
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  exact hcyc

/-! ============================================================================
    SECTION 9: Real `CodebookHelpers` + `BgsTree` Wiring (Ready for `BgsOwner` + `BuildTree`)
    ============================================================================ -/

private theorem bgsDpTableAt_frame (s t : MachineState)
    (h : ∀ a : Word, a.toNat % 8 = 0 → 0x1400 ≤ a.toNat → a.toNat < 0x1500 → t.getMem a = s.getMem a)
    (hdp : CodebookHelpers.BgsDpTableAt s) : CodebookHelpers.BgsDpTableAt t := by
  intro m hm rem hrem
  unfold MachineState.getHalfword
  have hdw : (alignToDword (ADDR_DP + BitVec.ofNat 64 (32 * m + 2 * rem))).toNat =
      (0x1400 + (32 * m + 2 * rem)) / 8 * 8 := by
    rw [alignToDword_toNat, show ADDR_DP = BitVec.ofNat 64 0x1400 from rfl, bv_ofNat_add,
        bv_ofNat_toNat_of_lt (by unfold BGS_E at hrem; omega)]
    omega
  rw [h _ (by rw [hdw]; omega) (by rw [hdw]; unfold BGS_E at hrem; omega)
          (by rw [hdw]; unfold BGS_E at hrem; omega)]
  exact hdp m hm rem hrem

/-- Bridge from `BgsTree.SigRegionPreserved` to `SignProof.SigOutsidePreserved`. -/
private theorem sigOutsidePreserved_of_bgsTree {lo hi : Nat} {s t : MachineState}
    (h : BgsTree.SigRegionPreserved lo hi s t) :
    SigOutsidePreserved lo hi s t := by
  have hmem_low : ∀ addr : Nat, addr % 8 = 0 → addr + 8 ≤ LAYOUT_SIG + OFF_NODES →
      t.getMem (BitVec.ofNat 64 addr) = s.getMem (BitVec.ofNat 64 addr) := fun addr hal hle => by
    have hlt64 : addr + 8 < 2 ^ 64 := by unfold LAYOUT_SIG OFF_NODES at hle; omega
    apply getMem_eq_of_getByte_eq (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hal)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    intro j hj
    apply h.1
    · rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; unfold LAYOUT_SIG OFF_NODES at hle; omega
    · left; rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
    · left; rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; unfold LAYOUT_SIG OFF_NODES at hle; unfold LAYOUT_SIG OFF_HI; omega
  refine ⟨by simpa using hmem_low 16 (by decide) (by decide),
    by simpa using hmem_low 24 (by decide) (by decide),
    hmem_low LAYOUT_SIG (by decide) (by decide),
    hmem_low (LAYOUT_SIG + 8) (by decide) (by decide), ?_⟩
  intro idx hidx hout
  have hmem_node : ∀ off : Nat, (off = 0 ∨ off = 8) →
      t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + off)) =
        s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + off)) := fun off hoff => by
    have hlt : LAYOUT_SIG + OFF_NODES + 16 * idx + off + 8 < 0x1000 := by
      unfold TOTAL_NODES at hidx; unfold LAYOUT_SIG OFF_NODES; omega
    apply getMem_eq_of_getByte_eq
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold LAYOUT_SIG OFF_NODES; omega)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    intro j hj
    apply h.1
    · rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega
    · rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
      rcases hout with hlt' | hge'
      · left; omega
      · right; omega
    · left; rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
      unfold TOTAL_NODES at hidx; unfold LAYOUT_SIG OFF_NODES OFF_HI; omega
  refine ⟨by simpa using hmem_node 0 (Or.inl rfl), hmem_node 8 (Or.inr rfl), fun hw => ?_⟩
  have hw' := hiPos_wide idx hidx hw
  exact h.2 (hiPos idx) hw'.1 (by rw [hw'.2]; exact hout)

/-- Bridge from `BuildTree.SigPreservedOutside` to `SignProof.SigOutsidePreserved`. -/
private theorem sigOutsidePreserved_of_buildTree {lo hi : Nat} {s t : MachineState}
    (h : BuildTree.SigPreservedOutside lo hi s t) :
    SigOutsidePreserved lo hi s t := by
  have hmem_low : ∀ addr : Nat, addr % 8 = 0 → addr + 8 ≤ LAYOUT_SIG + OFF_NODES →
      t.getMem (BitVec.ofNat 64 addr) = s.getMem (BitVec.ofNat 64 addr) := fun addr hal hle => by
    have hlt64 : addr + 8 < 2 ^ 64 := by unfold LAYOUT_SIG OFF_NODES at hle; omega
    apply getMem_eq_of_getByte_eq (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hal)
      (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)
    intro j hj
    exact h.1 _ (by rw [bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]; omega)
  exact ⟨by simpa using hmem_low 16 (by decide) (by decide),
    by simpa using hmem_low 24 (by decide) (by decide),
    hmem_low LAYOUT_SIG (by decide) (by decide),
    hmem_low (LAYOUT_SIG + 8) (by decide) (by decide),
    h.2.2⟩

/-- Real `BuildTree.htBuildTree_spec` adapter matching `SignSubSpecs.hBuildTree`. -/
private theorem hBuildTree_real
    (skSeed : BitVec 128) (l tree leaf sigBase : Nat) (vf : Nat → Nat) (s : MachineState)
    (hl : l < D_LAYERS) (hleaf : leaf < 2 ^ htHeight l) (hsb : sigBase + htL l + htHeight l ≤ TOTAL_NODES)
    (hpc : s.pc = SG_PC_ht_build_tree)
    (hsp : s.getReg .x2 = SP_INIT)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 l)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 (htHeight l))
    (hs4 : s.getReg .x20 = BitVec.ofNat 64 leaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL l))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 (htW l - 1))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hvf : ∀ ci < htL l, vf ci ≤ htW l - 1 ∧ (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci)
    (hhiZ : ∀ idx, sigBase ≤ idx → idx < sigBase + htL l + htHeight l →
      sigNarrow idx = false → (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) = false)
    (htab : TabsAt s) (hsbEq : sigBase = htSigBase l) :
    SimRun signImage s (treehashM skSeed l tree (some leaf) (some vf) (htHeight l) 0)
      (BuildTree.htBuildTreeMaxSteps 10)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        res.2.1.length = htHeight l ∧
        res.2.2.length = htL l ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved htBuildTreeClob s t ∧
        HighMemEqOutside htBuildTreeMem s t ∧
        SigOutsidePreserved sigBase (sigBase + htL l + htHeight l) s t ∧
        (∀ j (hj : j < res.2.2.length), SigNodeAt t (sigBase + j) res.2.2[j]) ∧
        (∀ j (hj : j < res.2.1.length), SigNodeAt t (sigBase + htL l + j) res.2.1[j]) ∧
        cost.steps ≤ BuildTree.htBuildTreeMaxSteps 10 ∧
        cost.cycles ≤ BuildTree.htBuildTreeMaxCycles 10) := by
  have hst_le : BuildTree.htBuildTreeMaxSteps (htHeight l) ≤ BuildTree.htBuildTreeMaxSteps 10 := by
    unfold D_LAYERS at hl; interval_cases l <;> decide
  have hcy_le : BuildTree.htBuildTreeMaxCycles (htHeight l) ≤ BuildTree.htBuildTreeMaxCycles 10 := by
    unfold D_LAYERS at hl; interval_cases l <;> decide
  have hbt := BuildTree.htBuildTree_spec BuildTree.htBuildTreeLayout_sign
    skSeed l tree (htHeight l) sigBase (some leaf) (some vf)
    (by unfold D_LAYERS at hl; omega)
    (by unfold D_LAYERS at hl; interval_cases l <;> decide)
    (htHeight_le_10 l)
    (fun tl h => by injection h with h; subst h; exact hleaf)
    s hpc
    (by rw [hsp]; decide)
    (by rw [hsp]; decide)
    (by rw [hsp]; decide)
    hs1 hs2 hs3 hs4 hs5 hs10 hs11 hsk0 hsk1
    (fun _ _ => htab)
    (fun tl _ ci hci => by subst hsbEq; exact sigNarrow_htChain l hl ci hci)
    (fun tl _ h hh => by subst hsbEq; exact sigNarrow_htAuth l hl h hh)
    (fun tl h => by
      injection h with h; subst h
      exact ⟨hsb, fun idx hlo hhi _ hw => hhiZ idx hlo hhi hw, vf, rfl, hvf⟩)
  refine hbt.conseq hst_le ?_
  rintro t res cost ⟨htpc, ht14, ht15, ht16, hregs, hmf, hsome, hst, hcy⟩ _
  obtain ⟨hlen1, hlen2, hch, hau⟩ := hsome leaf rfl
  refine ⟨htpc, hlen1, hlen2, ht14, ht15, ht16, hregs, ?_, sigOutsidePreserved_of_buildTree hmf.2.2,
    fun j hj => by
      have h := hch j (by omega)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h,
    fun j hj => by
      have h := hau j (by omega)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h,
    le_trans hst hst_le, le_trans hcy hcy_le⟩
  intro a hal hge hle hout
  have hmem_eq : BuildTree.htBuildTreeMem (s.getReg .x2) = htBuildTreeMem := by
    rw [hsp]; rfl
  exact hmf.1 a hal hge hle (by rwa [hmem_eq])

/-- Owner-only contract (all 5 `CodebookHelpers` specs + `BuildTree.htBuildTree_spec` are wired in directly). -/
structure SignOwnerSpec where
  ownerSteps : Nat
  ownerCycles : Nat
  hOwnerSteps : ownerSteps ≤ 1_000_000
  hOwnerCycles : ownerCycles ≤ 5_000_000
  hBuildOwner : ∀ (skSeed : BitVec 128) (pos layer owner sigBase : Nat)
      (rNext : Option (List Node)) (targetLeaf : Option Nat) (cw : Option BgsDigits)
      (rNextPtr : Word) (s : MachineState),
    pos < 2 ^ 37 → layer < BGS_R → owner < BGS_T →
    (∀ rs, rNext = some rs → rs.length = BGS_T ∧ RootBufAt rNextPtr rs s ∧
      (rNextPtr = ADDR_RNEXT ∨ rNextPtr = ADDR_RCUR)) →
    (rNext = none → rNextPtr = 0#64) →
    (∀ tl, targetLeaf = some tl → tl < BGS_T ∧ sigBase + 7 ≤ TOTAL_NODES ∧
      (∃ d, cw = some d ∧ (∀ j : Fin 7, (d j).val ≤ bgsCap j.val) ∧
        ∀ j : Fin 7, (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 j.val)).toNat = (d j).val) ∧
      (∀ idx, sigBase ≤ idx → idx < sigBase + 7 →
        sigNarrow idx = false ∧ (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) = false)) →
    s.pc = SG_PC_bgs_build_owner →
    s.getReg .x2 = SP_INIT →
    s.getReg .x8 = BitVec.ofNat 64 layer →
    s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) →
    s.getReg .x18 = rNextPtr →
    s.getReg .x19 = (match targetLeaf with | none => 0xffffffffffffffff#64 | some tl => BitVec.ofNat 64 tl) →
    s.getReg .x20 = BitVec.ofNat 64 sigBase →
    s.getMem 16#64 = skSeed.extractLsb' 0 64 →
    s.getMem 24#64 = skSeed.extractLsb' 64 64 →
    CCapTableAt s →
    SimRun signImage s (bgsOwnerTreeM skSeed pos layer owner rNext targetLeaf cw) ownerSteps
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved bgsBuildOwnerClob s t ∧
        MemAlignedEqOutside ((0x0050, 0x0c00) :: bgsBuildOwnerMem) s t ∧
        (targetLeaf = none → SigOutsidePreserved 0 0 s t) ∧
        (∀ tl, targetLeaf = some tl →
          res.2.length = 7 ∧
          SigOutsidePreserved sigBase (sigBase + 7) s t ∧
          (∀ j (hj : j < res.2.length), SigNodeAt t (sigBase + j) res.2[j])) ∧
        cost.steps ≤ ownerSteps ∧ cost.cycles ≤ ownerCycles)

private def SignOwnerSpec.toSignSubSpecs (t : SignOwnerSpec) : SignSubSpecs where
  BgsDpAt := CodebookHelpers.BgsDpTableAt
  hDp_frame := bgsDpTableAt_frame
  hBuildDp := fun s hpc hccap => CodebookHelpers.bgsBuildDp_spec codeAt_bgsBuildDp_sign s hpc hccap
  hCheckHMsg := fun ans s hpc h0 h2 h3 => CodebookHelpers.bgsCheckHMsg_spec codeAt_bgsCheckHMsg_sign ans s hpc h0 h2 h3
  hExtractRanks := fun ans s hpc h2 h3 => by
    obtain ⟨u, hst, hpc', hranks, hregs, hmem⟩ := CodebookHelpers.bgsExtractRanks_spec codeAt_bgsExtractRanks_sign ans s hpc h2 h3
    exact ⟨88, 142, u, by decide, by decide, hst, hpc', hranks, hregs, hmem⟩
  hUnrank := fun rank s hpc hx10 hdp => CodebookHelpers.bgsUnrank_spec codeAt_bgsUnrank_sign rank s hpc hx10 hdp
  hDecodeWots := fun l hl ans s hpc hx10 hht hm0 hm1 =>
    CodebookHelpers.decodeWots_spec codeAt_decodeWots_sign l hl ans s hpc hx10 hht hm0 hm1
  ownerSteps := t.ownerSteps
  ownerCycles := t.ownerCycles
  hOwnerSteps := t.hOwnerSteps
  hOwnerCycles := t.hOwnerCycles
  hBuildOwner := t.hBuildOwner
  htTreeSteps := BuildTree.htBuildTreeMaxSteps 10
  htTreeCycles := BuildTree.htBuildTreeMaxCycles 10
  hHtTreeSteps := by decide
  hHtTreeCycles := by decide
  hBuildTree := hBuildTree_real

theorem sign_execSim_of_owner (specs : SignOwnerSpec) (input : Input submission.sizes .sign) :
    ExecSim
      (fun e idealOut blks _ =>
        e.cycles < CYCLE_LIMIT ∧
        e.compressions = blks ∧
        (if e.exit = .success then some (readOutput bgs4Sizes bgs4Layout .sign e.state) else none) =
          idealOut)
      (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign input))
      (signIdeal input) :=
  sign_execSim_of_specs specs.toSignSubSpecs input

theorem sign_output_of_owner (specs : SignOwnerSpec) (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output =
      evalWithAnswerFn h (idealProgram .sign input) :=
  sign_output_of_specs specs.toSignSubSpecs h input

theorem sign_compressions_of_owner (specs : SignOwnerSpec) (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions =
      compBlocks h (idealProgram .sign input) :=
  sign_compressions_of_specs specs.toSignSubSpecs h input

theorem sign_calls_of_owner (specs : SignOwnerSpec) (h : Hash) (input : Input submission.sizes .sign) :
    calls h (idealProgram .sign input) ≤ calls h (submission.run .sign input) :=
  sign_calls_of_specs specs.toSignSubSpecs h input

theorem sign_termination_of_owner (specs : SignOwnerSpec) (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT :=
  sign_termination_of_specs specs.toSignSubSpecs h input

private def realSignOwnerSpec : SignOwnerSpec where
  ownerSteps := BgsOwnerBase.bgsBuildOwnerMaxSteps
  ownerCycles := BgsOwnerBase.bgsBuildOwnerMaxCycles
  hOwnerSteps := le_trans BgsOwnerBase.bgsBuildOwnerMaxSteps_le (by decide)
  hOwnerCycles := le_trans BgsOwnerBase.bgsBuildOwnerMaxCycles_le (by decide)
  hBuildOwner := fun skSeed pos layer owner sigBase rNext targetLeaf cw rNextPtr s
      _ hlayer _ hrn hrn0 htgt hpc hsp hs0 hs1 hs2 hs3 hs4 hsk0 hsk1 hccap => by
    have hbo := BgsOwner.bgsBuildOwner_spec skSeed pos layer owner sigBase rNext targetLeaf cw rNextPtr s
      (by unfold BGS_R at hlayer; omega)
      (fun rs hrs => by
        obtain ⟨hlen, hrb, hptr⟩ := hrn rs hrs
        refine ⟨hlen, fun i hi => ?_, hptr⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        exact hrb.2 i hi)
      hrn0 htgt hpc
      (by rw [hsp]; decide)
      (by rw [hsp]; decide)
      (by rw [hsp]; decide)
      hs0 hs1 hs2 hs3 hs4 ⟨hsk0, hsk1⟩ hccap
    refine hbo.conseq le_rfl ?_
    rintro t res cost ⟨htpc, ht14, ht15, ht16, hregs, hma, hnone, hsome, hst, hcy⟩ _
    refine ⟨htpc, ht14, ht15, ht16, hregs, ?_,
      fun hn => sigOutsidePreserved_of_bgsTree (hnone hn),
      fun tl htl => by
        obtain ⟨hlen, hreg, hsaved⟩ := hsome tl htl
        refine ⟨hlen, sigOutsidePreserved_of_bgsTree hreg, fun j hj => ?_⟩
        have h := hsaved j hj
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at h,
      hst, hcy⟩
    have hsp_nat : (s.getReg .x2).toNat = MEMORY_BYTES := by rw [hsp]; decide
    intro a hal _ hout
    refine hma a hal (fun r' hr' => ?_)
    simp only [BgsOwnerBase.bgsBuildOwnerMem, BgsOwnerBase.bgsBuildOwnerScratchMem,
      hsp_nat, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hout (0x0050, 0x0c00) (by simp)
    · exact hout (MEMORY_BYTES - 128, MEMORY_BYTES) (by simp [bgsBuildOwnerMem])
    · exact hout (0x1000, 0x1040) (by simp [bgsBuildOwnerMem])
    · exact hout (0x1200, 0x1220) (by simp [bgsBuildOwnerMem])
    · have h := hout (0x1600, 0x1740) (by simp [bgsBuildOwnerMem]); omega
    · exact hout (0x2a00, 0x2a10) (by simp [bgsBuildOwnerMem])

theorem sign_execSim (input : Input submission.sizes .sign) :
    ExecSim
      (fun e idealOut blks _ =>
        e.cycles < CYCLE_LIMIT ∧
        e.compressions = blks ∧
        (if e.exit = .success then some (readOutput bgs4Sizes bgs4Layout .sign e.state) else none) =
          idealOut)
      (Riscv.execute signImage CYCLE_LIMIT (initialState submission .sign input))
      (signIdeal input) :=
  sign_execSim_of_owner realSignOwnerSpec input

theorem sign_output (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).output =
      evalWithAnswerFn h (idealProgram .sign input) :=
  sign_output_of_owner realSignOwnerSpec h input

theorem sign_compressions (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).compressions =
      compBlocks h (idealProgram .sign input) :=
  sign_compressions_of_owner realSignOwnerSpec h input

theorem sign_calls (h : Hash) (input : Input submission.sizes .sign) :
    calls h (idealProgram .sign input) ≤ calls h (submission.run .sign input) :=
  sign_calls_of_owner realSignOwnerSpec h input

theorem sign_termination (h : Hash) (input : Input submission.sizes .sign) :
    (evalWithAnswerFn h (submission.run .sign input)).cycles < CYCLE_LIMIT :=
  sign_termination_of_owner realSignOwnerSpec h input

end ShrincsGolfCandidate.Bgs4.Machine.SignProof
