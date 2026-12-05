import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable

/-!
# `S = 2,899 B` (`D180-2899`) `ht_build_tree`: layout, footprints, symbolic blocks (`BuildTreeDefs`)

Part 1 of the port of the Wave D (`2,925 B`) `Machine/BuildTree.lean` onto the `2,899 B` machine
(`ext5_rv64_2899/rv64/d180_asm.py`, `emit_ht_build_tree`, `240` instructions, `KG_PC_ht_build_tree = 0x1148`,
`SG_PC_ht_build_tree = 0x1e78`). Deltas against Wave D that show up here:
- `hbt_leaf_loop` first loads `HT_PARAMS[layer].N` and branches to `hbt_zero_leaf` (`rel 10..15`);
- `skip_top` checks (`li t0, 3; beq s1, t0, ...`) at `rel 84..85`, `108..110`, `191..200`;
- merged-root store into `CHILD` (`rel 178..190`).
`chainWireM_eq_chainM_ht` (the only lemma Wave D took from `BgsTree`) is proved here.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BuildTree

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Security.FiniteTable (calls)

set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ============================================================================
    SECTION 1: `HtBuildTreeLayout`, Footprint Predicates, and Bit/Wire Helpers
    ============================================================================ -/

/-- The 8 contiguous code segments of `ht_build_tree` separated by its 7 `call` instructions
    at relative word indices `75, 83, 93, 97, 145, 158, 228` (total `240` instructions).
    Segment 1 (`rel 76..82`) is the inline `chain_idx` (`Base.chainIdxBuildCode`). -/
def hbtSeg0 : List (BitVec 32) := (keygenCode.drop 82).take 75
def hbtSeg2 : List (BitVec 32) := (keygenCode.drop 166).take 9
def hbtSeg3 : List (BitVec 32) := (keygenCode.drop 176).take 3
def hbtSeg4 : List (BitVec 32) := (keygenCode.drop 180).take 47
def hbtSeg5 : List (BitVec 32) := (keygenCode.drop 228).take 12
def hbtSeg6 : List (BitVec 32) := (keygenCode.drop 241).take 69
def hbtSeg7 : List (BitVec 32) := (keygenCode.drop 311).take 11

set_option maxRecDepth 8000 in
theorem hbtSeg0_len : hbtSeg0.length = 75 := rfl
set_option maxRecDepth 8000 in
theorem hbtSeg2_len : hbtSeg2.length = 9 := rfl
set_option maxRecDepth 8000 in
theorem hbtSeg3_len : hbtSeg3.length = 3 := rfl
set_option maxRecDepth 8000 in
theorem hbtSeg4_len : hbtSeg4.length = 47 := rfl
set_option maxRecDepth 8000 in
theorem hbtSeg5_len : hbtSeg5.length = 12 := rfl
set_option maxRecDepth 8000 in
theorem hbtSeg6_len : hbtSeg6.length = 69 := rfl
set_option maxRecDepth 8000 in
theorem hbtSeg7_len : hbtSeg7.length = 11 := rfl

/-- EXT-PAD: the appended `hbt_pad_leaf` routine, words `0..39` (identical in `keygen` and `sign`; word `40`,
    `j hbt_wl`, is image-specific and is the layout field `hPad`). Entered from `ht_build_tree` rel `15`
    (`bgeu s6, N, hbt_pad_leaf`, also image-specific). -/
def hbtPadCode : List (BitVec 32) := (keygenCode.drop 322).take 40

set_option maxRecDepth 8000 in
theorem hbtPadCode_len : hbtPadCode.length = 40 := rfl

set_option maxRecDepth 100000 in
/-- Wave 9B: the `13`-instruction `L3_CACHE` hook inserted at `rel 159` (`hbt_no_auth`) in `signImage`. -/
def hbtCacheCode : List (BitVec 32) := (signCode.drop 1465).take 13

set_option maxRecDepth 100000 in
theorem hbtCacheCode_len : hbtCacheCode.length = 13 := rfl


/-- Relocatable layout for `ht_build_tree` in either `keygenImage` or `signImage`. -/
structure HtBuildTreeLayout (image : Image) (base rcBase wsnBase hrBase : Word) (cs : Nat := 0) : Prop where
  hBaseAl : base.toNat % 4 = 0
  hSeg0a : CodeAt image base (hbtSeg0.take 15)
  hSeg0b : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) (hbtSeg0.drop 16)
  hSeg1 : CodeAt image (base + BitVec.ofNat 64 (4 * 76)) chainIdxBuildCode
  hSeg2 : CodeAt image (base + BitVec.ofNat 64 (4 * 84)) hbtSeg2
  hSeg3 : CodeAt image (base + BitVec.ofNat 64 (4 * 94)) hbtSeg3
  hSeg4 : CodeAt image (base + BitVec.ofNat 64 (4 * 98)) hbtSeg4
  hSeg5 : CodeAt image (base + BitVec.ofNat 64 (4 * 146)) hbtSeg5
  hCache : cs = 0 ∨ (cs = 13 ∧ CodeAt image (base + BitVec.ofNat 64 (4 * 159)) hbtCacheCode)
  hSeg6a : CodeAt image (base + BitVec.ofNat 64 (4 * (159 + cs))) (hbtSeg6.take 41)
  hSeg6b : CodeAt image (base + BitVec.ofNat 64 (4 * (201 + cs))) (hbtSeg6.drop 42)
  hSeg7_0 : CodeAt image (base + BitVec.ofNat 64 (4 * (229 + cs))) (hbtSeg7.take 1)
  hJmpClimb2 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * (230 + cs)) →
    Steps image s 1 1 (s.setPC (base + BitVec.ofNat 64 (4 * 152)))
  hSeg7_2 : CodeAt image (base + BitVec.ofNat 64 (4 * (231 + cs))) ((hbtSeg7.drop 2).take 1)
  hBltLeaf : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * (232 + cs)) →
    Steps image s 1 1 (s.setPC (if BitVec.slt (s.getReg .x22) (s.getReg .x23)
      then base + BitVec.ofNat 64 (4 * 10) else base + BitVec.ofNat 64 (4 * (233 + cs))))
  hSeg7_tail : CodeAt image (base + BitVec.ofNat 64 (4 * (233 + cs))) (hbtSeg7.drop 4)
  hRunChain : CodeAt image rcBase runChainCode
  hWriteSig : CodeAt image wsnBase writeSigNodeCode
  hHoutRed : CodeAt image hrBase houtRedCode
  hCallRC1 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 75) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 76))).setPC rcBase)
  hCallWSN1 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 83) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 84))).setPC wsnBase)
  hCallRC2 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 93) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 94))).setPC rcBase)
  hCallRC3 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 97) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 98))).setPC rcBase)
  hCallHR1 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 145) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 146))).setPC hrBase)
  hCallWSN2 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 158) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 159))).setPC wsnBase)
  hCallHR2 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * (228 + cs)) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * (229 + cs)))).setPC hrBase)
  /-- EXT-PAD: rel `15` (`bgeu s6, t0, hbt_pad_leaf`) and the pad routine's closing `j hbt_wl`. -/
  hPad : ∃ pb : Word, CodeAt image pb hbtPadCode ∧
    (∀ s, s.pc = base + BitVec.ofNat 64 (4 * 15) →
      Steps image s 1 1 (s.setPC (if BitVec.ult (s.getReg .x22) (s.getReg .x5)
        then base + BitVec.ofNat 64 (4 * 16) else pb))) ∧
    (∀ s, s.pc = pb + BitVec.ofNat 64 (4 * 40) →
      Steps image s 1 1 (s.setPC (base + BitVec.ofNat 64 (4 * 111))))

theorem bv_reloc_idx (base : Word) (i j : Nat) :
    (0x1000#64 + BitVec.ofNat 64 (4 * j)) + (base + BitVec.ofNat 64 (4 * i) - 0x1000#64) =
      base + BitVec.ofNat 64 (4 * (i + j)) := by
  have h1 : (0x1000#64 + BitVec.ofNat 64 (4 * j)) + (base + BitVec.ofNat 64 (4 * i) - 0x1000#64) =
      base + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * j)) := by bv_omega
  rw [h1, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]

theorem bv_reloc_sub (base : Word) (i j : Nat) (hji : j ≤ i) (hi : 4 * i < 2 ^ 64) :
    (0x1000#64 + BitVec.ofNat 64 (2 ^ 64 - 4 * j)) + (base + BitVec.ofNat 64 (4 * i) - 0x1000#64) =
      base + BitVec.ofNat 64 (4 * (i - j)) := by
  have h1 : (0x1000#64 + BitVec.ofNat 64 (2 ^ 64 - 4 * j)) + (base + BitVec.ofNat 64 (4 * i) - 0x1000#64) =
      base + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (2 ^ 64 - 4 * j)) := by bv_omega
  rw [h1, bv_ofNat_add_neg_nat (by omega) hi, show 4 * i - 4 * j = 4 * (i - j) by omega]

theorem HtBuildTreeLayout.seg0_sub {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs) (i len : Nat)
    (h : i + len ≤ 15 ∨ (16 ≤ i ∧ i + len ≤ 75)) :
    CodeAt image (base + BitVec.ofNat 64 (4 * i)) ((hbtSeg0.drop i).take len) := by
  rcases h with h | ⟨h1, h2⟩
  · have hc := CodeAt.sub lay.hSeg0a i len (by rw [List.length_take, hbtSeg0_len]; omega)
    have hl : ((hbtSeg0.take 15).drop i).take len = (hbtSeg0.drop i).take len := by
      rw [List.drop_take, List.take_take]; congr 1; omega
    rwa [hl] at hc
  · have hc := CodeAt.sub lay.hSeg0b (i - 16) len (by rw [List.length_drop, hbtSeg0_len]; omega)
    have hl : (hbtSeg0.drop 16).drop (i - 16) = hbtSeg0.drop i := by
      rw [List.drop_drop]; congr 1; omega
    rwa [hl, BitVec.add_assoc, bv_ofNat_add, show 4 * 16 + 4 * (i - 16) = 4 * i by omega] at hc

/-- Fetch one word of `hbtSeg0` (any word but the image-specific rel `15`). -/
theorem HtBuildTreeLayout.fetch_seg0 {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs) (k : Nat) (w : BitVec 32)
    (hk : k < 15 ∨ (16 ≤ k ∧ k < 75)) (hw : hbtSeg0[k]? = some w)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * k)) :
    fetch image s = decodeInstruction w := by
  have hc := lay.seg0_sub k 1 (by omega)
  refine CodeAt.fetch_at hc 0 w ?_ s (by rw [hpc]; simp)
  simpa [List.getElem?_take, List.getElem?_drop] using hw

theorem HtBuildTreeLayout.seg2_sub {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs) (i len : Nat) (h : i + len ≤ 9) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (84 + i))) ((hbtSeg2.drop i).take len) := by
  have h1 := CodeAt.sub lay.hSeg2 i len (by rw [hbtSeg2_len]; exact h)
  rwa [BitVec.add_assoc, bv_ofNat_add, show 4 * 84 + 4 * i = 4 * (84 + i) by omega] at h1

theorem HtBuildTreeLayout.seg3_sub {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs) (i len : Nat) (h : i + len ≤ 3) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (94 + i))) ((hbtSeg3.drop i).take len) := by
  have h1 := CodeAt.sub lay.hSeg3 i len (by rw [hbtSeg3_len]; exact h)
  rwa [BitVec.add_assoc, bv_ofNat_add, show 4 * 94 + 4 * i = 4 * (94 + i) by omega] at h1

theorem HtBuildTreeLayout.seg4_sub {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs) (i len : Nat) (h : i + len ≤ 47) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (98 + i))) ((hbtSeg4.drop i).take len) := by
  have h1 := CodeAt.sub lay.hSeg4 i len (by rw [hbtSeg4_len]; exact h)
  rwa [BitVec.add_assoc, bv_ofNat_add, show 4 * 98 + 4 * i = 4 * (98 + i) by omega] at h1

theorem HtBuildTreeLayout.seg5_sub {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs) (i len : Nat) (h : i + len ≤ 12) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (146 + i))) ((hbtSeg5.drop i).take len) := by
  have h1 := CodeAt.sub lay.hSeg5 i len (by rw [hbtSeg5_len]; exact h)
  rwa [BitVec.add_assoc, bv_ofNat_add, show 4 * 146 + 4 * i = 4 * (146 + i) by omega] at h1

theorem HtBuildTreeLayout.seg6a_sub {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs) (i len : Nat) (h : i + len ≤ 41) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (159 + cs + i))) ((hbtSeg6.drop i).take len) := by
  have h1 := CodeAt.sub lay.hSeg6a i len (by rw [List.length_take, hbtSeg6_len]; omega)
  have htake : ((hbtSeg6.take 41).drop i).take len = (hbtSeg6.drop i).take len := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  rw [htake] at h1
  rwa [BitVec.add_assoc, bv_ofNat_add, show 4 * (159 + cs) + 4 * i = 4 * (159 + cs + i) by omega] at h1

theorem HtBuildTreeLayout.seg6b_sub {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs) (i len : Nat) (h : 42 ≤ i) (hle : i + len ≤ 69) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (159 + cs + i))) ((hbtSeg6.drop i).take len) := by
  have h1 := CodeAt.sub lay.hSeg6b (i - 42) len (by rw [List.length_drop, hbtSeg6_len]; omega)
  have hdrop : ((hbtSeg6.drop 42).drop (i - 42)).take len = (hbtSeg6.drop i).take len := by
    rw [List.drop_drop, show 42 + (i - 42) = i by omega]
  rw [hdrop] at h1
  rwa [BitVec.add_assoc, bv_ofNat_add, show 4 * (201 + cs) + 4 * (i - 42) = 4 * (159 + cs + i) by omega] at h1

theorem HtBuildTreeLayout.seg7_epi_sub {image : Image} {base rcBase wsnBase hrBase : Word} {cs : Nat}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase cs) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (233 + cs))) ((hbtSeg7.drop 4).take 6) := by
  have h1 := CodeAt.sub lay.hSeg7_tail 0 6 (by rw [List.length_drop, hbtSeg7_len]; decide)
  simpa using h1


theorem jal_step_of_word {image : Image} {s : MachineState} {pc target retPc : Word}
    {w : BitVec 32} {off : BitVec 21}
    (hfetch : fetch image s = decodeInstruction w)
    (hdec : decodeInstruction w = some (.base (.JAL .x1 off)))
    (hpc : s.pc = pc)
    (hret : pc + 4#64 = retPc)
    (htgt : pc + signExtend21 off = target) :
    Steps image s 1 1 ((s.setReg .x1 retPc).setPC target) := by
  rw [hdec] at hfetch
  have hst := Steps.of_jal_ra hfetch
  rwa [hpc, hret, htgt] at hst

/-- Single step for `bgeu rs1, rs2, off`. -/
theorem Steps.of_bgeu {image : Image} {s : MachineState} {a b : Reg} {off : BitVec 13}
    (hf : fetch image s = some (.base (.BGEU a b off))) :
    Steps image s 1 1 (s.setPC (if BitVec.ult (s.getReg a) (s.getReg b) then s.pc + 4#64
      else s.pc + signExtend13 off)) := by
  have hs : ordinaryStep s (.base (.BGEU a b off)) =
      some (s.setPC (if BitVec.ult (s.getReg a) (s.getReg b) then s.pc + 4#64 else s.pc + signExtend13 off)) := by
    by_cases hu : BitVec.ult (s.getReg a) (s.getReg b) <;>
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hu]
  exact Steps.step hf hs (Steps.refl _)

/-- Single step for `blt rs1, rs2, off`. -/
theorem Steps.of_blt {image : Image} {s : MachineState} {a b : Reg} {off : BitVec 13}
    (hf : fetch image s = some (.base (.BLT a b off))) :
    Steps image s 1 1 (s.setPC (if BitVec.slt (s.getReg a) (s.getReg b) then s.pc + signExtend13 off
      else s.pc + 4#64)) := by
  have hs : ordinaryStep s (.base (.BLT a b off)) =
      some (s.setPC (if BitVec.slt (s.getReg a) (s.getReg b) then s.pc + signExtend13 off else s.pc + 4#64)) := by
    by_cases hu : BitVec.slt (s.getReg a) (s.getReg b) <;>
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, hu]
  exact Steps.step hf hs (Steps.refl _)

/-- Single step for `j off` (`jal x0, off`). -/
theorem Steps.of_j0 {image : Image} {s : MachineState} {off : BitVec 21}
    (hf : fetch image s = some (.base (.JAL .x0 off))) :
    Steps image s 1 1 (s.setPC (s.pc + signExtend21 off)) := by
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]; rfl
  exact Steps.step hf hs (Steps.refl _)

theorem fetch_at_word {image : Image} {idx : Nat} {w : BitVec 32}
    (hget : image.code[idx]? = some w)
    (s : MachineState) (hpc : s.pc = BitVec.ofNat 64 (0x1000 + 4 * idx))
    (hfit : 0x1000 + 4 * image.code.length < 2 ^ 64) :
    fetch image s = decodeInstruction w := by
  have hca : CodeAt image 0x1000#64 image.code := CodeAt.self image.code hfit
  have hpc' : s.pc = 0x1000#64 + BitVec.ofNat 64 (4 * idx) := by
    rw [hpc]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  exact CodeAt.fetch_at hca idx w hget s hpc'

set_option maxRecDepth 16000 in
theorem htBuildTreeLayout_keygen :
    HtBuildTreeLayout keygenImage KG_PC_ht_build_tree AutoLayout.KG_PC_run_chain
      AutoLayout.KG_PC_write_sig_node AutoLayout.KG_PC_hout_red 0 where
  hBaseAl := by decide
  hSeg0a := CodeAt.of_take (by decide) (by decide) (by rw [List.length_take, hbtSeg0_len]; decide) rfl
  hSeg0b := CodeAt.of_take (by decide) (by decide) (by rw [List.length_drop, hbtSeg0_len]; decide) rfl
  hSeg1 := by
    rw [show KG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 76) = 0x1278#64 by decide]
    exact codeAt_chainIdxBuild_keygen
  hSeg2 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg2_len]; decide) rfl
  hSeg3 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg3_len]; decide) rfl
  hSeg4 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg4_len]; decide) rfl
  hSeg5 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg5_len]; decide) rfl
  hCache := Or.inl rfl
  hSeg6a := CodeAt.of_take (by decide) (by decide) (by rw [List.length_take, hbtSeg6_len]; decide) rfl
  hSeg6b := CodeAt.of_take (by decide) (by decide) (by rw [List.length_drop, hbtSeg6_len]; decide) rfl
  hSeg7_0 := CodeAt.of_take (by decide) (by decide) (by rw [List.length_take, hbtSeg7_len]; decide) rfl
  hJmpClimb2 := fun s hpc => by
    have hf : fetch keygenImage s = some (.base (.JAL .x0 0x1ffec8#21)) := by
      rw [fetch_at_word (idx := 312) rfl s (by simpa [KG_PC_ht_build_tree] using hpc) (by decide)]; rfl
    have h := Steps.of_j0 hf
    rwa [hpc, show KG_PC_ht_build_tree + BitVec.ofNat 64 (4 * (230 + 0)) + signExtend21 0x1ffec8#21 =
        KG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 152) by decide] at h
  hSeg7_2 := CodeAt.of_take (by decide) (by decide) (by rw [List.length_take, List.length_drop, hbtSeg7_len]; decide) rfl
  hBltLeaf := fun s hpc => by
    have hf : fetch keygenImage s = some (.base (.BLT .x22 .x23 0x1c88#13)) := by
      rw [fetch_at_word (idx := 314) rfl s (by simpa [KG_PC_ht_build_tree] using hpc) (by decide)]; rfl
    have h := Steps.of_blt hf
    rwa [hpc, show KG_PC_ht_build_tree + BitVec.ofNat 64 (4 * (232 + 0)) + signExtend13 0x1c88#13 =
        KG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 10) by decide,
      show KG_PC_ht_build_tree + BitVec.ofNat 64 (4 * (232 + 0)) + 4#64 =
        KG_PC_ht_build_tree + BitVec.ofNat 64 (4 * (233 + 0)) by decide] at h
  hSeg7_tail := CodeAt.of_take (by decide) (by decide) (by rw [List.length_drop, hbtSeg7_len]; decide) rfl
  hRunChain := codeAt_runChain_keygen
  hWriteSig := codeAt_writeSigNode_keygen
  hHoutRed := codeAt_houtRed_keygen
  hCallRC1 := fun s hpc => jal_step_of_word (w := 0xdddff0ef#32) (off := 0x1ffddc#21)
    (fetch_at_word (idx := 157) rfl s (by simpa [KG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallWSN1 := fun s hpc => jal_step_of_word (w := 0xe99ff0ef#32) (off := 0x1ffe98#21)
    (fetch_at_word (idx := 165) rfl s (by simpa [KG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallRC2 := fun s hpc => jal_step_of_word (w := 0xd95ff0ef#32) (off := 0x1ffd94#21)
    (fetch_at_word (idx := 175) rfl s (by simpa [KG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallRC3 := fun s hpc => jal_step_of_word (w := 0xd85ff0ef#32) (off := 0x1ffd84#21)
    (fetch_at_word (idx := 179) rfl s (by simpa [KG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallHR1 := fun s hpc => jal_step_of_word (w := 0xd65ff0ef#32) (off := 0x1ffd64#21)
    (fetch_at_word (idx := 227) rfl s (by simpa [KG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallWSN2 := fun s hpc => jal_step_of_word (w := 0xd6dff0ef#32) (off := 0x1ffd6c#21)
    (fetch_at_word (idx := 240) rfl s (by simpa [KG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallHR2 := fun s hpc => jal_step_of_word (w := 0xc19ff0ef#32) (off := 0x1ffc18#21)
    (fetch_at_word (idx := 310) rfl s (by simpa [KG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hPad := ⟨KG_PC_hbt_pad_leaf,
    CodeAt.of_take (by decide) (by decide) (by rw [hbtPadCode_len]; decide) rfl,
    fun s hpc => by
      have hf : fetch keygenImage s = some (.base (.BGEU .x22 .x5 0x384#13)) := by
        rw [fetch_at_word (idx := 97) rfl s (by simpa [KG_PC_ht_build_tree] using hpc) (by decide)]; rfl
      have h := Steps.of_bgeu hf
      rwa [hpc, show KG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 15) + 4#64 =
          KG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 16) by decide,
        show KG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 15) + signExtend13 0x384#13 =
          KG_PC_hbt_pad_leaf by decide] at h,
    fun s hpc => by
      have hf : fetch keygenImage s = some (.base (.JAL .x0 0x1ffd5c#21)) := by
        rw [fetch_at_word (idx := 362) rfl s (by simpa [KG_PC_hbt_pad_leaf] using hpc) (by decide)]; rfl
      have h := Steps.of_j0 hf
      rwa [hpc, show KG_PC_hbt_pad_leaf + BitVec.ofNat 64 (4 * 40) + signExtend21 0x1ffd5c#21 =
          KG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 111) by decide] at h⟩

set_option maxRecDepth 100000 in
theorem htBuildTreeLayout_sign :
    HtBuildTreeLayout signImage AutoLayout.SG_PC_ht_build_tree AutoLayout.SG_PC_run_chain
      AutoLayout.SG_PC_write_sig_node AutoLayout.SG_PC_hout_red 13 where
  hBaseAl := by decide
  hSeg0a := CodeAt.of_take (by decide) (by decide) (by rw [List.length_take, hbtSeg0_len]; decide) rfl
  hSeg0b := CodeAt.of_take (by decide) (by decide) (by rw [List.length_drop, hbtSeg0_len]; decide) rfl
  hSeg1 := by
    rw [show AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 76) = 0x2598#64 by decide]
    exact codeAt_chainIdxBuild_sign
  hSeg2 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg2_len]; decide) rfl
  hSeg3 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg3_len]; decide) rfl
  hSeg4 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg4_len]; decide) rfl
  hSeg5 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg5_len]; decide) rfl
  hCache := Or.inr ⟨rfl, CodeAt.of_take (by decide) (by decide) (by rw [hbtCacheCode_len]; decide) rfl⟩
  hSeg6a := CodeAt.of_take (by decide) (by decide) (by rw [List.length_take, hbtSeg6_len]; decide) rfl
  hSeg6b := CodeAt.of_take (by decide) (by decide) (by rw [List.length_drop, hbtSeg6_len]; decide) rfl
  hSeg7_0 := CodeAt.of_take (by decide) (by decide) (by rw [List.length_take, hbtSeg7_len]; decide) rfl
  hJmpClimb2 := fun s hpc => by
    have hf : fetch signImage s = some (.base (.JAL .x0 0x1ffe94#21)) := by
      rw [fetch_at_word (idx := 1549) rfl s (by simpa [AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide)]; rfl
    have h := Steps.of_j0 hf
    rwa [hpc, show AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * (230 + 13)) + signExtend21 0x1ffe94#21 =
        AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 152) by decide] at h
  hSeg7_2 := CodeAt.of_take (by decide) (by decide) (by rw [List.length_take, List.length_drop, hbtSeg7_len]; decide) rfl
  hBltLeaf := fun s hpc => by
    have hf : fetch signImage s = some (.base (.BLT .x22 .x23 0x1c54#13)) := by
      rw [fetch_at_word (idx := 1551) rfl s (by simpa [AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide)]; rfl
    have h := Steps.of_blt hf
    rwa [hpc, show AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * (232 + 13)) + signExtend13 0x1c54#13 =
        AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 10) by decide,
      show AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * (232 + 13)) + 4#64 =
        AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * (233 + 13)) by decide] at h
  hSeg7_tail := CodeAt.of_take (by decide) (by decide) (by rw [List.length_drop, hbtSeg7_len]; decide) rfl
  hRunChain := codeAt_runChain_sign
  hWriteSig := codeAt_writeSigNode_sign
  hHoutRed := codeAt_houtRed_sign
  hCallRC1 := fun s hpc => jal_step_of_word (w := 0x9a1ff0ef#32) (off := 0x1ff9a0#21)
    (fetch_at_word (idx := 1381) rfl s (by simpa [AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallWSN1 := fun s hpc => jal_step_of_word (w := 0xa5dff0ef#32) (off := 0x1ffa5c#21)
    (fetch_at_word (idx := 1389) rfl s (by simpa [AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallRC2 := fun s hpc => jal_step_of_word (w := 0x959ff0ef#32) (off := 0x1ff958#21)
    (fetch_at_word (idx := 1399) rfl s (by simpa [AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallRC3 := fun s hpc => jal_step_of_word (w := 0x949ff0ef#32) (off := 0x1ff948#21)
    (fetch_at_word (idx := 1403) rfl s (by simpa [AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallHR1 := fun s hpc => jal_step_of_word (w := 0x929ff0ef#32) (off := 0x1ff928#21)
    (fetch_at_word (idx := 1451) rfl s (by simpa [AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallWSN2 := fun s hpc => jal_step_of_word (w := 0x931ff0ef#32) (off := 0x1ff930#21)
    (fetch_at_word (idx := 1464) rfl s (by simpa [AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallHR2 := fun s hpc => jal_step_of_word (w := 0xfa8ff0ef#32) (off := 0x1ff7a8#21)
    (fetch_at_word (idx := 1547) rfl s (by simpa [AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hPad := ⟨AutoLayout.SG_PC_hbt_pad_leaf,
    CodeAt.of_take (by decide) (by decide) (by rw [hbtPadCode_len]; decide) rfl,
    fun s hpc => by
      have hf : fetch signImage s = some (.base (.BGEU .x22 .x5 0x740#13)) := by
        rw [fetch_at_word (idx := 1321) rfl s (by simpa [AutoLayout.SG_PC_ht_build_tree] using hpc) (by decide)]; rfl
      have h := Steps.of_bgeu hf
      rwa [hpc, show AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 15) + 4#64 =
          AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 16) by decide,
        show AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 15) + signExtend13 0x740#13 =
          AutoLayout.SG_PC_hbt_pad_leaf by decide] at h,
    fun s hpc => by
      have hf : fetch signImage s = some (.base (.JAL .x0 0x1ff9a0#21)) := by
        rw [fetch_at_word (idx := 1825) rfl s (by simpa [AutoLayout.SG_PC_hbt_pad_leaf] using hpc) (by decide)]; rfl
      have h := Steps.of_j0 hf
      rwa [hpc, show AutoLayout.SG_PC_hbt_pad_leaf + BitVec.ofNat 64 (4 * 40) + signExtend21 0x1ff9a0#21 =
          AutoLayout.SG_PC_ht_build_tree + BitVec.ofNat 64 (4 * 111) by decide] at h⟩


/-! ### 1.2 Clobber, Memory Footprint, and `NARR` Slot Frame Predicates -/

/-- Registers clobbered by `ht_build_tree`: caller-saved registers plus `a7` (set to `thr = 1`).
    All callee-saved registers (`ra, sp, gp, tp, s0..s11`) are preserved. -/
def htBuildTreeClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Internal loop clobber set (includes `s6, s8, s9` saved on stack by prologue; `s7` is read-only;
    `a7 = 1` is invariant). -/
def hbtBodyClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16,
   .x22, .x24, .x25, .x28, .x29, .x30, .x31]

/-- Scratch memory touched by `ht_build_tree` (excluding stack and `NARR` writes):
    `HBUF [0x1000, 0x11c0)` (up to `7` leaf blocks), `HOUT [0x1200, 0x1220)`, `TSTACK [0x1600, 0x1740)`,
    `EBUF [0x2800, 0x2980)` (up to `24` chain endpoints), `ODD_SEED [0x2a00, 0x2a10)` and the merged-root
    `CHILD [0x2a40, 0x2a80)` (one range `[0x2a00, 0x2a80)`). -/
def htBuildTreeScratchMem : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1600, 0x1740), (0x2800, 0x2980), (0x2a00, 0x2a80)]

/-- Full non-`NARR` footprint of `ht_build_tree` (scratch + 48-byte stack frame `[sp - 48, sp)`). -/
def htBuildTreeMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x11c0), (0x1200, 0x1220), (0x1600, 0x1740), (0x2800, 0x2980), (0x2a00, 0x2a80),
   (sp.toNat - 48, sp.toNat)]

/-- Non-`NARR` memory (every address outside `[0x3000, 0x46c0)`) is preserved outside `ranges`. -/
def HighMemEqOutside (ranges : List (Nat × Nat)) (s t : MachineState) : Prop :=
  ∀ a : Word, (a.toNat < 0x3000 ∨ 0x46c0 ≤ a.toNat) →
    (∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → t.getMem a = s.getMem a

/-- `NARR` memory `[0x3000, 0x46c0)` is preserved outside the 24-byte node slots `j` with `W j`. -/
def NarrEqExcept (W : Nat → Prop) (s t : MachineState) : Prop :=
  ∀ a : Word, 0x3000 ≤ a.toNat → a.toNat < 0x46c0 →
    (∀ j, W j → a.toNat < 0x3000 + 32 * j ∨ 0x3000 + 32 * j + 24 ≤ a.toNat) → t.getMem a = s.getMem a

/-- Combined memory frame for `ht_build_tree`: non-`NARR` memory preserved outside `htBuildTreeMem sp`,
    `NARR` preserved outside the written slots `W`. -/
def HbtMemFrame (sp : Word) (W : Nat → Prop) (s t : MachineState) : Prop :=
  HighMemEqOutside (htBuildTreeMem sp) s t ∧ NarrEqExcept W s t

/-- `NARR` slots written by a whole `ht_build_tree` call: the `L` chain slots
    `chainIdxNat layer ob s1 ci` and the `height` auth slots `ab + h` (nothing for `targetLeaf = none`). -/
def hbtWritten (targetLeaf : Option Nat) (layer ob ab s1 L height : Nat) (j : Nat) : Prop :=
  targetLeaf ≠ none ∧ ((∃ ci < L, j = chainIdxNat layer ob s1 ci) ∨ (∃ h < height, j = ab + h))

theorem HighMemEqOutside.refl (ranges : List (Nat × Nat)) (s : MachineState) :
    HighMemEqOutside ranges s s := fun _ _ _ => rfl

theorem HighMemEqOutside.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) : HighMemEqOutside ranges s t :=
  fun a _ hout => h a hout

theorem HighMemEqOutside.of_eq {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : ∀ a, t.getMem a = s.getMem a) : HighMemEqOutside ranges s t :=
  fun a _ _ => h a

theorem HighMemEqOutside.mono {r1 r2 : List (Nat × Nat)} {s t : MachineState}
    (h : HighMemEqOutside r1 s t)
    (hsub : ∀ rng₁ ∈ r1, ∃ rng₂ ∈ r2, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2) :
    HighMemEqOutside r2 s t := fun a hn hout =>
  h a hn fun rng₁ hrng₁ => by
    obtain ⟨rng₂, hrng₂, h1, h2⟩ := hsub rng₁ hrng₁
    have := hout rng₂ hrng₂; omega

theorem HighMemEqOutside.trans {ranges : List (Nat × Nat)} {s t u : MachineState}
    (h1 : HighMemEqOutside ranges s t) (h2 : HighMemEqOutside ranges t u) :
    HighMemEqOutside ranges s u := fun a hn hout =>
  (h2 a hn hout).trans (h1 a hn hout)

/-- A `write_sig_node` into `NARR[idx]` preserves all non-`NARR` memory. -/
theorem HighMemEqOutside.of_narrWrite {ranges : List (Nat × Nat)} {idx : Nat} {s t : MachineState}
    (hidx : idx < N_NARR)
    (h : ∀ a : Word, (a.toNat < 0x3000 + 32 * idx ∨ 0x3000 + 32 * idx + 24 ≤ a.toNat) →
      t.getMem a = s.getMem a) :
    HighMemEqOutside ranges s t := fun a hn _ =>
  h a (by unfold N_NARR at hidx; omega)

theorem NarrEqExcept.refl (W : Nat → Prop) (s : MachineState) : NarrEqExcept W s s :=
  fun _ _ _ _ => rfl

theorem NarrEqExcept.of_eq {W : Nat → Prop} {s t : MachineState}
    (h : ∀ a, t.getMem a = s.getMem a) : NarrEqExcept W s t :=
  fun a _ _ _ => h a

theorem NarrEqExcept.trans {W : Nat → Prop} {s t u : MachineState}
    (h1 : NarrEqExcept W s t) (h2 : NarrEqExcept W t u) : NarrEqExcept W s u :=
  fun a h3 h4 hout => (h2 a h3 h4 hout).trans (h1 a h3 h4 hout)

theorem NarrEqExcept.mono {W V : Nat → Prop} {s t : MachineState}
    (h : NarrEqExcept W s t) (hWV : ∀ j, W j → V j) : NarrEqExcept V s t :=
  fun a h3 h4 hout => h a h3 h4 fun j hj => hout j (hWV j hj)

theorem NarrEqExcept.of_memEqOutside {W : Nat → Prop} {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) (hdisj : ∀ rng ∈ ranges, rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1) :
    NarrEqExcept W s t := fun a h3 h4 _ =>
  h a fun rng hrng => by rcases hdisj rng hrng with h5 | h5 <;> omega

theorem NarrEqExcept.of_highMem {W : Nat → Prop} {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : ∀ a : Word, (∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → t.getMem a = s.getMem a)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1) :
    NarrEqExcept W s t := NarrEqExcept.of_memEqOutside h hdisj

/-- A `write_sig_node` into `NARR[idx]` only changes slot `idx`. -/
theorem NarrEqExcept.of_narrWrite {W : Nat → Prop} {idx : Nat} {s t : MachineState} (hW : W idx)
    (h : ∀ a : Word, (a.toNat < 0x3000 + 32 * idx ∨ 0x3000 + 32 * idx + 24 ≤ a.toNat) →
      t.getMem a = s.getMem a) :
    NarrEqExcept W s t := fun a _ _ hout => h a (hout idx hW)

theorem narrW_toNat (idx k : Nat) (hidx : idx < N_NARR) (hk : k < 32) :
    (narrW idx k).toNat = 0x3000 + 32 * idx + k := by
  unfold narrW N_NARR at *
  rw [bv_ofNat_toNat_of_lt (by omega)]

/-- `NARR[j]` survives any step that writes only slots `≠ j`. -/
theorem NarrEqExcept.narrAt {W : Nat → Prop} {s t : MachineState} {j : Nat} {nd : Node}
    (h : NarrEqExcept W s t) (hj : j < N_NARR) (hW : ¬ W j) (hn : NarrAt s j nd) : NarrAt t j nd := by
  have go : ∀ k, k < 24 → t.getMem (narrW j k) = s.getMem (narrW j k) := fun k hk => by
    have ha := narrW_toNat j k hj (by omega)
    unfold N_NARR at hj
    refine h _ (by rw [ha]; omega) (by rw [ha]; omega) fun j' hj' => ?_
    have hne : j' ≠ j := fun he => hW (he ▸ hj')
    rw [ha]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · right; omega
    · left; omega
  exact ⟨(go 0 (by omega)).trans hn.1, (go 8 (by omega)).trans hn.2.1, (go 16 (by omega)).trans hn.2.2⟩

theorem HbtMemFrame.refl (sp : Word) (W : Nat → Prop) (s : MachineState) : HbtMemFrame sp W s s :=
  ⟨HighMemEqOutside.refl _ s, NarrEqExcept.refl _ s⟩

theorem HbtMemFrame.trans {sp : Word} {W : Nat → Prop} {s t u : MachineState}
    (h1 : HbtMemFrame sp W s t) (h2 : HbtMemFrame sp W t u) : HbtMemFrame sp W s u :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem HbtMemFrame.mono {sp : Word} {W V : Nat → Prop} {s t : MachineState}
    (h : HbtMemFrame sp W s t) (hWV : ∀ j, W j → V j) : HbtMemFrame sp V s t :=
  ⟨h.1, h.2.mono hWV⟩

theorem HbtMemFrame.of_eq {sp : Word} {W : Nat → Prop} {s t : MachineState}
    (h : ∀ a, t.getMem a = s.getMem a) : HbtMemFrame sp W s t :=
  ⟨HighMemEqOutside.of_eq h, NarrEqExcept.of_eq h⟩

/-- `TSTACK` entries at heights `j ∈ [k, 10)` are preserved from `s` to `t`. -/
def TStackPreservedFrom (k : Nat) (s t : MachineState) : Prop :=
  ∀ j, k ≤ j → j < 10 →
    t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j)) = s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j)) ∧
    t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + 8)) = s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + 8)) ∧
    t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + 16)) = s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + 16))

theorem TStackPreservedFrom.refl (k : Nat) (s : MachineState) : TStackPreservedFrom k s s :=
  fun _ _ _ => ⟨rfl, rfl, rfl⟩

theorem TStackPreservedFrom.trans {k : Nat} {s t u : MachineState}
    (h1 : TStackPreservedFrom k s t) (h2 : TStackPreservedFrom k t u) : TStackPreservedFrom k s u :=
  fun j hkj hj => ⟨(h2 j hkj hj).1.trans (h1 j hkj hj).1,
    (h2 j hkj hj).2.1.trans (h1 j hkj hj).2.1, (h2 j hkj hj).2.2.trans (h1 j hkj hj).2.2⟩

theorem TStackPreservedFrom.mono {k1 k2 : Nat} {s t : MachineState}
    (hle : k1 ≤ k2) (h : TStackPreservedFrom k1 s t) : TStackPreservedFrom k2 s t :=
  fun j hkj hj => h j (le_trans hle hkj) hj

theorem TStackPreservedFrom.of_eq {k : Nat} {s t : MachineState}
    (h : ∀ a, t.getMem a = s.getMem a) : TStackPreservedFrom k s t :=
  fun _ _ _ => ⟨h _, h _, h _⟩

theorem tstack_toNat (j off : Nat) (hj : j < 10) (hoff : off < 32) :
    (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)).toNat = 0x1600 + 32 * j + off := by
  simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem TStackPreservedFrom.of_memEqOutside {k : Nat} {ranges : List (Nat × Nat)}
    {s t : MachineState} (h : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ 0x1600 ∨ 0x1740 ≤ rng.1) :
    TStackPreservedFrom k s t := by
  intro j _ hj
  have hgo : ∀ off : Nat, off < 24 →
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) =
        s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff =>
    h _ fun rng hrng => by
      have ha := tstack_toNat j off hj (by omega)
      rcases hdisj rng hrng with hlt | hge <;> omega
  exact ⟨by simpa using hgo 0 (by omega), hgo 8 (by omega), hgo 16 (by omega)⟩

/-- A `NARR` write never touches `TSTACK`. -/
theorem TStackPreservedFrom.of_narrWrite {k idx : Nat} {s t : MachineState}
    (hidx : idx < N_NARR)
    (h : ∀ a : Word, (a.toNat < 0x3000 + 32 * idx ∨ 0x3000 + 32 * idx + 24 ≤ a.toNat) →
      t.getMem a = s.getMem a) :
    TStackPreservedFrom k s t := by
  intro j _ hj
  have hgo : ∀ off : Nat, off < 24 →
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) =
        s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff =>
    h _ (by rw [tstack_toNat j off hj (by omega)]; left; omega)
  exact ⟨by simpa using hgo 0 (by omega), hgo 8 (by omega), hgo 16 (by omega)⟩

theorem HbtMemFrame.of_memEqOutside {sp : Word} {W : Nat → Prop}
    {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t)
    (hsub : ∀ rng₁ ∈ ranges, ∃ rng₂ ∈ htBuildTreeMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ 0x3000 ∨ 0x46c0 ≤ rng.1) :
    HbtMemFrame sp W s t :=
  ⟨(HighMemEqOutside.of_memEqOutside h).mono hsub, NarrEqExcept.of_memEqOutside h hdisj⟩

/-- Helper: the `ht_build_tree` frame preserves the `DIGITS` bytes. -/
theorem HighMemEqOutside.getByte_digits {sp : Word} {s t : MachineState}
    (h : HighMemEqOutside (htBuildTreeMem sp) s t) (hsp : 0x6000 ≤ sp.toNat - 48) {ci : Nat} (hci : ci < 24) :
    t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
  unfold MachineState.getByte
  set a := ADDR_DIGITS + BitVec.ofNat 64 ci
  have ha : a.toNat = 0x1300 + ci := by
    simp only [a, ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hal : (alignToDword a).toNat = (0x1300 + ci) / 8 * 8 := by
    rw [alignToDword_toNat, ha]; omega
  rw [h (alignToDword a) (by omega) (fun rng hrng => by
    simp only [htBuildTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]

/-- Helper: the `ht_build_tree` frame preserves all low memory (`< 0x1000`), e.g. `skSeed`. -/
theorem HighMemEqOutside.getMem_low {sp : Word} {s t : MachineState}
    (h : HighMemEqOutside (htBuildTreeMem sp) s t) (hsp : 0x6000 ≤ sp.toNat - 48)
    (a : Word) (ha : a.toNat + 8 ≤ 0x1000) : t.getMem a = s.getMem a :=
  h a (by omega) fun rng hrng => by
    simp only [htBuildTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)

/-- Helper: the `ht_build_tree` frame preserves `CTRS[6]` (`step1Idx`, at `0x1380`). -/
theorem HighMemEqOutside.getMem_ctrs6 {sp : Word} {s t : MachineState}
    (h : HighMemEqOutside (htBuildTreeMem sp) s t) (hsp : 0x6000 ≤ sp.toNat - 48) :
    t.getMem (ADDR_CTRS + 48#64) = s.getMem (ADDR_CTRS + 48#64) := by
  have ha : (ADDR_CTRS + 48#64).toNat = 0x1380 := by decide
  exact h _ (by rw [ha]; omega) fun rng hrng => by
    rw [ha]
    simp only [htBuildTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)

/-! ### 1.3 Bit/Wire Packing Lemmas -/
theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

theorem bv_ofNat_slt_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) :=
  bv_ofNat_slt (lt_trans ha (by decide)) (lt_trans hb (by decide))

theorem bv_ofNat_ult_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, bv_ofNat_toNat_small ha, bv_ofNat_toNat_small hb]

theorem hiMaskOf_lt_pow (nodes : List Node) : hiMaskOf nodes < 2 ^ nodes.length := by
  have aux : ∀ (l : List Node) (base acc : Nat), acc < 2 ^ base →
      (l.zipIdx base).foldl (fun a (nd, i) => a + nodeHiBit nd * 2 ^ i) acc < 2 ^ (base + l.length) := by
    intro l; induction l with
    | nil => intro base acc hacc; simpa using hacc
    | cons x xs ih =>
      intro base acc hacc
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
      have hb : nodeHiBit x * 2 ^ base ≤ 2 ^ base := by unfold nodeHiBit; split <;> simp
      have hstep : acc + nodeHiBit x * 2 ^ base < 2 ^ (base + 1) := by rw [pow_succ]; omega
      have := ih (base + 1) (acc + nodeHiBit x * 2 ^ base) hstep
      rwa [show base + 1 + xs.length = base + (xs.length + 1) by omega] at this
  unfold hiMaskOf; simpa using aux nodes 0 0 (by norm_num)

theorem hiMaskOf_append_singleton (xs : List Node) (e : Node) :
    hiMaskOf (xs ++ [e]) = hiMaskOf xs + nodeHiBit e * 2 ^ xs.length := by
  unfold hiMaskOf
  have hzip : (xs ++ [e]).zipIdx 0 = xs.zipIdx 0 ++ [(e, xs.length)] := by
    rw [List.zipIdx_append]; simp
  rw [hzip, List.foldl_append]; rfl

theorem packHdr0_prfHt (layer leaf pairIdx : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hp : pairIdx < 32) :
    (((1#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 leaf <<< 16)) |||
      (BitVec.ofNat 64 pairIdx <<< 28)) =
    packHdr0 TAG_PRF 0 layer leaf pairIdx 0 0 := by
  have h1 : 1 < 2 ^ 12 := by decide
  have hb1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_or_shift_eq_add h1 (by decide) hb1]
  have ha2 : 1 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc 1 + layer * 2 ^ 12 ≤ 1 + 15 * 2 ^ 12 := by omega
      _ < 2 ^ 16 := by norm_num
  have hb2 : leaf * 2 ^ 16 < 2 ^ 64 := by
    calc leaf * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : 1 + layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 28 := by
    calc 1 + layer * 2 ^ 12 + leaf * 2 ^ 16 ≤ 1 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 28 := by norm_num
  have hb3 : pairIdx * 2 ^ 28 < 2 ^ 64 := by
    calc pairIdx * 2 ^ 28 ≤ 31 * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  unfold packHdr0
  rw [show TAG_PRF % 256 = 1 from rfl, Nat.zero_mod, Nat.zero_mul, Nat.add_zero,
    Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hp,
    Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]

theorem packHdr0_F_ht (layer leaf ci : Nat)
    (hl : layer < 16) (hlf : leaf < 4096) (hci : ci < 32) :
    (((BitVec.ofNat 64 layer <<< 12) ||| (BitVec.ofNat 64 leaf <<< 16)) |||
      (BitVec.ofNat 64 ci <<< 28)) =
    packHdr0 TAG_CIRCUIT KIND_F_HT layer leaf ci 0 0 := by
  rw [bv_ofNat_shl]
  have ha1 : layer * 2 ^ 12 < 2 ^ 16 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 16 := by norm_num
  have hb1 : leaf * 2 ^ 16 < 2 ^ 64 := by
    calc leaf * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 28 := by
    calc layer * 2 ^ 12 + leaf * 2 ^ 16 ≤ 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 28 := by norm_num
  have hb2 : ci * 2 ^ 28 < 2 ^ 64 := by
    calc ci * 2 ^ 28 ≤ 31 * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 from rfl, show KIND_F_HT % 16 = 0 from rfl,
    Nat.zero_mul, Nat.add_zero, Nat.zero_add,
    Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hci,
    Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_mod, Nat.zero_mul, Nat.add_zero]

theorem packHdr0_wotsLeaf (layer leaf : Nat) (es : List Node)
    (hl : layer < 16) (hlf : leaf < 4096) (hes : es.length ≤ 24) :
    (((256#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 leaf <<< 16)) |||
      (BitVec.ofNat 64 (hiMaskOf es) <<< 40)) =
    packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF layer leaf 0 0 (hiMaskOf es) := by
  have hhm : hiMaskOf es < 2 ^ 24 :=
    (hiMaskOf_lt_pow es).trans_le (Nat.pow_le_pow_right (by decide) hes)
  have hhm24 : hiMaskOf es < 2 ^ 24 := hhm
  have ha1 : 256 < 2 ^ 12 := by decide
  have hb1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [show (256#64 : Word) = BitVec.ofNat 64 256 from rfl, bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : 256 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc 256 + layer * 2 ^ 12 ≤ 256 + 15 * 2 ^ 12 := by omega
      _ < 2 ^ 16 := by norm_num
  have hb2 : leaf * 2 ^ 16 < 2 ^ 64 := by
    calc leaf * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : 256 + layer * 2 ^ 12 + leaf * 2 ^ 16 < 2 ^ 40 := by
    calc 256 + layer * 2 ^ 12 + leaf * 2 ^ 16 ≤ 256 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 40 := by norm_num
  have hb3 : hiMaskOf es * 2 ^ 40 < 2 ^ 64 := by
    calc hiMaskOf es * 2 ^ 40 ≤ (2 ^ 24 - 1) * 2 ^ 40 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hhm)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 from rfl, show KIND_WOTS_LEAF % 16 * 2 ^ 8 = 256 from rfl,
    Nat.zero_add, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hhm24,
    Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]

theorem packHdr0_H_ht (layer nidx lvl : Nat) (left right : Node)
    (hl : layer < 16) (hn : nidx < 4096) (hlv : lvl < 32) :
    (((((512#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 nidx <<< 16)) |||
      (BitVec.ofNat 64 lvl <<< 28)) ||| (BitVec.ofNat 64 (nodeHiBit left) <<< 40)) |||
      (BitVec.ofNat 64 (nodeHiBit right) <<< 41)) =
    packHdr0 TAG_CIRCUIT KIND_H_HT layer nidx lvl 0 (hiMaskOf [left, right]) := by
  have hbl : nodeHiBit left < 2 := by unfold nodeHiBit; split <;> decide
  have hbr : nodeHiBit right < 2 := by unfold nodeHiBit; split <;> decide
  have ha1 : 512 < 2 ^ 12 := by decide
  have hb1 : layer * 2 ^ 12 < 2 ^ 64 := by
    calc layer * 2 ^ 12 ≤ 15 * 2 ^ 12 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [show (512#64 : Word) = BitVec.ofNat 64 512 from rfl, bv_or_shift_eq_add ha1 (by decide) hb1]
  have ha2 : 512 + layer * 2 ^ 12 < 2 ^ 16 := by
    calc 512 + layer * 2 ^ 12 ≤ 512 + 15 * 2 ^ 12 := by omega
      _ < 2 ^ 16 := by norm_num
  have hb2 : nidx * 2 ^ 16 < 2 ^ 64 := by
    calc nidx * 2 ^ 16 ≤ 4095 * 2 ^ 16 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha2 (by decide) hb2]
  have ha3 : 512 + layer * 2 ^ 12 + nidx * 2 ^ 16 < 2 ^ 28 := by
    calc 512 + layer * 2 ^ 12 + nidx * 2 ^ 16 ≤ 512 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 := by gcongr <;> omega
      _ < 2 ^ 28 := by norm_num
  have hb3 : lvl * 2 ^ 28 < 2 ^ 64 := by
    calc lvl * 2 ^ 28 ≤ 31 * 2 ^ 28 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  have ha4 : 512 + layer * 2 ^ 12 + nidx * 2 ^ 16 + lvl * 2 ^ 28 < 2 ^ 40 := by
    calc 512 + layer * 2 ^ 12 + nidx * 2 ^ 16 + lvl * 2 ^ 28
        ≤ 512 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 := by gcongr <;> omega
      _ < 2 ^ 40 := by norm_num
  have hb4 : nodeHiBit left * 2 ^ 40 < 2 ^ 64 := by
    calc nodeHiBit left * 2 ^ 40 ≤ 1 * 2 ^ 40 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha4 (by decide) hb4]
  have ha5 : 512 + layer * 2 ^ 12 + nidx * 2 ^ 16 + lvl * 2 ^ 28 + nodeHiBit left * 2 ^ 40 < 2 ^ 41 := by
    calc 512 + layer * 2 ^ 12 + nidx * 2 ^ 16 + lvl * 2 ^ 28 + nodeHiBit left * 2 ^ 40
        ≤ 512 + 15 * 2 ^ 12 + 4095 * 2 ^ 16 + 31 * 2 ^ 28 + 1 * 2 ^ 40 := by gcongr <;> omega
      _ < 2 ^ 41 := by norm_num
  have hb5 : nodeHiBit right * 2 ^ 41 < 2 ^ 64 := by
    calc nodeHiBit right * 2 ^ 41 ≤ 1 * 2 ^ 41 := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha5 (by decide) hb5]
  have hpair : hiMaskOf [left, right] = nodeHiBit left + nodeHiBit right * 2 := by simp [hiMaskOf]
  rw [hpair]; unfold packHdr0
  have hhm : nodeHiBit left + nodeHiBit right * 2 < 2 ^ 24 := by
    calc nodeHiBit left + nodeHiBit right * 2 ≤ 1 + 1 * 2 := by omega
      _ < 2 ^ 24 := by norm_num
  rw [show TAG_CIRCUIT % 256 = 0 from rfl, show KIND_H_HT % 16 * 2 ^ 8 = 512 from rfl,
    Nat.zero_add, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hlv,
    Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hhm]
  apply congrArg (BitVec.ofNat 64)
  have h41 : (2 : Nat) ^ 41 = 2 * 2 ^ 40 := by rw [show (41 : Nat) = 40 + 1 from rfl, pow_succ, Nat.mul_comm]
  rw [h41, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm (nodeHiBit right) 2]


/-! ============================================================================
    SECTION 2: Symbolic Basic Blocks (`shrincs_block`) of `ht_build_tree` & `keygen`
    ============================================================================ -/

def hbtBlkPrologue : List (BitVec 32) := (hbtSeg0.drop 0).take 10
def hbtBlkLeafHead : List (BitVec 32) := (hbtSeg0.drop 10).take 5
def hbtBlkLeafInit : List (BitVec 32) := (hbtSeg0.drop 16).take 2
def hbtBlkChainPar : List (BitVec 32) := (hbtSeg0.drop 18).take 2
def hbtBlkPrfPre : List (BitVec 32) := (hbtSeg0.drop 20).take 24
def hbtBlkPrfPost : List (BitVec 32) := (hbtSeg0.drop 45).take 11
def hbtBlkOddSeed : List (BitVec 32) := (hbtSeg0.drop 56).take 4
def hbtBlkSeedOk : List (BitVec 32) := (hbtSeg0.drop 60).take 8
def hbtBlkSavePre0 : List (BitVec 32) := (hbtSeg0.drop 68).take 4
def hbtBlkSavePre1 : List (BitVec 32) := (hbtSeg0.drop 73).take 2
def hbtBlkSkipChk : List (BitVec 32) := (hbtSeg2.drop 0).take 2
def hbtBlkSaveMid0 : List (BitVec 32) := (hbtSeg2.drop 2).take 3
def hbtBlkSaveMid1 : List (BitVec 32) := (hbtSeg2.drop 6).take 3
def hbtBlkSaveJump : List (BitVec 32) := (hbtSeg3.drop 0).take 1
def hbtBlkFullPre : List (BitVec 32) := (hbtSeg3.drop 1).take 2
def hbtBlkChainDone : List (BitVec 32) := (hbtSeg4.drop 0).take 10
def hbtBlkPostChain0 : List (BitVec 32) := (hbtSeg4.drop 10).take 1
def hbtBlkPostChain1 : List (BitVec 32) := (hbtSeg4.drop 11).take 2
def hbtBlkLeafHdr : List (BitVec 32) := (hbtSeg4.drop 13).take 14
def hbtBlkLeafCp : List (BitVec 32) := (hbtSeg4.drop 27).take 6
def hbtBlkLeafZpSet : List (BitVec 32) := (hbtSeg4.drop 33).take 5
def hbtBlkLeafZp : List (BitVec 32) := (hbtSeg4.drop 38).take 3
def hbtBlkLeafPre : List (BitVec 32) := (hbtSeg4.drop 41).take 4
def hbtBlkRed56 : List (BitVec 32) := (hbtSeg4.drop 46).take 1
def hbtBlkLeafJ : List (BitVec 32) := (hbtSeg5.drop 0).take 1
def hbtBlkZeroLeaf : List (BitVec 32) := (hbtSeg5.drop 1).take 5
def hbtBlkLeafPost : List (BitVec 32) := (hbtSeg5.drop 4).take 2
def hbtBlkClimb0 : List (BitVec 32) := (hbtSeg5.drop 6).take 1
def hbtBlkClimb1 : List (BitVec 32) := (hbtSeg5.drop 7).take 1
def hbtBlkClimb2 : List (BitVec 32) := (hbtSeg5.drop 8).take 3
def hbtBlkAuthPre : List (BitVec 32) := (hbtSeg5.drop 11).take 1
def hbtBlkNoAuth0 : List (BitVec 32) := (hbtSeg6.drop 0).take 1
def hbtBlkNoAuth1 : List (BitVec 32) := (hbtSeg6.drop 1).take 2
def hbtBlkPush : List (BitVec 32) := (hbtSeg6.drop 3).take 8
def hbtBlkMergeLoad : List (BitVec 32) := (hbtSeg6.drop 11).take 10
def hbtBlkMergeChk : List (BitVec 32) := (hbtSeg6.drop 21).take 2
def hbtBlkChildStore : List (BitVec 32) := (hbtSeg6.drop 23).take 9
def hbtBlkMHash0 : List (BitVec 32) := (hbtSeg6.drop 32).take 2
def hbtBlkMHash1 : List (BitVec 32) := (hbtSeg6.drop 34).take 3
def hbtBlkSkipMerge : List (BitVec 32) := (hbtSeg6.drop 37).take 5
def hbtBlkMhGo : List (BitVec 32) := (hbtSeg6.drop 42).take 25
def hbtBlkMergePost0 : List (BitVec 32) := hbtSeg7.take 1
def hbtBlkNextLeaf0 : List (BitVec 32) := (hbtSeg7.drop 2).take 1
def hbtBlkCacheChk : List (BitVec 32) := hbtCacheCode.take 2
def hbtBlkCacheStore : List (BitVec 32) := hbtCacheCode.drop 2
def hbtBlkMergePost : List (BitVec 32) := (hbtSeg7.drop 0).take 2
def hbtBlkNextLeaf : List (BitVec 32) := (hbtSeg7.drop 2).take 2
def hbtBlkEpilogue : List (BitVec 32) := (hbtSeg7.drop 4).take 6
def kgBlkPre : List (BitVec 32) := (keygenCode.drop 0).take 11
def kgBlkPost : List (BitVec 32) := (keygenCode.drop 12).take 7

set_option maxRecDepth 8000 in
theorem hbtBlkRed56_seg6 : (hbtSeg6.drop 68).take 1 = hbtBlkRed56 := rfl

shrincs_block hbtSymPrologue := symRun {} hbtBlkPrologue 0x1000#64 16
shrincs_block hbtSymLeafHead := symRun {} hbtBlkLeafHead 0x1000#64 16
shrincs_block hbtSymLeafInit := symRun {} hbtBlkLeafInit 0x1000#64 8
shrincs_block hbtSymChainPar := symRun {} hbtBlkChainPar 0x1000#64 8
shrincs_block hbtSymPrfPre := symRun {} hbtBlkPrfPre 0x1000#64 32
shrincs_block hbtSymPrfPost := symRun {} hbtBlkPrfPost 0x1000#64 16
shrincs_block hbtSymOddSeed := symRun {} hbtBlkOddSeed 0x1000#64 8
shrincs_block hbtSymSeedOk := symRun {} hbtBlkSeedOk 0x1000#64 16
shrincs_block hbtSymSavePre0 := symRun {} hbtBlkSavePre0 0x1000#64 8
shrincs_block hbtSymSavePre1 := symRun {} hbtBlkSavePre1 0x1000#64 8
shrincs_block hbtSymSkipChk := symRun {} hbtBlkSkipChk 0x1000#64 8
shrincs_block hbtSymSaveMid0 := symRun {} hbtBlkSaveMid0 0x1000#64 8
shrincs_block hbtSymSaveMid1 := symRun {} hbtBlkSaveMid1 0x1000#64 8
shrincs_block hbtSymSaveJump := symRun {} hbtBlkSaveJump 0x1000#64 8
shrincs_block hbtSymFullPre := symRun {} hbtBlkFullPre 0x1000#64 8
shrincs_block hbtSymChainDone := symRun {} hbtBlkChainDone 0x1000#64 16
shrincs_block hbtSymPostChain0 := symRun {} hbtBlkPostChain0 0x1000#64 8
shrincs_block hbtSymPostChain1 := symRun {} hbtBlkPostChain1 0x1000#64 8
shrincs_block hbtSymLeafHdr := symRun {} hbtBlkLeafHdr 0x1000#64 16
shrincs_block hbtSymLeafCp := symRun {} hbtBlkLeafCp 0x1000#64 8
shrincs_block hbtSymLeafZpSet := symRun {} hbtBlkLeafZpSet 0x1000#64 8
shrincs_block hbtSymLeafZp := symRun {} hbtBlkLeafZp 0x1000#64 8
shrincs_block hbtSymLeafPre := symRun {} hbtBlkLeafPre 0x1000#64 8
shrincs_block hbtSymRed56 := symRun {} hbtBlkRed56 0x1000#64 8
shrincs_block hbtSymLeafJ := symRun {} hbtBlkLeafJ 0x1000#64 8
shrincs_block hbtSymZeroLeaf := symRun {} hbtBlkZeroLeaf 0x1000#64 8
shrincs_block hbtSymLeafPost := symRun {} hbtBlkLeafPost 0x1000#64 8
shrincs_block hbtSymClimb0 := symRun {} hbtBlkClimb0 0x1000#64 8
shrincs_block hbtSymClimb1 := symRun {} hbtBlkClimb1 0x1000#64 8
shrincs_block hbtSymClimb2 := symRun {} hbtBlkClimb2 0x1000#64 8
shrincs_block hbtSymAuthPre := symRun {} hbtBlkAuthPre 0x1000#64 8
shrincs_block hbtSymNoAuth0 := symRun {} hbtBlkNoAuth0 0x1000#64 8
shrincs_block hbtSymNoAuth1 := symRun {} hbtBlkNoAuth1 0x1000#64 8
shrincs_block hbtSymPush := symRun {} hbtBlkPush 0x1000#64 16
shrincs_block hbtSymMergeLoad := symRun {} hbtBlkMergeLoad 0x1000#64 16
shrincs_block hbtSymMergeChk := symRun {} hbtBlkMergeChk 0x1000#64 8
shrincs_block hbtSymChildStore := symRun {} hbtBlkChildStore 0x1000#64 16
shrincs_block hbtSymMHash0 := symRun {} hbtBlkMHash0 0x1000#64 8
shrincs_block hbtSymMHash1 := symRun {} hbtBlkMHash1 0x1000#64 8
shrincs_block hbtSymSkipMerge := symRun {} hbtBlkSkipMerge 0x1000#64 8
shrincs_block hbtSymMhGo := symRun {} hbtBlkMhGo 0x1000#64 32
shrincs_block hbtSymMergePost := symRun {} hbtBlkMergePost 0x1000#64 8
shrincs_block hbtSymNextLeaf := symRun {} hbtBlkNextLeaf 0x1000#64 8
shrincs_block hbtSymEpilogue := symRun {} hbtBlkEpilogue 0x1000#64 16
shrincs_block kgSymPre := symRun {} kgBlkPre 0x1000#64 16
shrincs_block kgSymPost := symRun {} kgBlkPost 0x1000#64 16

theorem hbtIndepPrologue : allPcIndep hbtBlkPrologue = true := rfl
theorem hbtIndepLeafHead : allPcIndep hbtBlkLeafHead = true := rfl
theorem hbtIndepLeafInit : allPcIndep hbtBlkLeafInit = true := rfl
theorem hbtIndepChainPar : allPcIndep hbtBlkChainPar = true := rfl
theorem hbtIndepPrfPre : allPcIndep hbtBlkPrfPre = true := rfl
theorem hbtIndepPrfPost : allPcIndep hbtBlkPrfPost = true := rfl
theorem hbtIndepOddSeed : allPcIndep hbtBlkOddSeed = true := rfl
theorem hbtIndepSeedOk : allPcIndep hbtBlkSeedOk = true := rfl
theorem hbtIndepSavePre0 : allPcIndep hbtBlkSavePre0 = true := rfl
theorem hbtIndepSavePre1 : allPcIndep hbtBlkSavePre1 = true := rfl
theorem hbtIndepSkipChk : allPcIndep hbtBlkSkipChk = true := rfl
theorem hbtIndepSaveMid0 : allPcIndep hbtBlkSaveMid0 = true := rfl
theorem hbtIndepSaveMid1 : allPcIndep hbtBlkSaveMid1 = true := rfl
theorem hbtIndepSaveJump : allPcIndep hbtBlkSaveJump = true := rfl
theorem hbtIndepFullPre : allPcIndep hbtBlkFullPre = true := rfl
theorem hbtIndepChainDone : allPcIndep hbtBlkChainDone = true := rfl
theorem hbtIndepPostChain0 : allPcIndep hbtBlkPostChain0 = true := rfl
theorem hbtIndepPostChain1 : allPcIndep hbtBlkPostChain1 = true := rfl
theorem hbtIndepLeafHdr : allPcIndep hbtBlkLeafHdr = true := rfl
theorem hbtIndepLeafCp : allPcIndep hbtBlkLeafCp = true := rfl
theorem hbtIndepLeafZpSet : allPcIndep hbtBlkLeafZpSet = true := rfl
theorem hbtIndepLeafZp : allPcIndep hbtBlkLeafZp = true := rfl
theorem hbtIndepLeafPre : allPcIndep hbtBlkLeafPre = true := rfl
theorem hbtIndepRed56 : allPcIndep hbtBlkRed56 = true := rfl
theorem hbtIndepLeafJ : allPcIndep hbtBlkLeafJ = true := rfl
theorem hbtIndepZeroLeaf : allPcIndep hbtBlkZeroLeaf = true := rfl
theorem hbtIndepLeafPost : allPcIndep hbtBlkLeafPost = true := rfl
theorem hbtIndepClimb0 : allPcIndep hbtBlkClimb0 = true := rfl
theorem hbtIndepClimb1 : allPcIndep hbtBlkClimb1 = true := rfl
theorem hbtIndepClimb2 : allPcIndep hbtBlkClimb2 = true := rfl
theorem hbtIndepAuthPre : allPcIndep hbtBlkAuthPre = true := rfl
theorem hbtIndepNoAuth0 : allPcIndep hbtBlkNoAuth0 = true := rfl
theorem hbtIndepNoAuth1 : allPcIndep hbtBlkNoAuth1 = true := rfl
theorem hbtIndepPush : allPcIndep hbtBlkPush = true := rfl
theorem hbtIndepMergeLoad : allPcIndep hbtBlkMergeLoad = true := rfl
theorem hbtIndepMergeChk : allPcIndep hbtBlkMergeChk = true := rfl
theorem hbtIndepChildStore : allPcIndep hbtBlkChildStore = true := rfl
theorem hbtIndepMHash0 : allPcIndep hbtBlkMHash0 = true := rfl
theorem hbtIndepMHash1 : allPcIndep hbtBlkMHash1 = true := rfl
theorem hbtIndepSkipMerge : allPcIndep hbtBlkSkipMerge = true := rfl
theorem hbtIndepMhGo : allPcIndep hbtBlkMhGo = true := rfl
theorem hbtIndepMergePost : allPcIndep hbtBlkMergePost = true := rfl
theorem hbtIndepNextLeaf : allPcIndep hbtBlkNextLeaf = true := rfl
theorem hbtIndepEpilogue : allPcIndep hbtBlkEpilogue = true := rfl
theorem kgIndepPre : allPcIndep kgBlkPre = true := rfl
theorem kgIndepPost : allPcIndep kgBlkPost = true := rfl

theorem hbtPresPrologue : regFilePreserved [.x2, .x17, .x22, .x23] hbtSymPrologue.res.st.regs = true := by decide
theorem hbtPresLeafHead : regFilePreserved [.x5, .x6] hbtSymLeafHead.res.st.regs = true := by decide
theorem hbtPresLeafInit : regFilePreserved [.x24, .x25] hbtSymLeafInit.res.st.regs = true := by decide
theorem hbtPresChainPar : regFilePreserved [.x5] hbtSymChainPar.res.st.regs = true := by decide
theorem hbtPresPrfPre : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] hbtSymPrfPre.res.st.regs = true := by decide
theorem hbtPresPrfPost : regFilePreserved [.x6, .x7, .x14, .x15, .x28] hbtSymPrfPost.res.st.regs = true := by decide
theorem hbtPresOddSeed : regFilePreserved [.x6, .x14, .x15] hbtSymOddSeed.res.st.regs = true := by decide
theorem hbtPresSeedOk : regFilePreserved [.x7, .x10, .x11, .x16] hbtSymSeedOk.res.st.regs = true := by decide
theorem hbtPresSavePre0 : regFilePreserved [.x5] hbtSymSavePre0.res.st.regs = true := by decide
theorem hbtPresSavePre1 : regFilePreserved [.x12, .x13] hbtSymSavePre1.res.st.regs = true := by decide
theorem hbtPresSkipChk : regFilePreserved [.x5] hbtSymSkipChk.res.st.regs = true := by decide
theorem hbtPresSaveMid0 : regFilePreserved [.x5] hbtSymSaveMid0.res.st.regs = true := by decide
theorem hbtPresSaveMid1 : regFilePreserved [.x10, .x11, .x12] hbtSymSaveMid1.res.st.regs = true := by decide
theorem hbtPresSaveJump : regFilePreserved [] hbtSymSaveJump.res.st.regs = true := by decide
theorem hbtPresFullPre : regFilePreserved [.x12, .x13] hbtSymFullPre.res.st.regs = true := by decide
theorem hbtPresChainDone : regFilePreserved [.x5, .x6, .x24, .x25] hbtSymChainDone.res.st.regs = true := by decide
theorem hbtPresPostChain0 : regFilePreserved [] hbtSymPostChain0.res.st.regs = true := by decide
theorem hbtPresPostChain1 : regFilePreserved [.x5] hbtSymPostChain1.res.st.regs = true := by decide
theorem hbtPresLeafHdr : regFilePreserved [.x5, .x6, .x7, .x28, .x29] hbtSymLeafHdr.res.st.regs = true := by decide
theorem hbtPresLeafCp : regFilePreserved [.x7, .x28, .x29, .x30] hbtSymLeafCp.res.st.regs = true := by decide
theorem hbtPresLeafZpSet : regFilePreserved [.x11, .x29] hbtSymLeafZpSet.res.st.regs = true := by decide
theorem hbtPresLeafZp : regFilePreserved [.x28] hbtSymLeafZp.res.st.regs = true := by decide
theorem hbtPresLeafPre : regFilePreserved [.x5, .x10, .x12] hbtSymLeafPre.res.st.regs = true := by decide
theorem hbtPresRed56 : regFilePreserved [.x10] hbtSymRed56.res.st.regs = true := by decide
theorem hbtPresLeafJ : regFilePreserved [] hbtSymLeafJ.res.st.regs = true := by decide
theorem hbtPresZeroLeaf : regFilePreserved [.x14, .x15, .x16, .x24, .x25] hbtSymZeroLeaf.res.st.regs = true := by decide
theorem hbtPresLeafPost : regFilePreserved [.x24, .x25] hbtSymLeafPost.res.st.regs = true := by decide
theorem hbtPresClimb0 : regFilePreserved [] hbtSymClimb0.res.st.regs = true := by decide
theorem hbtPresClimb1 : regFilePreserved [] hbtSymClimb1.res.st.regs = true := by decide
theorem hbtPresClimb2 : regFilePreserved [.x5] hbtSymClimb2.res.st.regs = true := by decide
theorem hbtPresAuthPre : regFilePreserved [.x10] hbtSymAuthPre.res.st.regs = true := by decide
theorem hbtPresNoAuth0 : regFilePreserved [] hbtSymNoAuth0.res.st.regs = true := by decide
theorem hbtPresNoAuth1 : regFilePreserved [.x5] hbtSymNoAuth1.res.st.regs = true := by decide
theorem hbtPresPush : regFilePreserved [.x5, .x6] hbtSymPush.res.st.regs = true := by decide
theorem hbtPresMergeLoad : regFilePreserved [.x5, .x6, .x25, .x28, .x29, .x30] hbtSymMergeLoad.res.st.regs = true := by decide
theorem hbtPresMergeChk : regFilePreserved [.x5] hbtSymMergeChk.res.st.regs = true := by decide
theorem hbtPresChildStore : regFilePreserved [.x6] hbtSymChildStore.res.st.regs = true := by decide
theorem hbtPresMHash0 : regFilePreserved [.x5] hbtSymMHash0.res.st.regs = true := by decide
theorem hbtPresMHash1 : regFilePreserved [.x5] hbtSymMHash1.res.st.regs = true := by decide
theorem hbtPresSkipMerge : regFilePreserved [.x14, .x15, .x16, .x24] hbtSymSkipMerge.res.st.regs = true := by decide
theorem hbtPresMhGo : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x30] hbtSymMhGo.res.st.regs = true := by decide
theorem hbtPresMergePost : regFilePreserved [.x24] hbtSymMergePost.res.st.regs = true := by decide
theorem hbtPresNextLeaf : regFilePreserved [.x22] hbtSymNextLeaf.res.st.regs = true := by decide
theorem hbtPresEpilogue : regFilePreserved [.x1, .x2, .x22, .x23, .x24, .x25] hbtSymEpilogue.res.st.regs = true := by decide
theorem kgPresPre : regFilePreserved [.x5, .x6, .x9, .x18, .x19, .x20, .x21, .x26, .x27] kgSymPre.res.st.regs = true := by decide
theorem kgPresPost : regFilePreserved [.x5, .x6, .x7, .x10] kgSymPost.res.st.regs = true := by decide

theorem hbtMemNilLeafHead : hbtSymLeafHead.res.st.mem = [] := rfl
theorem hbtMemNilLeafInit : hbtSymLeafInit.res.st.mem = [] := rfl
theorem hbtMemNilChainPar : hbtSymChainPar.res.st.mem = [] := rfl
theorem hbtMemNilOddSeed : hbtSymOddSeed.res.st.mem = [] := rfl
theorem hbtMemNilSeedOk : hbtSymSeedOk.res.st.mem = [] := rfl
theorem hbtMemNilSavePre1 : hbtSymSavePre1.res.st.mem = [] := rfl
theorem hbtMemNilSkipChk : hbtSymSkipChk.res.st.mem = [] := rfl
theorem hbtMemNilSaveMid0 : hbtSymSaveMid0.res.st.mem = [] := rfl
theorem hbtMemNilSaveMid1 : hbtSymSaveMid1.res.st.mem = [] := rfl
theorem hbtMemNilSaveJump : hbtSymSaveJump.res.st.mem = [] := rfl
theorem hbtMemNilFullPre : hbtSymFullPre.res.st.mem = [] := rfl
theorem hbtMemNilPostChain0 : hbtSymPostChain0.res.st.mem = [] := rfl
theorem hbtMemNilPostChain1 : hbtSymPostChain1.res.st.mem = [] := rfl
theorem hbtMemNilLeafZpSet : hbtSymLeafZpSet.res.st.mem = [] := rfl
theorem hbtMemNilLeafPre : hbtSymLeafPre.res.st.mem = [] := rfl
theorem hbtMemNilRed56 : hbtSymRed56.res.st.mem = [] := rfl
theorem hbtMemNilLeafJ : hbtSymLeafJ.res.st.mem = [] := rfl
theorem hbtMemNilZeroLeaf : hbtSymZeroLeaf.res.st.mem = [] := rfl
theorem hbtMemNilLeafPost : hbtSymLeafPost.res.st.mem = [] := rfl
theorem hbtMemNilClimb0 : hbtSymClimb0.res.st.mem = [] := rfl
theorem hbtMemNilClimb1 : hbtSymClimb1.res.st.mem = [] := rfl
theorem hbtMemNilClimb2 : hbtSymClimb2.res.st.mem = [] := rfl
theorem hbtMemNilAuthPre : hbtSymAuthPre.res.st.mem = [] := rfl
theorem hbtMemNilNoAuth0 : hbtSymNoAuth0.res.st.mem = [] := rfl
theorem hbtMemNilNoAuth1 : hbtSymNoAuth1.res.st.mem = [] := rfl
theorem hbtMemNilMergeLoad : hbtSymMergeLoad.res.st.mem = [] := rfl
theorem hbtMemNilMergeChk : hbtSymMergeChk.res.st.mem = [] := rfl
theorem hbtMemNilMHash0 : hbtSymMHash0.res.st.mem = [] := rfl
theorem hbtMemNilMHash1 : hbtSymMHash1.res.st.mem = [] := rfl
theorem hbtMemNilSkipMerge : hbtSymSkipMerge.res.st.mem = [] := rfl
theorem hbtMemNilMergePost : hbtSymMergePost.res.st.mem = [] := rfl
theorem hbtMemNilNextLeaf : hbtSymNextLeaf.res.st.mem = [] := rfl
theorem hbtMemNilEpilogue : hbtSymEpilogue.res.st.mem = [] := rfl
/-! ============================================================================
    SECTION 3 (helpers): instruction-word facts and small arithmetic lemmas
    ============================================================================ -/

theorem decode_lbu_x6_x5_0 :
    decodeInstruction 0x0002c303#32 = some (.base (.LBU .x6 .x5 0#12)) := rfl

theorem decode_lbu_x13_x5_0 :
    decodeInstruction 0x0002c683#32 = some (.base (.LBU .x13 .x5 0#12)) := rfl

theorem hbtSeg0_44 : hbtSeg0[44]? = some 0x00000073#32 := rfl
theorem hbtSeg0_72 : hbtSeg0[72]? = some 0x0002c303#32 := rfl
theorem hbtSeg2_5  : hbtSeg2[5]?  = some 0x0002c683#32 := rfl
theorem hbtSeg4_45 : hbtSeg4[45]? = some 0x00000073#32 := rfl
theorem hbtSeg6_67 : hbtSeg6[67]? = some 0x00000073#32 := rfl
theorem hbtSeg6b_25 : (hbtSeg6.drop 42)[25]? = some 0x00000073#32 := rfl
theorem hbtSeg7_tail_6 : (hbtSeg7.drop 4)[6]? = some 0x00008067#32 := rfl
theorem hbtSeg7_10 : hbtSeg7[10]? = some 0x00008067#32 := rfl

shrincs_block hbtSymMergePost0 := symRun {} hbtBlkMergePost0 0x1000#64 6
shrincs_block hbtSymNextLeaf0 := symRun {} hbtBlkNextLeaf0 0x1000#64 6
set_option maxRecDepth 100000 in
shrincs_block hbtSymCacheChk := symRun {} hbtBlkCacheChk 0x1000#64 6
set_option maxRecDepth 100000 in
shrincs_block hbtSymCacheStore := symRun {} hbtBlkCacheStore 0x1000#64 20
theorem hbtIndepMergePost0 : allPcIndep hbtBlkMergePost0 = true := rfl
theorem hbtIndepNextLeaf0 : allPcIndep hbtBlkNextLeaf0 = true := rfl
set_option maxRecDepth 100000 in
theorem hbtIndepCacheChk : allPcIndep hbtBlkCacheChk = true := rfl
set_option maxRecDepth 100000 in
theorem hbtIndepCacheStore : allPcIndep hbtBlkCacheStore = true := rfl
theorem hbtPresMergePost0 : regFilePreserved [.x24] hbtSymMergePost0.res.st.regs = true := rfl
theorem hbtPresNextLeaf0 : regFilePreserved [.x22] hbtSymNextLeaf0.res.st.regs = true := rfl
theorem hbtPresCacheChk : regFilePreserved [.x5] hbtSymCacheChk.res.st.regs = true := rfl
theorem hbtPresCacheStore : regFilePreserved [.x5, .x6] hbtSymCacheStore.res.st.regs = true := rfl
theorem hbtMemNilMergePost0 : hbtSymMergePost0.res.st.mem = [] := rfl
theorem hbtMemNilNextLeaf0 : hbtSymNextLeaf0.res.st.mem = [] := rfl
theorem hbtMemNilCacheChk : hbtSymCacheChk.res.st.mem = [] := rfl

theorem htL_ge_1 (layer : Nat) : 1 ≤ htL layer := by
  match layer with | 0 | 1 | 2 => decide | _ + 3 => simp [htL]

theorem htL_le_24 (layer : Nat) : htL layer ≤ 24 := by
  match layer with | 0 | 1 | 2 => decide | _ + 3 => simp [htL]

theorem htW_sub1_le_79 (layer : Nat) : htW layer - 1 ≤ 79 := by
  match layer with | 0 | 1 | 2 => decide | _ + 3 => simp [htW]

theorem nodeLo0_seedNode (lo : BitVec 128) :
    nodeLo0 (seedNode lo) = lo.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo0, seedNode, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi, show i < 128 by omega, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]

theorem nodeLo1_seedNode (lo : BitVec 128) :
    nodeLo1 (seedNode lo) = lo.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo1, seedNode, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi, show 64 + i < 128 by omega, decide_true, Bool.true_and, ↓reduceIte]

theorem nodeLo0_seedNode_lo (a : BitVec 256) :
    nodeLo0 (seedNode (a.extractLsb' 0 128)) = a.extractLsb' 0 64 := by
  rw [nodeLo0_seedNode]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem nodeLo1_seedNode_lo (a : BitVec 256) :
    nodeLo1 (seedNode (a.extractLsb' 0 128)) = a.extractLsb' 64 64 := by
  rw [nodeLo1_seedNode]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem nodeLo0_seedNode_hi (a : BitVec 256) :
    nodeLo0 (seedNode (a.extractLsb' 128 128)) = a.extractLsb' 128 64 := by
  rw [nodeLo0_seedNode]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show i < 128 by omega]

theorem nodeLo1_seedNode_hi (a : BitVec 256) :
    nodeLo1 (seedNode (a.extractLsb' 128 128)) = a.extractLsb' 192 64 := by
  rw [nodeLo1_seedNode]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega]

/-- Non-dependent save-vector selector for leaf `leaf` (definitionally equal to `treehashM` at `0`). -/
def leafSaveV (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (leaf : Nat) : Option (Nat → Nat) :=
  match targetLeaf with
  | some tl => if tl = leaf then saveV else none
  | none => none

theorem leafSaveV_hit {targetLeaf : Option Nat} {saveV : Option (Nat → Nat)} {leaf : Nat} {vf : Nat → Nat}
    (h1 : targetLeaf = some leaf) (h2 : saveV = some vf) :
    leafSaveV targetLeaf saveV leaf = some vf := by
  simp [leafSaveV, h1, h2]

theorem leafSaveV_miss {targetLeaf : Option Nat} {saveV : Option (Nat → Nat)} {leaf : Nat}
    (h : targetLeaf ≠ some leaf) :
    leafSaveV targetLeaf saveV leaf = none := by
  cases targetLeaf with
  | none => rfl
  | some tl => simp [leafSaveV]; intro heq; exact absurd (congrArg some heq) h

theorem nodeHi_seedNode (lo : BitVec 128) : nodeHi (seedNode lo) = false :=
  nodeHi_mkNode lo false

theorem nodeHiBit_seedNode (lo : BitVec 128) : nodeHiBit (seedNode lo) = 0 := by
  simp [nodeHiBit, nodeHi_seedNode]

/-- Register `s4` encoding of `targetLeaf : Option Nat`: `-1` (`0xffffffffffffffff`) for `none`. -/
def targetLeafWord (tl : Option Nat) : Word :=
  match tl with
  | none => 0xffffffffffffffff#64
  | some x => BitVec.ofNat 64 x

theorem bv_ofNat_eq_targetLeafWord {leaf : Nat} {tl : Option Nat}
    (hlf : leaf < 4096) (htl : ∀ x, tl = some x → x < 4096) :
    BitVec.ofNat 64 leaf = targetLeafWord tl ↔ tl = some leaf := by
  cases tl with
  | none =>
    simp only [targetLeafWord, reduceCtorEq, iff_false]
    intro h; have := congrArg BitVec.toNat h
    rw [bv_ofNat_toNat_small (by omega)] at this
    have hff : (0xffffffffffffffff#64 : Word).toNat = 2 ^ 64 - 1 := by decide
    omega
  | some x =>
    simp only [targetLeafWord, Option.some.injEq]
    have hx := htl x rfl
    constructor
    · intro h; have := congrArg BitVec.toNat h
      rw [bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this
      exact this.symm
    · intro h; subst h; rfl

/-- Aligned 64-bit high-RAM (`≥ 0x1000`) is preserved outside `ranges`. -/
def StackSavedPreserved (sp : Word) (s t : MachineState) : Prop :=
  ∀ off ∈ ([0#64, 8#64, 16#64, 24#64, 32#64] : List Word),
    t.getMem (sp - 48#64 + off) = s.getMem (sp - 48#64 + off)

theorem StackSavedPreserved.refl (sp : Word) (s : MachineState) :
    StackSavedPreserved sp s s := fun _ _ => rfl

theorem StackSavedPreserved.trans {sp : Word} {s t u : MachineState}
    (h1 : StackSavedPreserved sp s t) (h2 : StackSavedPreserved sp t u) :
    StackSavedPreserved sp s u := fun off hoff => (h2 off hoff).trans (h1 off hoff)

theorem StackSavedPreserved.of_highMem {sp : Word} {ranges : List (Nat × Nat)}
    {s t : MachineState} (h : HighMemEqOutside ranges s t)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x6000 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ sp.toNat - 48 ∨ sp.toNat - 8 ≤ rng.1) :
    StackSavedPreserved sp s t := by
  intro off hoff
  have hoff_nat : off.toNat % 8 = 0 ∧ off.toNat ≤ 32 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl | rfl <;> decide
  have ha : (sp - 48#64 + off).toNat = sp.toNat - 48 + off.toNat := by
    have h48 : (48#64 : Word).toNat = 48 := rfl
    have hsp48 : (sp - 48#64).toNat = sp.toNat - 48 := by
      rw [BitVec.toNat_sub, h48]; unfold MEMORY_BYTES at hsp_hi; omega
    rw [BitVec.toNat_add, hsp48]; unfold MEMORY_BYTES at hsp_hi; omega
  exact h _ (by omega) fun rng hrng => by
    rcases hdisj rng hrng with hlt | hge <;> omega

theorem bv_add_align4 (base : Word) (hBaseAl : base.toNat % 4 = 0) (k : Nat) :
    (base + BitVec.ofNat 64 (4 * k)) &&& ~~~1#64 = base + BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have hnot1 : (~~~1#64 : Word).toNat = 2 ^ 64 - 2 := by decide
  have heven : (base + BitVec.ofNat 64 (4 * k)).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hnot1]
  have hlt := (base + BitVec.ofNat 64 (4 * k)).isLt
  have hmask : ∀ x : Nat, x < 2 ^ 64 → x % 2 = 0 → x &&& (2 ^ 64 - 2) = x := by
    intro x hx hev
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hi0 : i = 0
    · subst hi0
      have hx0 : Nat.testBit x 0 = false := by
        rw [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two, hev]; rfl
      simp [hx0]
    · by_cases hi64 : i < 64
      · have hm : Nat.testBit (2 ^ 64 - 2) i = true := by
          have h1 : 2 ^ 64 - 2 = (2 ^ 64 - 1) - 1 := by omega
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ 64 = 2 ^ (64 - i) * 2 ^ i := by rw [← pow_add, show 64 - i + i = 64 by omega]
          have h2le : 2 ≤ 2 ^ i := Nat.le_self_pow hi0 2
          have hdiv : (2 ^ 64 - 2) / 2 ^ i = 2 ^ (64 - i) - 1 := by
            have hq : 2 ^ 64 - 2 = (2 ^ i - 2) + (2 ^ (64 - i) - 1) * 2 ^ i := by
              have h2i_le : 2 ^ i ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
              rw [Nat.sub_mul, Nat.one_mul, ← hpow]; omega
            rw [hq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt (by omega), Nat.zero_add]
          rw [hdiv, Nat.one_and_eq_mod_two]
          have hge1 : 1 ≤ 64 - i := by omega
          have hev2 : 2 ∣ 2 ^ (64 - i) := dvd_pow_self 2 (by omega)
          obtain ⟨q, hq⟩ := hev2
          have hqpos : 1 ≤ q := by
            have := Nat.one_le_pow (64 - i) 2 (by decide); omega
          rw [hq, show 2 * q - 1 = 2 * (q - 1) + 1 by omega, Nat.mul_add_mod]; rfl
        rw [hm]; exact Bool.and_true _
      · have hx0 : Nat.testBit x i = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hx0]
  exact hmask _ hlt heven

/-! ### 2,899 B additions: HT `F` chain bridge, `HT_PARAMS[l].N`, zero node -/

/-- HT `F` chain with `thr = 1` is `Scheme.chainM` (Wave D took this from `BgsTree`; proved here so that
    `BuildTree` does not depend on `BgsTree`). -/
theorem chainWireM_eq_chainM_ht (layer tree leaf chain : Nat) :
    ∀ (n start : Nat) (nd : Node),
      chainWireM KIND_F_HT layer tree leaf chain 1 start n nd = chainM layer tree leaf chain start n nd := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro start nd
    simp only [chainWireM, chainM, qQuery, hQuery, wireF]
    congr 1; funext a
    have : rcRed 1 start a = chainRed start a := by
      unfold rcRed chainRed
      by_cases h : start = 0
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
    rw [this]
    exact ih (start + 1) _

/-- Address of `HT_PARAMS[layer].N` (present leaves), `0x2c00 + 128·layer + 80`. -/
def htNAddr (layer : Nat) : Word := BitVec.ofNat 64 (0x2c50 + 128 * layer)

theorem htNAddr_toNat (layer : Nat) (hl : layer < 16) : (htNAddr layer).toNat = 0x2c50 + 128 * layer := by
  unfold htNAddr; rw [bv_ofNat_toNat_of_lt (by omega)]

/-- The `HtParamsTableAt` spelling of the same address. -/
theorem htNAddr_eq_table (layer : Nat) (hl : layer < 4) :
    ADDR_HT_PARAMS + BitVec.ofNat 64 (128 * layer) + 80#64 = htNAddr layer := by
  interval_cases layer <;> decide

/-- The address `ht_build_tree` computes: `(s1 << 7) + 0x2c00 + 80`. -/
theorem htNAddr_eq_shl (layer : Nat) (hl : layer < 16) :
    BitVec.ofNat 64 layer <<< 7 + 0x2c50#64 = htNAddr layer := by
  interval_cases layer <;> decide

/-- The `ht_build_tree` frame preserves `HT_PARAMS[layer].N`. -/
theorem HighMemEqOutside.getMem_htN {sp : Word} {s t : MachineState}
    (h : HighMemEqOutside (htBuildTreeMem sp) s t) (hsp : 0x6000 ≤ sp.toNat - 48)
    (layer : Nat) (hl : layer < 4) : t.getMem (htNAddr layer) = s.getMem (htNAddr layer) := by
  have ha := htNAddr_toNat layer (by omega)
  exact h _ (by rw [ha]; omega) fun rng hrng => by
    rw [ha]
    simp only [htBuildTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only; omega)

theorem merkleNodeOf_zero : merkleNodeOf (0 : BitVec 256) = 0 := by
  rw [merkleNodeOf_def]; rfl

theorem nodeLo0_zero : nodeLo0 (0 : Node) = 0#64 := by decide
theorem nodeLo1_zero : nodeLo1 (0 : Node) = 0#64 := by decide
theorem nodeHiBit_zero : nodeHiBit (0 : Node) = 0 := by decide

end ShrincsGolfCandidate.Bgs4.Machine.BuildTree
