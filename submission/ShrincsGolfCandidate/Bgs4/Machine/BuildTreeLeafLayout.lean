import ShrincsGolfCandidate.Bgs4.Machine.BuildTreeDefs

/-! Leaf-only entry points of the existing tree builder. The cached top builder can
return to its own node store at relative word 152; the leaf proof needs no code
at that continuation. The complete existing builder supplies this interface. -/
namespace ShrincsGolfCandidate.Bgs4.Machine.BuildTree
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire
open Machine.Rv Machine.Images Machine.Base
set_option maxRecDepth 8000

structure HtLeafLayout (image : Image) (base rcBase wsnBase hrBase : Word) : Prop where
  hBaseAl : base.toNat % 4 = 0
  hSeg0a : CodeAt image base (hbtSeg0.take 15)
  hSeg0b : CodeAt image (base + BitVec.ofNat 64 (4 * 16)) (hbtSeg0.drop 16)
  hSeg1 : CodeAt image (base + BitVec.ofNat 64 (4 * 76)) chainIdxBuildCode
  hSeg2 : CodeAt image (base + BitVec.ofNat 64 (4 * 84)) hbtSeg2
  hSeg3 : CodeAt image (base + BitVec.ofNat 64 (4 * 94)) hbtSeg3
  hSeg4 : CodeAt image (base + BitVec.ofNat 64 (4 * 98)) hbtSeg4
  hSeg5 : CodeAt image (base + BitVec.ofNat 64 (4 * 146)) (hbtSeg5.take 6)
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
  /-- EXT-PAD: rel `15` (`bgeu s6, t0, hbt_pad_leaf`) and the pad routine's closing `j hbt_wl`. -/
  hPad : ∃ pb : Word, CodeAt image pb hbtPadCode ∧
    (∀ s, s.pc = base + BitVec.ofNat 64 (4 * 15) →
      Steps image s 1 1 (s.setPC (if BitVec.ult (s.getReg .x22) (s.getReg .x5)
        then base + BitVec.ofNat 64 (4 * 16) else pb))) ∧
    (∀ s, s.pc = pb + BitVec.ofNat 64 (4 * 40) →
      Steps image s 1 1 (s.setPC (base + BitVec.ofNat 64 (4 * 111))))

theorem HtLeafLayout.seg0_sub {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtLeafLayout image base rcBase wsnBase hrBase) (i len : Nat)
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
theorem HtLeafLayout.fetch_seg0 {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtLeafLayout image base rcBase wsnBase hrBase) (k : Nat) (w : BitVec 32)
    (hk : k < 15 ∨ (16 ≤ k ∧ k < 75)) (hw : hbtSeg0[k]? = some w)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * k)) :
    fetch image s = decodeInstruction w := by
  have hc := lay.seg0_sub k 1 (by omega)
  refine CodeAt.fetch_at hc 0 w ?_ s (by rw [hpc]; simp)
  simpa [List.getElem?_take, List.getElem?_drop] using hw

theorem HtLeafLayout.seg2_sub {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtLeafLayout image base rcBase wsnBase hrBase) (i len : Nat) (h : i + len ≤ 9) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (84 + i))) ((hbtSeg2.drop i).take len) := by
  have h1 := CodeAt.sub lay.hSeg2 i len (by rw [hbtSeg2_len]; exact h)
  rwa [BitVec.add_assoc, bv_ofNat_add, show 4 * 84 + 4 * i = 4 * (84 + i) by omega] at h1

theorem HtLeafLayout.seg3_sub {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtLeafLayout image base rcBase wsnBase hrBase) (i len : Nat) (h : i + len ≤ 3) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (94 + i))) ((hbtSeg3.drop i).take len) := by
  have h1 := CodeAt.sub lay.hSeg3 i len (by rw [hbtSeg3_len]; exact h)
  rwa [BitVec.add_assoc, bv_ofNat_add, show 4 * 94 + 4 * i = 4 * (94 + i) by omega] at h1

theorem HtLeafLayout.seg4_sub {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtLeafLayout image base rcBase wsnBase hrBase) (i len : Nat) (h : i + len ≤ 47) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (98 + i))) ((hbtSeg4.drop i).take len) := by
  have h1 := CodeAt.sub lay.hSeg4 i len (by rw [hbtSeg4_len]; exact h)
  rwa [BitVec.add_assoc, bv_ofNat_add, show 4 * 98 + 4 * i = 4 * (98 + i) by omega] at h1

theorem HtLeafLayout.seg5_sub {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtLeafLayout image base rcBase wsnBase hrBase) (i len : Nat) (h : i + len ≤ 6) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (146 + i))) ((hbtSeg5.drop i).take len) := by
  have hc := CodeAt.sub lay.hSeg5 i len (by rw [List.length_take, hbtSeg5_len]; omega)
  have hl : ((hbtSeg5.take 6).drop i).take len = (hbtSeg5.drop i).take len := by
    rw [List.drop_take, List.take_take]; congr 1; omega
  rwa [hl, BitVec.add_assoc, bv_ofNat_add, show 4 * 146 + 4 * i = 4 * (146 + i) by omega] at hc

def HtBuildTreeLayout.toLeaf {image : Image} {base rcBase wsnBase hrBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase hrBase) : HtLeafLayout image base rcBase wsnBase hrBase where
  hBaseAl := lay.hBaseAl
  hSeg0a := lay.hSeg0a
  hSeg0b := lay.hSeg0b
  hSeg1 := lay.hSeg1
  hSeg2 := lay.hSeg2
  hSeg3 := lay.hSeg3
  hSeg4 := lay.hSeg4
  hRunChain := lay.hRunChain
  hWriteSig := lay.hWriteSig
  hHoutRed := lay.hHoutRed
  hCallRC1 := lay.hCallRC1
  hCallWSN1 := lay.hCallWSN1
  hCallRC2 := lay.hCallRC2
  hCallRC3 := lay.hCallRC3
  hCallHR1 := lay.hCallHR1
  hPad := lay.hPad
  hSeg5 := by
    simpa using CodeAt.sub lay.hSeg5 0 6 (by rw [hbtSeg5_len]; decide)

instance {image : Image} {base rcBase wsnBase hrBase : Word} :
    Coe (HtBuildTreeLayout image base rcBase wsnBase hrBase) (HtLeafLayout image base rcBase wsnBase hrBase) :=
  ⟨HtBuildTreeLayout.toLeaf⟩

end ShrincsGolfCandidate.Bgs4.Machine.BuildTree
