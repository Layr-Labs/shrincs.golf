import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Security.FiniteTable

/-!
# Bgs4-S1 Shared `ht_build_tree` Subroutine and Complete `keygen` Verification

Proves:
1. `htBuildTree_spec`: the shared `ht_build_tree` RV64IM subroutine (`203` instructions,
   bit-for-bit identical in `keygenImage` at `KG_PC_ht_build_tree = 0x10f4#64` and `signImage`
   at `SG_PC_ht_build_tree = 0x1ea4#64` modulo the 5 PC-relative `call` instructions) lockstep-
   simulates `Scheme.treehashM` for EVERY HT layer (`layer < D_LAYERS`, `1 ≤ height ≤ 10`,
   `L = htL layer ≤ 23`, `maxStep = htW layer - 1 ≤ 79`), both for `targetLeaf = none` (`keygen`)
   and `targetLeaf = some tl` (`sign`, writing `L` saved chain nodes at `sigBase + 0..L-1` and
   `height` auth nodes at `sigBase + L..L+height-1`).
2. Complete `keygen` theorems required by `Certificate`:
   - `keygen_execSim`
   - `keygen_output`
   - `keygen_compressions`
   - `keygen_calls`
   - `keygen_termination`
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

/-! ============================================================================
    SECTION 1: `HtBuildTreeLayout`, Footprint Predicates, and Bit/Wire Helpers
    ============================================================================ -/

/-- The 6 contiguous code segments of `ht_build_tree` separated by its 5 `call` instructions
    at relative word indices `68, 70, 78, 82, 140` (total `203` instructions). -/
def hbtSeg0 : List (BitVec 32) := (keygenCode.drop 61).take 68
def hbtSeg1 : List (BitVec 32) := (keygenCode.drop 130).take 1
def hbtSeg2 : List (BitVec 32) := (keygenCode.drop 132).take 7
def hbtSeg3 : List (BitVec 32) := (keygenCode.drop 140).take 3
def hbtSeg4 : List (BitVec 32) := (keygenCode.drop 144).take 57
def hbtSeg5 : List (BitVec 32) := (keygenCode.drop 202).take 62

set_option maxRecDepth 8000 in
private theorem hbtSeg0_len : hbtSeg0.length = 68 := rfl
set_option maxRecDepth 8000 in
private theorem hbtSeg1_len : hbtSeg1.length = 1 := rfl
set_option maxRecDepth 8000 in
private theorem hbtSeg2_len : hbtSeg2.length = 7 := rfl
set_option maxRecDepth 8000 in
private theorem hbtSeg3_len : hbtSeg3.length = 3 := rfl
set_option maxRecDepth 8000 in
private theorem hbtSeg4_len : hbtSeg4.length = 57 := rfl
set_option maxRecDepth 8000 in
private theorem hbtSeg5_len : hbtSeg5.length = 62 := rfl

/-- Relocatable layout for `ht_build_tree` in either `keygenImage` or `signImage`. -/
structure HtBuildTreeLayout (image : Image) (base rcBase wsnBase : Word) : Prop where
  hBaseAl : base.toNat % 4 = 0
  hSeg0 : CodeAt image base hbtSeg0
  hSeg1 : CodeAt image (base + BitVec.ofNat 64 (4 * 69)) hbtSeg1
  hSeg2 : CodeAt image (base + BitVec.ofNat 64 (4 * 71)) hbtSeg2
  hSeg3 : CodeAt image (base + BitVec.ofNat 64 (4 * 79)) hbtSeg3
  hSeg4 : CodeAt image (base + BitVec.ofNat 64 (4 * 83)) hbtSeg4
  hSeg5 : CodeAt image (base + BitVec.ofNat 64 (4 * 141)) hbtSeg5
  hRunChain : CodeAt image rcBase runChainCode
  hWriteSig : CodeAt image wsnBase writeSigNodeCode
  hCallRC1 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 68) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 69))).setPC rcBase)
  hCallWSN1 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 70) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 71))).setPC wsnBase)
  hCallRC2 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 78) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 79))).setPC rcBase)
  hCallRC3 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 82) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 83))).setPC rcBase)
  hCallWSN2 : ∀ s, s.pc = base + BitVec.ofNat 64 (4 * 140) →
    Steps image s 1 1 ((s.setReg .x1 (base + BitVec.ofNat 64 (4 * 141))).setPC wsnBase)

private theorem bv_reloc_idx (base : Word) (i j : Nat) :
    (0x1000#64 + BitVec.ofNat 64 (4 * j)) + (base + BitVec.ofNat 64 (4 * i) - 0x1000#64) =
      base + BitVec.ofNat 64 (4 * (i + j)) := by
  have h1 : (0x1000#64 + BitVec.ofNat 64 (4 * j)) + (base + BitVec.ofNat 64 (4 * i) - 0x1000#64) =
      base + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (4 * j)) := by bv_omega
  rw [h1, bv_ofNat_add, show 4 * i + 4 * j = 4 * (i + j) by omega]

private theorem bv_reloc_sub (base : Word) (i j : Nat) (hji : j ≤ i) (hi : 4 * i < 2 ^ 64) :
    (0x1000#64 + BitVec.ofNat 64 (2 ^ 64 - 4 * j)) + (base + BitVec.ofNat 64 (4 * i) - 0x1000#64) =
      base + BitVec.ofNat 64 (4 * (i - j)) := by
  have h1 : (0x1000#64 + BitVec.ofNat 64 (2 ^ 64 - 4 * j)) + (base + BitVec.ofNat 64 (4 * i) - 0x1000#64) =
      base + (BitVec.ofNat 64 (4 * i) + BitVec.ofNat 64 (2 ^ 64 - 4 * j)) := by bv_omega
  rw [h1, bv_ofNat_add_neg_nat (by omega) hi, show 4 * i - 4 * j = 4 * (i - j) by omega]

private theorem HtBuildTreeLayout.seg0_sub {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase) (i len : Nat) (h : i + len ≤ 68) :
    CodeAt image (base + BitVec.ofNat 64 (4 * i)) ((hbtSeg0.drop i).take len) :=
  CodeAt.sub lay.hSeg0 i len (by rw [hbtSeg0_len]; exact h)

private theorem HtBuildTreeLayout.seg2_sub {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase) (i len : Nat) (h : i + len ≤ 7) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (71 + i))) ((hbtSeg2.drop i).take len) := by
  have h1 := CodeAt.sub lay.hSeg2 i len (by rw [hbtSeg2_len]; exact h)
  rwa [BitVec.add_assoc, bv_ofNat_add, show 4 * 71 + 4 * i = 4 * (71 + i) by omega] at h1

private theorem HtBuildTreeLayout.seg3_sub {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase) (i len : Nat) (h : i + len ≤ 3) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (79 + i))) ((hbtSeg3.drop i).take len) := by
  have h1 := CodeAt.sub lay.hSeg3 i len (by rw [hbtSeg3_len]; exact h)
  rwa [BitVec.add_assoc, bv_ofNat_add, show 4 * 79 + 4 * i = 4 * (79 + i) by omega] at h1

private theorem HtBuildTreeLayout.seg4_sub {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase) (i len : Nat) (h : i + len ≤ 57) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (83 + i))) ((hbtSeg4.drop i).take len) := by
  have h1 := CodeAt.sub lay.hSeg4 i len (by rw [hbtSeg4_len]; exact h)
  rwa [BitVec.add_assoc, bv_ofNat_add, show 4 * 83 + 4 * i = 4 * (83 + i) by omega] at h1

private theorem HtBuildTreeLayout.seg5_sub {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase) (i len : Nat) (h : i + len ≤ 62) :
    CodeAt image (base + BitVec.ofNat 64 (4 * (141 + i))) ((hbtSeg5.drop i).take len) := by
  have h1 := CodeAt.sub lay.hSeg5 i len (by rw [hbtSeg5_len]; exact h)
  rwa [BitVec.add_assoc, bv_ofNat_add, show 4 * 141 + 4 * i = 4 * (141 + i) by omega] at h1

private theorem jal_step_of_word {image : Image} {s : MachineState} {pc target retPc : Word}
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

private theorem fetch_at_word {image : Image} {idx : Nat} {w : BitVec 32}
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
    HtBuildTreeLayout keygenImage KG_PC_ht_build_tree KG_PC_run_chain KG_PC_write_sig_node where
  hBaseAl := by decide
  hSeg0 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg0_len]; decide) rfl
  hSeg1 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg1_len]; decide) rfl
  hSeg2 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg2_len]; decide) rfl
  hSeg3 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg3_len]; decide) rfl
  hSeg4 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg4_len]; decide) rfl
  hSeg5 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg5_len]; decide) rfl
  hRunChain := codeAt_runChain_keygen
  hWriteSig := codeAt_writeSigNode_keygen
  hCallRC1 := fun s hpc => jal_step_of_word (w := 0xe31ff0ef#32) (off := 0x1ffe30#21)
    (fetch_at_word (idx := 129) rfl s (by simpa [KG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallWSN1 := fun s hpc => jal_step_of_word (w := 0xea9ff0ef#32) (off := 0x1ffea8#21)
    (fetch_at_word (idx := 131) rfl s (by simpa [KG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallRC2 := fun s hpc => jal_step_of_word (w := 0xe09ff0ef#32) (off := 0x1ffe08#21)
    (fetch_at_word (idx := 139) rfl s (by simpa [KG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallRC3 := fun s hpc => jal_step_of_word (w := 0xdf9ff0ef#32) (off := 0x1ffdf8#21)
    (fetch_at_word (idx := 143) rfl s (by simpa [KG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallWSN2 := fun s hpc => jal_step_of_word (w := 0xd91ff0ef#32) (off := 0x1ffd90#21)
    (fetch_at_word (idx := 201) rfl s (by simpa [KG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)

set_option maxRecDepth 16000 in
theorem htBuildTreeLayout_sign :
    HtBuildTreeLayout signImage SG_PC_ht_build_tree SG_PC_run_chain SG_PC_write_sig_node where
  hBaseAl := by decide
  hSeg0 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg0_len]; decide) rfl
  hSeg1 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg1_len]; decide) rfl
  hSeg2 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg2_len]; decide) rfl
  hSeg3 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg3_len]; decide) rfl
  hSeg4 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg4_len]; decide) rfl
  hSeg5 := CodeAt.of_take (by decide) (by decide) (by rw [hbtSeg5_len]; decide) rfl
  hRunChain := codeAt_runChain_sign
  hWriteSig := codeAt_writeSigNode_sign
  hCallRC1 := fun s hpc => jal_step_of_word (w := 0x9fdff0ef#32) (off := 0x1ff9fc#21)
    (fetch_at_word (idx := 919) rfl s (by simpa [SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallWSN1 := fun s hpc => jal_step_of_word (w := 0xa75ff0ef#32) (off := 0x1ffa74#21)
    (fetch_at_word (idx := 921) rfl s (by simpa [SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallRC2 := fun s hpc => jal_step_of_word (w := 0x9d5ff0ef#32) (off := 0x1ff9d4#21)
    (fetch_at_word (idx := 929) rfl s (by simpa [SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallRC3 := fun s hpc => jal_step_of_word (w := 0x9c5ff0ef#32) (off := 0x1ff9c4#21)
    (fetch_at_word (idx := 933) rfl s (by simpa [SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)
  hCallWSN2 := fun s hpc => jal_step_of_word (w := 0x95dff0ef#32) (off := 0x1ff95c#21)
    (fetch_at_word (idx := 991) rfl s (by simpa [SG_PC_ht_build_tree] using hpc) (by decide))
    rfl hpc (by decide) (by decide)

/-! ### 1.2 Clobber, Memory Footprint, and Signature Preservation Predicates -/

/-- Registers clobbered by `ht_build_tree`: ONLY caller-saved registers!
    All callee-saved registers (`ra, sp, gp, tp, s0..s11, a7`) are preserved. -/
def htBuildTreeClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

/-- Internal loop clobber set (includes `s6, s8, s9` saved on stack by prologue; `s7` is read-only). -/
def hbtBodyClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17,
   .x22, .x24, .x25, .x28, .x29, .x30, .x31]

/-- Scratch memory above `0x1000` touched by `ht_build_tree` (excluding stack and signature writes):
    `HBUF [0x1000, 0x1180)`, `HOUT [0x1200, 0x1220)`, `TSTACK [0x1600, 0x1740)`,
    `EBUF [0x2800, 0x2970)`, `ODD_SEED [0x2a00, 0x2a10)`. -/
def htBuildTreeScratchMem : List (Nat × Nat) :=
  [(0x1000, 0x1180), (0x1200, 0x1220), (0x1600, 0x1740), (0x2800, 0x2970), (0x2a00, 0x2a10)]

/-- Full high-memory footprint of `ht_build_tree` (scratch + 48-byte stack frame `[sp - 48, sp)`). -/
def htBuildTreeMem (sp : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1180), (0x1200, 0x1220), (0x1600, 0x1740), (0x2800, 0x2970), (0x2a00, 0x2a10),
   (sp.toNat - 48, sp.toNat)]

/-- Low-memory (`< 0x1000`) signature preservation outside node slots `[lo, hi)`:
    preserves SK/PK/MSG/`R` (`< 96`), packed counters (`[3063, 0x1000)`), and every node slot
    `idx ∉ [lo, hi)` (both 16-byte low words and its high bit). -/
def SigPreservedOutside (lo hi : Nat) (s t : MachineState) : Prop :=
  (∀ a : Word, a.toNat < LAYOUT_SIG + OFF_NODES → t.getByte a = s.getByte a) ∧
  (∀ a : Word, LAYOUT_SIG + OFF_CTR + 1 ≤ a.toNat → a.toNat < 0x1000 → t.getByte a = s.getByte a) ∧
  (∀ idx < TOTAL_NODES, (idx < lo ∨ hi ≤ idx) →
    t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx)) =
      s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx)) ∧
    t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8)) =
      s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8)) ∧
    (sigNarrow idx = false → (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) =
      (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8)))

/-- Combined memory frame for `ht_build_tree`: aligned high-RAM (`≥ 0x1000`) preserved outside
    `htBuildTreeMem sp`, low-RAM preserved per `SigPreservedOutside lo hi` (and ALL low-RAM
    preserved when `targetLeaf = none`). -/
def HbtMemFrame (sp : Word) (targetLeaf : Option Nat) (lo hi : Nat) (s t : MachineState) : Prop :=
  (∀ a : Word, a.toNat % 8 = 0 → 0x1000 ≤ a.toNat → a.toNat + 8 ≤ MEMORY_BYTES →
    (∀ rng ∈ htBuildTreeMem sp, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → t.getMem a = s.getMem a) ∧
  (targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a) ∧
  SigPreservedOutside lo hi s t

theorem SigPreservedOutside.refl (lo hi : Nat) (s : MachineState) :
    SigPreservedOutside lo hi s s :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩⟩

theorem SigPreservedOutside.trans {lo hi : Nat} {s t u : MachineState}
    (h1 : SigPreservedOutside lo hi s t) (h2 : SigPreservedOutside lo hi t u) :
    SigPreservedOutside lo hi s u :=
  ⟨fun a ha => (h2.1 a ha).trans (h1.1 a ha),
   fun a h1' h2' => (h2.2.1 a h1' h2').trans (h1.2.1 a h1' h2'),
   fun idx hidx hout =>
     ⟨(h2.2.2 idx hidx hout).1.trans (h1.2.2 idx hidx hout).1,
      (h2.2.2 idx hidx hout).2.1.trans (h1.2.2 idx hidx hout).2.1,
      fun hw => ((h2.2.2 idx hidx hout).2.2 hw).trans ((h1.2.2 idx hidx hout).2.2 hw)⟩⟩

theorem SigPreservedOutside.of_low_eq {lo hi : Nat} {s t : MachineState}
    (h : ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a) :
    SigPreservedOutside lo hi s t := by
  have hbyte : ∀ a : Word, a.toNat < 0x1000 → t.getByte a = s.getByte a := by
    intro a ha
    unfold MachineState.getByte
    have hal : (alignToDword a).toNat < 0x1000 := by
      rw [alignToDword_toNat]; omega
    rw [h _ hal]
  refine ⟨fun a ha => hbyte a (by unfold LAYOUT_SIG OFF_NODES at ha; omega),
    fun a _ ha => hbyte a ha, fun idx hidx _ => ?_⟩
  have hp := hiPos_le idx hidx
  refine ⟨h _ (by rw [bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega)]; unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega),
    h _ (by rw [bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega)]; unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega),
    fun _ => congrArg (fun b => b.getLsbD (hiPos idx % 8)) (hbyte _ (by rw [bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_HI HI_BITS TOTAL_NODES at *; omega)]; unfold LAYOUT_SIG OFF_HI HI_BITS TOTAL_NODES at *; omega))⟩

theorem SigPreservedOutside.getMem_lt_96 {lo hi : Nat} {s t : MachineState}
    (h : SigPreservedOutside lo hi s t) (a : Word) (hal : a.toNat % 8 = 0) (ha : a.toNat + 8 ≤ 96) :
    t.getMem a = s.getMem a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have hb : i / 8 < 8 := by omega
  have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have hlt : a.toNat + i / 8 < LAYOUT_SIG + OFF_NODES := by unfold LAYOUT_SIG OFF_NODES; omega
  have h1 := getByte_aligned_eq t a hal 0 (i / 8) hb (by omega)
  have h2 := getByte_aligned_eq s a hal 0 (i / 8) hb (by omega)
  simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at h1 h2
  have hbeq := h.1 (BitVec.ofNat 64 (a.toNat + i / 8))
    (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hlt)
  rw [h1, h2] at hbeq
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) hbeq
  simp only [extractByte_getLsbD, hr, decide_true, Bool.true_and,
    show i / 8 * 8 + i % 8 = i by omega] at hbit
  exact hbit

theorem SigPreservedOutside.sigNodeAt {lo hi : Nat} {s t : MachineState}
    (h : SigPreservedOutside lo hi s t) {idx : Nat} (hidx : idx < TOTAL_NODES)
    (hout : idx < lo ∨ hi ≤ idx) {nd : Node} (hnd : SigNodeAt s idx nd) :
    SigNodeAt t idx nd := by
  obtain ⟨h0, h1, hhi⟩ := h.2.2 idx hidx hout
  exact ⟨h0.trans hnd.1, h1.trans hnd.2.1, fun hw => (hhi hw).trans (hnd.2.2.1 hw), hnd.2.2.2⟩

theorem HbtMemFrame.refl (sp : Word) (tl : Option Nat) (lo hi : Nat) (s : MachineState) :
    HbtMemFrame sp tl lo hi s s :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ => rfl, SigPreservedOutside.refl lo hi s⟩

theorem HbtMemFrame.trans {sp : Word} {tl : Option Nat} {lo hi : Nat} {s t u : MachineState}
    (h1 : HbtMemFrame sp tl lo hi s t) (h2 : HbtMemFrame sp tl lo hi t u) :
    HbtMemFrame sp tl lo hi s u :=
  ⟨fun a hal hge hle hout => (h2.1 a hal hge hle hout).trans (h1.1 a hal hge hle hout),
   fun hn a hlt => (h2.2.1 hn a hlt).trans (h1.2.1 hn a hlt),
   h1.2.2.trans h2.2.2⟩

private theorem TabsAt.of_hbtFrame {sp : Word} {tl : Option Nat} {lo hi : Nat} {s t : MachineState}
    (h : HbtMemFrame sp tl lo hi s t) (hsp_lo : 0x2e00 ≤ sp.toNat - 48) (ht : TabsAt s) : TabsAt t :=
  TabsAt.of_getMem (fun a hal h1 h2 => h.1 a hal (by omega) (by unfold MEMORY_BYTES; omega) (fun r hr => by
    simp only [htBuildTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)) ht

theorem HbtMemFrame.of_memEqOutside {sp : Word} {tl : Option Nat} {lo hi : Nat}
    {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t)
    (hsub : ∀ rng₁ ∈ ranges, ∃ rng₂ ∈ htBuildTreeMem sp, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2)
    (hhi : ∀ rng₁ ∈ ranges, 0x1000 ≤ rng₁.1) :
    HbtMemFrame sp tl lo hi s t := by
  have hlow : ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a := by
    intro a ha; apply h a; intro rng₁ hrng₁; left; have := hhi rng₁ hrng₁; omega
  refine ⟨fun a _ _ _ hout => h a fun rng₁ hrng₁ => ?_, fun _ => hlow, SigPreservedOutside.of_low_eq hlow⟩
  obtain ⟨rng₂, hrng₂, h1, h2⟩ := hsub rng₁ hrng₁
  have := hout rng₂ hrng₂; omega

theorem HbtMemFrame.of_eq {sp : Word} {tl : Option Nat} {lo hi : Nat} {s t : MachineState}
    (h : ∀ a, t.getMem a = s.getMem a) : HbtMemFrame sp tl lo hi s t :=
  ⟨fun a _ _ _ _ => h a, fun _ a _ => h a, SigPreservedOutside.of_low_eq (fun a _ => h a)⟩

private theorem getMem_eq_of_getByte_eq {s t : MachineState} (a : Word)
    (hal : a.toNat % 8 = 0) (hle : a.toNat + 8 ≤ MEMORY_BYTES)
    (hb : ∀ b < 8, t.getByte (BitVec.ofNat 64 (a.toNat + b)) = s.getByte (BitVec.ofNat 64 (a.toNat + b))) :
    t.getMem a = s.getMem a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hdiv : i / 8 < 8 := by omega
  have hmod : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have h1 := getByte_aligned_eq t a hal 0 (i / 8) hdiv (by unfold MEMORY_BYTES at hle; omega)
  have h2 := getByte_aligned_eq s a hal 0 (i / 8) hdiv (by unfold MEMORY_BYTES at hle; omega)
  simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero] at h1 h2
  have hbeq := hb (i / 8) hdiv
  rw [h1, h2] at hbeq
  have hbit := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) hbeq
  simp only [extractByte_getLsbD, hmod, decide_true, Bool.true_and,
    show i / 8 * 8 + i % 8 = i by omega] at hbit
  exact hbit

private theorem HbtMemFrame.of_writeSigNode {sp : Word} {tl idx lo hi : Nat} {nd : Node}
    {s t : MachineState} (hidx : idx < TOTAL_NODES) (hlo : lo ≤ idx) (hhi : idx < hi)
    (hnar : sigNarrow idx = true → nodeHi nd = false)
    (hbit : ∀ k < 8, (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD k =
      if k = hiPos idx % 8 then (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD k || nodeHi nd
      else (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD k)
    (hbyte : ∀ a : Word,
      (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨ LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ a.toNat) →
      a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8) → t.getByte a = s.getByte a) :
    HbtMemFrame sp (some tl) lo hi s t := by
  have hp := hiPos_le idx hidx
  have hhi_addr : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8)).toNat = LAYOUT_SIG + OFF_HI + hiPos idx / 8 :=
    bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_HI HI_BITS TOTAL_NODES at *; omega)
  have hne_of_toNat : ∀ a : Word, a.toNat ≠ LAYOUT_SIG + OFF_HI + hiPos idx / 8 →
      a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8) := fun a h heq => h (by rw [heq, hhi_addr])
  refine ⟨fun a hal hge hle _ => getMem_eq_of_getByte_eq a hal hle fun b hb => ?_,
    (fun hcon _ _ => nomatch hcon), ?_⟩
  · apply hbyte
    · right; rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hle; omega)]
      unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega
    · exact hne_of_toNat _ (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hle; omega)];
                                unfold LAYOUT_SIG OFF_HI HI_BITS TOTAL_NODES at *; omega)
  · refine ⟨fun a ha => hbyte a (Or.inl (by omega)) (hne_of_toNat a (by unfold LAYOUT_SIG OFF_NODES OFF_HI at *; omega)),
      fun a h1 _ => hbyte a (Or.inr (by unfold LAYOUT_SIG OFF_NODES OFF_CTR TOTAL_NODES at *; omega))
        (hne_of_toNat a (by unfold LAYOUT_SIG OFF_HI OFF_CTR HI_BITS TOTAL_NODES at *; omega)),
      fun idx' hidx' hout => ?_⟩
    have hne : idx' ≠ idx := by omega
    have hp' := hiPos_le idx' hidx'
    have ha0 : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx')).toNat = LAYOUT_SIG + OFF_NODES + 16 * idx' :=
      bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega)
    have ha8 : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx' + 8)).toNat = LAYOUT_SIG + OFF_NODES + 16 * idx' + 8 :=
      bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega)
    have hhi' : (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx' / 8)).toNat = LAYOUT_SIG + OFF_HI + hiPos idx' / 8 :=
      bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_HI HI_BITS TOTAL_NODES at *; omega)
    refine ⟨getMem_eq_of_getByte_eq _ (by rw [ha0]; unfold LAYOUT_SIG OFF_NODES; omega)
        (by rw [ha0]; unfold LAYOUT_SIG OFF_NODES TOTAL_NODES MEMORY_BYTES at *; omega)
        (fun b hb => hbyte _
          (by rw [bv_ofNat_toNat_of_lt (by rw [ha0]; unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega), ha0]; omega)
          (hne_of_toNat _ (by rw [bv_ofNat_toNat_of_lt (by rw [ha0]; unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega), ha0]; unfold LAYOUT_SIG OFF_NODES OFF_HI HI_BITS TOTAL_NODES at *; omega))),
      getMem_eq_of_getByte_eq _ (by rw [ha8]; unfold LAYOUT_SIG OFF_NODES; omega)
        (by rw [ha8]; unfold LAYOUT_SIG OFF_NODES TOTAL_NODES MEMORY_BYTES at *; omega)
        (fun b hb => hbyte _
          (by rw [bv_ofNat_toNat_of_lt (by rw [ha8]; unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega), ha8]; omega)
          (hne_of_toNat _ (by rw [bv_ofNat_toNat_of_lt (by rw [ha8]; unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega), ha8]; unfold LAYOUT_SIG OFF_NODES OFF_HI HI_BITS TOTAL_NODES at *; omega))),
      ?_⟩
    intro hw'
    by_cases hdiv : hiPos idx' / 8 = hiPos idx / 8
    · rw [hdiv, hbit (hiPos idx' % 8) (Nat.mod_lt _ (by decide))]
      split_ifs with hm
      · cases hn : sigNarrow idx
        · exact absurd (hiPos_inj hidx' hidx hw' hn (by omega)) hne
        · rw [hnar hn, Bool.or_false]
      · rfl
    · rw [hbyte _ (Or.inr (by rw [hhi']; unfold LAYOUT_SIG OFF_NODES OFF_HI HI_BITS TOTAL_NODES at *; omega))
        (hne_of_toNat _ (by rw [hhi']; omega))]

private theorem HbtMemFrame.getByte_digits {sp : Word} {tl : Option Nat} {lo hi : Nat} {s t : MachineState}
    (h : HbtMemFrame sp tl lo hi s t) (hsp : 0x2e00 ≤ sp.toNat - 48) {ci : Nat} (hci : ci < 23) :
    t.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
  unfold MachineState.getByte
  set a := ADDR_DIGITS + BitVec.ofNat 64 ci
  have ha : a.toNat = 0x1300 + ci := by
    simp only [a, ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hal : (alignToDword a).toNat = (0x1300 + ci) / 8 * 8 := by
    rw [alignToDword_toNat, ha]; omega
  rw [h.1 (alignToDword a) (by omega) (by omega) (by unfold MEMORY_BYTES; omega) (fun rng hrng => by
    simp only [htBuildTreeMem, List.mem_cons, List.not_mem_nil, or_false] at hrng
    rcases hrng with rfl | rfl | rfl | rfl | rfl | rfl <;> omega)]

/-- Exact per-slot equality in the signature region (both 64-bit low words and high bit). -/
def SigSlotEq (s t : MachineState) (idx : Nat) : Prop :=
  t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx)) =
    s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx)) ∧
  t.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8)) =
    s.getMem (BitVec.ofNat 64 (LAYOUT_SIG + OFF_NODES + 16 * idx + 8)) ∧
  (sigNarrow idx = false → (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) =
    (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8))

theorem SigSlotEq.refl (s : MachineState) (idx : Nat) : SigSlotEq s s idx := ⟨rfl, rfl, fun _ => rfl⟩

theorem SigSlotEq.trans {s t u : MachineState} {idx : Nat}
    (h1 : SigSlotEq s t idx) (h2 : SigSlotEq t u idx) : SigSlotEq s u idx :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun hw => (h2.2.2 hw).trans (h1.2.2 hw)⟩

theorem SigSlotEq.sigNodeAt {s t : MachineState} {idx : Nat} {nd : Node}
    (h : SigSlotEq s t idx) (hnd : SigNodeAt s idx nd) : SigNodeAt t idx nd :=
  ⟨h.1.trans hnd.1, h.2.1.trans hnd.2.1, fun hw => (h.2.2 hw).trans (hnd.2.2.1 hw), hnd.2.2.2⟩

theorem SigSlotEq.hi_zero {s t : MachineState} {idx : Nat}
    (h : SigSlotEq s t idx)
    (hz : sigNarrow idx = false → (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) = false) :
    sigNarrow idx = false → (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) = false :=
  fun hw => (h.2.2 hw).trans (hz hw)

theorem SigSlotEq.hi_zero' {s t : MachineState} {idx : Nat}
    (h : SigSlotEq s t idx) (hw : sigNarrow idx = false)
    (hz : (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) = false) :
    (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) = false :=
  (h.2.2 hw).trans hz

private theorem SigSlotEq.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) (hhi : ∀ rng ∈ ranges, 0x1000 ≤ rng.1)
    {idx : Nat} (hidx : idx < TOTAL_NODES) : SigSlotEq s t idx := by
  have hlow : ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a := fun a ha =>
    h a fun rng hrng => Or.inl (by have := hhi rng hrng; omega)
  exact (SigPreservedOutside.of_low_eq (lo := 0) (hi := 0) hlow).2.2 idx hidx (Or.inr (Nat.zero_le _))

private theorem SigSlotEq.of_eq {s t : MachineState} (h : ∀ a, t.getMem a = s.getMem a) (idx : Nat) :
    SigSlotEq s t idx :=
  ⟨h _, h _, fun _ => by unfold MachineState.getByte; rw [h]⟩

private theorem SigSlotEq.of_writeSigNode {idx idx' : Nat} {nd : Node} {s t : MachineState}
    (hidx : idx < TOTAL_NODES) (hidx' : idx' < TOTAL_NODES) (hne : idx' ≠ idx)
    (hnar : sigNarrow idx = true → nodeHi nd = false)
    (hbit : ∀ k < 8, (t.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD k =
      if k = hiPos idx % 8 then (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD k || nodeHi nd
      else (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD k)
    (hbyte : ∀ a : Word,
      (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨ LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ a.toNat) →
      a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8) → t.getByte a = s.getByte a) :
    SigSlotEq s t idx' := by
  have hfr := HbtMemFrame.of_writeSigNode (sp := 0x3000#64) (tl := 0) (lo := idx) (hi := idx + 1)
    hidx le_rfl (by omega) hnar hbit hbyte
  exact hfr.2.2.2.2 idx' hidx' (by omega)

/-- All signature high-bits in `[lo, hi)` are zero (precondition for OR-only `write_sig_node`). -/
def SigHiZeroRange (lo hi : Nat) (s : MachineState) : Prop :=
  ∀ idx, lo ≤ idx → idx < hi → idx < TOTAL_NODES → sigNarrow idx = false →
    (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8))).getLsbD (hiPos idx % 8) = false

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

private theorem TStackPreservedFrom.of_eq {k : Nat} {s t : MachineState}
    (h : ∀ a, t.getMem a = s.getMem a) : TStackPreservedFrom k s t :=
  fun _ _ _ => ⟨h _, h _, h _⟩

private theorem TStackPreservedFrom.of_memEqOutside {k : Nat} {ranges : List (Nat × Nat)}
    {s t : MachineState} (h : MemEqOutside ranges s t)
    (hdisj : ∀ rng ∈ ranges, rng.2 ≤ 0x1600 ∨ 0x1740 ≤ rng.1) :
    TStackPreservedFrom k s t := by
  intro j _ hj
  have hgo : ∀ off : Nat, off < 24 →
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) =
        s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff =>
    h _ fun rng hrng => by
      have ha : (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)).toNat = 0x1600 + 32 * j + off := by
        simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rcases hdisj rng hrng with hlt | hge <;> omega
  exact ⟨by simpa using hgo 0 (by omega), hgo 8 (by omega), hgo 16 (by omega)⟩

private theorem TStackPreservedFrom.of_writeSigNode {k idx : Nat} {s t : MachineState}
    (hidx : idx < TOTAL_NODES)
    (hbyte : ∀ a : Word,
      (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨ LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ a.toNat) →
      a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8) → t.getByte a = s.getByte a) :
    TStackPreservedFrom k s t := by
  have hp := hiPos_le idx hidx
  intro j _ hj
  have hgo : ∀ off : Nat, off % 8 = 0 → off < 24 →
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) =
        s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hal hoff => by
    have ha : (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)).toNat = 0x1600 + 32 * j + off := by
      simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact getMem_eq_of_getByte_eq _ (by omega) (by unfold MEMORY_BYTES; omega) fun b hb =>
      hbyte _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega))
        (fun heq => by
          have := congrArg BitVec.toNat heq
          rw [bv_ofNat_toNat_of_lt (by omega),
            bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_HI HI_BITS TOTAL_NODES at *; omega)] at this
          unfold LAYOUT_SIG OFF_HI HI_BITS TOTAL_NODES at *; omega)
  exact ⟨by simpa using hgo 0 (by omega) (by omega), hgo 8 (by omega) (by omega), hgo 16 (by omega) (by omega)⟩

/-- Helper: `HbtMemFrame` preserves the `skSeed` words at `16#64` and `24#64`. -/
private theorem HbtMemFrame.getMem_skSeed {sp : Word} {tl : Option Nat} {lo hi : Nat} {s t : MachineState}
    (h : HbtMemFrame sp tl lo hi s t) :
    t.getMem 16#64 = s.getMem 16#64 ∧ t.getMem 24#64 = s.getMem 24#64 :=
  ⟨h.2.2.getMem_lt_96 16#64 (by decide) (by decide),
   h.2.2.getMem_lt_96 24#64 (by decide) (by decide)⟩

/-- Helper: `HbtMemFrame` preserves the stack slots `[sp - 48, sp - 8)` whenever untouched. -/
private theorem HbtMemFrame.of_memEqOutside_single {sp : Word} {tl : Option Nat} {lo hi : Nat}
    {s t : MachineState} {rlo rhi : Nat}
    (h : MemEqOutside [(rlo, rhi)] s t) (hr : ∃ rng ∈ htBuildTreeMem sp, rng.1 ≤ rlo ∧ rhi ≤ rng.2)
    (hge : 0x1000 ≤ rlo) : HbtMemFrame sp tl lo hi s t :=
  HbtMemFrame.of_memEqOutside h (fun _ hmem => by simp at hmem; rwa [hmem]) (fun _ hmem => by simp at hmem; rwa [hmem])

/-! ### 1.3 Bit/Wire Packing Lemmas -/

private theorem bv_ofNat_toNat_small {n : Nat} (hn : n < 0x10000000) :
    (BitVec.ofNat 64 n).toNat = n :=
  bv_ofNat_toNat_of_lt (lt_trans hn (by decide))

private theorem bv_ofNat_slt_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) :=
  bv_ofNat_slt (lt_trans ha (by decide)) (lt_trans hb (by decide))

private theorem bv_ofNat_ult_small {a b : Nat} (ha : a < 0x10000000) (hb : b < 0x10000000) :
    BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp [BitVec.ult, bv_ofNat_toNat_small ha, bv_ofNat_toNat_small hb]

private theorem chainWireM_eq_chainM (layer tree leaf ci : Nat) :
    ∀ n start nd, chainWireM KIND_F_HT layer tree leaf ci start n nd =
      chainM layer tree leaf ci start n nd := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro start nd
    simp only [chainWireM, chainM]
    congr 1; funext a; exact ih (start + 1) (ansNode a)

private theorem hiMaskOf_lt_pow (nodes : List Node) : hiMaskOf nodes < 2 ^ nodes.length := by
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

private theorem hiMaskOf_append_singleton (xs : List Node) (e : Node) :
    hiMaskOf (xs ++ [e]) = hiMaskOf xs + nodeHiBit e * 2 ^ xs.length := by
  unfold hiMaskOf
  have hzip : (xs ++ [e]).zipIdx 0 = xs.zipIdx 0 ++ [(e, xs.length)] := by
    rw [List.zipIdx_append]; simp
  rw [hzip, List.foldl_append]; rfl

private theorem packHdr0_prfHt (layer leaf pairIdx : Nat)
    (hl : layer < 4) (hlf : leaf < 4096) (hp : pairIdx < 32) :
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
    Nat.mod_eq_of_lt (show layer < 16 by omega), Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hp,
    Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]

private theorem packHdr0_F_ht (layer leaf ci : Nat)
    (hl : layer < 4) (hlf : leaf < 4096) (hci : ci < 32) :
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
    Nat.mod_eq_of_lt (show layer < 16 by omega), Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hci,
    Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_mod, Nat.zero_mul, Nat.add_zero]

private theorem packHdr0_wotsLeaf (layer leaf : Nat) (es : List Node)
    (hl : layer < 4) (hlf : leaf < 4096) (hes : es.length ≤ 23) :
    (((256#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 leaf <<< 16)) |||
      (BitVec.ofNat 64 (hiMaskOf es) <<< 40)) =
    packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF layer leaf 0 0 (hiMaskOf es) := by
  have hhm : hiMaskOf es < 2 ^ 23 :=
    (hiMaskOf_lt_pow es).trans_le (Nat.pow_le_pow_right (by decide) hes)
  have hhm24 : hiMaskOf es < 2 ^ 24 := lt_trans hhm (by decide)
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
    calc hiMaskOf es * 2 ^ 40 ≤ (2 ^ 23 - 1) * 2 ^ 40 := Nat.mul_le_mul_right _ (Nat.le_pred_of_lt hhm)
      _ < 2 ^ 64 := by norm_num
  rw [bv_or_shift_eq_add ha3 (by decide) hb3]
  unfold packHdr0
  rw [show TAG_CIRCUIT % 256 = 0 from rfl, show KIND_WOTS_LEAF % 16 * 2 ^ 8 = 256 from rfl,
    Nat.zero_add, Nat.mod_eq_of_lt (show layer < 16 by omega), Nat.mod_eq_of_lt hlf, Nat.mod_eq_of_lt hhm24,
    Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]

private theorem packHdr0_H_ht (layer nidx lvl : Nat) (left right : Node)
    (hl : layer < 4) (hn : nidx < 4096) (hlv : lvl < 32) :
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
    Nat.zero_add, Nat.mod_eq_of_lt (show layer < 16 by omega), Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hlv,
    Nat.zero_mod, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt hhm]
  apply congrArg (BitVec.ofNat 64)
  have h41 : (2 : Nat) ^ 41 = 2 * 2 ^ 40 := by rw [show (41 : Nat) = 40 + 1 from rfl, pow_succ, Nat.mul_comm]
  rw [h41, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm (nodeHiBit right) 2]

/-! ============================================================================
    SECTION 2: Symbolic Basic Blocks (`shrincs_block`) of `ht_build_tree` & `keygen`
    ============================================================================ -/

private def hbtBlkPrologue    : List (BitVec 32) := (hbtSeg0.drop 0).take 9
private def hbtBlkLeafInit    : List (BitVec 32) := (hbtSeg0.drop 9).take 2
private def hbtBlkChainPar    : List (BitVec 32) := (hbtSeg0.drop 11).take 2
private def hbtBlkPrfPre      : List (BitVec 32) := (hbtSeg0.drop 13).take 24
private def hbtBlkPrfPost     : List (BitVec 32) := (hbtSeg0.drop 38).take 11
private def hbtBlkOddSeed     : List (BitVec 32) := (hbtSeg0.drop 49).take 4
private def hbtBlkSeedOk      : List (BitVec 32) := (hbtSeg0.drop 53).take 8
private def hbtBlkSavePre0    : List (BitVec 32) := (hbtSeg0.drop 61).take 4
private def hbtBlkSavePre1    : List (BitVec 32) := (hbtSeg0.drop 66).take 2
private def hbtBlkSaveWsnPre  : List (BitVec 32) := hbtSeg1
private def hbtBlkSaveMid0    : List (BitVec 32) := (hbtSeg2.drop 0).take 3
private def hbtBlkSaveMid1    : List (BitVec 32) := (hbtSeg2.drop 4).take 3
private def hbtBlkSaveJump    : List (BitVec 32) := (hbtSeg3.drop 0).take 1
private def hbtBlkFullPre     : List (BitVec 32) := (hbtSeg3.drop 1).take 2
private def hbtBlkChainDone   : List (BitVec 32) := (hbtSeg4.drop 0).take 10
private def hbtBlkLeafHdr     : List (BitVec 32) := (hbtSeg4.drop 10).take 14
private def hbtBlkLeafCp      : List (BitVec 32) := (hbtSeg4.drop 24).take 6
private def hbtBlkLeafZpSet   : List (BitVec 32) := (hbtSeg4.drop 30).take 3
private def hbtBlkLeafZp      : List (BitVec 32) := (hbtSeg4.drop 33).take 3
private def hbtBlkLeafPre     : List (BitVec 32) := (hbtSeg4.drop 36).take 5
private def hbtBlkLeafPost    : List (BitVec 32) := (hbtSeg4.drop 42).take 8
private def hbtBlkClimb0      : List (BitVec 32) := (hbtSeg4.drop 50).take 1
private def hbtBlkClimb1      : List (BitVec 32) := (hbtSeg4.drop 51).take 1
private def hbtBlkClimb2      : List (BitVec 32) := (hbtSeg4.drop 52).take 3
private def hbtBlkAuthPre     : List (BitVec 32) := (hbtSeg4.drop 55).take 2
private def hbtBlkNoAuth0     : List (BitVec 32) := (hbtSeg5.drop 0).take 1
private def hbtBlkNoAuth1     : List (BitVec 32) := (hbtSeg5.drop 1).take 2
private def hbtBlkPush        : List (BitVec 32) := (hbtSeg5.drop 3).take 8
private def hbtBlkMergePre    : List (BitVec 32) := (hbtSeg5.drop 11).take 33
private def hbtBlkMergePost   : List (BitVec 32) := (hbtSeg5.drop 45).take 8
private def hbtBlkNextLeaf    : List (BitVec 32) := (hbtSeg5.drop 53).take 2
private def hbtBlkEpilogue    : List (BitVec 32) := (hbtSeg5.drop 55).take 6
private def kgBlkPre          : List (BitVec 32) := (keygenCode.drop 0).take 7
private def kgBlkPost         : List (BitVec 32) := (keygenCode.drop 8).take 4

shrincs_block hbtSymPrologue   := symRun {} hbtBlkPrologue   0x1000#64 16
shrincs_block hbtSymLeafInit   := symRun {} hbtBlkLeafInit   0x1000#64 8
shrincs_block hbtSymChainPar   := symRun {} hbtBlkChainPar   0x1000#64 8
shrincs_block hbtSymPrfPre     := symRun {} hbtBlkPrfPre     0x1000#64 32
shrincs_block hbtSymPrfPost    := symRun {} hbtBlkPrfPost    0x1000#64 16
shrincs_block hbtSymOddSeed    := symRun {} hbtBlkOddSeed    0x1000#64 8
shrincs_block hbtSymSeedOk     := symRun {} hbtBlkSeedOk     0x1000#64 16
shrincs_block hbtSymSavePre0   := symRun {} hbtBlkSavePre0   0x1000#64 8
shrincs_block hbtSymSavePre1   := symRun {} hbtBlkSavePre1   0x1000#64 8
shrincs_block hbtSymSaveWsnPre := symRun {} hbtBlkSaveWsnPre 0x1000#64 8
shrincs_block hbtSymSaveMid0   := symRun {} hbtBlkSaveMid0   0x1000#64 8
shrincs_block hbtSymSaveMid1   := symRun {} hbtBlkSaveMid1   0x1000#64 8
shrincs_block hbtSymSaveJump   := symRun {} hbtBlkSaveJump   0x1000#64 8
shrincs_block hbtSymFullPre    := symRun {} hbtBlkFullPre    0x1000#64 8
shrincs_block hbtSymChainDone  := symRun {} hbtBlkChainDone  0x1000#64 16
shrincs_block hbtSymLeafHdr    := symRun {} hbtBlkLeafHdr    0x1000#64 16
shrincs_block hbtSymLeafCp     := symRun {} hbtBlkLeafCp     0x1000#64 8
shrincs_block hbtSymLeafZpSet  := symRun {} hbtBlkLeafZpSet  0x1000#64 8
shrincs_block hbtSymLeafZp     := symRun {} hbtBlkLeafZp     0x1000#64 8
shrincs_block hbtSymLeafPre    := symRun {} hbtBlkLeafPre    0x1000#64 8
shrincs_block hbtSymLeafPost   := symRun {} hbtBlkLeafPost   0x1000#64 16
shrincs_block hbtSymClimb0     := symRun {} hbtBlkClimb0     0x1000#64 8
shrincs_block hbtSymClimb1     := symRun {} hbtBlkClimb1     0x1000#64 8
shrincs_block hbtSymClimb2     := symRun {} hbtBlkClimb2     0x1000#64 8
shrincs_block hbtSymAuthPre    := symRun {} hbtBlkAuthPre    0x1000#64 8
shrincs_block hbtSymNoAuth0    := symRun {} hbtBlkNoAuth0    0x1000#64 8
shrincs_block hbtSymNoAuth1    := symRun {} hbtBlkNoAuth1    0x1000#64 8
shrincs_block hbtSymPush       := symRun {} hbtBlkPush       0x1000#64 16
shrincs_block hbtSymMergePre   := symRun {} hbtBlkMergePre   0x1000#64 40
shrincs_block hbtSymMergePost  := symRun {} hbtBlkMergePost  0x1000#64 16
shrincs_block hbtSymNextLeaf   := symRun {} hbtBlkNextLeaf   0x1000#64 8
shrincs_block hbtSymEpilogue   := symRun {} hbtBlkEpilogue   0x1000#64 16
shrincs_block kgSymPre         := symRun {} kgBlkPre         0x1000#64 16
shrincs_block kgSymPost        := symRun {} kgBlkPost        0x1000#64 8

private theorem hbtIndepPrologue   : allPcIndep hbtBlkPrologue = true := rfl
private theorem hbtIndepLeafInit   : allPcIndep hbtBlkLeafInit = true := rfl
private theorem hbtIndepChainPar   : allPcIndep hbtBlkChainPar = true := rfl
private theorem hbtIndepPrfPre     : allPcIndep hbtBlkPrfPre = true := rfl
private theorem hbtIndepPrfPost    : allPcIndep hbtBlkPrfPost = true := rfl
private theorem hbtIndepOddSeed    : allPcIndep hbtBlkOddSeed = true := rfl
private theorem hbtIndepSeedOk     : allPcIndep hbtBlkSeedOk = true := rfl
private theorem hbtIndepSavePre0   : allPcIndep hbtBlkSavePre0 = true := rfl
private theorem hbtIndepSavePre1   : allPcIndep hbtBlkSavePre1 = true := rfl
private theorem hbtIndepSaveWsnPre : allPcIndep hbtBlkSaveWsnPre = true := rfl
private theorem hbtIndepSaveMid0   : allPcIndep hbtBlkSaveMid0 = true := rfl
private theorem hbtIndepSaveMid1   : allPcIndep hbtBlkSaveMid1 = true := rfl
private theorem hbtIndepSaveJump   : allPcIndep hbtBlkSaveJump = true := rfl
private theorem hbtIndepFullPre    : allPcIndep hbtBlkFullPre = true := rfl
private theorem hbtIndepChainDone  : allPcIndep hbtBlkChainDone = true := rfl
private theorem hbtIndepLeafHdr    : allPcIndep hbtBlkLeafHdr = true := rfl
private theorem hbtIndepLeafCp     : allPcIndep hbtBlkLeafCp = true := rfl
private theorem hbtIndepLeafZpSet  : allPcIndep hbtBlkLeafZpSet = true := rfl
private theorem hbtIndepLeafZp     : allPcIndep hbtBlkLeafZp = true := rfl
private theorem hbtIndepLeafPre    : allPcIndep hbtBlkLeafPre = true := rfl
private theorem hbtIndepLeafPost   : allPcIndep hbtBlkLeafPost = true := rfl
private theorem hbtIndepClimb0     : allPcIndep hbtBlkClimb0 = true := rfl
private theorem hbtIndepClimb1     : allPcIndep hbtBlkClimb1 = true := rfl
private theorem hbtIndepClimb2     : allPcIndep hbtBlkClimb2 = true := rfl
private theorem hbtIndepAuthPre    : allPcIndep hbtBlkAuthPre = true := rfl
private theorem hbtIndepNoAuth0    : allPcIndep hbtBlkNoAuth0 = true := rfl
private theorem hbtIndepNoAuth1    : allPcIndep hbtBlkNoAuth1 = true := rfl
private theorem hbtIndepPush       : allPcIndep hbtBlkPush = true := rfl
private theorem hbtIndepMergePre   : allPcIndep hbtBlkMergePre = true := rfl
private theorem hbtIndepMergePost  : allPcIndep hbtBlkMergePost = true := rfl
private theorem hbtIndepNextLeaf   : allPcIndep hbtBlkNextLeaf = true := rfl
private theorem hbtIndepEpilogue   : allPcIndep hbtBlkEpilogue = true := rfl
private theorem kgIndepPre         : allPcIndep kgBlkPre = true := rfl
private theorem kgIndepPost        : allPcIndep kgBlkPost = true := rfl

private theorem hbtPresPrologue    : regFilePreserved [.x2, .x22, .x23] hbtSymPrologue.res.st.regs = true := by decide
private theorem hbtPresLeafInit    : regFilePreserved [.x24, .x25] hbtSymLeafInit.res.st.regs = true := by decide
private theorem hbtPresChainPar    : regFilePreserved [.x5] hbtSymChainPar.res.st.regs = true := by decide
private theorem hbtPresPrfPre      : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] hbtSymPrfPre.res.st.regs = true := by decide
private theorem hbtPresPrfPost     : regFilePreserved [.x6, .x7, .x14, .x15, .x28] hbtSymPrfPost.res.st.regs = true := by decide
private theorem hbtPresOddSeed     : regFilePreserved [.x6, .x14, .x15] hbtSymOddSeed.res.st.regs = true := by decide
private theorem hbtPresSeedOk      : regFilePreserved [.x7, .x10, .x11, .x16] hbtSymSeedOk.res.st.regs = true := by decide
private theorem hbtPresSavePre0    : regFilePreserved [.x5] hbtSymSavePre0.res.st.regs = true := by decide
private theorem hbtPresSavePre1    : regFilePreserved [.x12, .x13] hbtSymSavePre1.res.st.regs = true := by decide
private theorem hbtPresSaveWsnPre  : regFilePreserved [.x10] hbtSymSaveWsnPre.res.st.regs = true := by decide
private theorem hbtPresSaveMid0    : regFilePreserved [.x5] hbtSymSaveMid0.res.st.regs = true := by decide
private theorem hbtPresSaveMid1    : regFilePreserved [.x10, .x11, .x12] hbtSymSaveMid1.res.st.regs = true := by decide
private theorem hbtPresSaveJump    : regFilePreserved [] hbtSymSaveJump.res.st.regs = true := by decide
private theorem hbtPresFullPre     : regFilePreserved [.x12, .x13] hbtSymFullPre.res.st.regs = true := by decide
private theorem hbtPresChainDone   : regFilePreserved [.x5, .x6, .x24, .x25] hbtSymChainDone.res.st.regs = true := by decide
private theorem hbtPresLeafHdr     : regFilePreserved [.x5, .x6, .x7, .x28, .x29] hbtSymLeafHdr.res.st.regs = true := by decide
private theorem hbtPresLeafCp      : regFilePreserved [.x7, .x28, .x29, .x30] hbtSymLeafCp.res.st.regs = true := by decide
private theorem hbtPresLeafZpSet   : regFilePreserved [.x11, .x29] hbtSymLeafZpSet.res.st.regs = true := by decide
private theorem hbtPresLeafZp      : regFilePreserved [.x28] hbtSymLeafZp.res.st.regs = true := by decide
private theorem hbtPresLeafPre     : regFilePreserved [.x5, .x10, .x11, .x12] hbtSymLeafPre.res.st.regs = true := by decide
private theorem hbtPresLeafPost    : regFilePreserved [.x6, .x14, .x15, .x16, .x17, .x24, .x25] hbtSymLeafPost.res.st.regs = true := by decide
private theorem hbtPresClimb0      : regFilePreserved [] hbtSymClimb0.res.st.regs = true := by decide
private theorem hbtPresClimb1      : regFilePreserved [] hbtSymClimb1.res.st.regs = true := by decide
private theorem hbtPresClimb2      : regFilePreserved [.x5] hbtSymClimb2.res.st.regs = true := by decide
private theorem hbtPresAuthPre     : regFilePreserved [.x10] hbtSymAuthPre.res.st.regs = true := by decide
private theorem hbtPresNoAuth0     : regFilePreserved [] hbtSymNoAuth0.res.st.regs = true := by decide
private theorem hbtPresNoAuth1     : regFilePreserved [.x5] hbtSymNoAuth1.res.st.regs = true := by decide
private theorem hbtPresPush        : regFilePreserved [.x5, .x6] hbtSymPush.res.st.regs = true := by decide
private theorem hbtPresMergePre    : regFilePreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x25, .x28, .x29, .x30] hbtSymMergePre.res.st.regs = true := by decide
private theorem hbtPresMergePost   : regFilePreserved [.x6, .x14, .x15, .x16, .x17, .x24] hbtSymMergePost.res.st.regs = true := by decide
private theorem hbtPresNextLeaf    : regFilePreserved [.x22] hbtSymNextLeaf.res.st.regs = true := by decide
private theorem hbtPresEpilogue    : regFilePreserved [.x1, .x2, .x22, .x23, .x24, .x25] hbtSymEpilogue.res.st.regs = true := by decide
private theorem kgPresPre          : regFilePreserved [.x9, .x18, .x19, .x20, .x21, .x26, .x27] kgSymPre.res.st.regs = true := by decide
private theorem kgPresPost         : regFilePreserved [.x5, .x10] kgSymPost.res.st.regs = true := by decide

private theorem hbtMemNilLeafInit  : hbtSymLeafInit.res.st.mem = [] := rfl
private theorem hbtMemNilChainPar  : hbtSymChainPar.res.st.mem = [] := rfl
private theorem hbtMemNilOddSeed   : hbtSymOddSeed.res.st.mem = [] := rfl
private theorem hbtMemNilSeedOk    : hbtSymSeedOk.res.st.mem = [] := rfl
private theorem hbtMemNilSavePre1  : hbtSymSavePre1.res.st.mem = [] := rfl
private theorem hbtMemNilSaveWsn   : hbtSymSaveWsnPre.res.st.mem = [] := rfl
private theorem hbtMemNilSaveMid0  : hbtSymSaveMid0.res.st.mem = [] := rfl
private theorem hbtMemNilSaveMid1  : hbtSymSaveMid1.res.st.mem = [] := rfl
private theorem hbtMemNilSaveJump  : hbtSymSaveJump.res.st.mem = [] := rfl
private theorem hbtMemNilFullPre   : hbtSymFullPre.res.st.mem = [] := rfl
private theorem hbtMemNilLeafZpSet : hbtSymLeafZpSet.res.st.mem = [] := rfl
private theorem hbtMemNilLeafPre   : hbtSymLeafPre.res.st.mem = [] := rfl
private theorem hbtMemNilLeafPost  : hbtSymLeafPost.res.st.mem = [] := rfl
private theorem hbtMemNilClimb0    : hbtSymClimb0.res.st.mem = [] := rfl
private theorem hbtMemNilClimb1    : hbtSymClimb1.res.st.mem = [] := rfl
private theorem hbtMemNilClimb2    : hbtSymClimb2.res.st.mem = [] := rfl
private theorem hbtMemNilAuthPre   : hbtSymAuthPre.res.st.mem = [] := rfl
private theorem hbtMemNilNoAuth0   : hbtSymNoAuth0.res.st.mem = [] := rfl
private theorem hbtMemNilNoAuth1   : hbtSymNoAuth1.res.st.mem = [] := rfl
private theorem hbtMemNilMergePost : hbtSymMergePost.res.st.mem = [] := rfl
private theorem hbtMemNilNextLeaf  : hbtSymNextLeaf.res.st.mem = [] := rfl
private theorem hbtMemNilEpilogue  : hbtSymEpilogue.res.st.mem = [] := rfl
private theorem kgMemNilPre        : kgSymPre.res.st.mem = [] := rfl

/-! ============================================================================
    SECTION 3: HT Leaf Computation (`rel 9..132` ↔ `Scheme.leafM`)
    ============================================================================ -/

private theorem decode_lbu_x6_x5_0 :
    decodeInstruction 0x0002c303#32 = some (.base (.LBU .x6 .x5 0#12)) := rfl

private theorem decode_lbu_x13_x5_0 :
    decodeInstruction 0x0002c683#32 = some (.base (.LBU .x13 .x5 0#12)) := rfl

private theorem hbtSeg0_37 : hbtSeg0[37]? = some 0x00000073#32 := rfl
private theorem hbtSeg0_65 : hbtSeg0[65]? = some 0x0002c303#32 := rfl
private theorem hbtSeg2_3  : hbtSeg2[3]?  = some 0x0002c683#32 := rfl
private theorem hbtSeg4_41 : hbtSeg4[41]? = some 0x00000073#32 := rfl
private theorem hbtSeg5_44 : hbtSeg5[44]? = some 0x00000073#32 := rfl
private theorem hbtSeg5_61 : hbtSeg5[61]? = some 0x00008067#32 := rfl

private theorem htL_ge_1 (layer : Nat) : 1 ≤ htL layer := by
  match layer with | 0 | 1 | 2 => decide | _ + 3 => simp [htL]

private theorem htL_le_23 (layer : Nat) : htL layer ≤ 23 := by
  match layer with | 0 | 1 | 2 => decide | _ + 3 => simp [htL]

private theorem htW_sub1_le_79 (layer : Nat) : htW layer - 1 ≤ 79 := by
  match layer with | 0 | 1 | 2 => decide | _ + 3 => simp [htW]

private theorem nodeLo0_seedNode (lo : BitVec 128) :
    nodeLo0 (seedNode lo) = lo.extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo0, seedNode, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi, show i < 128 by omega, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte]

private theorem nodeLo1_seedNode (lo : BitVec 128) :
    nodeLo1 (seedNode lo) = lo.extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [nodeLo1, seedNode, mkNode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    hi, show 64 + i < 128 by omega, decide_true, Bool.true_and, ↓reduceIte]

private theorem nodeLo0_seedNode_lo (a : BitVec 256) :
    nodeLo0 (seedNode (a.extractLsb' 0 128)) = a.extractLsb' 0 64 := by
  rw [nodeLo0_seedNode]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem nodeLo1_seedNode_lo (a : BitVec 256) :
    nodeLo1 (seedNode (a.extractLsb' 0 128)) = a.extractLsb' 64 64 := by
  rw [nodeLo1_seedNode]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem nodeLo0_seedNode_hi (a : BitVec 256) :
    nodeLo0 (seedNode (a.extractLsb' 128 128)) = a.extractLsb' 128 64 := by
  rw [nodeLo0_seedNode]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show i < 128 by omega]

private theorem nodeLo1_seedNode_hi (a : BitVec 256) :
    nodeLo1 (seedNode (a.extractLsb' 128 128)) = a.extractLsb' 192 64 := by
  rw [nodeLo1_seedNode]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega]

/-- Non-dependent save-vector selector for leaf `leaf` (definitionally equal to `treehashM` at `0`). -/
def leafSaveV (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (leaf : Nat) : Option (Nat → Nat) :=
  match targetLeaf with
  | some tl => if tl = leaf then saveV else none
  | none => none

private theorem leafSaveV_hit {targetLeaf : Option Nat} {saveV : Option (Nat → Nat)} {leaf : Nat} {vf : Nat → Nat}
    (h1 : targetLeaf = some leaf) (h2 : saveV = some vf) :
    leafSaveV targetLeaf saveV leaf = some vf := by
  simp [leafSaveV, h1, h2]

private theorem leafSaveV_miss {targetLeaf : Option Nat} {saveV : Option (Nat → Nat)} {leaf : Nat}
    (h : targetLeaf ≠ some leaf) :
    leafSaveV targetLeaf saveV leaf = none := by
  cases targetLeaf with
  | none => rfl
  | some tl => simp [leafSaveV]; intro heq; exact absurd (congrArg some heq) h

private theorem nodeHi_seedNode (lo : BitVec 128) : nodeHi (seedNode lo) = false :=
  nodeHi_mkNode lo false

private theorem nodeHiBit_seedNode (lo : BitVec 128) : nodeHiBit (seedNode lo) = 0 := by
  simp [nodeHiBit, nodeHi_seedNode]

/-- Register `s4` encoding of `targetLeaf : Option Nat`: `-1` (`0xffffffffffffffff`) for `none`. -/
def targetLeafWord (tl : Option Nat) : Word :=
  match tl with
  | none => 0xffffffffffffffff#64
  | some x => BitVec.ofNat 64 x

private theorem bv_ofNat_eq_targetLeafWord {leaf : Nat} {tl : Option Nat}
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
def HighMemEqOutside (ranges : List (Nat × Nat)) (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat % 8 = 0 → 0x1000 ≤ a.toNat → a.toNat + 8 ≤ MEMORY_BYTES →
    (∀ rng ∈ ranges, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → t.getMem a = s.getMem a

private theorem HighMemEqOutside.of_memEqOutside {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : MemEqOutside ranges s t) : HighMemEqOutside ranges s t :=
  fun a _ _ _ hout => h a hout

private theorem TabsAt.of_highMem {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : HighMemEqOutside ranges s t) (hR : ∀ r ∈ ranges, r.2 ≤ 0x2a40 ∨ 0x2bb8 ≤ r.1) (ht : TabsAt s) : TabsAt t :=
  TabsAt.of_getMem (fun a hal h1 h2 => h a hal (by omega) (by unfold MEMORY_BYTES; omega)
    (fun r hr => by rcases hR r hr with h3 | h3 <;> omega)) ht

private theorem HighMemEqOutside.of_eq {ranges : List (Nat × Nat)} {s t : MachineState}
    (h : ∀ a, t.getMem a = s.getMem a) : HighMemEqOutside ranges s t :=
  fun a _ _ _ _ => h a

private theorem HighMemEqOutside.mono {r1 r2 : List (Nat × Nat)} {s t : MachineState}
    (h : HighMemEqOutside r1 s t)
    (hsub : ∀ rng₁ ∈ r1, ∃ rng₂ ∈ r2, rng₂.1 ≤ rng₁.1 ∧ rng₁.2 ≤ rng₂.2) :
    HighMemEqOutside r2 s t := fun a hal hge hle hout =>
  h a hal hge hle fun rng₁ hrng₁ => by
    obtain ⟨rng₂, hrng₂, h1, h2⟩ := hsub rng₁ hrng₁
    have := hout rng₂ hrng₂; omega

private theorem HighMemEqOutside.trans {ranges : List (Nat × Nat)} {s t u : MachineState}
    (h1 : HighMemEqOutside ranges s t) (h2 : HighMemEqOutside ranges t u) :
    HighMemEqOutside ranges s u := fun a hal hge hle hout =>
  (h2 a hal hge hle hout).trans (h1 a hal hge hle hout)

private theorem HighMemEqOutside.of_writeSigNode {ranges : List (Nat × Nat)} {idx : Nat}
    {s t : MachineState} (hidx : idx < TOTAL_NODES)
    (hbyte : ∀ a : Word,
      (a.toNat < LAYOUT_SIG + OFF_NODES + 16 * idx ∨ LAYOUT_SIG + OFF_NODES + 16 * idx + 16 ≤ a.toNat) →
      a ≠ BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos idx / 8) → t.getByte a = s.getByte a) :
    HighMemEqOutside ranges s t := by
  have hp := hiPos_le idx hidx
  exact fun a hal hge hle _ => getMem_eq_of_getByte_eq a hal hle fun b hb =>
    hbyte _ (Or.inr (by rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hle; omega)];
                        unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega))
      (fun heq => by
        have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at hle; omega),
          bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_HI HI_BITS TOTAL_NODES at *; omega)] at this
        unfold LAYOUT_SIG OFF_HI HI_BITS TOTAL_NODES at *; omega)

/-- Saved prologue frame `[sp - 48, sp - 8)` (`ra, s6, s7, s8, s9`) is preserved. -/
def StackSavedPreserved (sp : Word) (s t : MachineState) : Prop :=
  ∀ off ∈ ([0#64, 8#64, 16#64, 24#64, 32#64] : List Word),
    t.getMem (sp - 48#64 + off) = s.getMem (sp - 48#64 + off)

private theorem StackSavedPreserved.refl (sp : Word) (s : MachineState) :
    StackSavedPreserved sp s s := fun _ _ => rfl

private theorem StackSavedPreserved.trans {sp : Word} {s t u : MachineState}
    (h1 : StackSavedPreserved sp s t) (h2 : StackSavedPreserved sp t u) :
    StackSavedPreserved sp s u := fun off hoff => (h2 off hoff).trans (h1 off hoff)

private theorem StackSavedPreserved.of_highMem {sp : Word} {ranges : List (Nat × Nat)}
    {s t : MachineState} (h : HighMemEqOutside ranges s t)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x2e00 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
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
  exact h _ (by omega) (by omega) (by omega) fun rng hrng => by
    rcases hdisj rng hrng with hlt | hge <;> omega

private theorem bv_add_align4 (base : Word) (hBaseAl : base.toNat % 4 = 0) (k : Nat) :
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

private theorem hbtPrfStep_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (skSeed : BitVec 128) (layer tree leaf pair : Nat)
    (hl : layer < 4) (hlf : leaf < 4096) (hp : pair < 16)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 11))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64) :
    SimRun image s (hQuery (wirePrfHt layer tree leaf pair skSeed)) 38
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 53) ∧
        t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
        t.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
        t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
        cost = ⟨38, 167, 1, 1⟩) := by
  have hsubPar := lay.seg0_sub 11 2 (by decide)
  have hsubPre := lay.seg0_sub 13 24 (by decide)
  have hsubPost := lay.seg0_sub 38 11 (by decide)
  have hstPar := symRun_reloc hbtSymChainPar hbtIndepChainPar hsubPar s hpc trivial
  set s1 := hbtSymChainPar.res.st.toState s (hbtSymChainPar.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
  have heven : (BitVec.ofNat 64 (2 * pair) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)]
    change (2 * pair &&& 1) = 0; rw [Nat.and_one_is_mod]; omega
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 13) := by
    simp only [s1, SymState.toState_pc, hbtSymChainPar.res, E.eval, CmpOp.eval, BinOp.eval,
      hs8, heven, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base 11 2
  have hregsPar : RegsPreserved [.x5] s s1 := SymState.regsPreserved hbtPresChainPar s _
  have hmemPar : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilChainPar s _
  have hoblPre : hbtSymPrfPre.res.obligs s1 := by
    simp [Result.obligs, hbtSymPrfPre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstPre := symRun_reloc hbtSymPrfPre hbtIndepPrfPre hsubPre s1 hpc1 hoblPre
  set s2 := hbtSymPrfPre.res.st.toState s1 (hbtSymPrfPre.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 37) := by
    simp only [s2, SymState.toState_pc, hbtSymPrfPre.res, E.eval]
    exact bv_reloc_idx base 13 24
  have hregsPre : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28] s1 s2 :=
    SymState.regsPreserved hbtPresPrfPre s1 _
  have hmemPre : MemEqOutside [(0x1000, 0x1040)] s1 s2 := by
    apply SymState.memEqOutside s1 _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [hbtSymPrfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hfEc : fetch image s2 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at lay.hSeg0 37 _ hbtSeg0_37 s2 hpc2, decode_ecall]
  have hs2_5 : s2.getReg .x5 = 0#64 := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval]
  have hs2_10 : s2.getReg .x10 = ADDR_HBUF := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs2_11 : s2.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval]
  have hs2_12 : s2.getReg .x12 = ADDR_HOUT := by simp [s2, hbtSymPrfPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hval : hashArgumentsValid s2 = true :=
    hashArgumentsValid_of s2 ADDR_HBUF ADDR_HOUT 1 hs2_10 hs2_11 hs2_12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 layer := by rw [hregsPar .x9 (by decide), hs1]
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 tree := by rw [hregsPar .x18 (by decide), hs2]
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hregsPar .x22 (by decide), hs6]
  have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 (2 * pair) := by rw [hregsPar .x24 (by decide), hs8]
  have hq : hashInput s2 = wirePrfHt layer tree leaf pair skSeed := by
    rw [hashInput_eq_mkQuery s2 ADDR_HBUF 1 le_rfl hs2_10 hs2_11 (by decide) (by decide)]
    unfold wirePrfHt wirePrf
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs1_9, hs1_22, hs1_24]
      rw [show (ADDR_HBUF + BitVec.ofNat 64 (8 * 0)) = 0x1000#64 by decide]
      simp only [show (0x1000#64 : Word) ≠ 0x1038#64 by decide, show (0x1000#64 : Word) ≠ 0x1030#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1028#64 by decide, show (0x1000#64 : Word) ≠ 0x1020#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1018#64 by decide, show (0x1000#64 : Word) ≠ 0x1010#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1008#64 by decide, ↓reduceIte]
      have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
      have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
      have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
      have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
      rw [hsh1, hsh12, hsh16, hsh28, bv_ofNat_shr (by omega), show 2 * pair / 2 ^ 1 = pair by omega]
      exact packHdr0_prfHt layer leaf pair hl hlf (by omega)
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hs1_18]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hmemPar, hsk0]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, hmemPar, hsk1]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
    · simp [s2, SymState.toState_getMem, hbtSymPrfPre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF]
  have hPreHash := SimRun.steps_then (Steps.of_eq (hstPar.trans hstPre) rfl rfl : Steps image s 26 26 s2)
    (SimRun.of_hash hfEc hs2_5 hval hq)
  rw [← bind_pure (hQuery (wirePrfHt layer tree leaf pair skSeed))]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 11)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = base + BitVec.ofNat 64 (4 * 53) ∧
      t.getReg .x14 = nodeLo0 (seedNode (ans.extractLsb' 0 128)) ∧
      t.getReg .x15 = nodeLo1 (seedNode (ans.extractLsb' 0 128)) ∧
      t.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) ∧
      t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
      c₂ = ⟨11, 11, 0, 0⟩)
    hPreHash (fun sHash ans _ ⟨_, ⟨hsH_eq, _⟩, _, _⟩ _ => by
      subst hsH_eq
      have hpcH : (writeHash s2 ans).pc = base + BitVec.ofNat 64 (4 * 38) := by
        rw [writeHash_pc, hpc2, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 37) + 4#64 = BitVec.ofNat 64 (4 * 38) by decide]
      have hoblPost : hbtSymPrfPost.res.obligs (writeHash s2 ans) := by
        simp [Result.obligs, hbtSymPrfPost.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
      have hstPost : Steps image (writeHash s2 ans) 11 11 _ :=
        Steps.of_eq (symRun_reloc hbtSymPrfPost hbtIndepPrfPost hsubPost (writeHash s2 ans) hpcH hoblPost) rfl rfl
      have hw := writeHash_getMem_words s2 ans
      rw [hs2_12] at hw
      refine (SimRun.of_steps_val ans hstPost).conseq le_rfl ?_
      rintro t a' c₂ ⟨rfl, ha', rfl⟩ _
      set pcPost := hbtSymPrfPost.res.pc.eval (writeHash s2 ans) + (base + BitVec.ofNat 64 (4 * 38) - 0x1000#64)
      have hregsPost : RegsPreserved [.x6, .x7, .x14, .x15, .x28] (writeHash s2 ans) (hbtSymPrfPost.res.st.toState (writeHash s2 ans) pcPost) :=
        SymState.regsPreserved hbtPresPrfPost (writeHash s2 ans) pcPost
      have hmemPost : MemEqOutside [(0x2a00, 0x2a10)] (writeHash s2 ans) (hbtSymPrfPost.res.st.toState (writeHash s2 ans) pcPost) := by
        apply SymState.memEqOutside (writeHash s2 ans) pcPost
        intro kv hkv a ha
        have h1 := ha (0x2a00, 0x2a10) (by simp)
        simp only [hbtSymPrfPost.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;>
          (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
      refine ⟨ha', ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simp only [SymState.toState_pc, hbtSymPrfPost.res, E.eval]; exact bv_reloc_idx base 38 15
      · simp only [SymState.toState_getReg, hbtSymPrfPost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hw.1, nodeLo0_seedNode_lo]
      · simp only [SymState.toState_getReg, hbtSymPrfPost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, hw.2.1, nodeLo1_seedNode_lo]
      · simp only [SymState.toState_getMem, hbtSymPrfPost.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_ODD_SEED]
        have hne : (0x2a00#64 : Word) ≠ 0x2a08#64 := by decide
        simp only [hne, ↓reduceIte]
        rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by decide, hw.2.2.1, nodeLo0_seedNode_hi]
      · simp only [SymState.toState_getMem, hbtSymPrfPost.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_ODD_SEED,
          show (0x2a00#64 + 8#64 : Word) = 0x2a08#64 by decide, ↓reduceIte]
        rw [show (0x1218#64 : Word) = ADDR_HOUT + 24#64 by decide, hw.2.2.2, nodeLo1_seedNode_hi]
      · exact (((hregsPar.mono (by decide)).trans (hregsPre.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (writeHash_regsPreserved _ s2 ans) (fun _ h => h) (fun _ h => h)).trans (hregsPost.mono (by decide)) (fun _ h => h) (fun _ h => h)
      · intro a ha
        have ha1 := ha (0x1000, 0x1040) (by simp)
        have ha2 := ha (0x1200, 0x1220) (by simp)
        have ha3 := ha (0x2a00, 0x2a10) (by simp)
        rw [hmemPost a (fun r hr => by simp at hr; rwa [hr]),
          writeHash_getMem_ne s2 ans a
            (by rw [hs2_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
            (by rw [hs2_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
            (by rw [hs2_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
            (by rw [hs2_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2),
          hmemPre a (fun r hr => by simp at hr; rwa [hr]), hmemPar a])).conseq (m₂ := 38) (by omega) ?_
  rintro t ans cost ⟨_, _, c₁, c₂, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨rfl, hpc', h14, h15, ho0, ho1, hr, hm, rfl⟩, _, rfl⟩ _
  exact ⟨hpc', h14, h15, ho0, ho1, hr, hm,
    by simp [ExecCost.add, blocks_wirePrfHt, ORACLE_QUERY_RISCV_CYCLES]⟩

private theorem hbtOddSeedStep_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (pair : Nat) (hp : pair < 16)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 11))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 (2 * pair + 1)) :
    ∃ t : MachineState,
      Steps image s 6 6 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 53) ∧
      t.getReg .x14 = s.getMem ADDR_ODD_SEED ∧
      t.getReg .x15 = s.getMem (ADDR_ODD_SEED + 8#64) ∧
      RegsPreserved [.x5, .x6, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubPar := lay.seg0_sub 11 2 (by decide)
  have hsubOdd := lay.seg0_sub 49 4 (by decide)
  have hstPar := symRun_reloc hbtSymChainPar hbtIndepChainPar hsubPar s hpc trivial
  set s1 := hbtSymChainPar.res.st.toState s (hbtSymChainPar.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
  have hodd : (BitVec.ofNat 64 (2 * pair + 1) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)]
    change (2 * pair + 1 &&& 1) = 1; rw [Nat.and_one_is_mod]; omega
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 49) := by
    simp only [s1, SymState.toState_pc, hbtSymChainPar.res, E.eval, CmpOp.eval, BinOp.eval,
      hs8, hodd, show (1#64 != 0#64) = true by decide, ↓reduceIte]
    exact bv_reloc_idx base 11 38
  have hregsPar : RegsPreserved [.x5] s s1 := SymState.regsPreserved hbtPresChainPar s _
  have hmemPar : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilChainPar s _
  have hoblOdd : hbtSymOddSeed.res.obligs s1 := by
    simp [Result.obligs, hbtSymOddSeed.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstOdd := symRun_reloc hbtSymOddSeed hbtIndepOddSeed hsubOdd s1 hpc1 hoblOdd
  refine ⟨_, Steps.of_eq (hstPar.trans hstOdd) rfl rfl, ?_, ?_, ?_,
    hregsPar.trans (SymState.regsPreserved hbtPresOddSeed s1 _) (by decide) (by decide),
    fun a => (SymState.memEq_of_nil hbtMemNilOddSeed s1 _ a).trans (hmemPar a)⟩
  · simp only [SymState.toState_pc, hbtSymOddSeed.res, E.eval]; exact bv_reloc_idx base 49 4
  · simp only [SymState.toState_getReg, hbtSymOddSeed.res, RegFile.get, E.eval, BinOp.eval]
    rw [hmemPar, show (0x2a00#64 : Word) = ADDR_ODD_SEED from rfl]
  · simp only [SymState.toState_getReg, hbtSymOddSeed.res, RegFile.get, E.eval, BinOp.eval]
    rw [hmemPar, show (0x2a08#64 : Word) = ADDR_ODD_SEED + 8#64 by decide]

/-- Execute one WOTS chain body (`rel 53..82` → `rel 83`) lockstep-simulating `chainWithSave`. -/
private theorem hbtChainBody_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (layer tree leaf ci maxStep sigBase : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (sd : Node) (sp : Word)
    (hl : layer < 4) (hlf : leaf < 4096) (hci : ci < 23) (hms : maxStep ≤ 79)
    (htl_lt : ∀ x, targetLeaf = some x → x < 4096)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x2e00 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hsd_hi : nodeHi sd = false)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 53))
    (hsp : s.getReg .x2 = sp - 48#64)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs4 : s.getReg .x20 = targetLeafWord targetLeaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci)
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 maxStep)
    (ha4 : s.getReg .x14 = nodeLo0 sd)
    (ha5 : s.getReg .x15 = nodeLo1 sd)
    (hsave : targetLeaf = some leaf →
      sigBase + ci < TOTAL_NODES ∧
      (sigNarrow (sigBase + ci) = false ∧ TabsAt s ∧
        (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos (sigBase + ci) / 8))).getLsbD (hiPos (sigBase + ci) % 8) = false) ∧
      ∃ vf, saveV = some vf ∧ vf ci ≤ maxStep ∧ (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) :
    SimRun image s
      (chainWithSave layer tree leaf ci maxStep (leafSaveV targetLeaf saveV leaf) sd) 1500
      (fun t res cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 83) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]) s t ∧
        HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 8, sp.toNat)] s t ∧
        (targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a) ∧
        SigPreservedOutside sigBase (sigBase + ci + 1) s t ∧
        (∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx ≠ sigBase + ci) → SigSlotEq s t idx) ∧
        (targetLeaf = some leaf → ∃ mid, res.2 = some mid ∧ SigNodeAt t (sigBase + ci) mid) ∧
        (targetLeaf ≠ some leaf → res.2 = none) ∧
        cost.steps ≤ 1500 ∧ cost.cycles ≤ 11700) := by
  have hsubSO := lay.seg0_sub 53 8 (by decide)
  have hstSO := symRun_reloc hbtSymSeedOk hbtIndepSeedOk hsubSO s hpc trivial
  set s1 := hbtSymSeedOk.res.st.toState s (hbtSymSeedOk.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 53) - 0x1000#64))
  have hregsSO : RegsPreserved [.x7, .x10, .x11, .x16] s s1 := SymState.regsPreserved hbtPresSeedOk s _
  have hmemSO : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilSeedOk s _
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sd) := by
    simp only [s1, SymState.toState_getReg, hbtSymSeedOk.res, RegFile.get, E.eval]
    rw [nodeHiBit, hsd_hi]; rfl
  have hs1_10 : s1.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_F_HT layer leaf ci 0 0 := by
    simp only [s1, SymState.toState_getReg, hbtSymSeedOk.res, RegFile.get, E.eval, BinOp.eval, hs1, hs6, hs8]
    exact packHdr0_F_ht layer leaf ci hl hlf (by omega)
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 tree := by
    simp [s1, hbtSymSeedOk.res, RegFile.get, E.eval, hs2]
  have hs1_14 : s1.getReg .x14 = nodeLo0 sd := by rw [hregsSO .x14 (by decide), ha4]
  have hs1_15 : s1.getReg .x15 = nodeLo1 sd := by rw [hregsSO .x15 (by decide), ha5]
  by_cases hhit : targetLeaf = some leaf
  · -- SAVE PATH: `targetLeaf = some leaf`
    obtain ⟨hidx, ⟨hcw, htabS, hhi0⟩, vf, hvf_eq, hvle, hdig⟩ := hsave hhit
    have hp := hiPos_le (sigBase + ci) hidx
    rw [leafSaveV_hit hhit hvf_eq]; unfold chainWithSave; dsimp only
    set v := vf ci
    set pre := maxStep - v
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 61) := by
      simp only [s1, SymState.toState_pc, hbtSymSeedOk.res, E.eval, CmpOp.eval, hs6, hs4, hhit,
        targetLeafWord, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_idx base 53 8
    have hsp40_eq : (sp - 48#64) + 40#64 = sp - 8#64 := by bv_omega
    have hsp8_nat : (sp - 8#64).toNat = sp.toNat - 8 := by
      rw [BitVec.toNat_sub, show (8#64 : Word).toNat = 8 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
    have hsubSP0 := lay.seg0_sub 61 4 (by decide)
    have hoblSP0 : hbtSymSavePre0.res.obligs s1 := by
      simp only [Result.obligs, hbtSymSavePre0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hregsSO .x2 (by decide), hsp, hsp40_eq]
      exact accessValid_of_nat _ 8 (by rw [hsp8_nat]; omega) (by rw [hsp8_nat]; omega)
    have hstSP0 := symRun_reloc hbtSymSavePre0 hbtIndepSavePre0 hsubSP0 s1 hpc1 hoblSP0
    set s2 := hbtSymSavePre0.res.st.toState s1 (hbtSymSavePre0.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 61) - 0x1000#64))
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 65) := by
      simp only [s2, SymState.toState_pc, hbtSymSavePre0.res, E.eval]; exact bv_reloc_idx base 61 4
    have hregsSP0 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved hbtPresSavePre0 s1 _
    have hmemSP0 : MemEqOutside [(sp.toNat - 8, sp.toNat)] s1 s2 := by
      apply SymState.memEqOutside s1 _
      intro kv hkv a ha
      have h1 := ha (sp.toNat - 8, sp.toNat) (by simp)
      simp only [hbtSymSavePre0.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl
      simp only [Addr.eval, E.eval, BinOp.eval, hregsSO .x2 (by decide), hsp, hsp40_eq]
      intro heq; rw [heq, hsp8_nat] at h1; omega
    have hs2_sp40 : s2.getMem (sp - 8#64) = packHdr0 TAG_CIRCUIT KIND_F_HT layer leaf ci 0 0 := by
      simp only [s2, SymState.toState_getMem, hbtSymSavePre0.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hregsSO .x2 (by decide), hsp, hsp40_eq, ↓reduceIte, hs1_10]
    have hs2_t0 : s2.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
      simp only [s2, SymState.toState_getReg, hbtSymSavePre0.res, RegFile.get, E.eval, BinOp.eval,
        hregsSO .x24 (by decide), hs8, ADDR_DIGITS]
      exact BitVec.add_comm _ _
    have hflbu1 : fetch image s2 = some (.base (.LBU .x6 .x5 0#12)) := by
      rw [CodeAt.fetch_at lay.hSeg0 65 _ hbtSeg0_65 s2 hpc2, decode_lbu_x6_x5_0]
    have hdig_addr : s2.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
      rw [hs2_t0]; simp [signExtend12]
    have hv_lbu1 : accessValid (s2.getReg .x5 + signExtend12 0#12) 1 = true := by
      rw [hdig_addr]
      exact accessValid_of_nat _ 1 (by
        simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES]; omega) (by omega)
    have hstLbu1 := Steps.of_lbu hflbu1 hv_lbu1
    set s3 := (s2.setReg .x6 ((s2.getByte (s2.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s2.pc + 4#64)
    have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 66) := by
      change s2.pc + 4#64 = _; rw [hpc2, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 65) + 4#64 = BitVec.ofNat 64 (4 * 66) by decide]
    have hdig_s2 : s2.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
      rw [hmemSP0.getByte (fun r hr => by simp at hr; rw [hr]; omega) _
        (fun r hr => by
          simp at hr; rw [hr]; left
          simp only [ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      unfold MachineState.getByte; rw [hmemSO]
    have hs3_t1 : s3.getReg .x6 = BitVec.ofNat 64 v := by
      dsimp only [s3]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hdig_addr, hdig_s2]
      apply BitVec.eq_of_toNat_eq
      rw [bv_zeroExtend8_toNat, hdig, bv_ofNat_toNat_small (by omega)]
    have hsubSP1 := lay.seg0_sub 66 2 (by decide)
    have hstSP1 := symRun_reloc hbtSymSavePre1 hbtIndepSavePre1 hsubSP1 s3 hpc3 trivial
    set s4 := hbtSymSavePre1.res.st.toState s3 (hbtSymSavePre1.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 66) - 0x1000#64))
    have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 68) := by
      simp only [s4, SymState.toState_pc, hbtSymSavePre1.res, E.eval]; exact bv_reloc_idx base 66 2
    have hregs3 : RegsPreserved [.x6] s2 s3 :=
      (setReg_regsPreserved (by decide) s2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hregsSP1 : RegsPreserved [.x12, .x13] s3 s4 := SymState.regsPreserved hbtPresSavePre1 s3 _
    have hregs_0_4 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x16] s s4 :=
      (((hregsSO.mono (by decide)).trans (hregsSP0.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregs3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregsSP1.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hmem_0_4 : MemEqOutside [(sp.toNat - 8, sp.toNat)] s s4 := fun a ha => by
      rw [SymState.memEq_of_nil hbtMemNilSavePre1 s3 _ a]
      change ((s2.setReg _ _).setPC _).getMem a = _
      rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSP0 a ha, hmemSO a]
    have hstCall1 := lay.hCallRC1 s4 hpc4
    set s5 := (s4.setReg .x1 (base + BitVec.ofNat 64 (4 * 69))).setPC rcBase
    have hregs_4_5 : RegsPreserved [.x1] s4 s5 :=
      (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hst_0_5 : Steps image s 16 16 s5 :=
      Steps.of_eq ((((hstSO.trans hstSP0).trans hstLbu1).trans hstSP1).trans hstCall1) rfl rfl
    have hrc1_raw := runChain_spec lay.hRunChain KIND_F_HT layer tree leaf ci 0 pre sd
      (by decide) (by omega) hlf (by omega) (by omega) s5 rfl
      (by rw [hregs_4_5 .x10 (by decide), hregsSP1 .x10 (by decide), hregs3 .x10 (by decide),
              hregsSP0 .x10 (by decide), hs1_10])
      (by rw [hregs_4_5 .x11 (by decide), hregsSP1 .x11 (by decide), hregs3 .x11 (by decide),
              hregsSP0 .x11 (by decide), hs1_11])
      (by rw [hregs_4_5 .x12 (by decide)]; simp [s4, hbtSymSavePre1.res, RegFile.get, E.eval])
      (by rw [hregs_4_5 .x13 (by decide)]
          simp only [s4, SymState.toState_getReg, hbtSymSavePre1.res, RegFile.get, E.eval, BinOp.eval, hs3_t1]
          rw [hregs3 .x27 (by decide), hregsSP0 .x27 (by decide), hregsSO .x27 (by decide), hs11]
          exact bv_ofNat_sub hvle (by omega))
      (by rw [hregs_4_5 .x14 (by decide), hregs_0_4 .x14 (by decide), ha4])
      (by rw [hregs_4_5 .x15 (by decide), hregs_0_4 .x15 (by decide), ha5])
      (by rw [hregs_4_5 .x16 (by decide), hregsSP1 .x16 (by decide), hregs3 .x16 (by decide),
              hregsSP0 .x16 (by decide), hs1_16])
    rw [chainWireM_eq_chainM] at hrc1_raw
    have hrc1 := SimRun.steps_then hst_0_5 hrc1_raw
    refine (SimRun.bind (m₂ := 30 + 14 + 18 * v)
      (P₂ := fun _ _ c1 t (res : Node × Option Node) c2 =>
        t.pc = base + BitVec.ofNat 64 (4 * 83) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31]) s t ∧
        HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 8, sp.toNat)] s t ∧
        (targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a) ∧
        SigPreservedOutside sigBase (sigBase + ci + 1) s t ∧
        (∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx ≠ sigBase + ci) → SigSlotEq s t idx) ∧
        (targetLeaf = some leaf → ∃ mid, res.2 = some mid ∧ SigNodeAt t (sigBase + ci) mid) ∧
        (targetLeaf ≠ some leaf → res.2 = none) ∧
        c1.steps + c2.steps ≤ 1500 ∧ c1.cycles + c2.cycles ≤ 11700)
      hrc1 (fun u1 mid c1 ⟨c1', ⟨hu1_pc, hu1_14, hu1_15, hu1_16, hregsRC1, hmemRC1, hc1'⟩, _, hc1_eq⟩ _ => by
      have hu1_pc' : u1.pc = base + BitVec.ofNat 64 (4 * 69) := by
        rw [hu1_pc]; change ((s4.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        exact bv_add_align4 base lay.hBaseAl 69
      have hregs_0_u1 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] s u1 :=
        ((hregs_0_4.mono (by decide)).trans (hregs_4_5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsRC1.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hmem_0_u1 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 8, sp.toNat)] s u1 := fun a ha => by
        rw [hmemRC1 a (fun r hr => by simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> exact ha _ (by simp))]
        change s4.getMem a = _; exact hmem_0_4 a (fun r hr => by simp at hr; rw [hr]; exact ha _ (by simp))
      have hstWsnPre : Steps image u1 1 1 _ :=
        Steps.of_eq (symRun_reloc hbtSymSaveWsnPre hbtIndepSaveWsnPre lay.hSeg1 u1 hu1_pc' trivial) rfl rfl
      set u2 := hbtSymSaveWsnPre.res.st.toState u1 (hbtSymSaveWsnPre.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 69) - 0x1000#64))
      have hpc_u2 : u2.pc = base + BitVec.ofNat 64 (4 * 70) := by
        simp only [u2, SymState.toState_pc, hbtSymSaveWsnPre.res, E.eval]; exact bv_reloc_idx base 69 1
      have hregsWsnPre : RegsPreserved [.x10] u1 u2 := SymState.regsPreserved hbtPresSaveWsnPre u1 _
      have hmemWsnPre : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil hbtMemNilSaveWsn u1 _
      have hstCallWsn := lay.hCallWSN1 u2 hpc_u2
      set u3 := (u2.setReg .x1 (base + BitVec.ofNat 64 (4 * 71))).setPC wsnBase
      have hregs_u2_u3 : RegsPreserved [.x1] u2 u3 :=
        (setReg_regsPreserved (by decide) u2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hcwN : sigNarrow (sigBase + ci) = true → nodeHi mid = false := fun h => by rw [hcw] at h; cases h
      have htab_u3 : TabsAt u3 := TabsAt.of_getMem (fun a _ h1 h2 => by
        dsimp only [u3]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemWsnPre, hmem_0_u1 a (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)]) htabS
      obtain ⟨u4, hstWsn, hu4_pc, hregsWsn, hu4_lo0, hu4_lo1, hu4_bit, hu4_byte⟩ :=
        writeSigNode_spec lay.hWriteSig (sigBase + ci) hidx mid u3 rfl
          (by rw [hregs_u2_u3 .x10 (by decide)]
              simp only [u2, SymState.toState_getReg, hbtSymSaveWsnPre.res, RegFile.get, E.eval, BinOp.eval,
                hregs_0_u1 .x21 (by decide), hs5, hregs_0_u1 .x24 (by decide), hs8]
              exact bv_ofNat_add sigBase ci)
          (by rw [hregs_u2_u3 .x14 (by decide), hregsWsnPre .x14 (by decide), hu1_14])
          (by rw [hregs_u2_u3 .x15 (by decide), hregsWsnPre .x15 (by decide), hu1_15])
          (by rw [hregs_u2_u3 .x16 (by decide), hregsWsnPre .x16 (by decide), hu1_16])
          htab_u3 hcwN
      have hu4_pc' : u4.pc = base + BitVec.ofNat 64 (4 * 71) := by
        rw [hu4_pc]; change ((u2.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
        exact bv_add_align4 base lay.hBaseAl 71
      have hhi0_u3 : (u3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos (sigBase + ci) / 8))).getLsbD (hiPos (sigBase + ci) % 8) = false := by
        have hb : u3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos (sigBase + ci) / 8)) =
            s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos (sigBase + ci) / 8)) := by
          unfold MachineState.getByte
          dsimp only [u3]
          rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemWsnPre, hmem_0_u1 _ (fun r hr => by
            left; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_HI HI_BITS TOTAL_NODES at *; omega)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> (unfold LAYOUT_SIG OFF_HI HI_BITS TOTAL_NODES at *; omega))]
        rw [hb, hhi0]
      have hu4_sigNode : SigNodeAt u4 (sigBase + ci) mid := by
        refine ⟨hu4_lo0, hu4_lo1, fun _ => ?_, hcwN⟩
        rw [hu4_bit (hiPos (sigBase + ci) % 8) (Nat.mod_lt _ (by decide)), if_pos rfl, hhi0_u3, Bool.false_or]
      have hregs_u1_u4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x28] u1 u4 :=
        ((hregsWsnPre.mono (by decide)).trans (hregs_u2_u3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsWsn.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hregs_0_u4 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x28, .x29, .x30, .x31] s u4 :=
        hregs_0_u1.trans hregs_u1_u4 (by decide) (by decide)
      have hhigh_u1_u4 : HighMemEqOutside [] u1 u4 :=
        (HighMemEqOutside.of_eq hmemWsnPre).trans ((HighMemEqOutside.of_eq (fun _ => rfl)).trans
          (HighMemEqOutside.of_writeSigNode hidx hu4_byte))
      have hhigh_0_u4 : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (sp.toNat - 8, sp.toNat)] s u4 :=
        (HighMemEqOutside.of_memEqOutside hmem_0_u1).trans (hhigh_u1_u4.mono (by simp))
      have hsubSM0 := lay.seg2_sub 0 3 (by decide)
      have hstSM0 : Steps image u4 3 3 _ :=
        Steps.of_eq (symRun_reloc hbtSymSaveMid0 hbtIndepSaveMid0 hsubSM0 u4 hu4_pc' trivial) rfl rfl
      set u5 := hbtSymSaveMid0.res.st.toState u4 (hbtSymSaveMid0.res.pc.eval u4 + (base + BitVec.ofNat 64 (4 * 71) - 0x1000#64))
      have hpc_u5 : u5.pc = base + BitVec.ofNat 64 (4 * 74) := by
        simp only [u5, SymState.toState_pc, hbtSymSaveMid0.res, E.eval]; exact bv_reloc_idx base 71 3
      have hregsSM0 : RegsPreserved [.x5] u4 u5 := SymState.regsPreserved hbtPresSaveMid0 u4 _
      have hmemSM0 : ∀ a, u5.getMem a = u4.getMem a := SymState.memEq_of_nil hbtMemNilSaveMid0 u4 _
      have hu5_t0 : u5.getReg .x5 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
        simp only [u5, SymState.toState_getReg, hbtSymSaveMid0.res, RegFile.get, E.eval, BinOp.eval,
          hregs_0_u4 .x24 (by decide), hs8, ADDR_DIGITS]
        exact BitVec.add_comm _ _
      have hflbu2 : fetch image u5 = some (.base (.LBU .x13 .x5 0#12)) := by
        rw [CodeAt.fetch_at lay.hSeg2 3 _ hbtSeg2_3 u5 (by rw [hpc_u5, BitVec.add_assoc, bv_ofNat_add]),
          decode_lbu_x13_x5_0]
      have hdig_addr2 : u5.getReg .x5 + signExtend12 0#12 = ADDR_DIGITS + BitVec.ofNat 64 ci := by
        rw [hu5_t0]; simp [signExtend12]
      have hv_lbu2 : accessValid (u5.getReg .x5 + signExtend12 0#12) 1 = true := by
        rw [hdig_addr2]; simpa [hdig_addr] using hv_lbu1
      have hstLbu2 := Steps.of_lbu hflbu2 hv_lbu2
      set u6 := (u5.setReg .x13 ((u5.getByte (u5.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (u5.pc + 4#64)
      have hpc_u6 : u6.pc = base + BitVec.ofNat 64 (4 * 75) := by
        change u5.pc + 4#64 = _; rw [hpc_u5, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 74) + 4#64 = BitVec.ofNat 64 (4 * 75) by decide]
      have hdig_u5 : u5.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := by
        unfold MachineState.getByte
        set a := ADDR_DIGITS + BitVec.ofNat 64 ci
        have ha : a.toNat = 0x1300 + ci := by simp only [a, ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hal : (alignToDword a).toNat = (0x1300 + ci) / 8 * 8 := by rw [alignToDword_toNat, ha]; omega
        rw [hmemSM0, hhigh_0_u4 (alignToDword a) (by omega) (by omega) (by unfold MEMORY_BYTES; omega) (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> omega)]
      have hu6_a3 : u6.getReg .x13 = BitVec.ofNat 64 v := by
        dsimp only [u6]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hdig_addr2, hdig_u5]
        apply BitVec.eq_of_toNat_eq
        rw [bv_zeroExtend8_toNat, hdig, bv_ofNat_toNat_small (by omega)]
      have hregs_u5_u6 : RegsPreserved [.x13] u5 u6 :=
        (setReg_regsPreserved (by decide) u5 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hsubSM1 := lay.seg2_sub 4 3 (by decide)
      have hu6_x2 : u6.getReg .x2 = sp - 48#64 := by
        rw [hregs_u5_u6 .x2 (by decide), hregsSM0 .x2 (by decide), hregs_0_u4 .x2 (by decide), hsp]
      have hoblSM1 : hbtSymSaveMid1.res.obligs u6 := by
        simp only [Result.obligs, hbtSymSaveMid1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu6_x2, hsp40_eq]
        exact accessValid_of_nat _ 8 (by rw [hsp8_nat]; omega) (by rw [hsp8_nat]; omega)
      have hstSM1 : Steps image u6 3 3 _ :=
        Steps.of_eq (symRun_reloc hbtSymSaveMid1 hbtIndepSaveMid1 hsubSM1 u6 hpc_u6 hoblSM1) rfl rfl
      set u7 := hbtSymSaveMid1.res.st.toState u6 (hbtSymSaveMid1.res.pc.eval u6 + (base + BitVec.ofNat 64 (4 * 75) - 0x1000#64))
      have hpc_u7 : u7.pc = base + BitVec.ofNat 64 (4 * 78) := by
        simp only [u7, SymState.toState_pc, hbtSymSaveMid1.res, E.eval]; exact bv_reloc_idx base 75 3
      have hregsSM1 : RegsPreserved [.x10, .x11, .x12] u6 u7 := SymState.regsPreserved hbtPresSaveMid1 u6 _
      have hmemSM1 : ∀ a, u7.getMem a = u6.getMem a := SymState.memEq_of_nil hbtMemNilSaveMid1 u6 _
      have hu6_sp40 : u6.getMem (sp - 8#64) = packHdr0 TAG_CIRCUIT KIND_F_HT layer leaf ci 0 0 := by
        dsimp only [u6]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSM0]
        rw [hhigh_u1_u4 (sp - 8#64) (by rw [hsp8_nat]; omega) (by rw [hsp8_nat]; omega)
          (by rw [hsp8_nat]; omega) (by simp)]
        rw [hmemRC1 (sp - 8#64) (fun r hr => by
          right; rw [hsp8_nat]; simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> omega)]
        change s4.getMem (sp - 8#64) = _
        rw [SymState.memEq_of_nil hbtMemNilSavePre1 s3 _]
        dsimp only [s3]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs2_sp40]
      have hstCall2 := lay.hCallRC2 u7 hpc_u7
      set u8 := (u7.setReg .x1 (base + BitVec.ofNat 64 (4 * 79))).setPC rcBase
      have hregs_u7_u8 : RegsPreserved [.x1] u7 u8 :=
        (setReg_regsPreserved (by decide) u7 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hregs_u4_u8 : RegsPreserved [.x1, .x5, .x10, .x11, .x12, .x13] u4 u8 :=
        (((hregsSM0.mono (by decide)).trans (hregs_u5_u6.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsSM1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregs_u7_u8.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hmem_u4_u8 : ∀ a, u8.getMem a = u4.getMem a := fun a => by
        dsimp only [u8]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSM1 a]
        dsimp only [u6]
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemSM0 a]
      have hst_u1_u8 : Steps image u1 ((if nodeHi mid then 14 else 6) + 10)
          ((if nodeHi mid then 14 else 6) + 10) u8 :=
        Steps.of_eq ((((((hstWsnPre.trans hstCallWsn).trans hstWsn).trans hstSM0).trans hstLbu2).trans hstSM1).trans hstCall2)
          (by omega) (by omega)
      have hrc2_raw := runChain_spec lay.hRunChain KIND_F_HT layer tree leaf ci pre v mid
        (by decide) (by omega) hlf (by omega) (by omega) u8 rfl
        (by rw [hregs_u7_u8 .x10 (by decide)]
            simp only [u7, SymState.toState_getReg, hbtSymSaveMid1.res, RegFile.get, E.eval, BinOp.eval,
              hu6_x2, hsp40_eq, hu6_sp40])
        (by rw [hregs_u7_u8 .x11 (by decide)]
            simp only [u7, SymState.toState_getReg, hbtSymSaveMid1.res, RegFile.get, E.eval,
              hregs_u5_u6 .x18 (by decide), hregsSM0 .x18 (by decide), hregs_0_u4 .x18 (by decide), hs2])
        (by rw [hregs_u7_u8 .x12 (by decide)]
            simp only [u7, SymState.toState_getReg, hbtSymSaveMid1.res, RegFile.get, E.eval, BinOp.eval,
              hu6_a3, hregs_u5_u6 .x27 (by decide), hregsSM0 .x27 (by decide), hregs_0_u4 .x27 (by decide), hs11]
            exact bv_ofNat_sub hvle (by omega))
        (by rw [hregs_u7_u8 .x13 (by decide), hregsSM1 .x13 (by decide), hu6_a3])
        (by rw [hregs_u4_u8 .x14 (by decide), hregs_u1_u4 .x14 (by decide), hu1_14])
        (by rw [hregs_u4_u8 .x15 (by decide), hregs_u1_u4 .x15 (by decide), hu1_15])
        (by rw [hregs_u4_u8 .x16 (by decide), hregs_u1_u4 .x16 (by decide), hu1_16])
      rw [chainWireM_eq_chainM] at hrc2_raw
      have hrc2 := SimRun.steps_then hst_u1_u8 hrc2_raw
      have hsubJump := lay.seg3_sub 0 1 (by decide)
      have hrc2_j := SimRun.then_steps hrc2 (f := fun u9 =>
        hbtSymSaveJump.res.st.toState u9 (hbtSymSaveJump.res.pc.eval u9 + (base + BitVec.ofNat 64 (4 * 79) - 0x1000#64)))
        (k := 1) (cyc := 1)
        (fun u9 _ _ ⟨_, ⟨hu9_pc, _⟩, _, _⟩ _ => by
          have hu9_pc' : u9.pc = base + BitVec.ofNat 64 (4 * 79) := by
            rw [hu9_pc]; change ((u7.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
            rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
            exact bv_add_align4 base lay.hBaseAl 79
          exact Steps.of_eq (symRun_reloc hbtSymSaveJump hbtIndepSaveJump hsubJump u9 hu9_pc' trivial) rfl rfl)
      have hsig_s_u4 : SigPreservedOutside sigBase (sigBase + ci + 1) s u4 := by
        have hlow1 : ∀ a : Word, a.toNat < 0x1000 → u3.getMem a = s.getMem a := fun a ha => by
          change u2.getMem a = _; rw [hmemWsnPre a, hmem_0_u1 a (fun r hr => by
            left; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl <;> omega)]
        exact (SigPreservedOutside.of_low_eq hlow1).trans
          (HbtMemFrame.of_writeSigNode (sp := sp) (tl := leaf) (lo := sigBase) (hi := sigBase + ci + 1)
            hidx (by omega) (by omega) hcwN hu4_bit hu4_byte).2.2
      have hslot_s_u4 : ∀ idx' < TOTAL_NODES, idx' ≠ sigBase + ci → SigSlotEq s u4 idx' := by
        intro idx' hidx' hne'
        have hlow1 : SigSlotEq s u3 idx' :=
          ⟨by change u2.getMem _ = _; rw [hmemWsnPre, hmem_0_u1 _ (fun r hr => by
                left; rw [bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega)]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl <;> (unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega))],
           by change u2.getMem _ = _; rw [hmemWsnPre, hmem_0_u1 _ (fun r hr => by
                left; rw [bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega)]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl <;> (unfold LAYOUT_SIG OFF_NODES TOTAL_NODES at *; omega))],
           fun _ => by
              have hp := hiPos_le idx' hidx'
              unfold MachineState.getByte; dsimp only [u3]
              rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hmemWsnPre, hmem_0_u1 _ (fun r hr => by
                left; rw [alignToDword_toNat, bv_ofNat_toNat_of_lt (by unfold LAYOUT_SIG OFF_HI HI_BITS TOTAL_NODES at *; omega)]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl <;> (unfold LAYOUT_SIG OFF_HI HI_BITS TOTAL_NODES at *; omega))]⟩
        exact hlow1.trans (SigSlotEq.of_writeSigNode hidx hidx' hne' hcwN hu4_bit hu4_byte)
      rw [show (do let e ← chainM layer tree leaf ci pre v mid; pure (e, some mid)) =
          (fun e => (e, some mid)) <$> chainM layer tree leaf ci pre v mid by
        simp [map_eq_bind_pure_comp]]
      refine (hrc2_j.map (fun e => (e, some mid))).conseq (m₂ := 30 + 14 + 18 * v) (by split_ifs <;> omega) ?_
      rintro u10 res c2 ⟨e, ⟨u9, c2a, ⟨c2', ⟨hu9_pc, hu9_14, hu9_15, hu9_16, hregsRC2, hmemRC2, hc2'⟩, _, rfl⟩, _, rfl, rfl⟩, rfl⟩ _
      set pcJ := hbtSymSaveJump.res.pc.eval u9 + (base + BitVec.ofNat 64 (4 * 79) - 0x1000#64)
      have hregsJ : RegsPreserved [] u9 (hbtSymSaveJump.res.st.toState u9 pcJ) := SymState.regsPreserved hbtPresSaveJump u9 pcJ
      have hmemJ : ∀ a, (hbtSymSaveJump.res.st.toState u9 pcJ).getMem a = u9.getMem a :=
        SymState.memEq_of_nil hbtMemNilSaveJump u9 pcJ
      have hmem_u4_u10 : MemEqOutside runChainMem u4 (hbtSymSaveJump.res.st.toState u9 pcJ) := fun a ha => by
        rw [hmemJ a, hmemRC2 a ha, hmem_u4_u8 a]
      have hlow_u4_u10 : ∀ a : Word, a.toNat < 0x1000 → (hbtSymSaveJump.res.st.toState u9 pcJ).getMem a = u4.getMem a := fun a ha =>
        hmem_u4_u10 a (fun r hr => by left; simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
      refine ⟨?_, by rw [hregsJ .x14 (by simp), hu9_14], by rw [hregsJ .x15 (by simp), hu9_15],
        by rw [hregsJ .x16 (by simp), hu9_16],
        ((hregs_0_u4.trans (hregs_u4_u8.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsRC2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsJ.mono (by simp)) (fun _ h => h) (fun _ h => h),
        hhigh_0_u4.trans ((HighMemEqOutside.of_memEqOutside hmem_u4_u10).mono (fun r hr => by
          simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl; · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
          · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩)),
        fun hnone => absurd hhit (by rw [hnone]; simp),
        hsig_s_u4.trans (SigPreservedOutside.of_low_eq hlow_u4_u10),
        fun idx' hidx' hne' => (hslot_s_u4 idx' hidx' (hne' hhit)).trans
          (SigSlotEq.of_memEqOutside hmem_u4_u10 (fun r hr => by
            simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> decide) hidx'),
        fun _ => ⟨mid, rfl, (SigSlotEq.of_memEqOutside hmem_u4_u10 (fun r hr => by
          simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl <;> decide) hidx).sigNodeAt hu4_sigNode⟩,
        fun hne => absurd hhit hne,
        ?_, ?_⟩
      · simp only [pcJ, SymState.toState_pc, hbtSymSaveJump.res, E.eval]; exact bv_reloc_idx base 79 4
      · rw [hc1_eq, hc1', hc2']; split_ifs <;> (simp only [ExecCost.add]; omega)
      · rw [hc1_eq, hc1', hc2']; split_ifs <;> (simp only [ExecCost.add]; omega))).conseq (m₂ := 1500) (by omega) ?_
    rintro t res c ⟨u1, mid, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, hc1'⟩, _, rfl⟩, _,
      ⟨hpc', h14, h15, h16, hr, hh, hnone, hsig, hslot, hsv, hnsv, hst2, hcy2⟩, _, rfl⟩ _
    exact ⟨hpc', h14, h15, h16, hr, hh, hnone, hsig, hslot, hsv, hnsv,
      by simp only [ExecCost.add] at hst2 ⊢; omega,
      by simp only [ExecCost.add] at hcy2 ⊢; omega⟩
  · -- FULL CHAIN PATH: `targetLeaf ≠ some leaf`
    rw [leafSaveV_miss hhit]; unfold chainWithSave; dsimp only
    have hne_s4 : BitVec.ofNat 64 leaf ≠ targetLeafWord targetLeaf :=
      fun heq => hhit ((bv_ofNat_eq_targetLeafWord hlf htl_lt).mp heq)
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 80) := by
      simp only [s1, SymState.toState_pc, hbtSymSeedOk.res, E.eval, CmpOp.eval, hs6, hs4,
        bne_iff_ne.mpr hne_s4, ↓reduceIte]
      exact bv_reloc_idx base 53 27
    have hsubFP := lay.seg3_sub 1 2 (by decide)
    have hstFP := symRun_reloc hbtSymFullPre hbtIndepFullPre hsubFP s1 hpc1 trivial
    set s2 := hbtSymFullPre.res.st.toState s1 (hbtSymFullPre.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 80) - 0x1000#64))
    have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 82) := by
      simp only [s2, SymState.toState_pc, hbtSymFullPre.res, E.eval]; exact bv_reloc_idx base 80 2
    have hregsFP : RegsPreserved [.x12, .x13] s1 s2 := SymState.regsPreserved hbtPresFullPre s1 _
    have hmemFP : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil hbtMemNilFullPre s1 _
    have hstCall3 := lay.hCallRC3 s2 hpc2
    set s3 := (s2.setReg .x1 (base + BitVec.ofNat 64 (4 * 83))).setPC rcBase
    have hregs_2_3 : RegsPreserved [.x1] s2 s3 :=
      (setReg_regsPreserved (by decide) s2 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    have hst_0_3 : Steps image s 11 11 s3 := Steps.of_eq ((hstSO.trans hstFP).trans hstCall3) rfl rfl
    have hrc_raw := runChain_spec lay.hRunChain KIND_F_HT layer tree leaf ci 0 maxStep sd
      (by decide) (by omega) hlf (by omega) (by omega) s3 rfl
      (by rw [hregs_2_3 .x10 (by decide), hregsFP .x10 (by decide), hs1_10])
      (by rw [hregs_2_3 .x11 (by decide), hregsFP .x11 (by decide), hs1_11])
      (by rw [hregs_2_3 .x12 (by decide)]; simp [s2, hbtSymFullPre.res, RegFile.get, E.eval])
      (by rw [hregs_2_3 .x13 (by decide)]
          simp only [s2, SymState.toState_getReg, hbtSymFullPre.res, RegFile.get, E.eval,
            hregsSO .x27 (by decide), hs11])
      (by rw [hregs_2_3 .x14 (by decide), hregsFP .x14 (by decide), hs1_14])
      (by rw [hregs_2_3 .x15 (by decide), hregsFP .x15 (by decide), hs1_15])
      (by rw [hregs_2_3 .x16 (by decide), hregsFP .x16 (by decide), hs1_16])
    rw [chainWireM_eq_chainM] at hrc_raw
    have hrc := (SimRun.steps_then hst_0_3 hrc_raw).map (fun e => (e, (none : Option Node)))
    rw [show (do let e ← chainM layer tree leaf ci 0 maxStep sd; pure (e, (none : Option Node))) =
        (fun e => (e, (none : Option Node))) <$> chainM layer tree leaf ci 0 maxStep sd by
      simp [map_eq_bind_pure_comp]]
    refine hrc.conseq (m₂ := 1500) (by omega) ?_
    rintro t res c ⟨e, ⟨c', ⟨htpc, h14, h15, h16, hregsRC, hmemRC, hc'⟩, _, rfl⟩, rfl⟩ _
    have hmem_s_t : MemEqOutside runChainMem s t := fun a ha => by
      rw [hmemRC a ha]; change s2.getMem a = _; rw [hmemFP a, hmemSO a]
    have hlow : ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a := fun a ha =>
      hmem_s_t a (fun r hr => by left; simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
    refine ⟨?_, h14, h15, h16,
      (((hregsSO.mono (by decide)).trans (hregsFP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregs_2_3.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
        (hregsRC.mono (by decide)) (fun _ h => h) (fun _ h => h),
      (HighMemEqOutside.of_memEqOutside hmem_s_t).mono (fun r hr => by
        simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl; · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
        · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩),
      fun _ => hlow,
      SigPreservedOutside.of_low_eq hlow,
      fun idx' hidx' _ => SigSlotEq.of_memEqOutside hmem_s_t (fun r hr => by
        simp only [runChainMem, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> decide) hidx',
      fun h => absurd h hhit,
      fun _ => rfl,
      by rw [hc']; split_ifs <;> (simp only [ExecCost.add]; omega),
      by rw [hc']; split_ifs <;> (simp only [ExecCost.add]; omega)⟩
    · rw [htpc]; change ((s2.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
      rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
      exact bv_add_align4 base lay.hBaseAl 83

/-- Execute `hbt_chain_done` (`rel 83..92`, 10 steps): store endpoint into `EBUF`, update `hiMask` in `s9`,
    increment `s8`, and branch back to `rel 11` (`hbt_chain_loop`) or fall through to `rel 93`. -/
private theorem hbtChainDone_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (ci L : Nat) (ends : List Node) (e : Node)
    (hci : ci < L) (hL : L ≤ 23) (hlen : ends.length = ci)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 83))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 ci)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 L)
    (ha4 : s.getReg .x14 = nodeLo0 e)
    (ha5 : s.getReg .x15 = nodeLo1 e)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit e)) :
    ∃ t : MachineState,
      Steps image s 10 10 t ∧
      t.pc = (if ci + 1 < L then base + BitVec.ofNat 64 (4 * 11) else base + BitVec.ofNat 64 (4 * 93)) ∧
      t.getReg .x24 = BitVec.ofNat 64 (ci + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf (e :: ends).reverse) ∧
      t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci)) = nodeLo0 e ∧
      t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8)) = nodeLo1 e ∧
      RegsPreserved [.x5, .x6, .x24, .x25] s t ∧
      MemEqOutside [(0x2800 + 16 * ci, 0x2800 + 16 * ci + 16)] s t := by
  have hsub := lay.seg4_sub 0 10 (by decide)
  have hsh4 : (4#64 : Word).toNat % 64 = 4 := rfl
  have haddr0 : BitVec.ofNat 64 ci <<< 4 + 0x2800#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci) := by
    rw [bv_ofNat_shl, BitVec.add_comm, show ADDR_EBUF = 0x2800#64 from rfl]; congr 2; omega
  have haddr8 : BitVec.ofNat 64 ci <<< 4 + 0x2808#64 = ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
    rw [show (0x2808#64 : Word) = 0x2800#64 + 8#64 by decide, ← BitVec.add_assoc, haddr0,
      BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
  have h0_nat : (ADDR_EBUF + BitVec.ofNat 64 (16 * ci)).toNat = 0x2800 + 16 * ci := by
    simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h8_nat : (ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8)).toNat = 0x2800 + 16 * ci + 8 := by
    simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hobl : hbtSymChainDone.res.obligs s := by
    simp only [Result.obligs, hbtSymChainDone.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs8, hsh4, haddr0, haddr8]
    refine ⟨accessValid_of_nat _ 8 (by rw [h8_nat]; unfold MEMORY_BYTES; omega) (by rw [h8_nat]; omega),
      accessValid_of_nat _ 8 (by rw [h0_nat]; unfold MEMORY_BYTES; omega) (by rw [h0_nat]; omega)⟩
  have hst := symRun_reloc hbtSymChainDone hbtIndepChainDone hsub s hpc hobl
  refine ⟨_, hst, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved hbtPresChainDone s _, ?_⟩
  · have hslt : BitVec.slt (BitVec.ofNat 64 ci + 1#64) (BitVec.ofNat 64 L) = decide (ci + 1 < L) := by
      rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      exact bv_ofNat_slt_small (by omega) (by omega)
    simp only [SymState.toState_pc, hbtSymChainDone.res, E.eval, CmpOp.eval, BinOp.eval, hs8, hs10, hslt]
    by_cases hlt : ci + 1 < L
    · simp only [hlt, decide_true, ↓reduceIte]
      have hback := bv_reloc_sub base 83 72 (by decide) (by decide)
      simpa using hback
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_idx base 83 10
  · simp only [SymState.toState_getReg, hbtSymChainDone.res, RegFile.get, E.eval, BinOp.eval, hs8]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · simp only [SymState.toState_getReg, hbtSymChainDone.res, RegFile.get, E.eval, BinOp.eval, hs9, ha6, hs8]
    have hmod : (BitVec.ofNat 64 ci).toNat % 64 = ci := by rw [bv_ofNat_toNat_small (by omega)]; omega
    rw [hmod]
    have hlt_m : hiMaskOf ends.reverse < 2 ^ ci := by
      have := hiMaskOf_lt_pow ends.reverse; rwa [List.length_reverse, hlen] at this
    have hb_lt : nodeHiBit e * 2 ^ ci < 2 ^ 64 := by
      have hb : nodeHiBit e ≤ 1 := by unfold nodeHiBit; split <;> decide
      calc nodeHiBit e * 2 ^ ci ≤ 1 * 2 ^ 22 := Nat.mul_le_mul hb (Nat.pow_le_pow_right (by decide) (by omega))
        _ < 2 ^ 64 := by norm_num
    rw [bv_or_shift_eq_add hlt_m (by omega) hb_lt, List.reverse_cons, hiMaskOf_append_singleton,
      List.length_reverse, hlen]
  · simp only [SymState.toState_getMem, hbtSymChainDone.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs8, ha4, hsh4, haddr0, haddr8]
    have hne : ADDR_EBUF + BitVec.ofNat 64 (16 * ci) ≠ ADDR_EBUF + BitVec.ofNat 64 (16 * ci + 8) := by
      intro h; have := congrArg BitVec.toNat h; rw [h0_nat, h8_nat] at this; omega
    simp [hne]
  · simp only [SymState.toState_getMem, hbtSymChainDone.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs8, ha5, hsh4, haddr8, ↓reduceIte]
  · apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h1 := ha (0x2800 + 16 * ci, 0x2800 + 16 * ci + 16) (by simp)
    simp only [hbtSymChainDone.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl
    · simp only [Addr.eval, E.eval, BinOp.eval, hs8, hsh4, haddr8]; intro heq; rw [heq, h8_nat] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hs8, hsh4, haddr0]; intro heq; rw [heq, h0_nat] at h1; omega

/-- Execute the pair loop (`rel 11..92` repeated for `rem` pairs) lockstep-simulating `Scheme.leafM.goPairs`. -/
private theorem hbtPairLoop_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (skSeed : BitVec 128) (layer tree leaf L maxStep sigBase : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (sp : Word)
    (hl : layer < 4) (hlf : leaf < 4096) (hL1 : 1 ≤ L) (hL2 : L ≤ 23) (hms : maxStep ≤ 79)
    (htl_lt : ∀ x, targetLeaf = some x → x < 4096)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x2e00 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hnarC : targetLeaf = some leaf → ∀ ci < L, sigNarrow (sigBase + ci) = false) :
    ∀ (rem pair : Nat) (ends saved : List Node) (s : MachineState),
      pair + rem = (L + 1) / 2 →
      ends.length = (if rem = 0 then L else 2 * pair) →
      saved.length = (if targetLeaf = some leaf then ends.length else 0) →
      s.pc = (if rem = 0 then base + BitVec.ofNat 64 (4 * 93) else base + BitVec.ofNat 64 (4 * 11)) →
      s.getReg .x2 = sp - 48#64 →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x20 = targetLeafWord targetLeaf →
      s.getReg .x21 = BitVec.ofNat 64 sigBase →
      s.getReg .x22 = BitVec.ofNat 64 leaf →
      s.getReg .x24 = BitVec.ofNat 64 ends.length →
      s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf ends.reverse) →
      s.getReg .x26 = BitVec.ofNat 64 L →
      s.getReg .x27 = BitVec.ofNat 64 maxStep →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      (∀ i < ends.length,
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (ends.reverse.getD i 0) ∧
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (ends.reverse.getD i 0)) →
      (targetLeaf = some leaf →
        sigBase + L ≤ TOTAL_NODES ∧
        (TabsAt s ∧ ∀ ci, ends.length ≤ ci → ci < L →
          (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos (sigBase + ci) / 8))).getLsbD (hiPos (sigBase + ci) % 8) = false) ∧
        (∀ ci < ends.length, SigNodeAt s (sigBase + ci) (saved.reverse.getD ci 0)) ∧
        ∃ vf, saveV = some vf ∧ ∀ ci < L, vf ci ≤ maxStep ∧ (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) →
      SimRun image s
        (leafM.goPairs skSeed layer tree leaf (leafSaveV targetLeaf saveV leaf)
          L maxStep pair rem ends saved) (3100 * rem)
        (fun t res cost =>
          t.pc = base + BitVec.ofNat 64 (4 * 93) ∧
          res.1.length = L ∧
          res.2.length = (if targetLeaf = some leaf then L else 0) ∧
          t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          (∀ i < L,
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
          RegsPreserved ([.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31]) s t ∧
          HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2970), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s t ∧
          (targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a) ∧
          SigPreservedOutside sigBase (sigBase + L) s t ∧
          (∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx < sigBase ∨ sigBase + L ≤ idx) → SigSlotEq s t idx) ∧
          (targetLeaf = some leaf → ∀ ci < L, SigNodeAt t (sigBase + ci) (res.2.getD ci 0)) ∧
          cost.steps ≤ 3100 * rem ∧ cost.cycles ≤ 23800 * rem) := by
  intro rem
  induction rem with
  | zero =>
    intro pair ends saved s hpr hends hsaved hpc _ _ _ _ _ _ _ hs9 _ _ _ _ hebuf hsave
    simp only [↓reduceIte] at hends hpc
    unfold leafM.goPairs
    refine (SimRun.of_steps_val (ends.reverse, saved.reverse) (Steps.refl s)).conseq (m₂ := 3100 * 0) (by omega) ?_
    rintro t res c ⟨ht, rfl, rfl⟩ _
    subst t
    refine ⟨hpc, by rw [List.length_reverse, hends], by rw [List.length_reverse, hsaved, hends],
      hs9, fun i hi => hebuf i (by omega), RegsPreserved.refl _ s, HighMemEqOutside.of_eq (fun _ => rfl),
      fun _ _ _ => rfl, SigPreservedOutside.refl _ _ s, fun _ _ _ => SigSlotEq.refl s _,
      fun h => by obtain ⟨_, _, hs, _⟩ := hsave h; intro ci hci; exact hs ci (by omega),
      by omega, by omega⟩
  | succ rem ih =>
    intro pair ends saved s hpr hends hsaved hpc hsp hs1 hs2 hs4 hs5 hs6 hs8 hs9 hs10 hs11 hsk0 hsk1 hebuf hsave
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hends hpc
    have h0lt : 2 * pair < L := by omega
    have hp16 : pair < 16 := by omega
    -- 1. PRF step for even chain `2 * pair`
    have hprf := hbtPrfStep_spec lay skSeed layer tree leaf pair hl hlf hp16 s hpc hs1 hs2 hs6
      (by rw [hs8, hends]) hsk0 hsk1
    unfold leafM.goPairs
    -- Helper: `getD` after `cons` + `reverse`
    have hgetD_rev : ∀ (xs : List Node) (x : Node) (i : Nat),
        (x :: xs).reverse.getD i 0 = if i < xs.length then xs.reverse.getD i 0 else if i = xs.length then x else 0 := by
      intro xs x i; rw [List.reverse_cons]
      by_cases h1 : i < xs.length
      · have h1' : i < xs.reverse.length := by rwa [List.length_reverse]
        simp only [h1, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left h1']
      · by_cases h2 : i = xs.length
        · subst h2
          have hge : xs.reverse.length ≤ xs.length := by rw [List.length_reverse]
          simp only [lt_irrefl, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_right hge, List.length_reverse, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
        · have hge : xs.reverse.length ≤ i := by rw [List.length_reverse]; omega
          have hsub : i - xs.reverse.length = (i - xs.length - 1) + 1 := by rw [List.length_reverse]; omega
          simp only [h1, h2, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_append_right hge, hsub, List.getElem?_cons_succ, List.getElem?_nil,
            Option.getD_none]
    refine (SimRun.bind (m₂ := 1500 + (16 + 1500 + 10 + 3100 * rem)) hprf
      (fun s1 ans c1 ⟨hs1_pc, hs1_14, hs1_15, hs1_o0, hs1_o1, hregsPrf, hmemPrf, hc1⟩ _ => by
      have hlow_prf : ∀ a : Word, a.toNat < 0x1000 → s1.getMem a = s.getMem a := fun a ha =>
        hmemPrf a (fun r hr => by left; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)
      have hdig_prf : ∀ ci < 23, s1.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := fun ci hci =>
        hmemPrf.getByte (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide)
          _ (fun r hr => by
            rw [show ADDR_DIGITS = BitVec.ofNat 64 0x1300 from rfl, bv_ofNat_add, bv_ofNat_toNat_small (by omega)]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)
      -- 2. Chain body for even chain `2 * pair`
      have hcb0 := hbtChainBody_spec lay layer tree leaf (2 * pair) maxStep sigBase targetLeaf saveV
        (seedNode (ans.extractLsb' 0 128)) sp hl hlf (by omega) hms htl_lt hsp_al hsp_lo hsp_hi
        (nodeHi_seedNode _) s1 hs1_pc
        (by rw [hregsPrf .x2 (by decide), hsp]) (by rw [hregsPrf .x9 (by decide), hs1])
        (by rw [hregsPrf .x18 (by decide), hs2]) (by rw [hregsPrf .x20 (by decide), hs4])
        (by rw [hregsPrf .x21 (by decide), hs5]) (by rw [hregsPrf .x22 (by decide), hs6])
        (by rw [hregsPrf .x24 (by decide), hs8, hends]) (by rw [hregsPrf .x27 (by decide), hs11])
        hs1_14 hs1_15
        (fun h => by
          obtain ⟨hsb, ⟨htabP, hhz⟩, hsn, vf, hvf, hdigs⟩ := hsave h
          refine ⟨by omega, ⟨hnarC h (2 * pair) h0lt, TabsAt.of_memEqOutside hmemPrf (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide) htabP, ?_⟩,
            vf, hvf, (hdigs (2 * pair) h0lt).1, by rw [hdig_prf (2 * pair) (by omega)]; exact (hdigs (2 * pair) h0lt).2⟩
          have heq := (SigSlotEq.of_memEqOutside hmemPrf (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide) (by omega : sigBase + 2 * pair < TOTAL_NODES)).hi_zero'
            (hnarC h (2 * pair) h0lt) (hhz (2 * pair) (by omega) h0lt)
          exact heq)
      refine SimRun.bind (m₂ := 16 + 1500 + 10 + 3100 * rem)
        (P₂ := fun _ _ _ t (res : List Node × List Node) c =>
          t.pc = base + BitVec.ofNat 64 (4 * 93) ∧
          res.1.length = L ∧
          res.2.length = (if targetLeaf = some leaf then L else 0) ∧
          t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
          (∀ i < L, t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
            t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
          RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
          HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2970), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s t ∧
          (targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a) ∧
          SigPreservedOutside sigBase (sigBase + L) s t ∧
          (∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx < sigBase ∨ sigBase + L ≤ idx) → SigSlotEq s t idx) ∧
          (targetLeaf = some leaf → ∀ ci < L, SigNodeAt t (sigBase + ci) (res.2.getD ci 0)) ∧
          c.steps ≤ 16 + 1500 + 10 + 3100 * rem ∧
          c.cycles ≤ 16 + 11700 + 10 + 23800 * rem)
        hcb0 (fun s2 r0 c2 ⟨hs2_pc, hs2_14, hs2_15, hs2_16, hregs0, hhigh0, hnone0, hsig0, hslot0, hsv0, hnsv0, hst0, hcy0⟩ _ => by
        -- 3. ChainDone for even chain `2 * pair`
        obtain ⟨s3, hstD0, hs3_pc, hs3_8, hs3_9, hs3_e0, hs3_e1, hregsD0, hmemD0⟩ :=
          hbtChainDone_spec lay (2 * pair) L ends r0.1 h0lt hL2 hends s2 hs2_pc
            (by rw [hregs0 .x24 (by decide), hregsPrf .x24 (by decide), hs8, hends])
            (by rw [hregs0 .x25 (by decide), hregsPrf .x25 (by decide), hs9])
            (by rw [hregs0 .x26 (by decide), hregsPrf .x26 (by decide), hs10])
            hs2_14 hs2_15 hs2_16
        set ends1 := r0.1 :: ends
        set saved1 := match r0.2 with | some nd => nd :: saved | none => saved
        have hregs_s_s3 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s s3 :=
          ((hregsPrf.mono (by decide)).trans (hregs0.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
            (hregsD0.mono (by decide)) (fun _ h => h) (fun _ h => h)
        have hhigh_s_s3 : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2970), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s s3 :=
          ((HighMemEqOutside.of_memEqOutside hmemPrf).mono (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl
              · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
              · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩
              · exact ⟨(0x2a00, 0x2a10), by simp, le_rfl, le_rfl⟩)).trans
            ((hhigh0.mono (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl
                · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
                · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩
                · exact ⟨(sp.toNat - 8, sp.toNat), by simp, le_rfl, le_rfl⟩)).trans
              ((HighMemEqOutside.of_memEqOutside hmemD0).mono (fun r hr => by
                simp at hr; rw [hr]; exact ⟨(0x2800, 0x2970), by simp, by omega, by omega⟩)))
        have hlow_d0 : ∀ a : Word, a.toNat < 0x1000 → s3.getMem a = s2.getMem a := fun a ha =>
          hmemD0 a (fun r hr => by simp at hr; rw [hr]; left; omega)
        have hnone_s_s3 : targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → s3.getMem a = s.getMem a := fun hn a ha => by
          rw [hlow_d0 a ha, hnone0 hn a ha, hlow_prf a ha]
        have hsig_s_s3 : SigPreservedOutside sigBase (sigBase + L) s s3 := by
          have h1 := SigPreservedOutside.of_low_eq (lo := sigBase) (hi := sigBase + L) hlow_prf
          have h2 : SigPreservedOutside sigBase (sigBase + L) s1 s2 :=
            ⟨hsig0.1, hsig0.2.1, fun idx hidx hout => hsig0.2.2 idx hidx (by omega)⟩
          exact (h1.trans h2).trans (SigPreservedOutside.of_low_eq hlow_d0)
        have hslot_s_s3 : ∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx ≠ sigBase + 2 * pair) → SigSlotEq s s3 idx := fun idx hidx hne =>
          ((SigSlotEq.of_memEqOutside hmemPrf (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> decide) hidx).trans
            (hslot0 idx hidx hne)).trans
            (SigSlotEq.of_memEqOutside hmemD0 (fun r hr => by simp at hr; rw [hr]; omega) hidx)
        have hebuf_s3 : ∀ i < ends1.length,
            s3.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (ends1.reverse.getD i 0) ∧
            s3.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (ends1.reverse.getD i 0) := by
          intro i hi; simp only [ends1, List.length_cons, hends] at hi
          rw [hgetD_rev ends r0.1 i, hends]
          by_cases hlt : i < 2 * pair
          · simp only [hlt, ↓reduceIte]
            have hkeep : ∀ off : Nat, off < 16 → off % 8 = 0 →
                s3.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) = s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) := fun off hoff hal => by
              have ha : (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)).toNat = 0x2800 + 16 * i + off := by
                simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              rw [hmemD0 _ (fun r hr => by simp at hr; rw [hr]; left; omega),
                hhigh0 _ (by omega) (by omega) (by unfold MEMORY_BYTES; omega) (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega),
                hmemPrf _ (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)]
            have hprev := hebuf i (by omega)
            exact ⟨by simpa using (hkeep 0 (by omega) (by omega)).trans hprev.1,
              (hkeep 8 (by omega) (by omega)).trans hprev.2⟩
          · have heq : i = 2 * pair := by omega
            subst heq; simp only [lt_irrefl, ↓reduceIte]
            exact ⟨hs3_e0, hs3_e1⟩
        have hsaved1_len : saved1.length = (if targetLeaf = some leaf then ends1.length else 0) := by
          by_cases h : targetLeaf = some leaf
          · obtain ⟨mid, hmid, _⟩ := hsv0 h
            simp [saved1, hmid, ends1, h, hsaved]
          · simp [saved1, hnsv0 h, h, hsaved]
        have hsk_s3 : s3.getMem 16#64 = skSeed.extractLsb' 0 64 ∧ s3.getMem 24#64 = skSeed.extractLsb' 64 64 :=
          ⟨(hsig_s_s3.getMem_lt_96 16#64 (by decide) (by decide)).trans hsk0,
           (hsig_s_s3.getMem_lt_96 24#64 (by decide) (by decide)).trans hsk1⟩
        have hdig_s3 : ∀ ci < 23, s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := fun ci hci => by
          unfold MachineState.getByte
          set a := ADDR_DIGITS + BitVec.ofNat 64 ci
          have ha : a.toNat = 0x1300 + ci := by simp only [a, ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have hal : (alignToDword a).toNat = (0x1300 + ci) / 8 * 8 := by rw [alignToDword_toNat, ha]; omega
          rw [hhigh_s_s3 (alignToDword a) (by omega) (by omega) (by unfold MEMORY_BYTES; omega) (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)]
        have hsave_s3 : targetLeaf = some leaf →
            sigBase + L ≤ TOTAL_NODES ∧
            (TabsAt s3 ∧ ∀ ci, ends1.length ≤ ci → ci < L →
              (s3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos (sigBase + ci) / 8))).getLsbD (hiPos (sigBase + ci) % 8) = false) ∧
            (∀ ci < ends1.length, SigNodeAt s3 (sigBase + ci) (saved1.reverse.getD ci 0)) ∧
            ∃ vf, saveV = some vf ∧ ∀ ci < L, vf ci ≤ maxStep ∧ (s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci := by
          intro h
          obtain ⟨hsb, ⟨htabP, hhz⟩, hsn, vf, hvf, hdigs⟩ := hsave h
          obtain ⟨mid, hmid, hmid_at⟩ := hsv0 h
          refine ⟨hsb, ⟨TabsAt.of_highMem hhigh_s_s3 (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega) htabP, ?_⟩, ?_, vf, hvf,
            fun ci hci => ⟨(hdigs ci hci).1, by rw [hdig_s3 ci (by omega)]; exact (hdigs ci hci).2⟩⟩
          · intro ci hge hlt
            simp only [ends1, List.length_cons, hends] at hge
            exact (hslot_s_s3 (sigBase + ci) (by omega) (fun _ => by omega)).hi_zero' (hnarC h ci hlt) (hhz ci (by omega) hlt)
          · intro ci hci; simp only [ends1, List.length_cons, hends] at hci
            simp only [saved1, hmid]; rw [hgetD_rev saved mid ci, hsaved, if_pos h, hends]
            by_cases hlt : ci < 2 * pair
            · simp only [hlt, ↓reduceIte]
              exact (hslot_s_s3 (sigBase + ci) (by omega) (fun _ => by omega)).sigNodeAt (hsn ci (by omega))
            · have heq : ci = 2 * pair := by omega
              subst heq; simp only [lt_irrefl, ↓reduceIte]
              exact (SigSlotEq.of_memEqOutside hmemD0 (fun r hr => by simp at hr; rw [hr]; omega) (by omega)).sigNodeAt hmid_at
        by_cases h1lt : 2 * pair + 1 < L
        · -- EVEN + ODD CHAIN BOTH EXIST
          simp only [h1lt, ↓reduceIte] at hs3_pc ⊢
          -- 4. Odd seed load (`rel 11..12` + `49..52` → `53`)
          obtain ⟨s4, hstOdd, hs4_pc, hs4_14, hs4_15, hregsOdd, hmemOdd⟩ :=
            hbtOddSeedStep_spec lay pair hp16 s3 hs3_pc hs3_8
          have hs3_o0 : s3.getMem ADDR_ODD_SEED = nodeLo0 (seedNode (ans.extractLsb' 128 128)) := by
            rw [hmemD0 ADDR_ODD_SEED (fun r hr => by simp at hr; rw [hr]; right; simp [ADDR_ODD_SEED]; omega),
              hhigh0 ADDR_ODD_SEED (by decide) (by decide) (by decide) (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl
                · decide
                · decide
                · left; simp [ADDR_ODD_SEED]; omega), hs1_o0]
          have hs3_o1 : s3.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 (seedNode (ans.extractLsb' 128 128)) := by
            rw [hmemD0 (ADDR_ODD_SEED + 8#64) (fun r hr => by simp at hr; rw [hr]; right; simp [ADDR_ODD_SEED]; omega),
              hhigh0 (ADDR_ODD_SEED + 8#64) (by decide) (by decide) (by decide) (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl
                · decide
                · decide
                · left; simp [ADDR_ODD_SEED]; omega), hs1_o1]
          -- 5. Chain body for odd chain `2 * pair + 1`
          have hcb1 := hbtChainBody_spec lay layer tree leaf (2 * pair + 1) maxStep sigBase targetLeaf saveV
            (seedNode (ans.extractLsb' 128 128)) sp hl hlf (by omega) hms htl_lt hsp_al hsp_lo hsp_hi
            (nodeHi_seedNode _) s4 hs4_pc
            (by rw [hregsOdd .x2 (by decide), hregs_s_s3 .x2 (by decide), hsp])
            (by rw [hregsOdd .x9 (by decide), hregs_s_s3 .x9 (by decide), hs1])
            (by rw [hregsOdd .x18 (by decide), hregs_s_s3 .x18 (by decide), hs2])
            (by rw [hregsOdd .x20 (by decide), hregs_s_s3 .x20 (by decide), hs4])
            (by rw [hregsOdd .x21 (by decide), hregs_s_s3 .x21 (by decide), hs5])
            (by rw [hregsOdd .x22 (by decide), hregs_s_s3 .x22 (by decide), hs6])
            (by rw [hregsOdd .x24 (by decide), hs3_8])
            (by rw [hregsOdd .x27 (by decide), hregs_s_s3 .x27 (by decide), hs11])
            (by rw [hs4_14, hs3_o0]) (by rw [hs4_15, hs3_o1])
            (fun h => by
              obtain ⟨hsb, ⟨htabP, hhz⟩, _, vf, hvf, hdigs⟩ := hsave_s3 h
              have hb : s4.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos (sigBase + (2 * pair + 1)) / 8)) =
                  s3.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos (sigBase + (2 * pair + 1)) / 8)) := by
                unfold MachineState.getByte; rw [hmemOdd]
              have hd : s4.getByte (ADDR_DIGITS + BitVec.ofNat 64 (2 * pair + 1)) =
                  s3.getByte (ADDR_DIGITS + BitVec.ofNat 64 (2 * pair + 1)) := by
                unfold MachineState.getByte; rw [hmemOdd]
              refine ⟨by omega, ⟨hnarC h (2 * pair + 1) h1lt, TabsAt.of_eq hmemOdd htabP,
                by rw [hb]; exact hhz (2 * pair + 1) (by simp [ends1, hends]) h1lt⟩,
                vf, hvf, (hdigs (2 * pair + 1) h1lt).1, by rw [hd]; exact (hdigs (2 * pair + 1) h1lt).2⟩)
          have hst_s2_s4 : Steps image s2 16 16 s4 := Steps.of_eq (hstD0.trans hstOdd) rfl rfl
          refine (SimRun.bind (m₂ := 10 + 3100 * rem)
            (P₂ := fun _ _ _ t (res : List Node × List Node) c =>
              t.pc = base + BitVec.ofNat 64 (4 * 93) ∧
              res.1.length = L ∧
              res.2.length = (if targetLeaf = some leaf then L else 0) ∧
              t.getReg .x25 = BitVec.ofNat 64 (hiMaskOf res.1) ∧
              (∀ i < L, t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (res.1.getD i 0) ∧
                t.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (res.1.getD i 0)) ∧
              RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s t ∧
              HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2970), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s t ∧
              (targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a) ∧
              SigPreservedOutside sigBase (sigBase + L) s t ∧
              (∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx < sigBase ∨ sigBase + L ≤ idx) → SigSlotEq s t idx) ∧
              (targetLeaf = some leaf → ∀ ci < L, SigNodeAt t (sigBase + ci) (res.2.getD ci 0)) ∧
              c.steps ≤ 10 + 3100 * rem ∧
              c.cycles ≤ 10 + 23800 * rem)
            (SimRun.steps_then hst_s2_s4 hcb1)
            (fun s5 r1 c3 ⟨c3', ⟨hs5_pc, hs5_14, hs5_15, hs5_16, hregs1, hhigh1, hnone1, hsig1, hslot1, hsv1, hnsv1, hst1, hcy1⟩, _, hc3_eq⟩ _ => by
              -- 6. ChainDone for odd chain `2 * pair + 1`
              obtain ⟨s6, hstD1, hs6_pc, hs6_8, hs6_9, hs6_e0, hs6_e1, hregsD1, hmemD1⟩ :=
                hbtChainDone_spec lay (2 * pair + 1) L ends1 r1.1 h1lt hL2 (by simp [ends1, hends]) s5 hs5_pc
                  (by rw [hregs1 .x24 (by decide), hregsOdd .x24 (by decide), hs3_8])
                  (by rw [hregs1 .x25 (by decide), hregsOdd .x25 (by decide), hs3_9])
                  (by rw [hregs1 .x26 (by decide), hregsOdd .x26 (by decide), hregs_s_s3 .x26 (by decide), hs10])
                  hs5_14 hs5_15 hs5_16
              set ends2 := r1.1 :: ends1
              set saved2 := match r1.2 with | some nd => nd :: saved1 | none => saved1
              have hregs_s_s6 : RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x24, .x25, .x28, .x29, .x30, .x31] s s6 :=
                ((hregs_s_s3.trans (hregsOdd.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
                  (hregs1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
                  (hregsD1.mono (by decide)) (fun _ h => h) (fun _ h => h)
              have hhigh_s_s6 : HighMemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2800, 0x2970), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s s6 :=
                hhigh_s_s3.trans ((HighMemEqOutside.of_eq hmemOdd).trans
                  ((hhigh1.mono (fun r hr => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                      rcases hr with rfl | rfl | rfl
                      · exact ⟨(0x1000, 0x1040), by simp, le_rfl, le_rfl⟩
                      · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩
                      · exact ⟨(sp.toNat - 8, sp.toNat), by simp, le_rfl, le_rfl⟩)).trans
                    ((HighMemEqOutside.of_memEqOutside hmemD1).mono (fun r hr => by
                      simp at hr; rw [hr]; exact ⟨(0x2800, 0x2970), by simp, by omega, by omega⟩))))
              have hlow_d1 : ∀ a : Word, a.toNat < 0x1000 → s6.getMem a = s5.getMem a := fun a ha =>
                hmemD1 a (fun r hr => by simp at hr; rw [hr]; left; omega)
              have hnone_s_s6 : targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → s6.getMem a = s.getMem a := fun hn a ha => by
                rw [hlow_d1 a ha, hnone1 hn a ha, hmemOdd a, hnone_s_s3 hn a ha]
              have hsig_s_s6 : SigPreservedOutside sigBase (sigBase + L) s s6 := by
                have h2 : SigPreservedOutside sigBase (sigBase + L) s4 s5 :=
                  ⟨hsig1.1, hsig1.2.1, fun idx hidx hout => hsig1.2.2 idx hidx (by omega)⟩
                exact ((hsig_s_s3.trans (SigPreservedOutside.of_low_eq (fun a _ => hmemOdd a))).trans h2).trans
                  (SigPreservedOutside.of_low_eq hlow_d1)
              have hslot_s3_s6 : ∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx ≠ sigBase + (2 * pair + 1)) → SigSlotEq s3 s6 idx := fun idx hidx hne =>
                ((SigSlotEq.of_eq hmemOdd idx).trans (hslot1 idx hidx hne)).trans
                  (SigSlotEq.of_memEqOutside hmemD1 (fun r hr => by simp at hr; rw [hr]; omega) hidx)
              have hslot_s_s6 : ∀ idx < TOTAL_NODES,
                  (targetLeaf = some leaf → idx < sigBase ∨ sigBase + L ≤ idx) → SigSlotEq s s6 idx := fun idx hidx hout =>
                (hslot_s_s3 idx hidx (fun h => by have := hout h; omega)).trans
                  (hslot_s3_s6 idx hidx (fun h => by have := hout h; omega))
              have hlen2 : ends2.length = (if rem = 0 then L else 2 * (pair + 1)) := by
                simp only [ends2, ends1, List.length_cons, hends]; split_ifs <;> omega
              have hpc_s6 : s6.pc = (if rem = 0 then base + BitVec.ofNat 64 (4 * 93) else base + BitVec.ofNat 64 (4 * 11)) := by
                rw [hs6_pc]; by_cases hrem0 : rem = 0
                · have : ¬ (2 * pair + 1 + 1 < L) := by omega
                  simp [hrem0, this]
                · have : 2 * pair + 1 + 1 < L := by omega
                  simp [hrem0, this]
              have hrec := ih (pair + 1) ends2 saved2 s6 (by omega) hlen2
                (by by_cases h : targetLeaf = some leaf
                    · obtain ⟨mid1, hmid1, _⟩ := hsv1 h
                      simp [saved2, hmid1, ends2, h, hsaved1_len]
                    · simp [saved2, hnsv1 h, h, hsaved1_len])
                hpc_s6
                (by rw [hregs_s_s6 .x2 (by decide), hsp]) (by rw [hregs_s_s6 .x9 (by decide), hs1])
                (by rw [hregs_s_s6 .x18 (by decide), hs2]) (by rw [hregs_s_s6 .x20 (by decide), hs4])
                (by rw [hregs_s_s6 .x21 (by decide), hs5]) (by rw [hregs_s_s6 .x22 (by decide), hs6])
                (by rw [hs6_8]; simp [ends2, ends1, hends])
                hs6_9 (by rw [hregs_s_s6 .x26 (by decide), hs10]) (by rw [hregs_s_s6 .x27 (by decide), hs11])
                (by rw [hsig_s_s6.getMem_lt_96 16#64 (by decide) (by decide), hsk0])
                (by rw [hsig_s_s6.getMem_lt_96 24#64 (by decide) (by decide), hsk1])
                (by intro i hi; simp only [ends2, List.length_cons] at hi
                    rw [hgetD_rev ends1 r1.1 i]; simp only [ends1, List.length_cons, hends] at hi ⊢
                    by_cases hlt : i < 2 * pair + 1
                    · simp only [hlt, ↓reduceIte]
                      have hkeep : ∀ off : Nat, off < 16 → off % 8 = 0 →
                          s6.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) = s3.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)) := fun off hoff hal => by
                        have ha : (ADDR_EBUF + BitVec.ofNat 64 (16 * i + off)).toNat = 0x2800 + 16 * i + off := by
                          simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                        rw [hmemD1 _ (fun r hr => by simp at hr; rw [hr]; left; omega),
                          hhigh1 _ (by omega) (by omega) (by unfold MEMORY_BYTES; omega) (fun r hr => by
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega),
                          hmemOdd]
                      have hprev := hebuf_s3 i (by simp [ends1, hends]; omega)
                      have hk0 := hkeep 0 (by omega) (by omega)
                      rw [Nat.add_zero] at hk0
                      exact ⟨hk0.trans hprev.1, (hkeep 8 (by omega) (by omega)).trans hprev.2⟩
                    · have heq : i = 2 * pair + 1 := by omega
                      subst heq; simp only [lt_irrefl, ↓reduceIte]; exact ⟨hs6_e0, hs6_e1⟩)
                (by intro h
                    obtain ⟨hsb, ⟨_, hhz⟩, hsn, vf, hvf, hdigs⟩ := hsave_s3 h
                    have htabS := (hsave h).2.1.1
                    obtain ⟨mid1, hmid1, hmid1_at⟩ := hsv1 h
                    have hdig_s6 : ∀ ci < 23, s6.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) = s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci) := fun ci hci => by
                      unfold MachineState.getByte
                      set a := ADDR_DIGITS + BitVec.ofNat 64 ci
                      have ha : a.toNat = 0x1300 + ci := by simp only [a, ADDR_DIGITS, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
                      have hal : (alignToDword a).toNat = (0x1300 + ci) / 8 * 8 := by rw [alignToDword_toNat, ha]; omega
                      rw [hhigh_s_s6 (alignToDword a) (by omega) (by omega) (by unfold MEMORY_BYTES; omega) (fun r hr => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)]
                    refine ⟨hsb, ⟨TabsAt.of_highMem hhigh_s_s6 (fun r hr => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                        rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega) htabS, ?_⟩, ?_, vf, hvf,
                      fun ci hci => ⟨(hdigs ci hci).1, by rw [hdig_s6 ci (by omega), ← hdig_s3 ci (by omega)]; exact (hdigs ci hci).2⟩⟩
                    · intro ci hge hlt; simp only [ends2, ends1, List.length_cons, hends] at hge
                      exact (hslot_s3_s6 (sigBase + ci) (by omega) (fun _ => by omega)).hi_zero' (hnarC h ci hlt)
                        (hhz ci (by simp [ends1, hends]; omega) hlt)
                    · intro ci hci; simp only [ends2, ends1, List.length_cons, hends] at hci
                      simp only [saved2, hmid1]; rw [hgetD_rev saved1 mid1 ci, hsaved1_len, if_pos h]
                      simp only [ends1, List.length_cons, hends]
                      by_cases hlt : ci < 2 * pair + 1
                      · simp only [hlt, ↓reduceIte]
                        exact (hslot_s3_s6 (sigBase + ci) (by omega) (fun _ => by omega)).sigNodeAt
                          (hsn ci (by simp [ends1, hends]; omega))
                      · have heq : ci = 2 * pair + 1 := by omega
                        subst heq; simp only [lt_irrefl, ↓reduceIte]
                        exact (SigSlotEq.of_memEqOutside hmemD1 (fun r hr => by simp at hr; rw [hr]; omega) (by omega)).sigNodeAt hmid1_at)
              refine (SimRun.steps_then hstD1 hrec).conseq (m₂ := 10 + 3100 * rem) (by omega) ?_
              rintro t res c ⟨cR, ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsigt, hslott, hsvt, hstr, hcyr⟩, _, rfl⟩ _
              exact ⟨htpc, hrl1, hrl2, ht25, htebuf,
                hregs_s_s6.trans hrt (by decide) (by decide),
                hhigh_s_s6.trans hht,
                fun hn a ha => (hnt hn a ha).trans (hnone_s_s6 hn a ha),
                hsig_s_s6.trans hsigt,
                fun idx hidx hout => (hslot_s_s6 idx hidx hout).trans (hslott idx hidx hout),
                hsvt,
                by simp only [ExecCost.add] at hc3_eq ⊢; omega,
                by simp only [ExecCost.add] at hc3_eq ⊢; omega⟩)).conseq (m₂ := 16 + 1500 + 10 + 3100 * rem) (by omega) ?_
          rintro t res c ⟨s5, r1, c3a, c3b, ⟨c3', ⟨_, _, _, _, _, _, _, _, _, _, _, hst1, hcy1⟩, _, rfl⟩, _,
            ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsigt, hslott, hsvt, hstr, hcyr⟩, _, rfl⟩ _
          exact ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsigt, hslott, hsvt,
            by simp only [ExecCost.add] at hstr ⊢; omega,
            by simp only [ExecCost.add] at hcyr ⊢; omega⟩
        · -- FINAL ODD-L PAIR (`2 * pair + 1 = L`, so `rem = 0`!)
          have hrem0 : rem = 0 := by omega
          subst hrem0
          simp only [h1lt, ↓reduceIte] at hs3_pc ⊢
          have hrec := ih (pair + 1) ends1 saved1 s3 (by omega) (by simp [ends1, hends]; omega) hsaved1_len
            hs3_pc
            (by rw [hregs_s_s3 .x2 (by decide), hsp]) (by rw [hregs_s_s3 .x9 (by decide), hs1])
            (by rw [hregs_s_s3 .x18 (by decide), hs2]) (by rw [hregs_s_s3 .x20 (by decide), hs4])
            (by rw [hregs_s_s3 .x21 (by decide), hs5]) (by rw [hregs_s_s3 .x22 (by decide), hs6])
            (by rw [hs3_8]; simp [ends1, hends])
            hs3_9 (by rw [hregs_s_s3 .x26 (by decide), hs10]) (by rw [hregs_s_s3 .x27 (by decide), hs11])
            hsk_s3.1 hsk_s3.2 hebuf_s3 hsave_s3
          refine (SimRun.steps_then hstD0 hrec).conseq (m₂ := 16 + 1500 + 10 + 3100 * 0) (by omega) ?_
          rintro t res c ⟨cR, ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsigt, hslott, hsvt, hstr, hcyr⟩, _, rfl⟩ _
          exact ⟨htpc, hrl1, hrl2, ht25, htebuf,
            hregs_s_s3.trans hrt (by decide) (by decide),
            hhigh_s_s3.trans hht,
            fun hn a ha => (hnt hn a ha).trans (hnone_s_s3 hn a ha),
            hsig_s_s3.trans hsigt,
            fun idx hidx hout => (hslot_s_s3 idx hidx (fun h => by have := hout h; omega)).trans (hslott idx hidx hout),
            hsvt,
            by simp only [ExecCost.add]; omega,
            by simp only [ExecCost.add]; omega⟩))).conseq (m₂ := 3100 * (rem + 1)) (by omega) ?_
    rintro t res c ⟨s1, ans, c1, c23, ⟨_, _, _, _, _, _, _, hc1⟩, _,
      ⟨s2, r0, c2, c3, ⟨_, _, _, _, _, _, _, _, _, _, _, hst0, hcy0⟩, _,
        ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsigt, hslott, hsvt, hstr, hcyr⟩, _, rfl⟩, _, rfl⟩ _
    exact ⟨htpc, hrl1, hrl2, ht25, htebuf, hrt, hht, hnt, hsigt, hslott, hsvt,
      by rw [hc1]; simp only [ExecCost.add]; omega,
      by rw [hc1]; simp only [ExecCost.add]; omega⟩

/-- Copy loop `hbt_cp` (`rel 107..112`): copies `rem` 64-bit words from `EBUF + 8*done` to `HBUF + 16 + 8*done`. -/
private theorem hbtCopyLoop_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase) :
    ∀ (rem done : Nat) (s : MachineState),
      1 ≤ rem → done + rem ≤ 46 →
      s.pc = base + BitVec.ofNat 64 (4 * 107) →
      s.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * done) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) →
      s.getReg .x29 = BitVec.ofNat 64 (8 * rem) →
      ∃ t : MachineState,
        Steps image s (6 * rem) (6 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 113) ∧
        t.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + rem)) ∧
        (∀ j < rem, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + j))) =
          s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * (done + j)))) ∧
        RegsPreserved [.x7, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1010 + 8 * done, 0x1010 + 8 * (done + rem))] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro done s _ hbound hpc hx7 hx28 hx29
    have hsub := lay.seg4_sub 24 6 (by decide)
    have haSrc : (ADDR_EBUF + BitVec.ofNat 64 (8 * done)).toNat = 0x2800 + 8 * done := by
      simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have haDst : (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)).toNat = 0x1010 + 8 * done := by
      simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hobl : hbtSymLeafCp.res.obligs s := by
      simp only [Result.obligs, hbtSymLeafCp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx7, hx28, BitVec.add_zero]
      refine ⟨accessValid_of_nat _ 8 (by rw [haDst]; unfold MEMORY_BYTES; omega) (by rw [haDst]; omega),
        accessValid_of_nat _ 8 (by rw [haSrc]; unfold MEMORY_BYTES; omega) (by rw [haSrc]; omega)⟩
    have hst1 := symRun_reloc hbtSymLeafCp hbtIndepLeafCp hsub s hpc hobl
    have hcp_st : hbtSymLeafCp.res.steps = 6 := rfl
    have hcp_cy : hbtSymLeafCp.res.cycles = 6 := rfl
    set s1 := hbtSymLeafCp.res.st.toState s (hbtSymLeafCp.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 107) - 0x1000#64))
    have hregs1 : RegsPreserved [.x7, .x28, .x29, .x30] s s1 := SymState.regsPreserved hbtPresLeafCp s _
    have hmem1 : MemEqOutside [(0x1010 + 8 * done, 0x1010 + 8 * (done + 1))] s s1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h1 := ha (0x1010 + 8 * done, 0x1010 + 8 * (done + 1)) (by simp)
      simp only [hbtSymLeafCp.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; simp only [Addr.eval, E.eval, hx28, BitVec.add_zero]; intro heq; rw [heq, haDst] at h1; omega
    have hs1_wrote : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) =
        s.getMem (ADDR_EBUF + BitVec.ofNat 64 (8 * done)) := by
      simp [s1, SymState.toState_getMem, hbtSymLeafCp.res, memEval, Addr.eval, E.eval, hx7, hx28]
    have hs1_29 : s1.getReg .x29 = BitVec.ofNat 64 (8 * rem') := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval, hx29]
      have := bv_ofNat_add_neg8 (n := 8 * (rem' + 1)) (by omega) (by omega)
      simpa [show 8 * (rem' + 1) - 8 = 8 * rem' by omega] using this
    have hs1_7 : s1.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval, hx7]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        show 8 * done + 8 = 8 * (done + 1) by omega]
    have hs1_28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafCp.res, RegFile.get, E.eval, BinOp.eval, hx28]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        show 16 + 8 * done + 8 = 16 + 8 * (done + 1) by omega]
    have hrem_sub : BitVec.ofNat 64 (8 * (rem' + 1)) + 0xfffffffffffffff8#64 = BitVec.ofNat 64 (8 * rem') := by
      have := bv_ofNat_add_neg8 (n := 8 * (rem' + 1)) (by omega) (by omega)
      simpa [show 8 * (rem' + 1) - 8 = 8 * rem' by omega] using this
    cases rem' with
    | zero =>
      refine ⟨s1, Steps.of_eq hst1 (by omega) (by omega), ?_, hs1_28, ?_, hregs1, hmem1⟩
      · simp only [s1, SymState.toState_pc, hbtSymLeafCp.res, E.eval, CmpOp.eval, BinOp.eval, hx29,
          hrem_sub, Nat.mul_zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 107 6
      · intro j hj; have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_wrote
    | succ rem'' =>
      have hne0 : BitVec.ofNat 64 (8 * (rem'' + 1)) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        rw [bv_ofNat_toNat_small (by omega)] at this; simp at this
      have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 107) := by
        simp only [s1, SymState.toState_pc, hbtSymLeafCp.res, E.eval, CmpOp.eval, BinOp.eval, hx29,
          hrem_sub, bne_iff_ne.mpr hne0, ↓reduceIte]
        have := bv_reloc_sub base 107 0 (by decide) (by decide)
        simpa using this
      obtain ⟨t, hst2, htpc, ht28, htwrote, hregs2, hmem2⟩ :=
        ih (done + 1) s1 (by omega) (by omega) hpc1 hs1_7 hs1_28 hs1_29
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by rw [hcp_st]; omega) (by rw [hcp_cy]; omega), htpc,
        by rwa [show done + 1 + (rem'' + 1) = done + (rem'' + 1 + 1) by omega] at ht28,
        ?_, hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), ?_⟩
      · intro j hj
        cases j with
        | zero =>
          simp only [Nat.add_zero]
          rw [hmem2 _ (fun r hr => by simp at hr; rw [hr]; left; rw [haDst]; omega), hs1_wrote]
        | succ j' =>
          have h1 := htwrote j' (by omega)
          rw [show done + 1 + j' = done + (j' + 1) by omega] at h1
          rw [h1, hmem1 _ (fun r hr => by
            simp at hr; rw [hr]; right
            simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
      · intro a ha
        have h1 := ha (0x1010 + 8 * done, 0x1010 + 8 * (done + (rem'' + 1 + 1))) (by simp)
        rw [hmem2 a (fun r hr => by simp at hr; rw [hr]; omega),
          hmem1 a (fun r hr => by simp at hr; rw [hr]; omega)]

/-- Zero-pad loop `hbt_zp` (`rel 116..118`): zeros `rem` 64-bit words from `HBUF + 16 + 8*done` up to `0x1180`. -/
private theorem hbtZeroPadLoop_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase) :
    ∀ (rem done : Nat) (s : MachineState),
      1 ≤ rem → done + rem = 46 →
      s.pc = base + BitVec.ofNat 64 (4 * 116) →
      s.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) →
      s.getReg .x29 = 0x1180#64 →
      ∃ t : MachineState,
        Steps image s (3 * rem) (3 * rem) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 119) ∧
        (∀ j < rem, t.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + j))) = 0#64) ∧
        RegsPreserved [.x28] s t ∧
        MemEqOutside [(0x1010 + 8 * done, 0x1180)] s t := by
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ rem' ih =>
    intro done s _ hsum hpc hx28 hx29
    have hsub := lay.seg4_sub 33 3 (by decide)
    have haDst : (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)).toNat = 0x1010 + 8 * done := by
      simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hobl : hbtSymLeafZp.res.obligs s := by
      simp only [Result.obligs, hbtSymLeafZp.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx28, BitVec.add_zero]
      exact accessValid_of_nat _ 8 (by rw [haDst]; unfold MEMORY_BYTES; omega) (by rw [haDst]; omega)
    have hst1 := symRun_reloc hbtSymLeafZp hbtIndepLeafZp hsub s hpc hobl
    have hzp_st : hbtSymLeafZp.res.steps = 3 := rfl
    have hzp_cy : hbtSymLeafZp.res.cycles = 3 := rfl
    set s1 := hbtSymLeafZp.res.st.toState s (hbtSymLeafZp.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 116) - 0x1000#64))
    have hregs1 : RegsPreserved [.x28] s s1 := SymState.regsPreserved hbtPresLeafZp s _
    have hmem1 : MemEqOutside [(0x1010 + 8 * done, 0x1010 + 8 * (done + 1))] s s1 := by
      apply SymState.memEqOutside s _
      intro kv hkv a ha
      have h1 := ha (0x1010 + 8 * done, 0x1010 + 8 * (done + 1)) (by simp)
      simp only [hbtSymLeafZp.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl; simp only [Addr.eval, E.eval, hx28, BitVec.add_zero]; intro heq; rw [heq, haDst] at h1; omega
    have hs1_wrote : s1.getMem (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done)) = 0#64 := by
      simp [s1, SymState.toState_getMem, hbtSymLeafZp.res, memEval, Addr.eval, E.eval, hx28]
    have hs1_28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (done + 1)) := by
      simp only [s1, SymState.toState_getReg, hbtSymLeafZp.res, RegFile.get, E.eval, BinOp.eval, hx28]
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        show 16 + 8 * done + 8 = 16 + 8 * (done + 1) by omega]
    have hult : BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * done) + 8#64) 0x1180#64 = decide (rem' ≠ 0) := by
      rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add,
        show ADDR_HBUF = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add,
        show (0x1180#64 : Word) = BitVec.ofNat 64 0x1180 from rfl, bv_ofNat_ult_small (by omega) (by decide)]
      by_cases h0 : rem' = 0 <;> simp [h0] <;> omega
    cases rem' with
    | zero =>
      refine ⟨s1, Steps.of_eq hst1 (by omega) (by omega), ?_, ?_, hregs1, fun a ha => hmem1 a (fun r hr => by
        simp at hr; rw [hr]; have := ha (0x1010 + 8 * done, 0x1180) (by simp); omega)⟩
      · simp only [s1, SymState.toState_pc, hbtSymLeafZp.res, E.eval, CmpOp.eval, BinOp.eval, hx28, hx29,
          hult, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 116 3
      · intro j hj; have hj0 : j = 0 := by omega
        subst hj0; simpa using hs1_wrote
    | succ rem'' =>
      have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 116) := by
        simp only [s1, SymState.toState_pc, hbtSymLeafZp.res, E.eval, CmpOp.eval, BinOp.eval, hx28, hx29,
          hult, ne_eq, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, not_false_eq_true, decide_true, ↓reduceIte]
        have := bv_reloc_sub base 116 0 (by decide) (by decide)
        simpa using this
      obtain ⟨t, hst2, htpc, htwrote, hregs2, hmem2⟩ :=
        ih (done + 1) s1 (by omega) (by omega) hpc1 hs1_28 (by rw [hregs1 .x29 (by decide), hx29])
      refine ⟨t, Steps.of_eq (hst1.trans hst2) (by rw [hzp_st]; omega) (by rw [hzp_cy]; omega), htpc, ?_,
        hregs1.trans hregs2 (fun _ h => h) (fun _ h => h), fun a ha => by
          have h1 := ha (0x1010 + 8 * done, 0x1180) (by simp)
          rw [hmem2 a (fun r hr => by simp at hr; rw [hr]; omega),
            hmem1 a (fun r hr => by simp at hr; rw [hr]; omega)]⟩
      intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        rw [hmem2 _ (fun r hr => by simp at hr; rw [hr]; left; rw [haDst]; omega), hs1_wrote]
      | succ j' =>
        have h1 := htwrote j' (by omega)
        rwa [show done + 1 + j' = done + (j' + 1) by omega] at h1

/-- Finalize one HT leaf (`rel 93..132` → `rel 133`) lockstep-simulating `hQuery (wireWotsLeaf ...)`. -/
private theorem hbtLeafHash_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (layer tree leaf L : Nat) (endpoints : List Node)
    (hl : layer < 4) (hlf : leaf < 4096) (hL1 : 1 ≤ L) (hL2 : L ≤ 23) (hlen : endpoints.length = L)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 93))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (hiMaskOf endpoints))
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 L)
    (hebuf : ∀ i < L,
      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i)) = nodeLo0 (endpoints.getD i 0) ∧
      s.getMem (ADDR_EBUF + BitVec.ofNat 64 (16 * i + 8)) = nodeLo1 (endpoints.getD i 0)) :
    SimRun image s (hQuery (wireWotsLeaf layer tree leaf endpoints)) 450
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 133) ∧
        t.getReg .x14 = nodeLo0 (ansNode ans) ∧
        t.getReg .x15 = nodeLo1 (ansNode ans) ∧
        (t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (nz (htNarrow layer 0) (ansNode ans))) ∧
          t.getReg .x17 = hiMask (htNarrow layer 0)) ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x17, .x24, .x25, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220)] s t ∧
        cost.steps ≤ 450 ∧ cost.cycles ≤ 1225) := by
  have hsubHdr := lay.seg4_sub 10 14 (by decide)
  have hsubZpSet := lay.seg4_sub 30 3 (by decide)
  have hsubPre := lay.seg4_sub 36 5 (by decide)
  have hsubPost := lay.seg4_sub 42 8 (by decide)
  have hoblHdr : hbtSymLeafHdr.res.obligs s := by
    simp [Result.obligs, hbtSymLeafHdr.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
  have hstHdr := symRun_reloc hbtSymLeafHdr hbtIndepLeafHdr hsubHdr s hpc hoblHdr
  set s1 := hbtSymLeafHdr.res.st.toState s (hbtSymLeafHdr.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 93) - 0x1000#64))
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 107) := by
    simp only [s1, SymState.toState_pc, hbtSymLeafHdr.res, E.eval]; exact bv_reloc_idx base 93 14
  have hregsHdr : RegsPreserved [.x5, .x6, .x7, .x28, .x29] s s1 := SymState.regsPreserved hbtPresLeafHdr s _
  have hmemHdr : MemEqOutside [(0x1000, 0x1010)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h1 := ha (0x1000, 0x1010) (by simp)
    simp only [hbtSymLeafHdr.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl <;> (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hs1_hdr0 : s1.getMem ADDR_HBUF = packHdr0 TAG_CIRCUIT KIND_WOTS_LEAF layer leaf 0 0 (hiMaskOf endpoints) := by
    simp only [s1, SymState.toState_getMem, hbtSymLeafHdr.res, memEval, Addr.eval, E.eval, BinOp.eval,
      ADDR_HBUF, hs1, hs6, hs9, show (0x1000#64 : Word) ≠ 0x1008#64 by decide, ↓reduceIte]
    exact packHdr0_wotsLeaf layer leaf endpoints hl hlf (by omega)
  have hs1_hdr1 : s1.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 tree := by
    simp [s1, SymState.toState_getMem, hbtSymLeafHdr.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2]
  have hs1_x6 : s1.getReg .x6 = ADDR_HBUF := by simp [s1, hbtSymLeafHdr.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_x7 : s1.getReg .x7 = ADDR_EBUF + BitVec.ofNat 64 (8 * 0) := by
    simp [s1, hbtSymLeafHdr.res, RegFile.get, E.eval, ADDR_EBUF]
  have hs1_x28 : s1.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * 0) := by
    simp [s1, hbtSymLeafHdr.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs1_x29 : s1.getReg .x29 = BitVec.ofNat 64 (8 * (2 * L)) := by
    simp only [s1, SymState.toState_getReg, hbtSymLeafHdr.res, RegFile.get, E.eval, BinOp.eval, hs10]
    change BitVec.ofNat 64 L <<< 4 = _; rw [bv_ofNat_shl]; congr 1; omega
  obtain ⟨s2, hstCp, hpc2, hs2_28, hs2_cp, hregsCp, hmemCp⟩ :=
    hbtCopyLoop_spec lay (2 * L) 0 s1 (by omega) (by omega) hpc1 hs1_x7 hs1_x28 hs1_x29
  have hstZpSet := symRun_reloc hbtSymLeafZpSet hbtIndepLeafZpSet hsubZpSet s2 hpc2 trivial
  set s3 := hbtSymLeafZpSet.res.st.toState s2 (hbtSymLeafZpSet.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 113) - 0x1000#64))
  have hregsZpSet : RegsPreserved [.x11, .x29] s2 s3 := SymState.regsPreserved hbtPresLeafZpSet s2 _
  have hmemZpSet : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil hbtMemNilLeafZpSet s2 _
  have hs3_29 : s3.getReg .x29 = 0x1180#64 := by
    simp only [s3, SymState.toState_getReg, hbtSymLeafZpSet.res, RegFile.get, E.eval, BinOp.eval,
      hregsCp .x6 (by decide), hs1_x6, ADDR_HBUF]; decide
  have hs3_28 : s3.getReg .x28 = ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (2 * L)) := by
    rw [hregsZpSet .x28 (by decide), hs2_28]; simp
  have hstZp : ∃ s4, Steps image s3 (3 * (46 - 2 * L)) (3 * (46 - 2 * L)) s4 ∧
      s4.pc = base + BitVec.ofNat 64 (4 * 119) ∧
      (∀ w, 2 + 2 * L ≤ w → w < 48 → s4.getMem (ADDR_HBUF + BitVec.ofNat 64 (8 * w)) = 0#64) ∧
      RegsPreserved [.x28] s3 s4 ∧
      MemEqOutside [(0x1010 + 8 * (2 * L), 0x1180)] s3 s4 := by
    have hult_set : BitVec.ult (ADDR_HBUF + BitVec.ofNat 64 (16 + 8 * (2 * L))) 0x1180#64 = decide (2 * L < 46) := by
      rw [show ADDR_HBUF = BitVec.ofNat 64 0x1000 from rfl, bv_ofNat_add,
        show (0x1180#64 : Word) = BitVec.ofNat 64 0x1180 from rfl, bv_ofNat_ult_small (by omega) (by decide)]
      by_cases hlt : 2 * L < 46 <;> simp [hlt] <;> omega
    by_cases hL23 : 2 * L = 46
    · have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 119) := by
        simp only [s3, SymState.toState_pc, hbtSymLeafZpSet.res, E.eval, CmpOp.eval, BinOp.eval,
          hs2_28, hregsCp .x6 (by decide), hs1_x6, Nat.zero_add,
          show (ADDR_HBUF + 0x180#64 : Word) = 0x1180#64 by decide, hult_set,
          show ¬ (2 * L < 46) by omega, decide_false, Bool.not_false, ↓reduceIte]
        exact bv_reloc_idx base 113 6
      refine ⟨s3, by rw [show 46 - 2 * L = 0 by omega]; exact Steps.refl s3, hpc3,
        fun w hw1 hw2 => by omega, RegsPreserved.refl _ s3, MemEqOutside.refl _ s3⟩
    · have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 116) := by
        simp only [s3, SymState.toState_pc, hbtSymLeafZpSet.res, E.eval, CmpOp.eval, BinOp.eval,
          hs2_28, hregsCp .x6 (by decide), hs1_x6, Nat.zero_add,
          show (ADDR_HBUF + 0x180#64 : Word) = 0x1180#64 by decide, hult_set,
          show 2 * L < 46 by omega, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 113 3
      obtain ⟨s4, hst4, hpc4, hzero, hregs4, hmem4⟩ :=
        hbtZeroPadLoop_spec lay (46 - 2 * L) (2 * L) s3 (by omega) (by omega) hpc3 hs3_28 hs3_29
      refine ⟨s4, hst4, hpc4, fun w hw1 hw2 => ?_, hregs4, hmem4⟩
      have h1 := hzero (w - (2 + 2 * L)) (by omega)
      rwa [show 16 + 8 * (2 * L + (w - (2 + 2 * L))) = 8 * w by omega] at h1
  obtain ⟨s4, hst4, hpc4, hs4_zero, hregs4, hmem4⟩ := hstZp
  have hstPre := symRun_reloc hbtSymLeafPre hbtIndepLeafPre hsubPre s4 hpc4 trivial
  set s5 := hbtSymLeafPre.res.st.toState s4 (hbtSymLeafPre.res.pc.eval s4 + (base + BitVec.ofNat 64 (4 * 119) - 0x1000#64))
  have hpc5 : s5.pc = base + BitVec.ofNat 64 (4 * 124) := by
    simp only [s5, SymState.toState_pc, hbtSymLeafPre.res, E.eval]; exact bv_reloc_idx base 119 5
  have hregsPre : RegsPreserved [.x5, .x10, .x11, .x12] s4 s5 := SymState.regsPreserved hbtPresLeafPre s4 _
  have hmemPre : ∀ a, s5.getMem a = s4.getMem a := SymState.memEq_of_nil hbtMemNilLeafPre s4 _
  have hfEc : fetch image s5 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at lay.hSeg4 41 _ hbtSeg4_41 s5 (by rw [hpc5, BitVec.add_assoc, bv_ofNat_add]), decode_ecall]
  have hs5_5 : s5.getReg .x5 = 0#64 := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval]
  have hs5_10 : s5.getReg .x10 = ADDR_HBUF := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs5_11 : s5.getReg .x11 = BitVec.ofNat 64 (64 * 6) := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval]
  have hs5_12 : s5.getReg .x12 = ADDR_HOUT := by simp [s5, hbtSymLeafPre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hval : hashArgumentsValid s5 = true :=
    hashArgumentsValid_of s5 ADDR_HBUF ADDR_HOUT 6 hs5_10 hs5_11 hs5_12 (by decide)
      (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput s5 = wireWotsLeaf layer tree leaf endpoints := by
    rw [hashInput_eq_mkQuery s5 ADDR_HBUF 6 (by decide) hs5_10 hs5_11 (by decide) (by decide)]
    unfold wireWotsLeaf wireCircuit
    apply mkQuery_congr; intro w hw
    rw [hmemPre]
    by_cases hw0 : w = 0
    · subst hw0; simp only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ↓reduceIte]
      rw [hmem4 _ (fun r hr => by simp at hr; rw [hr]; left; simp [ADDR_HBUF]; omega), hmemZpSet,
        hmemCp _ (fun r hr => by simp at hr; rw [hr]; left; simp [ADDR_HBUF]), hs1_hdr0]
    · by_cases hw1 : w = 1
      · subst hw1; simp only [hw0, ↓reduceIte]
        rw [hmem4 _ (fun r hr => by simp at hr; rw [hr]; left; simp [ADDR_HBUF]; omega), hmemZpSet,
          hmemCp _ (fun r hr => by simp at hr; rw [hr]; left; simp [ADDR_HBUF]), hs1_hdr1]
      · simp only [hw0, hw1, ↓reduceIte, nodesPayloadWord]
        by_cases hlt : w < 2 + 2 * L
        · have hj : w - 2 < 2 * L := by omega
          have hi : (w - 2) / 2 < L := by omega
          rw [hmem4 _ (fun r hr => by
            simp at hr; rw [hr]; left; simp only [ADDR_HBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega),
            hmemZpSet]
          have hcp := hs2_cp (w - 2) hj
          rw [show 16 + 8 * (0 + (w - 2)) = 8 * w by omega, Nat.zero_add] at hcp
          rw [hcp, hmemHdr _ (fun r hr => by
            simp at hr; rw [hr]; right; simp only [ADDR_EBUF, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)]
          have he := hebuf ((w - 2) / 2) hi
          have hget : endpoints[(w - 2) / 2]? = some (endpoints.getD ((w - 2) / 2) 0) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
          rw [hget]
          by_cases hev : (w - 2) % 2 = 0
          · simp only [hev, ↓reduceIte]
            rw [show 8 * (w - 2) = 16 * ((w - 2) / 2) by omega, he.1]
          · simp only [hev, ↓reduceIte]
            rw [show 8 * (w - 2) = 16 * ((w - 2) / 2) + 8 by omega, he.2]
        · rw [hs4_zero w (by omega) hw, List.getElem?_eq_none (by omega)]; rfl
  have hst_0_5 : Steps image s (14 + 6 * (2 * L) + 3 + 3 * (46 - 2 * L) + 5)
      (14 + 6 * (2 * L) + 3 + 3 * (46 - 2 * L) + 5) s5 :=
    Steps.of_eq ((((hstHdr.trans hstCp).trans hstZpSet).trans hst4).trans hstPre) rfl rfl
  have hPreHash := SimRun.steps_then hst_0_5 (SimRun.of_hash hfEc hs5_5 hval hq)
  rw [← bind_pure (hQuery (wireWotsLeaf layer tree leaf endpoints))]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 8)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = base + BitVec.ofNat 64 (4 * 133) ∧
      t.getReg .x14 = nodeLo0 (ansNode ans) ∧
      t.getReg .x15 = nodeLo1 (ansNode ans) ∧
      (t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (nz (htNarrow layer 0) (ansNode ans))) ∧
        t.getReg .x17 = hiMask (htNarrow layer 0)) ∧
      t.getReg .x24 = 0#64 ∧
      t.getReg .x25 = BitVec.ofNat 64 leaf ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x17, .x24, .x25, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220)] s t ∧
      c₂ = ⟨8, 8, 0, 0⟩)
    hPreHash (fun sHash ans _ ⟨_, ⟨hsH_eq, _⟩, _, _⟩ _ => by
      subst hsH_eq
      have hpcH : (writeHash s5 ans).pc = base + BitVec.ofNat 64 (4 * 125) := by
        rw [writeHash_pc, hpc5, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 124) + 4#64 = BitVec.ofNat 64 (4 * 125) by decide]
      have hoblPost : hbtSymLeafPost.res.obligs (writeHash s5 ans) := by
        simp [Result.obligs, hbtSymLeafPost.res, Oblig.all, Oblig.holds]
      have hstPost : Steps image (writeHash s5 ans) 8 8 _ :=
        Steps.of_eq (symRun_reloc hbtSymLeafPost hbtIndepLeafPost hsubPost (writeHash s5 ans) hpcH hoblPost) rfl rfl
      have hw := writeHash_getMem_words s5 ans
      rw [hs5_12] at hw
      have hregs_0_5 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30] s s5 :=
        ((((hregsHdr.mono (by decide)).trans (hregsCp.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsZpSet.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregs4.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsPre.mono (by decide)) (fun _ h => h) (fun _ h => h)
      refine (SimRun.of_steps_val ans hstPost).conseq le_rfl ?_
      rintro t a' c₂ ⟨rfl, ha', rfl⟩ _
      set pcPost := hbtSymLeafPost.res.pc.eval (writeHash s5 ans) + (base + BitVec.ofNat 64 (4 * 125) - 0x1000#64)
      have hregsPost : RegsPreserved [.x6, .x14, .x15, .x16, .x17, .x24, .x25] (writeHash s5 ans) (hbtSymLeafPost.res.st.toState (writeHash s5 ans) pcPost) :=
        SymState.regsPreserved hbtPresLeafPost (writeHash s5 ans) pcPost
      have hmemPost : ∀ a, (hbtSymLeafPost.res.st.toState (writeHash s5 ans) pcPost).getMem a = (writeHash s5 ans).getMem a :=
        SymState.memEq_of_nil hbtMemNilLeafPost (writeHash s5 ans) pcPost
      refine ⟨ha', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simp only [SymState.toState_pc, hbtSymLeafPost.res, E.eval]; exact bv_reloc_idx base 125 8
      · simp only [SymState.toState_getReg, hbtSymLeafPost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1200#64 : Word) = ADDR_HOUT from rfl, hw.1, nodeLo0_ansNode]
      · simp only [SymState.toState_getReg, hbtSymLeafPost.res, RegFile.get, E.eval, BinOp.eval]
        rw [show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, hw.2.1, nodeLo1_ansNode]
      · have hx9 : (writeHash s5 ans).getReg .x9 = BitVec.ofNat 64 layer := by
          rw [writeHash_getReg, hregs_0_5 .x9 (by decide), hs1]
        refine ⟨?_, ?_⟩
        · simp only [SymState.toState_getReg, hbtSymLeafPost.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx9]
          rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by decide, hw.2.2.1, ← nodeHiBit_nz_and, ← hiMask_leaf layer hl]
          rfl
        · simp only [SymState.toState_getReg, hbtSymLeafPost.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hx9]
          rw [← hiMask_leaf layer hl]; rfl
      · simp [hbtSymLeafPost.res, RegFile.get, E.eval]
      · simp only [SymState.toState_getReg, hbtSymLeafPost.res, RegFile.get, E.eval, writeHash_getReg,
          hregs_0_5 .x22 (by decide), hs6]
      · exact ((hregs_0_5.mono (by decide)).trans (writeHash_regsPreserved _ s5 ans) (fun _ h => h) (fun _ h => h)).trans
          (hregsPost.mono (by decide)) (fun _ h => h) (fun _ h => h)
      · intro a ha
        have ha1 := ha (0x1000, 0x1180) (by simp)
        have ha2 := ha (0x1200, 0x1220) (by simp)
        rw [hmemPost a, writeHash_getMem_ne s5 ans a
          (by rw [hs5_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs5_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs5_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs5_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2),
          hmemPre a,
          hmem4 a (fun r hr => by simp at hr; rw [hr]; omega), hmemZpSet a,
          hmemCp a (fun r hr => by simp at hr; rw [hr]; omega),
          hmemHdr a (fun r hr => by simp at hr; rw [hr]; omega)])).conseq (m₂ := 450) (by omega) ?_
  rintro t ans c ⟨_, _, c₁, c₂, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨rfl, hpc', h14, h15, h16, h24, h25, hr, hm, rfl⟩, _, rfl⟩ _
  exact ⟨hpc', h14, h15, h16, h24, h25, hr, hm,
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add, blocks_wireWotsLeaf, ORACLE_QUERY_RISCV_CYCLES]; omega⟩

/-- Complete HT leaf computation (`rel 9..132` → `rel 133`) lockstep-simulating `Scheme.leafM`. -/
private theorem hbtLeaf_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (skSeed : BitVec 128) (layer tree leaf sigBase : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (sp : Word)
    (hl : layer < 4) (hlf : leaf < 4096)
    (htl_lt : ∀ x, targetLeaf = some x → x < 4096)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x2e00 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hnarC : targetLeaf = some leaf → ∀ ci < htL layer, sigNarrow (sigBase + ci) = false)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 9))
    (hsp : s.getReg .x2 = sp - 48#64)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs4 : s.getReg .x20 = targetLeafWord targetLeaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL layer))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 (htW layer - 1))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (hsave : targetLeaf = some leaf →
      sigBase + htL layer ≤ TOTAL_NODES ∧
      (SigHiZeroRange sigBase (sigBase + htL layer) s ∧ TabsAt s) ∧
      ∃ vf, saveV = some vf ∧ ∀ ci < htL layer, vf ci ≤ htW layer - 1 ∧
        (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) :
    SimRun image s
      (leafM skSeed layer tree leaf (leafSaveV targetLeaf saveV leaf)) 38000
      (fun t res cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 133) ∧
        res.2.length = (if targetLeaf = some leaf then htL layer else 0) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        (t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧ t.getReg .x17 = hiMask (htNarrow layer 0) ∧
          (htNarrow layer 0 = true → nodeHi res.1 = false)) ∧
        t.getReg .x22 = BitVec.ofNat 64 leaf ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        RegsPreserved hbtBodyClob s t ∧
        HighMemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220), (0x2800, 0x2970), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s t ∧
        (targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a) ∧
        SigPreservedOutside sigBase (sigBase + htL layer) s t ∧
        (∀ idx < TOTAL_NODES, (targetLeaf = some leaf → idx < sigBase ∨ sigBase + htL layer ≤ idx) → SigSlotEq s t idx) ∧
        (targetLeaf = some leaf → ∀ ci < htL layer, SigNodeAt t (sigBase + ci) (res.2.getD ci 0)) ∧
        cost.steps ≤ 38000 ∧ cost.cycles ≤ 287000) := by
  have hL1 : 1 ≤ htL layer := htL_ge_1 layer
  have hL2 : htL layer ≤ 23 := htL_le_23 layer
  have hms : htW layer - 1 ≤ 79 := htW_sub1_le_79 layer
  have hnp : 1 ≤ (htL layer + 1) / 2 ∧ (htL layer + 1) / 2 ≤ 12 := by omega
  have hsubInit := lay.seg0_sub 9 2 (by decide)
  have hstInit := symRun_reloc hbtSymLeafInit hbtIndepLeafInit hsubInit s hpc trivial
  have hinit_steps : hbtSymLeafInit.res.steps = 2 := rfl
  have hinit_cyc : hbtSymLeafInit.res.cycles = 2 := rfl
  set s1 := hbtSymLeafInit.res.st.toState s (hbtSymLeafInit.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 9) - 0x1000#64))
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 11) := by
    simp only [s1, SymState.toState_pc, hbtSymLeafInit.res, E.eval]; exact bv_reloc_idx base 9 2
  have hregsInit : RegsPreserved [.x24, .x25] s s1 := SymState.regsPreserved hbtPresLeafInit s _
  have hmemInit : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilLeafInit s _
  have hpairs := hbtPairLoop_spec lay skSeed layer tree leaf (htL layer) (htW layer - 1) sigBase targetLeaf saveV sp
    hl hlf hL1 hL2 hms htl_lt hsp_al hsp_lo hsp_hi hnarC ((htL layer + 1) / 2) 0 [] [] s1 (by omega)
    (by rw [if_neg (by omega)]; rfl) (by simp)
    (by rw [if_neg (by omega)]; exact hpc1)
    (by rw [hregsInit .x2 (by decide), hsp]) (by rw [hregsInit .x9 (by decide), hs1])
    (by rw [hregsInit .x18 (by decide), hs2]) (by rw [hregsInit .x20 (by decide), hs4])
    (by rw [hregsInit .x21 (by decide), hs5]) (by rw [hregsInit .x22 (by decide), hs6])
    (by simp [s1, hbtSymLeafInit.res, RegFile.get, E.eval])
    (by simp [s1, hbtSymLeafInit.res, RegFile.get, E.eval, hiMaskOf])
    (by rw [hregsInit .x26 (by decide), hs10]) (by rw [hregsInit .x27 (by decide), hs11])
    (by rw [hmemInit, hsk0]) (by rw [hmemInit, hsk1]) (by intro i hi; cases hi)
    (fun h => by
      obtain ⟨hsb, ⟨hhz, htabS⟩, vf, hvf, hdigs⟩ := hsave h
      refine ⟨hsb, ⟨TabsAt.of_eq hmemInit htabS, fun ci _ hci => ?_⟩, (fun ci hci => by cases hci), vf, hvf, fun ci hci =>
        ⟨(hdigs ci hci).1, by unfold MachineState.getByte; rw [hmemInit]; exact (hdigs ci hci).2⟩⟩
      unfold MachineState.getByte; rw [hmemInit]
      exact hhz (sigBase + ci) (by omega) (by omega) (by omega) (hnarC h ci hci))
  unfold leafM
  dsimp only
  refine (SimRun.bind (SimRun.steps_then (Steps.of_eq hstInit hinit_steps hinit_cyc) hpairs)
    (fun s2 pRes c1 ⟨c1', ⟨hs2_pc, hlen1, hlen2, hs2_25, hs2_ebuf, hregsP, hhighP, hnoneP, hsigP, hslotP, hsvP, hstP, hcyP⟩, _, _⟩ _ => by
      have hlh := hbtLeafHash_spec lay layer tree leaf (htL layer) pRes.1 hl hlf hL1 hL2 hlen1 s2 hs2_pc
        (by rw [hregsP .x9 (by decide), hregsInit .x9 (by decide), hs1])
        (by rw [hregsP .x18 (by decide), hregsInit .x18 (by decide), hs2])
        (by rw [hregsP .x22 (by decide), hregsInit .x22 (by decide), hs6])
        hs2_25
        (by rw [hregsP .x26 (by decide), hregsInit .x26 (by decide), hs10])
        hs2_ebuf
      exact hlh.map (fun a => (nz (htNarrow layer 0) (ansNode a), pRes.2)))).conseq (m₂ := 38000) (by omega) ?_
  rintro t res c ⟨s2, pRes, c1, c2, ⟨c1', ⟨_, _, hlen2, _, _, hregsP, hhighP, hnoneP, hsigP, hslotP, hsvP, hstP, hcyP⟩, _, rfl⟩, _,
    ⟨a, ⟨htpc, h14, h15, h16, h24, h25, hregsL, hmemL, hstL, hcyL⟩, rfl⟩, _, rfl⟩ _
  have hlowL : ∀ addr : Word, addr.toNat < 0x1000 → t.getMem addr = s2.getMem addr := fun addr ha =>
    hmemL addr (fun r hr => by left; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
  refine ⟨htpc, hlen2, by rw [h14, nodeLo0_nz], by rw [h15, nodeLo1_nz],
    ⟨h16.1, h16.2, fun hn => by rw [nodeHi_nz, hn]; rfl⟩,
    by rw [hregsL .x22 (by decide), hregsP .x22 (by decide), hregsInit .x22 (by decide), hs6],
    h24, h25,
    ((hregsInit.mono (by decide)).trans (hregsP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregsL.mono (by decide)) (fun _ h => h) (fun _ h => h),
    ((HighMemEqOutside.of_eq hmemInit).trans (hhighP.mono (fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact ⟨(0x1000, 0x1180), by simp, le_rfl, by omega⟩
      · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩
      · exact ⟨(0x2800, 0x2970), by simp, le_rfl, le_rfl⟩
      · exact ⟨(0x2a00, 0x2a10), by simp, le_rfl, le_rfl⟩
      · exact ⟨(sp.toNat - 8, sp.toNat), by simp, le_rfl, le_rfl⟩))).trans
      ((HighMemEqOutside.of_memEqOutside hmemL).mono (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ⟨(0x1000, 0x1180), by simp, le_rfl, le_rfl⟩
        · exact ⟨(0x1200, 0x1220), by simp, le_rfl, le_rfl⟩)),
    fun hn addr ha => by rw [hlowL addr ha, hnoneP hn addr ha, hmemInit addr],
    ((SigPreservedOutside.of_low_eq (fun addr _ => hmemInit addr)).trans hsigP).trans (SigPreservedOutside.of_low_eq hlowL),
    fun idx hidx hout => ((SigSlotEq.of_eq hmemInit idx).trans (hslotP idx hidx hout)).trans
      (SigSlotEq.of_memEqOutside hmemL (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide) hidx),
    fun h ci hci => (SigSlotEq.of_memEqOutside hmemL (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide)
      (by obtain ⟨hsb, _, _⟩ := hsave h; omega)).sigNodeAt (hsvP h ci hci),
    by simp only [ExecCost.add]; omega,
    by simp only [ExecCost.add]; omega⟩

/-! ============================================================================
    SECTION 4: Climb, Auth-Save, Push, Merge, and Post-Order Subtree Induction
    ============================================================================ -/

private theorem two_mul_xor_one (n : Nat) : (2 * n) ^^^ 1 = 2 * n + 1 := by
  apply Nat.eq_of_testBit_eq; intro i
  cases i with
  | zero => simp [Nat.testBit_xor, Nat.testBit_zero]
  | succ i' =>
    have hgt : 1 < 2 ^ (i' + 1) := Nat.one_lt_pow (Nat.succ_ne_zero _) (by decide : 1 < 2)
    rw [Nat.testBit_xor, show Nat.testBit 1 (i' + 1) = false by
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hgt],
      Bool.xor_false, Nat.testBit_succ, Nat.testBit_succ]
    congr 1; omega

private theorem two_mul_add_one_xor_one (n : Nat) : (2 * n + 1) ^^^ 1 = 2 * n := by
  rw [← two_mul_xor_one, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem nat_xor_one_ne (n : Nat) : n ^^^ 1 ≠ n := by
  intro h
  have hb := congrArg (fun x => Nat.testBit x 0) h
  rw [Nat.testBit_xor, show Nat.testBit 1 0 = true from rfl] at hb
  cases h0 : Nat.testBit n 0 <;> simp [h0] at hb

private theorem nat_xor_one_symm {a b : Nat} (h : a = b ^^^ 1) : b = a ^^^ 1 := by
  rw [h, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem bv_ofNat_xor_one (a : Nat) :
    BitVec.ofNat 64 a ^^^ 1#64 = BitVec.ofNat 64 (a ^^^ 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, BitVec.getLsbD_one, Nat.testBit_xor,
    hi, decide_true, Bool.true_and]

/-- Auth-node check and conditional `write_sig_node` (`rel 133..140` → `rel 141`). -/
private theorem hbtAuthCheck_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (layer height h nodeIdx sigBase : Nat) (targetLeaf : Option Nat) (nd : Node)
    (hh1 : 1 ≤ height) (hh2 : height ≤ 10) (hh : h ≤ height) (hni : nodeIdx < 4096)
    (htl_lt : ∀ tl, targetLeaf = some tl → tl < 2 ^ height)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 133))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs4 : s.getReg .x20 = targetLeafWord targetLeaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 nodeIdx)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL layer))
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd))
    (htab : ∀ tl, targetLeaf = some tl → TabsAt s)
    (hsave : ∀ tl, targetLeaf = some tl → h < height → nodeIdx = (tl / 2 ^ h) ^^^ 1 →
      sigBase + htL layer + h < TOTAL_NODES ∧
      (sigNarrow (sigBase + htL layer + h) = false →
        (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos (sigBase + htL layer + h) / 8))).getLsbD
          (hiPos (sigBase + htL layer + h) % 8) = false) ∧
      (sigNarrow (sigBase + htL layer + h) = true → nodeHi nd = false)) :
    ∃ (k : Nat) (t : MachineState),
      Steps image s k k t ∧ k ≤ 24 ∧
      t.pc = base + BitVec.ofNat 64 (4 * 141) ∧
      RegsPreserved [.x1, .x5, .x6, .x7, .x10, .x28] s t ∧
      HighMemEqOutside [] s t ∧
      TStackPreservedFrom 0 s t ∧
      (targetLeaf = none → ∀ a : Word, a.toNat < 0x1000 → t.getMem a = s.getMem a) ∧
      SigPreservedOutside sigBase (sigBase + htL layer + height) s t ∧
      (∀ idx < TOTAL_NODES,
        (∀ tl, targetLeaf = some tl → h < height → nodeIdx = (tl / 2 ^ h) ^^^ 1 →
          idx ≠ sigBase + htL layer + h) → SigSlotEq s t idx) ∧
      (∀ tl, targetLeaf = some tl → h < height → nodeIdx = (tl / 2 ^ h) ^^^ 1 →
        SigNodeAt t (sigBase + htL layer + h) nd) := by
  have hsubC0 := lay.seg4_sub 50 1 (by decide)
  have hsubC1 := lay.seg4_sub 51 1 (by decide)
  have hsubC2 := lay.seg4_sub 52 3 (by decide)
  have hsubAP := lay.seg4_sub 55 2 (by decide)
  have hstC0 := symRun_reloc hbtSymClimb0 hbtIndepClimb0 hsubC0 s hpc trivial
  set s1 := hbtSymClimb0.res.st.toState s (hbtSymClimb0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 133) - 0x1000#64))
  have hregsC0 : RegsPreserved [] s s1 := SymState.regsPreserved hbtPresClimb0 s _
  have hmemC0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilClimb0 s _
  cases targetLeaf with
  | none =>
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 141) := by
      simp only [s1, SymState.toState_pc, hbtSymClimb0.res, E.eval, CmpOp.eval, hs4, targetLeafWord,
        show BitVec.slt 0xffffffffffffffff#64 0#64 = true by decide, ↓reduceIte]
      exact bv_reloc_idx base 133 8
    exact ⟨1, s1, hstC0, by omega, hpc1, hregsC0.mono (by simp), HighMemEqOutside.of_eq hmemC0,
      TStackPreservedFrom.of_eq hmemC0, fun _ a _ => hmemC0 a,
      SigPreservedOutside.of_low_eq (fun a _ => hmemC0 a),
      fun idx _ _ => SigSlotEq.of_eq hmemC0 idx, fun _ h _ _ => nomatch h⟩
  | some tl =>
    have htl_pow : tl < 2 ^ height := htl_lt tl rfl
    have htl_small : tl < 1024 := lt_of_lt_of_le htl_pow (Nat.pow_le_pow_right (by decide) hh2)
    have hnslt0 : BitVec.slt (BitVec.ofNat 64 tl) 0#64 = false := by
      rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt_small (by omega) (by decide)]; simp
    have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 134) := by
      simp only [s1, SymState.toState_pc, hbtSymClimb0.res, E.eval, CmpOp.eval, hs4, targetLeafWord,
        hnslt0, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_idx base 133 1
    have hstC1 : Steps image s1 1 1 _ := Steps.of_eq (symRun_reloc hbtSymClimb1 hbtIndepClimb1 hsubC1 s1 hpc1 trivial) rfl rfl
    set s2 := hbtSymClimb1.res.st.toState s1 (hbtSymClimb1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 134) - 0x1000#64))
    have hregsC1 : RegsPreserved [] s1 s2 := SymState.regsPreserved hbtPresClimb1 s1 _
    have hmemC1 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil hbtMemNilClimb1 s1 _ a).trans (hmemC0 a)
    have hslt_h : BitVec.slt (BitVec.ofNat 64 h) (BitVec.ofNat 64 height) = decide (h < height) :=
      bv_ofNat_slt_small (by omega) (by omega)
    by_cases hlt : h < height
    · have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 135) := by
        simp only [s2, SymState.toState_pc, hbtSymClimb1.res, E.eval, CmpOp.eval,
          hregsC0 .x24 (by simp), hregsC0 .x19 (by simp), hs8, hs3, hslt_h, hlt, decide_true,
          Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 134 1
      have hstC2 : Steps image s2 3 3 _ := Steps.of_eq (symRun_reloc hbtSymClimb2 hbtIndepClimb2 hsubC2 s2 hpc2 trivial) rfl rfl
      set s3 := hbtSymClimb2.res.st.toState s2 (hbtSymClimb2.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 135) - 0x1000#64))
      have hregsC2 : RegsPreserved [.x5] s2 s3 := SymState.regsPreserved hbtPresClimb2 s2 _
      have hmemC2 : ∀ a, s3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil hbtMemNilClimb2 s2 _ a).trans (hmemC1 a)
      have hsib_expr : (BitVec.ofNat 64 tl >>> ((BitVec.ofNat 64 h).toNat % 64)) ^^^ 1#64 =
          BitVec.ofNat 64 ((tl / 2 ^ h) ^^^ 1) := by
        rw [bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega : h < 64),
          bv_ofNat_shr (by omega), bv_ofNat_xor_one]
      have hsib_lt : (tl / 2 ^ h) ^^^ 1 < 4096 := by
        have hd : tl / 2 ^ h < 1024 := lt_of_le_of_lt (Nat.div_le_self _ _) htl_small
        have : (tl / 2 ^ h) ^^^ 1 ≤ tl / 2 ^ h + 1 := by
          rcases Nat.mod_two_eq_zero_or_one (tl / 2 ^ h) with hm | hm
          · have hx : tl / 2 ^ h = 2 * ((tl / 2 ^ h) / 2) := by omega
            rw [hx, two_mul_xor_one]
          · have hx : tl / 2 ^ h = 2 * ((tl / 2 ^ h) / 2) + 1 := by omega
            rw [hx, two_mul_add_one_xor_one]; omega
        omega
      by_cases hmatch : nodeIdx = (tl / 2 ^ h) ^^^ 1
      · -- MATCH: write auth node to `sigBase + htL layer + h`!
        obtain ⟨hidx, hhi0, hndN⟩ := hsave tl rfl hlt hmatch
        have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 138) := by
          simp only [s3, SymState.toState_pc, hbtSymClimb2.res, E.eval, CmpOp.eval, BinOp.eval,
            hregsC1 .x25 (by simp), hregsC0 .x25 (by simp), hs9,
            hregsC1 .x20 (by simp), hregsC0 .x20 (by simp), hs4, targetLeafWord,
            hregsC1 .x24 (by simp), hregsC0 .x24 (by simp), hs8, hsib_expr, hmatch,
            bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_idx base 135 3
        have hstAP : Steps image s3 2 2 _ := Steps.of_eq (symRun_reloc hbtSymAuthPre hbtIndepAuthPre hsubAP s3 hpc3 trivial) rfl rfl
        set s4 := hbtSymAuthPre.res.st.toState s3 (hbtSymAuthPre.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 138) - 0x1000#64))
        have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 140) := by
          simp only [s4, SymState.toState_pc, hbtSymAuthPre.res, E.eval]; exact bv_reloc_idx base 138 2
        have hregsAP : RegsPreserved [.x10] s3 s4 := SymState.regsPreserved hbtPresAuthPre s3 _
        have hmemAP : ∀ a, s4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil hbtMemNilAuthPre s3 _ a).trans (hmemC2 a)
        have hregs_0_4 : RegsPreserved [.x5, .x10] s s4 :=
          (((hregsC0.mono (by simp)).trans (hregsC1.mono (by simp)) (fun _ h => h) (fun _ h => h)).trans
            (hregsC2.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
            (hregsAP.mono (by decide)) (fun _ h => h) (fun _ h => h)
        have hstCall := lay.hCallWSN2 s4 hpc4
        set s5 := (s4.setReg .x1 (base + BitVec.ofNat 64 (4 * 141))).setPC wsnBase
        have hregs_4_5 : RegsPreserved [.x1] s4 s5 :=
          (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
        have hmem_s5 : ∀ a, s5.getMem a = s.getMem a := fun a => hmemAP a
        obtain ⟨t, hstWsn, htpc, hregsWsn, hlo0, hlo1, hbit, hbyte⟩ :=
          writeSigNode_spec lay.hWriteSig (sigBase + htL layer + h) hidx nd s5 rfl
            (by rw [hregs_4_5 .x10 (by decide)]
                simp only [s4, SymState.toState_getReg, hbtSymAuthPre.res, RegFile.get, E.eval, BinOp.eval,
                  hregsC2 .x21 (by decide), hregsC1 .x21 (by simp), hregsC0 .x21 (by simp), hs5,
                  hregsC2 .x26 (by decide), hregsC1 .x26 (by simp), hregsC0 .x26 (by simp), hs10,
                  hregsC2 .x24 (by decide), hregsC1 .x24 (by simp), hregsC0 .x24 (by simp), hs8]
                rw [bv_ofNat_add, bv_ofNat_add])
            (by rw [hregs_4_5 .x14 (by decide), hregs_0_4 .x14 (by decide), ha4])
            (by rw [hregs_4_5 .x15 (by decide), hregs_0_4 .x15 (by decide), ha5])
            (by rw [hregs_4_5 .x16 (by decide), hregs_0_4 .x16 (by decide), ha6])
            (TabsAt.of_eq hmem_s5 (htab tl rfl)) hndN
        have htpc' : t.pc = base + BitVec.ofNat 64 (4 * 141) := by
          rw [htpc]; change ((s4.setReg .x1 _).setPC _).getReg .x1 &&& ~~~1#64 = _
          rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]
          exact bv_add_align4 base lay.hBaseAl 141
        have hstC0' : Steps image s 1 1 s1 := Steps.of_eq hstC0 rfl rfl
        have hsteps : Steps image s ((if nodeHi nd then 14 else 6) + 8) ((if nodeHi nd then 14 else 6) + 8) t :=
          Steps.of_eq (((((hstC0'.trans hstC1).trans hstC2).trans hstAP).trans hstCall).trans hstWsn)
            (by omega) (by omega)
        have hhi0_s5 : sigNarrow (sigBase + htL layer + h) = false →
            (s5.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos (sigBase + htL layer + h) / 8))).getLsbD
            (hiPos (sigBase + htL layer + h) % 8) = false := fun hw => by
          unfold MachineState.getByte; rw [hmem_s5]; exact hhi0 hw
        refine ⟨(if nodeHi nd then 14 else 6) + 8, t, hsteps, by split_ifs <;> omega, htpc',
          ((hregs_0_4.mono (by decide)).trans (hregs_4_5.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
            (hregsWsn.mono (by decide)) (fun _ h => h) (fun _ h => h),
          (HighMemEqOutside.of_eq hmem_s5).trans (HighMemEqOutside.of_writeSigNode hidx hbyte),
          (TStackPreservedFrom.of_eq hmem_s5).trans (TStackPreservedFrom.of_writeSigNode hidx hbyte),
          (fun hnone _ _ => nomatch hnone),
          (SigPreservedOutside.of_low_eq (fun a _ => hmem_s5 a)).trans
            (HbtMemFrame.of_writeSigNode (sp := 0x3000#64) (tl := tl) (lo := sigBase) (hi := sigBase + htL layer + height)
              hidx (by omega) (by omega) hndN hbit hbyte).2.2,
          fun idx' hidx' hne' => (SigSlotEq.of_eq hmem_s5 idx').trans
            (SigSlotEq.of_writeSigNode hidx hidx' (hne' tl rfl hlt hmatch) hndN hbit hbyte),
          fun tl' htl' _ _ => by
            injection htl' with heq; subst heq
            exact ⟨hlo0, hlo1, fun hw => by rw [hbit (hiPos (sigBase + htL layer + h) % 8) (Nat.mod_lt _ (by decide)), if_pos rfl, hhi0_s5 hw, Bool.false_or], hndN⟩⟩
      · -- NO MATCH: branch at `Climb2` to `rel 141`
        have hne_bv : BitVec.ofNat 64 nodeIdx ≠ BitVec.ofNat 64 ((tl / 2 ^ h) ^^^ 1) := by
          intro heq; apply hmatch
          have := congrArg BitVec.toNat heq
          rwa [bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this
        have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 141) := by
          simp only [s3, SymState.toState_pc, hbtSymClimb2.res, E.eval, CmpOp.eval, BinOp.eval,
            hregsC1 .x25 (by simp), hregsC0 .x25 (by simp), hs9,
            hregsC1 .x20 (by simp), hregsC0 .x20 (by simp), hs4, targetLeafWord,
            hregsC1 .x24 (by simp), hregsC0 .x24 (by simp), hs8, hsib_expr,
            bne_iff_ne.mpr hne_bv, ↓reduceIte]
          exact bv_reloc_idx base 135 6
        have hstC0' : Steps image s 1 1 s1 := Steps.of_eq hstC0 rfl rfl
        exact ⟨5, s3, Steps.of_eq ((hstC0'.trans hstC1).trans hstC2) rfl rfl, by omega, hpc3,
          ((hregsC0.mono (by simp)).trans (hregsC1.mono (by simp)) (fun _ h => h) (fun _ h => h)).trans
            (hregsC2.mono (by decide)) (fun _ h => h) (fun _ h => h),
          HighMemEqOutside.of_eq hmemC2, TStackPreservedFrom.of_eq hmemC2,
          (fun hnone _ _ => nomatch hnone),
          SigPreservedOutside.of_low_eq (fun a _ => hmemC2 a),
          fun idx _ _ => SigSlotEq.of_eq hmemC2 idx,
          fun tl' htl' _ hmeq => by injection htl' with heq; subst heq; exact absurd hmeq hmatch⟩
    · -- `h = height`: branch at `Climb1` to `rel 141`
      have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 141) := by
        simp only [s2, SymState.toState_pc, hbtSymClimb1.res, E.eval, CmpOp.eval,
          hregsC0 .x24 (by simp), hregsC0 .x19 (by simp), hs8, hs3, hslt_h, hlt, decide_false,
          Bool.not_false, ↓reduceIte]
        exact bv_reloc_idx base 134 7
      have hstC0' : Steps image s 1 1 s1 := Steps.of_eq hstC0 rfl rfl
      exact ⟨2, s2, Steps.of_eq (hstC0'.trans hstC1) rfl rfl, by omega, hpc2,
        ((hregsC0.mono (by simp)).trans (hregsC1.mono (by simp)) (fun _ h => h) (fun _ h => h)),
        HighMemEqOutside.of_eq hmemC1, TStackPreservedFrom.of_eq hmemC1,
        (fun hnone _ _ => nomatch hnone),
        SigPreservedOutside.of_low_eq (fun a _ => hmemC1 a),
        fun idx _ _ => SigSlotEq.of_eq hmemC1 idx,
        fun _ _ hlt' _ => absurd hlt' hlt⟩

/-- Push left subtree root onto `TSTACK[h]` and advance `s6` to next leaf (`rel 141..151` + `194..195` → `9`). -/
private theorem hbtPushNext_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (height h baseIdx leaf : Nat) (nd : Node)
    (hh1 : 1 ≤ height) (hh2 : height ≤ 10) (hlt : h < height)
    (hbi : 2 * baseIdx < 4096) (hlf_next : leaf + 1 < 2 ^ height)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 141))
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs7 : s.getReg .x23 = BitVec.ofNat 64 (2 ^ height))
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * baseIdx))
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ t : MachineState,
      Steps image s 13 13 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 9) ∧
      t.getReg .x22 = BitVec.ofNat 64 (leaf + 1) ∧
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)) = nodeLo0 nd ∧
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)) = nodeLo1 nd ∧
      t.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)) = BitVec.ofNat 64 (nodeHiBit nd) ∧
      RegsPreserved [.x5, .x6, .x22] s t ∧
      MemEqOutside [(0x1600 + 32 * h, 0x1600 + 32 * h + 24)] s t := by
  have hsubNA0 := lay.seg5_sub 0 1 (by decide)
  have hsubNA1 := lay.seg5_sub 1 2 (by decide)
  have hsubPush := lay.seg5_sub 3 8 (by decide)
  have hsubNext := lay.seg5_sub 53 2 (by decide)
  have hstNA0 := symRun_reloc hbtSymNoAuth0 hbtIndepNoAuth0 hsubNA0 s hpc trivial
  set s1 := hbtSymNoAuth0.res.st.toState s (hbtSymNoAuth0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 141) - 0x1000#64))
  have hne_h : BitVec.ofNat 64 h ≠ BitVec.ofNat 64 height := by
    intro heq; have := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this; omega
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 142) := by
    simp only [s1, SymState.toState_pc, hbtSymNoAuth0.res, E.eval, CmpOp.eval, hs8, hs3,
      beq_false_of_ne hne_h, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base 141 1
  have hregsNA0 : RegsPreserved [] s s1 := SymState.regsPreserved hbtPresNoAuth0 s _
  have hmemNA0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilNoAuth0 s _
  have hstNA1 := symRun_reloc hbtSymNoAuth1 hbtIndepNoAuth1 hsubNA1 s1 hpc1 trivial
  set s2 := hbtSymNoAuth1.res.st.toState s1 (hbtSymNoAuth1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 142) - 0x1000#64))
  have heven : (BitVec.ofNat 64 (2 * baseIdx) &&& 1#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)]
    change (2 * baseIdx &&& 1) = 0; rw [Nat.and_one_is_mod]; omega
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 144) := by
    simp only [s2, SymState.toState_pc, hbtSymNoAuth1.res, E.eval, CmpOp.eval, BinOp.eval,
      hregsNA0 .x25 (by simp), hs9, heven, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base 142 2
  have hregsNA1 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved hbtPresNoAuth1 s1 _
  have hmemNA1 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil hbtMemNilNoAuth1 s1 _ a).trans (hmemNA0 a)
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hts0 : BitVec.ofNat 64 h <<< 5 + 0x1600#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h) := by
    rw [bv_ofNat_shl, BitVec.add_comm, show ADDR_TSTACK = 0x1600#64 from rfl]; congr 2; omega
  have hts8 : BitVec.ofNat 64 h <<< 5 + 0x1608#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8) := by
    rw [show (0x1608#64 : Word) = 0x1600#64 + 8#64 by decide, ← BitVec.add_assoc, hts0,
      BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
  have hts16 : BitVec.ofNat 64 h <<< 5 + 0x1610#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16) := by
    rw [show (0x1610#64 : Word) = 0x1600#64 + 16#64 by decide, ← BitVec.add_assoc, hts0,
      BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
  have hn0 : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)).toNat = 0x1600 + 32 * h := by
    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn8 : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)).toNat = 0x1600 + 32 * h + 8 := by
    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn16 : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)).toNat = 0x1600 + 32 * h + 16 := by
    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hs2_24 : s2.getReg .x24 = BitVec.ofNat 64 h := by rw [hregsNA1 .x24 (by decide), hregsNA0 .x24 (by simp), hs8]
  have hoblPush : hbtSymPush.res.obligs s2 := by
    simp only [Result.obligs, hbtSymPush.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs2_24, hsh5, hts0, hts8, hts16]
    exact ⟨accessValid_of_nat _ 8 (by rw [hn16]; unfold MEMORY_BYTES; omega) (by rw [hn16]; omega),
      accessValid_of_nat _ 8 (by rw [hn8]; unfold MEMORY_BYTES; omega) (by rw [hn8]; omega),
      accessValid_of_nat _ 8 (by rw [hn0]; unfold MEMORY_BYTES; omega) (by rw [hn0]; omega)⟩
  have hstPush := symRun_reloc hbtSymPush hbtIndepPush hsubPush s2 hpc2 hoblPush
  set s3 := hbtSymPush.res.st.toState s2 (hbtSymPush.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 144) - 0x1000#64))
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 194) := by
    simp only [s3, SymState.toState_pc, hbtSymPush.res, E.eval]; exact bv_reloc_idx base 144 50
  have hregsPush : RegsPreserved [.x5, .x6] s2 s3 := SymState.regsPreserved hbtPresPush s2 _
  have hmemPush : MemEqOutside [(0x1600 + 32 * h, 0x1600 + 32 * h + 24)] s2 s3 := by
    apply SymState.memEqOutside s2 _
    intro kv hkv a ha; have h1 := ha (0x1600 + 32 * h, 0x1600 + 32 * h + 24) (by simp)
    simp only [hbtSymPush.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl
    · simp only [Addr.eval, E.eval, BinOp.eval, hs2_24, hsh5, hts16]; intro heq; rw [heq, hn16] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hs2_24, hsh5, hts8]; intro heq; rw [heq, hn8] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hs2_24, hsh5, hts0]; intro heq; rw [heq, hn0] at h1; omega
  have hstNext := symRun_reloc hbtSymNextLeaf hbtIndepNextLeaf hsubNext s3 hpc3 trivial
  set t := hbtSymNextLeaf.res.st.toState s3 (hbtSymNextLeaf.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 194) - 0x1000#64))
  have hregsNext : RegsPreserved [.x22] s3 t := SymState.regsPreserved hbtPresNextLeaf s3 _
  have hmemNext : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil hbtMemNilNextLeaf s3 _
  have h2pow_lt : 2 ^ height ≤ 1024 := Nat.pow_le_pow_right (by decide) hh2
  have hs3_22 : s3.getReg .x22 = BitVec.ofNat 64 leaf := by
    rw [hregsPush .x22 (by decide), hregsNA1 .x22 (by decide), hregsNA0 .x22 (by simp), hs6]
  have hs3_23 : s3.getReg .x23 = BitVec.ofNat 64 (2 ^ height) := by
    rw [hregsPush .x23 (by decide), hregsNA1 .x23 (by decide), hregsNA0 .x23 (by simp), hs7]
  have hslt_next : BitVec.slt (BitVec.ofNat 64 leaf + 1#64) (BitVec.ofNat 64 (2 ^ height)) = true := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add,
      bv_ofNat_slt_small (by omega) (by omega)]; exact decide_eq_true hlf_next
  have hne0_16 : ADDR_TSTACK + BitVec.ofNat 64 (32 * h) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16) := by
    intro heq; have := congrArg BitVec.toNat heq; rw [hn0, hn16] at this; omega
  have hne0_8 : ADDR_TSTACK + BitVec.ofNat 64 (32 * h) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8) := by
    intro heq; have := congrArg BitVec.toNat heq; rw [hn0, hn8] at this; omega
  have hne8_16 : ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16) := by
    intro heq; have := congrArg BitVec.toNat heq; rw [hn8, hn16] at this; omega
  refine ⟨t, Steps.of_eq (((hstNA0.trans hstNA1).trans hstPush).trans hstNext) rfl rfl, ?_, ?_, ?_, ?_, ?_,
    (((hregsNA0.mono (by simp)).trans (hregsNA1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregsPush.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
      (hregsNext.mono (by decide)) (fun _ h => h) (fun _ h => h),
    fun a ha => by rw [hmemNext a, hmemPush a ha, hmemNA1 a]⟩
  · simp only [t, SymState.toState_pc, hbtSymNextLeaf.res, E.eval, CmpOp.eval, BinOp.eval,
      hs3_22, hs3_23, hslt_next, ↓reduceIte]
    have := bv_reloc_sub base 194 185 (by decide) (by decide)
    simpa using this
  · simp only [t, SymState.toState_getReg, hbtSymNextLeaf.res, RegFile.get, E.eval, BinOp.eval, hs3_22]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
  · rw [hmemNext]; simp only [s3, SymState.toState_getMem, hbtSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs2_24, hsh5, hts0, hts8, hts16, hne0_16, hne0_8, ↓reduceIte]
    rw [hregsNA1 .x14 (by decide), hregsNA0 .x14 (by simp), ha4]
  · rw [hmemNext]; simp only [s3, SymState.toState_getMem, hbtSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs2_24, hsh5, hts8, hts16, hne8_16, ↓reduceIte]
    rw [hregsNA1 .x15 (by decide), hregsNA0 .x15 (by simp), ha5]
  · rw [hmemNext]; simp only [s3, SymState.toState_getMem, hbtSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs2_24, hsh5, hts16, ↓reduceIte]
    rw [hregsNA1 .x16 (by decide), hregsNA0 .x16 (by simp), ha6]

/-- Pop left sibling from `TSTACK[h]` and merge with right child (`rel 141..143` + `152..193` → `133`)
    lockstep-simulating `hQuery (wireH layer tree baseIdx h left right)`. -/
private theorem hbtMerge_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (layer tree height h baseIdx : Nat) (left right : Node)
    (hl : layer < 4) (hh1 : 1 ≤ height) (hh2 : height ≤ 10) (hlt : h < height)
    (hbi : 2 * baseIdx + 1 < 4096)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 141))
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 h)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 (2 * baseIdx + 1))
    (ha4 : s.getReg .x14 = nodeLo0 right)
    (ha5 : s.getReg .x15 = nodeLo1 right)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right))
    (ha7 : s.getReg .x17 = hiMask (htNarrow layer h))
    (ht0 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)) = nodeLo0 left)
    (ht8 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)) = nodeLo1 left)
    (ht16 : s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)) = BitVec.ofNat 64 (nodeHiBit left)) :
    SimRun image s (hQuery (wireH layer tree baseIdx h left right)) 45
      (fun t ans cost =>
        t.pc = base + BitVec.ofNat 64 (4 * 133) ∧
        t.getReg .x14 = nodeLo0 (nz (htNarrow layer (h + 1)) (ansNode ans)) ∧
        t.getReg .x15 = nodeLo1 (nz (htNarrow layer (h + 1)) (ansNode ans)) ∧
        (t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (nz (htNarrow layer (h + 1)) (ansNode ans))) ∧
          t.getReg .x17 = hiMask (htNarrow layer (h + 1))) ∧
        t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x17, .x24, .x25, .x28, .x29, .x30] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
        cost = ⟨45, 174, 1, 1⟩) := by
  have hsubNA0 := lay.seg5_sub 0 1 (by decide)
  have hsubNA1 := lay.seg5_sub 1 2 (by decide)
  have hsubMP := lay.seg5_sub 11 33 (by decide)
  have hsubPost := lay.seg5_sub 45 8 (by decide)
  have hstNA0 := symRun_reloc hbtSymNoAuth0 hbtIndepNoAuth0 hsubNA0 s hpc trivial
  set s1 := hbtSymNoAuth0.res.st.toState s (hbtSymNoAuth0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 141) - 0x1000#64))
  have hne_h : BitVec.ofNat 64 h ≠ BitVec.ofNat 64 height := by
    intro heq; have := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_small (by omega), bv_ofNat_toNat_small (by omega)] at this; omega
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 142) := by
    simp only [s1, SymState.toState_pc, hbtSymNoAuth0.res, E.eval, CmpOp.eval, hs8, hs3,
      beq_false_of_ne hne_h, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_idx base 141 1
  have hregsNA0 : RegsPreserved [] s s1 := SymState.regsPreserved hbtPresNoAuth0 s _
  have hmemNA0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil hbtMemNilNoAuth0 s _
  have hstNA1 := symRun_reloc hbtSymNoAuth1 hbtIndepNoAuth1 hsubNA1 s1 hpc1 trivial
  set s2 := hbtSymNoAuth1.res.st.toState s1 (hbtSymNoAuth1.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 142) - 0x1000#64))
  have hodd : (BitVec.ofNat 64 (2 * baseIdx + 1) &&& 1#64) = 1#64 := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, bv_ofNat_toNat_small (by omega)]
    change (2 * baseIdx + 1 &&& 1) = 1; rw [Nat.and_one_is_mod]; omega
  have hpc2 : s2.pc = base + BitVec.ofNat 64 (4 * 152) := by
    simp only [s2, SymState.toState_pc, hbtSymNoAuth1.res, E.eval, CmpOp.eval, BinOp.eval,
      hregsNA0 .x25 (by simp), hs9, hodd, show (1#64 != 0#64) = true by decide, ↓reduceIte]
    exact bv_reloc_idx base 142 10
  have hregsNA1 : RegsPreserved [.x5] s1 s2 := SymState.regsPreserved hbtPresNoAuth1 s1 _
  have hmemNA1 : ∀ a, s2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil hbtMemNilNoAuth1 s1 _ a).trans (hmemNA0 a)
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hts0 : BitVec.ofNat 64 h <<< 5 + 0x1600#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h) := by
    rw [bv_ofNat_shl, BitVec.add_comm, show ADDR_TSTACK = 0x1600#64 from rfl]; congr 2; omega
  have hts8 : BitVec.ofNat 64 h <<< 5 + 0x1608#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8) := by
    rw [show (0x1608#64 : Word) = 0x1600#64 + 8#64 by decide, ← BitVec.add_assoc, hts0,
      BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
  have hts16 : BitVec.ofNat 64 h <<< 5 + 0x1610#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16) := by
    rw [show (0x1610#64 : Word) = 0x1600#64 + 16#64 by decide, ← BitVec.add_assoc, hts0,
      BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
  have hn0 : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)).toNat = 0x1600 + 32 * h := by
    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn8 : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)).toNat = 0x1600 + 32 * h + 8 := by
    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn16 : (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)).toNat = 0x1600 + 32 * h + 16 := by
    simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hs2_24 : s2.getReg .x24 = BitVec.ofNat 64 h := by rw [hregsNA1 .x24 (by decide), hregsNA0 .x24 (by simp), hs8]
  have hoblMP : hbtSymMergePre.res.obligs s2 := by
    simp only [Result.obligs, hbtSymMergePre.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs2_24, hsh5, hts0, hts8, hts16]
    have h0 : accessValid (ADDR_TSTACK + BitVec.ofNat 64 (32 * h)) 8 = true :=
      accessValid_of_nat _ 8 (by rw [hn0]; unfold MEMORY_BYTES; omega) (by rw [hn0]; omega)
    have h8 : accessValid (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 8)) 8 = true :=
      accessValid_of_nat _ 8 (by rw [hn8]; unfold MEMORY_BYTES; omega) (by rw [hn8]; omega)
    have h16 : accessValid (ADDR_TSTACK + BitVec.ofNat 64 (32 * h + 16)) 8 = true :=
      accessValid_of_nat _ 8 (by rw [hn16]; unfold MEMORY_BYTES; omega) (by rw [hn16]; omega)
    simp [h0, h8, h16]
  have hstMP := symRun_reloc hbtSymMergePre hbtIndepMergePre hsubMP s2 hpc2 hoblMP
  set s3 := hbtSymMergePre.res.st.toState s2 (hbtSymMergePre.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 152) - 0x1000#64))
  have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 185) := by
    simp only [s3, SymState.toState_pc, hbtSymMergePre.res, E.eval]; exact bv_reloc_idx base 152 33
  have hregsMP : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x25, .x28, .x29, .x30] s2 s3 :=
    SymState.regsPreserved hbtPresMergePre s2 _
  have hmemMP : MemEqOutside [(0x1000, 0x1040)] s2 s3 := by
    apply SymState.memEqOutside s2 _
    intro kv hkv a ha; have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [hbtSymMergePre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, BinOp.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hfEc : fetch image s3 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at lay.hSeg5 44 _ hbtSeg5_44 s3 (by rw [hpc3, BitVec.add_assoc, bv_ofNat_add]), decode_ecall]
  have hs3_5 : s3.getReg .x5 = 0#64 := by simp [s3, hbtSymMergePre.res, RegFile.get, E.eval]
  have hs3_10 : s3.getReg .x10 = ADDR_HBUF := by simp [s3, hbtSymMergePre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs3_11 : s3.getReg .x11 = BitVec.ofNat 64 (64 * 1) := by simp [s3, hbtSymMergePre.res, RegFile.get, E.eval]
  have hs3_12 : s3.getReg .x12 = ADDR_HOUT := by simp [s3, hbtSymMergePre.res, RegFile.get, E.eval, ADDR_HOUT]
  have hval : hashArgumentsValid s3 = true :=
    hashArgumentsValid_of s3 ADDR_HBUF ADDR_HOUT 1 hs3_10 hs3_11 hs3_12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 layer := by rw [hregsNA1 .x9 (by decide), hregsNA0 .x9 (by simp), hs1]
  have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 tree := by rw [hregsNA1 .x18 (by decide), hregsNA0 .x18 (by simp), hs2]
  have hs2_25 : s2.getReg .x25 = BitVec.ofNat 64 (2 * baseIdx + 1) := by rw [hregsNA1 .x25 (by decide), hregsNA0 .x25 (by simp), hs9]
  have hs2_14 : s2.getReg .x14 = nodeLo0 right := by rw [hregsNA1 .x14 (by decide), hregsNA0 .x14 (by simp), ha4]
  have hs2_15 : s2.getReg .x15 = nodeLo1 right := by rw [hregsNA1 .x15 (by decide), hregsNA0 .x15 (by simp), ha5]
  have hs2_16 : s2.getReg .x16 = BitVec.ofNat 64 (nodeHiBit right) := by rw [hregsNA1 .x16 (by decide), hregsNA0 .x16 (by simp), ha6]
  have hs3_25 : s3.getReg .x25 = BitVec.ofNat 64 baseIdx := by
    simp only [s3, SymState.toState_getReg, hbtSymMergePre.res, RegFile.get, E.eval, BinOp.eval, hs2_25]
    change BitVec.ofNat 64 (2 * baseIdx + 1) >>> 1 = BitVec.ofNat 64 baseIdx
    rw [bv_ofNat_shr (by omega)]; congr 1; omega
  have hq : hashInput s3 = wireH layer tree baseIdx h left right := by
    rw [hashInput_eq_mkQuery s3 ADDR_HBUF 1 le_rfl hs3_10 hs3_11 (by decide) (by decide)]
    unfold wireH wireCircuit
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs2_9, hs2_24, hs2_25, hs2_16, hsh5, hts16, hmemNA1, ht16]
      rw [show (ADDR_HBUF + BitVec.ofNat 64 (8 * 0)) = 0x1000#64 by decide]
      simp only [show (0x1000#64 : Word) ≠ 0x1038#64 by decide, show (0x1000#64 : Word) ≠ 0x1030#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1028#64 by decide, show (0x1000#64 : Word) ≠ 0x1020#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1018#64 by decide, show (0x1000#64 : Word) ≠ 0x1010#64 by decide,
        show (0x1000#64 : Word) ≠ 0x1008#64 by decide, ↓reduceIte]
      have hsh1 : (1#64 : Word).toNat % 64 = 1 := rfl
      have hsh12 : (12#64 : Word).toNat % 64 = 12 := rfl
      have hsh16 : (16#64 : Word).toNat % 64 = 16 := rfl
      have hsh28 : (28#64 : Word).toNat % 64 = 28 := rfl
      have hsh40 : (40#64 : Word).toNat % 64 = 40 := rfl
      have hsh41 : (41#64 : Word).toNat % 64 = 41 := rfl
      rw [hsh1, hsh12, hsh16, hsh28, hsh40, hsh41, bv_ofNat_shr (by omega), show (2 * baseIdx + 1) / 2 ^ 1 = baseIdx by omega]
      exact packHdr0_H_ht layer baseIdx h left right hl (by omega) (by omega)
    · simp [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2_18]
    · simp [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2_24, hsh5, hts0, hmemNA1, ht0, nodesPayloadWord]
    · simp [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2_24, hsh5, hts8, hmemNA1, ht8, nodesPayloadWord]
    · simp [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2_14, nodesPayloadWord]
    · simp [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, hs2_15, nodesPayloadWord]
    · simp [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, nodesPayloadWord]
    · simp [s3, SymState.toState_getMem, hbtSymMergePre.res, memEval, Addr.eval, E.eval, BinOp.eval, ADDR_HBUF, nodesPayloadWord]
  have hPreHash := SimRun.steps_then (Steps.of_eq ((hstNA0.trans hstNA1).trans hstMP) rfl rfl : Steps image s 36 36 s3)
    (SimRun.of_hash hfEc hs3_5 hval hq)
  rw [← bind_pure (hQuery (wireH layer tree baseIdx h left right))]
  refine (SimRun.bind (ideal₂ := fun a => pure a) (m₂ := 8)
    (P₂ := fun _ ans _ t a' c₂ =>
      a' = ans ∧
      t.pc = base + BitVec.ofNat 64 (4 * 133) ∧
      t.getReg .x14 = nodeLo0 (nz (htNarrow layer (h + 1)) (ansNode ans)) ∧
      t.getReg .x15 = nodeLo1 (nz (htNarrow layer (h + 1)) (ansNode ans)) ∧
      (t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (nz (htNarrow layer (h + 1)) (ansNode ans))) ∧
        t.getReg .x17 = hiMask (htNarrow layer (h + 1))) ∧
      t.getReg .x24 = BitVec.ofNat 64 (h + 1) ∧
      t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x16, .x17, .x24, .x25, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] s t ∧
      c₂ = ⟨8, 8, 0, 0⟩)
    hPreHash (fun sHash ans _ ⟨_, ⟨hsH_eq, _⟩, _, _⟩ _ => by
      subst hsH_eq
      have hpcH : (writeHash s3 ans).pc = base + BitVec.ofNat 64 (4 * 186) := by
        rw [writeHash_pc, hpc3, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 185) + 4#64 = BitVec.ofNat 64 (4 * 186) by decide]
      have hoblPost : hbtSymMergePost.res.obligs (writeHash s3 ans) := by
        simp [Result.obligs, hbtSymMergePost.res, Oblig.all, Oblig.holds]
      have hstPost : Steps image (writeHash s3 ans) 8 8 _ :=
        Steps.of_eq (symRun_reloc hbtSymMergePost hbtIndepMergePost hsubPost (writeHash s3 ans) hpcH hoblPost) rfl rfl
      have hw := writeHash_getMem_words s3 ans
      rw [hs3_12] at hw
      refine (SimRun.of_steps_val ans hstPost).conseq le_rfl ?_
      rintro t a' c₂ ⟨rfl, ha', rfl⟩ _
      set pcPost := hbtSymMergePost.res.pc.eval (writeHash s3 ans) + (base + BitVec.ofNat 64 (4 * 186) - 0x1000#64)
      have hregsPost : RegsPreserved [.x6, .x14, .x15, .x16, .x17, .x24] (writeHash s3 ans) (hbtSymMergePost.res.st.toState (writeHash s3 ans) pcPost) :=
        SymState.regsPreserved hbtPresMergePost (writeHash s3 ans) pcPost
      have hmemPost : ∀ a, (hbtSymMergePost.res.st.toState (writeHash s3 ans) pcPost).getMem a = (writeHash s3 ans).getMem a :=
        SymState.memEq_of_nil hbtMemNilMergePost (writeHash s3 ans) pcPost
      refine ⟨ha', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simp only [pcPost, SymState.toState_pc, hbtSymMergePost.res, E.eval]
        have := bv_reloc_sub base 186 53 (by decide) (by decide)
        simpa using this
      · simp only [SymState.toState_getReg, hbtSymMergePost.res, RegFile.get, E.eval, BinOp.eval]
        rw [nodeLo0_nz, show (0x1200#64 : Word) = ADDR_HOUT from rfl, hw.1, nodeLo0_ansNode]
      · simp only [SymState.toState_getReg, hbtSymMergePost.res, RegFile.get, E.eval, BinOp.eval]
        rw [nodeLo1_nz, show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by decide, hw.2.1, nodeLo1_ansNode]
      · have hx17 : (writeHash s3 ans).getReg .x17 = hiMask (htNarrow layer h) := by
          rw [writeHash_getReg, hregsMP .x17 (by decide), hregsNA1 .x17 (by decide), hregsNA0 .x17 (by simp), ha7]
        refine ⟨?_, ?_⟩
        · simp only [SymState.toState_getReg, hbtSymMergePost.res, RegFile.get, E.eval, BinOp.eval, hx17]
          rw [show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by decide, hw.2.2.1, hiMask_xor, ← htNarrow_succ,
            nodeHiBit_nz_and]
        · simp only [SymState.toState_getReg, hbtSymMergePost.res, RegFile.get, E.eval, BinOp.eval, hx17]
          rw [hiMask_xor, ← htNarrow_succ]
      · simp only [SymState.toState_getReg, hbtSymMergePost.res, RegFile.get, E.eval, BinOp.eval,
          writeHash_getReg, hregsMP .x24 (by decide), hs2_24]
        rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_add]
      · rw [hregsPost .x25 (by decide), writeHash_getReg, hs3_25]
      · exact ((((hregsNA0.mono (by simp)).trans (hregsNA1.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (hregsMP.mono (by decide)) (fun _ h => h) (fun _ h => h)).trans
          (writeHash_regsPreserved _ s3 ans) (fun _ h => h) (fun _ h => h)).trans
          (hregsPost.mono (by decide)) (fun _ h => h) (fun _ h => h)
      · intro a ha
        have ha1 := ha (0x1000, 0x1040) (by simp)
        have ha2 := ha (0x1200, 0x1220) (by simp)
        rw [hmemPost a, writeHash_getMem_ne s3 ans a
          (by rw [hs3_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs3_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs3_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2)
          (by rw [hs3_12]; intro h; rw [h] at ha2; simp [ADDR_HOUT] at ha2),
          hmemMP a (fun r hr => by simp at hr; rw [hr]; exact ha1), hmemNA1 a])).conseq (m₂ := 45) (by omega) ?_
  rintro t ans c ⟨_, _, c₁, c₂, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _,
    ⟨rfl, hpc', h14, h15, h16, h24, h25, hr, hm, rfl⟩, _, rfl⟩ _
  exact ⟨hpc', h14, h15, h16, h24, h25, hr, hm,
    by simp [ExecCost.add, blocks_wireH, ORACLE_QUERY_RISCV_CYCLES]⟩

private def treehashMRet (targetLeaf : Option Nat) (k baseIdx : Nat)
    (root : Node) (lRes rRes : Node × List Node × List Node) : Node × List Node × List Node :=
  match targetLeaf with
  | none => (root, [], [])
  | some tl =>
      if tl / 2 ^ k = 2 * baseIdx then (root, lRes.2.1 ++ [rRes.1], lRes.2.2)
      else if tl / 2 ^ k = 2 * baseIdx + 1 then (root, rRes.2.1 ++ [lRes.1], rRes.2.2)
      else (root, [], [])

private theorem getD_append_sing (xs : List Node) (x : Node) (h : Nat) :
    (xs ++ [x]).getD h 0 = if h < xs.length then xs.getD h 0 else if h = xs.length then x else 0 := by
  by_cases h1 : h < xs.length
  · rw [if_pos h1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
  · by_cases h2 : h = xs.length
    · subst h2
      rw [if_neg (lt_irrefl _), if_pos rfl, List.getD_eq_getElem?_getD,
        List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    · have hge : xs.length ≤ h := by omega
      have hsub : h - xs.length = (h - xs.length - 1) + 1 := by omega
      rw [if_neg h1, if_neg h2, List.getD_eq_getElem?_getD,
        List.getElem?_append_right hge, hsub, List.getElem?_cons_succ, List.getElem?_nil, Option.getD_none]

private theorem treehashM_ret_eq (targetLeaf : Option Nat) (k baseIdx : Nat)
    (root : Node) (lRes rRes : Node × List Node × List Node) :
    (match targetLeaf with
      | none => pure (root, [], [])
      | some tl =>
          if tl / 2 ^ k = 2 * baseIdx then pure (root, lRes.2.1 ++ [rRes.1], lRes.2.2)
          else if tl / 2 ^ k = 2 * baseIdx + 1 then pure (root, rRes.2.1 ++ [lRes.1], rRes.2.2)
          else pure (root, [], []) : OracleComp HashSpec (Node × List Node × List Node)) =
    pure (treehashMRet targetLeaf k baseIdx root lRes rRes) := by
  cases targetLeaf with
  | none => rfl
  | some tl => dsimp only [treehashMRet]; split_ifs <;> rfl

/-- Upper bound on RV64IM steps for a height-`k` subtree (`k ≤ 10`). -/
def subtreeMaxSteps : Nat → Nat
  | 0 => 38100
  | k + 1 => 2 * subtreeMaxSteps k + 120

/-- Upper bound on RV64IM cycles for a height-`k` subtree (`k ≤ 10`). -/
def subtreeMaxCycles : Nat → Nat
  | 0 => 287500
  | k + 1 => 2 * subtreeMaxCycles k + 260

/-- Post-order subtree induction (`rel 9` → `rel 141`): lockstep-simulates `Scheme.treehashM`
    on the height-`k` subtree rooted at `(k, baseIdx)`, preserving `TSTACK` slots `≥ k`,
    saved stack frame `[sp - 48, sp - 8)`, and exact per-slot signature invariants. -/
private theorem hbtSubtree_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (skSeed : BitVec 128) (layer tree height sigBase : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat)) (sp : Word)
    (hl : layer < 4) (hh1 : 1 ≤ height) (hh2 : height ≤ 10)
    (htl_lt : ∀ tl, targetLeaf = some tl → tl < 2 ^ height)
    (hsp_al : sp.toNat % 8 = 0) (hsp_lo : 0x2e00 ≤ sp.toNat - 48) (hsp_hi : sp.toNat ≤ MEMORY_BYTES)
    (hnarC : ∀ tl, targetLeaf = some tl → ∀ ci < htL layer, sigNarrow (sigBase + ci) = false)
    (hnarA : ∀ tl, targetLeaf = some tl → ∀ h < height, sigNarrow (sigBase + htL layer + h) = htNarrow layer h) :
    ∀ (k baseIdx : Nat) (s : MachineState),
      k ≤ height → (baseIdx + 1) * 2 ^ k ≤ 2 ^ height →
      s.pc = base + BitVec.ofNat 64 (4 * 9) →
      s.getReg .x2 = sp - 48#64 →
      s.getReg .x9 = BitVec.ofNat 64 layer →
      s.getReg .x18 = BitVec.ofNat 64 tree →
      s.getReg .x19 = BitVec.ofNat 64 height →
      s.getReg .x20 = targetLeafWord targetLeaf →
      s.getReg .x21 = BitVec.ofNat 64 sigBase →
      s.getReg .x22 = BitVec.ofNat 64 (baseIdx * 2 ^ k) →
      s.getReg .x23 = BitVec.ofNat 64 (2 ^ height) →
      s.getReg .x26 = BitVec.ofNat 64 (htL layer) →
      s.getReg .x27 = BitVec.ofNat 64 (htW layer - 1) →
      s.getMem 16#64 = skSeed.extractLsb' 0 64 →
      s.getMem 24#64 = skSeed.extractLsb' 64 64 →
      (∀ tl, targetLeaf = some tl → TabsAt s) →
      (∀ tl, targetLeaf = some tl →
        sigBase + htL layer + height ≤ TOTAL_NODES ∧
        (tl / 2 ^ k = baseIdx → SigHiZeroRange sigBase (sigBase + htL layer + k) s) ∧
        (k < height → tl / 2 ^ k = baseIdx ^^^ 1 → sigNarrow (sigBase + htL layer + k) = false →
          (s.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + hiPos (sigBase + htL layer + k) / 8))).getLsbD
            (hiPos (sigBase + htL layer + k) % 8) = false) ∧
        ∃ vf, saveV = some vf ∧ ∀ ci < htL layer, vf ci ≤ htW layer - 1 ∧
          (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) →
      SimRun image s (treehashM skSeed layer tree targetLeaf saveV k baseIdx) (subtreeMaxSteps k)
        (fun t res cost =>
          t.pc = base + BitVec.ofNat 64 (4 * 141) ∧
          t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ k - 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 k ∧
          t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x14 = nodeLo0 res.1 ∧
          t.getReg .x15 = nodeLo1 res.1 ∧
          (t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧ t.getReg .x17 = hiMask (htNarrow layer k) ∧
            (htNarrow layer k = true → nodeHi res.1 = false)) ∧
          RegsPreserved hbtBodyClob s t ∧
          HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s t ∧
          StackSavedPreserved sp s t ∧
          TStackPreservedFrom k s t ∧
          (∀ tl, targetLeaf = some tl → tl / 2 ^ k = baseIdx →
            res.2.1.length = k ∧ res.2.2.length = htL layer ∧
            (∀ ci < htL layer, SigNodeAt t (sigBase + ci) (res.2.2.getD ci 0)) ∧
            (∀ h < k, SigNodeAt t (sigBase + htL layer + h) (res.2.1.getD h 0)) ∧
            (∀ idx < TOTAL_NODES, (idx < sigBase ∨ sigBase + htL layer + k ≤ idx) → SigSlotEq s t idx)) ∧
          (∀ tl, targetLeaf = some tl → k < height → tl / 2 ^ k = baseIdx ^^^ 1 →
            SigNodeAt t (sigBase + htL layer + k) res.1 ∧
            (∀ idx < TOTAL_NODES, idx ≠ sigBase + htL layer + k → SigSlotEq s t idx)) ∧
          (∀ tl, targetLeaf = some tl → tl / 2 ^ k ≠ baseIdx → ¬ (k < height ∧ tl / 2 ^ k = baseIdx ^^^ 1) →
            ∀ idx < TOTAL_NODES, SigSlotEq s t idx) ∧
          cost.steps ≤ subtreeMaxSteps k ∧ cost.cycles ≤ subtreeMaxCycles k) := by
  intro k
  induction k with
  | zero =>
    intro baseIdx s _ hbound hpc hsp hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs10 hs11 hsk0 hsk1 htab hsave
    have h2pow_le : 2 ^ height ≤ 1024 := Nat.pow_le_pow_right (by decide) hh2
    have hbi_lt : baseIdx < 4096 := by simp at hbound; omega
    have hleaf := hbtLeaf_spec lay skSeed layer tree baseIdx sigBase targetLeaf saveV sp
      hl hbi_lt (fun x hx => lt_of_lt_of_le (htl_lt x hx) (by omega)) hsp_al hsp_lo hsp_hi
      (fun h => hnarC baseIdx h)
      s hpc hsp hs1 hs2 hs4 hs5 (by simpa using hs6) hs10 hs11 hsk0 hsk1
      (fun h => by
        obtain ⟨hsb, hhz, _, vf, hvf, hdigs⟩ := hsave baseIdx h
        exact ⟨by omega, ⟨by simpa using hhz (by simp), htab baseIdx h⟩, vf, hvf, hdigs⟩)
    unfold treehashM
    have htl_lt' : ∀ tl, targetLeaf = some tl → tl < 2 ^ height := htl_lt
    refine (SimRun.bind (ideal₂ := fun r => pure (r.1, [], r.2)) (m₂ := 24)
      (P₂ := fun _ _ _ t res c2 =>
        t.pc = base + BitVec.ofNat 64 (4 * 141) ∧
        t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ 0 - 1) ∧
        t.getReg .x24 = BitVec.ofNat 64 0 ∧
        t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        (t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧ t.getReg .x17 = hiMask (htNarrow layer 0) ∧
            (htNarrow layer 0 = true → nodeHi res.1 = false)) ∧
        RegsPreserved hbtBodyClob s t ∧
        HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s t ∧
        StackSavedPreserved sp s t ∧
        TStackPreservedFrom 0 s t ∧
        (∀ tl, targetLeaf = some tl → tl / 2 ^ 0 = baseIdx →
          res.2.1.length = 0 ∧ res.2.2.length = htL layer ∧
          (∀ ci < htL layer, SigNodeAt t (sigBase + ci) (res.2.2.getD ci 0)) ∧
          (∀ h < 0, SigNodeAt t (sigBase + htL layer + h) (res.2.1.getD h 0)) ∧
          (∀ idx < TOTAL_NODES, (idx < sigBase ∨ sigBase + htL layer + 0 ≤ idx) → SigSlotEq s t idx)) ∧
        (∀ tl, targetLeaf = some tl → 0 < height → tl / 2 ^ 0 = baseIdx ^^^ 1 →
          SigNodeAt t (sigBase + htL layer + 0) res.1 ∧
          (∀ idx < TOTAL_NODES, idx ≠ sigBase + htL layer + 0 → SigSlotEq s t idx)) ∧
        (∀ tl, targetLeaf = some tl → tl / 2 ^ 0 ≠ baseIdx → ¬ (0 < height ∧ tl / 2 ^ 0 = baseIdx ^^^ 1) →
          ∀ idx < TOTAL_NODES, SigSlotEq s t idx) ∧
        ∃ kA, kA ≤ 24 ∧ c2 = ⟨kA, kA, 0, 0⟩)
      hleaf (fun s1 lRes c1 ⟨hs1_pc, hlen2, hs1_14, hs1_15, hs1_16, hs1_22, hs1_24, hs1_25, hregsL, hhighL, hnoneL, hsigL, hslotL, hsvL, hstL, hcyL⟩ _ => by
        obtain ⟨kA, t, hstA, hkA, htpc, hregsA, hhighA, htsA, hnoneA, hsigA, hslotA, hauthA⟩ :=
          hbtAuthCheck_spec lay layer height 0 baseIdx sigBase targetLeaf lRes.1 hh1 hh2 (Nat.zero_le _) hbi_lt htl_lt'
            s1 hs1_pc (by rw [hregsL .x19 (by decide), hs3]) (by rw [hregsL .x20 (by decide), hs4])
            (by rw [hregsL .x21 (by decide), hs5]) hs1_24 hs1_25 (by rw [hregsL .x26 (by decide), hs10])
            hs1_14 hs1_15 hs1_16.1
            (fun tl htl => TabsAt.of_highMem hhighL (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega) (htab tl htl))
            (fun tl htl _ hmatch => by
              obtain ⟨hsb, _, hhz0, _⟩ := hsave tl htl
              have hne_lf : targetLeaf ≠ some baseIdx := by
                rw [htl]; intro heq; injection heq with heq'; subst heq'
                simp only [pow_zero, Nat.div_one] at hmatch
                exact nat_xor_one_ne tl hmatch.symm
              have htl_xor : tl / 2 ^ 0 = baseIdx ^^^ 1 := by
                rw [hmatch, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
              refine ⟨by omega, (hslotL (sigBase + htL layer + 0) (by omega) (fun h => absurd h hne_lf)).hi_zero
                (hhz0 (by omega) htl_xor), fun hn => hs1_16.2.2 (by rw [← hnarA tl htl 0 (by omega)]; exact hn)⟩)
        refine (SimRun.of_steps_val (lRes.1, [], lRes.2) hstA).conseq (m₂ := 24) hkA ?_
        rintro t' res c2 ⟨ht', rfl, rfl⟩ _
        subst t'
        have hhigh_all : HighMemEqOutside [(0x1000, 0x1180), (0x1200, 0x1220), (0x2800, 0x2970), (0x2a00, 0x2a10), (sp.toNat - 8, sp.toNat)] s t :=
          hhighL.trans (hhighA.mono (by simp))
        have hmemFrame : HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s t := by
          refine ⟨fun a hal hge hle hout => hhigh_all a hal hge hle (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl
              · exact hout (0x1000, 0x1180) (by simp [htBuildTreeMem])
              · exact hout (0x1200, 0x1220) (by simp [htBuildTreeMem])
              · exact hout (0x2800, 0x2970) (by simp [htBuildTreeMem])
              · exact hout (0x2a00, 0x2a10) (by simp [htBuildTreeMem])
              · have := hout (sp.toNat - 48, sp.toNat) (by simp [htBuildTreeMem]); omega),
            fun hn a ha => (hnoneA hn a ha).trans (hnoneL hn a ha),
            SigPreservedOutside.trans ⟨hsigL.1, hsigL.2.1, fun idx hidx hout => hsigL.2.2 idx hidx (by omega)⟩ hsigA⟩
        have hts_all : TStackPreservedFrom 0 s t := by
          have htsL : TStackPreservedFrom 0 s s1 := fun j _ hj =>
            have hgo : ∀ off : Nat, off % 8 = 0 → off < 24 →
                s1.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) = s.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hal hoff => by
              have ha : (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)).toNat = 0x1600 + 32 * j + off := by
                simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
              exact hhighL _ (by omega) (by omega) (by unfold MEMORY_BYTES; omega) (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
            ⟨by simpa using hgo 0 (by omega) (by omega), hgo 8 (by omega) (by omega), hgo 16 (by omega) (by omega)⟩
          exact htsL.trans htsA
        have hstk : StackSavedPreserved sp s t :=
          StackSavedPreserved.of_highMem hhigh_all hsp_al hsp_lo hsp_hi (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
        refine ⟨htpc, by rw [hregsA .x22 (by decide), hs1_22]; congr 1; simp,
          by rw [hregsA .x24 (by decide), hs1_24], by rw [hregsA .x25 (by decide), hs1_25],
          by rw [hregsA .x14 (by decide), hs1_14], by rw [hregsA .x15 (by decide), hs1_15],
          ⟨by rw [hregsA .x16 (by decide), hs1_16.1], by rw [hregsA .x17 (by decide), hs1_16.2.1], hs1_16.2.2⟩,
          hregsL.trans hregsA (by decide) (by decide), hmemFrame, hstk, hts_all, ?_, ?_, ?_, kA, hkA, rfl⟩
        · intro tl htl heq; simp only [pow_zero, Nat.div_one] at heq; subst heq
          have hne_xor : tl ≠ tl ^^^ 1 := (nat_xor_one_ne tl).symm
          refine ⟨rfl, by rw [hlen2, if_pos htl], fun ci hci => ?_, fun _ h0 => by omega, fun idx hidx hout => ?_⟩
          · obtain ⟨hsb, _, _⟩ := hsave tl htl
            exact (hslotA (sigBase + ci) (by omega) (fun tl' htl' _ hm => by
              rw [htl] at htl'; injection htl' with h'; subst h'; simp only [pow_zero, Nat.div_one] at hm; exact absurd hm hne_xor)).sigNodeAt (hsvL htl ci hci)
          · exact (hslotL idx hidx (fun _ => by omega)).trans
              (hslotA idx hidx (fun tl' htl' _ hm => by
                rw [htl] at htl'; injection htl' with h'; subst h'; simp only [pow_zero, Nat.div_one] at hm; exact absurd hm hne_xor))
        · intro tl htl _ hmatch; simp only [pow_zero, Nat.div_one] at hmatch
          have hne_lf : targetLeaf ≠ some baseIdx := by
            rw [htl]; intro h; injection h with h'; subst h'; exact nat_xor_one_ne tl hmatch.symm
          refine ⟨hauthA tl htl hh1 (by simpa using nat_xor_one_symm hmatch), fun idx hidx hne => ?_⟩
          exact (hslotL idx hidx (fun h => absurd h hne_lf)).trans
            (hslotA idx hidx (fun _ _ _ _ => hne))
        · intro tl htl hne1 hne2 idx hidx
          simp only [pow_zero, Nat.div_one] at hne1 hne2
          have hne_lf : targetLeaf ≠ some baseIdx := by
            rw [htl]; intro h; injection h with h'; subst h'; exact hne1 rfl
          exact (hslotL idx hidx (fun h => absurd h hne_lf)).trans
            (hslotA idx hidx (fun tl' htl' hlt' hm => by
              rw [htl] at htl'; injection htl' with h'; subst h'; simp only [pow_zero, Nat.div_one] at hm
              exact absurd ⟨hlt', nat_xor_one_symm hm⟩ hne2)))).conseq (m₂ := subtreeMaxSteps 0) (by unfold subtreeMaxSteps; omega) ?_
    rintro t res c ⟨s1, lRes, c1, c2, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hstL, hcyL⟩, _,
      ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3, kA, hkA, rfl⟩, _, rfl⟩ _
    exact ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3,
      by simp only [ExecCost.add, subtreeMaxSteps]; omega,
      by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩
  | succ k ih =>
    intro baseIdx s hk_le hbound hpc hsp hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs10 hs11 hsk0 hsk1 htab hsave
    have hk_lt : k < height := by omega
    have h2pow_le : 2 ^ height ≤ 1024 := Nat.pow_le_pow_right (by decide) hh2
    have hbi_boundL : (2 * baseIdx + 1) * 2 ^ k ≤ 2 ^ height := by
      have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hlt : (2 * baseIdx + 1) * 2 ^ k < (baseIdx + 1) * 2 ^ (k + 1) := by
        rw [pow_succ']; nlinarith
      omega
    have hbi_boundR : (2 * baseIdx + 1 + 1) * 2 ^ k ≤ 2 ^ height := by
      have heq : (2 * baseIdx + 1 + 1) * 2 ^ k = (baseIdx + 1) * 2 ^ (k + 1) := by
        rw [pow_succ']; ring
      rw [heq]; exact hbound
    have hbi2_lt : 2 * baseIdx + 1 < 4096 := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      have h2 : (2 * baseIdx + 1) * 1 ≤ (2 * baseIdx + 1) * 2 ^ k := Nat.mul_le_mul_left _ h1
      omega
    have hdiv_step : ∀ tl : Nat, tl / 2 ^ (k + 1) = (tl / 2 ^ k) / 2 := fun tl => by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
    -- 1. Left subtree `(k, 2 * baseIdx)`
    have hleft := ih (2 * baseIdx) s (by omega) hbi_boundL hpc hsp hs1 hs2 hs3 hs4 hs5
      (by rw [hs6, show 2 * baseIdx * 2 ^ k = baseIdx * 2 ^ (k + 1) by rw [pow_succ']; ring])
      hs7 hs10 hs11 hsk0 hsk1 htab
      (fun tl htl => by
        obtain ⟨hsb, hhzIn, _, vf, hvf, hdigs⟩ := hsave tl htl
        refine ⟨hsb, fun hL => ?_, fun _ hR => ?_, vf, hvf, hdigs⟩
        · have hP : tl / 2 ^ (k + 1) = baseIdx := by rw [hdiv_step, hL]; omega
          intro idx h1 h2 h3; exact hhzIn hP idx h1 (by omega) h3
        · have hL' : tl / 2 ^ k = 2 * baseIdx + 1 := by rwa [two_mul_xor_one] at hR
          have hP : tl / 2 ^ (k + 1) = baseIdx := by rw [hdiv_step, hL']; omega
          exact hhzIn hP (sigBase + htL layer + k) (by omega) (by omega) (by omega))
    unfold treehashM
    refine (SimRun.bind (m₂ := 13 + subtreeMaxSteps k + (45 + 24))
      (P₂ := fun _ _ _ t (res : Node × List Node × List Node) c234 =>
        t.pc = base + BitVec.ofNat 64 (4 * 141) ∧
        t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
        t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
        t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        (t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧ t.getReg .x17 = hiMask (htNarrow layer (k + 1)) ∧
            (htNarrow layer (k + 1) = true → nodeHi res.1 = false)) ∧
        RegsPreserved hbtBodyClob s t ∧
        HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s t ∧
        StackSavedPreserved sp s t ∧
        TStackPreservedFrom (k + 1) s t ∧
        (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) = baseIdx →
          res.2.1.length = k + 1 ∧ res.2.2.length = htL layer ∧
          (∀ ci < htL layer, SigNodeAt t (sigBase + ci) (res.2.2.getD ci 0)) ∧
          (∀ h < k + 1, SigNodeAt t (sigBase + htL layer + h) (res.2.1.getD h 0)) ∧
          (∀ idx < TOTAL_NODES, (idx < sigBase ∨ sigBase + htL layer + (k + 1) ≤ idx) → SigSlotEq s t idx)) ∧
        (∀ tl, targetLeaf = some tl → k + 1 < height → tl / 2 ^ (k + 1) = baseIdx ^^^ 1 →
          SigNodeAt t (sigBase + htL layer + (k + 1)) res.1 ∧
          (∀ idx < TOTAL_NODES, idx ≠ sigBase + htL layer + (k + 1) → SigSlotEq s t idx)) ∧
        (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) ≠ baseIdx → ¬ (k + 1 < height ∧ tl / 2 ^ (k + 1) = baseIdx ^^^ 1) →
          ∀ idx < TOTAL_NODES, SigSlotEq s t idx) ∧
        c234.steps ≤ 13 + subtreeMaxSteps k + 45 + 24 ∧
        c234.cycles ≤ 13 + subtreeMaxCycles k + 174 + 24)
      hleft (fun s1 lRes c1
      ⟨hs1_pc, hs1_22, hs1_24, hs1_25, hs1_14, hs1_15, hs1_16, hregsL, hmfL, hstkL, htsL, hc1L, hc2L, hc3L, hstL, hcyL⟩ _ => by
      -- 2. Push left root onto `TSTACK[k]` and advance `s6` to `(2*baseIdx + 1) * 2^k`
      have hleafL_next : ((2 * baseIdx + 1) * 2 ^ k - 1) + 1 = (2 * baseIdx + 1) * 2 ^ k := by
        have h2 : 0 < (2 * baseIdx + 1) * 2 ^ k := Nat.mul_pos (by omega) (Nat.two_pow_pos k)
        omega
      have hleafL_lt : ((2 * baseIdx + 1) * 2 ^ k - 1) + 1 < 2 ^ height := by
        rw [hleafL_next]
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hlt : (2 * baseIdx + 1) * 2 ^ k < (baseIdx + 1) * 2 ^ (k + 1) := by
          rw [pow_succ']; nlinarith
        omega
      obtain ⟨s2, hstPush, hs2_pc, hs2_22, hs2_t0, hs2_t8, hs2_t16, hregsPush, hmemPush⟩ :=
        hbtPushNext_spec lay height k baseIdx ((2 * baseIdx + 1) * 2 ^ k - 1) lRes.1
          hh1 hh2 hk_lt (by omega) hleafL_lt s1 hs1_pc
          (by rw [hregsL .x19 (by decide), hs3]) hs1_22 (by rw [hregsL .x23 (by decide), hs7])
          hs1_24 hs1_25 hs1_14 hs1_15 hs1_16.1
      have hmfPush : HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s1 s2 :=
        HbtMemFrame.of_memEqOutside_single hmemPush ⟨(0x1600, 0x1740), by simp [htBuildTreeMem], by omega, by omega⟩ (by omega)
      have hmf_0_2 : HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s s2 := hmfL.trans hmfPush
      have hstk_0_2 : StackSavedPreserved sp s s2 :=
        hstkL.trans (StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemPush) hsp_al hsp_lo hsp_hi
          (fun r hr => by simp at hr; rw [hr]; left; omega))
      have hts_1_2 : TStackPreservedFrom (k + 1) s1 s2 := fun j hkj hj => by
        have hgo : ∀ off : Nat, off < 24 →
            s2.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) = s1.getMem (ADDR_TSTACK + BitVec.ofNat 64 (32 * j + off)) := fun off hoff =>
          hmemPush _ (fun r hr => by
            simp at hr; rw [hr]; right
            simp only [ADDR_TSTACK, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
        exact ⟨by simpa using hgo 0 (by omega), hgo 8 (by omega), hgo 16 (by omega)⟩
      have hslotPush : ∀ idx < TOTAL_NODES, SigSlotEq s1 s2 idx := fun idx hidx =>
        SigSlotEq.of_memEqOutside hmemPush (fun r hr => by simp at hr; rw [hr]; omega) hidx
      have hregs_0_2 : RegsPreserved hbtBodyClob s s2 := hregsL.trans hregsPush (by decide) (by decide)
      -- 3. Right subtree `(k, 2 * baseIdx + 1)`
      have hright := ih (2 * baseIdx + 1) s2 (by omega) hbi_boundR hs2_pc
        (by rw [hregs_0_2 .x2 (by decide), hsp]) (by rw [hregs_0_2 .x9 (by decide), hs1])
        (by rw [hregs_0_2 .x18 (by decide), hs2]) (by rw [hregs_0_2 .x19 (by decide), hs3])
        (by rw [hregs_0_2 .x20 (by decide), hs4]) (by rw [hregs_0_2 .x21 (by decide), hs5])
        (by rw [hs2_22, hleafL_next]) (by rw [hregs_0_2 .x23 (by decide), hs7])
        (by rw [hregs_0_2 .x26 (by decide), hs10]) (by rw [hregs_0_2 .x27 (by decide), hs11])
        (by rw [hmf_0_2.getMem_skSeed.1, hsk0]) (by rw [hmf_0_2.getMem_skSeed.2, hsk1])
        (fun tl htl => TabsAt.of_hbtFrame hmf_0_2 hsp_lo (htab tl htl))
        (fun tl htl => by
          obtain ⟨hsb, hhzIn, _, vf, hvf, hdigs⟩ := hsave tl htl
          refine ⟨hsb, fun hR => ?_, fun _ hL => ?_, vf, hvf, fun ci hci =>
            ⟨(hdigs ci hci).1, by rw [hmf_0_2.getByte_digits hsp_lo (lt_of_lt_of_le hci (htL_le_23 layer))]; exact (hdigs ci hci).2⟩⟩
          · -- `tl` is in RIGHT child (`tl / 2^k = 2*baseIdx + 1`): left child ONLY touched `sigBase + L + k`!
            have hP : tl / 2 ^ (k + 1) = baseIdx := by rw [hdiv_step, hR]; omega
            have hL_sib : tl / 2 ^ k = (2 * baseIdx) ^^^ 1 := by rw [two_mul_xor_one]; exact hR
            obtain ⟨_, hslotL'⟩ := hc2L tl htl hk_lt hL_sib
            intro idx h1 h2 h3
            exact ((hslotL' idx h3 (by omega)).trans (hslotPush idx h3)).hi_zero (hhzIn hP idx h1 (by omega) h3)
          · -- `tl` is in LEFT child (`tl / 2^k = 2*baseIdx`): left child did NOT touch `sigBase + L + k`!
            rw [two_mul_add_one_xor_one] at hL
            have hP : tl / 2 ^ (k + 1) = baseIdx := by rw [hdiv_step, hL]; omega
            obtain ⟨_, _, _, _, hslotL'⟩ := hc1L tl htl hL
            exact ((hslotL' (sigBase + htL layer + k) (by omega) (by omega)).trans
              (hslotPush (sigBase + htL layer + k) (by omega))).hi_zero
              (hhzIn hP (sigBase + htL layer + k) (by omega) (by omega) (by omega)))
      have hstepR := SimRun.steps_then hstPush hright
      refine (SimRun.bind (m₂ := 45 + 24)
        (P₂ := fun _ _ _ t (res : Node × List Node × List Node) c34 =>
          t.pc = base + BitVec.ofNat 64 (4 * 141) ∧
          t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
          t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
          t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
          t.getReg .x14 = nodeLo0 res.1 ∧
          t.getReg .x15 = nodeLo1 res.1 ∧
          (t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧ t.getReg .x17 = hiMask (htNarrow layer (k + 1)) ∧
            (htNarrow layer (k + 1) = true → nodeHi res.1 = false)) ∧
          RegsPreserved hbtBodyClob s t ∧
          HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s t ∧
          StackSavedPreserved sp s t ∧
          TStackPreservedFrom (k + 1) s t ∧
          (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) = baseIdx →
            res.2.1.length = k + 1 ∧ res.2.2.length = htL layer ∧
            (∀ ci < htL layer, SigNodeAt t (sigBase + ci) (res.2.2.getD ci 0)) ∧
            (∀ h < k + 1, SigNodeAt t (sigBase + htL layer + h) (res.2.1.getD h 0)) ∧
            (∀ idx < TOTAL_NODES, (idx < sigBase ∨ sigBase + htL layer + (k + 1) ≤ idx) → SigSlotEq s t idx)) ∧
          (∀ tl, targetLeaf = some tl → k + 1 < height → tl / 2 ^ (k + 1) = baseIdx ^^^ 1 →
            SigNodeAt t (sigBase + htL layer + (k + 1)) res.1 ∧
            (∀ idx < TOTAL_NODES, idx ≠ sigBase + htL layer + (k + 1) → SigSlotEq s t idx)) ∧
          (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) ≠ baseIdx → ¬ (k + 1 < height ∧ tl / 2 ^ (k + 1) = baseIdx ^^^ 1) →
            ∀ idx < TOTAL_NODES, SigSlotEq s t idx) ∧
          c34.steps ≤ 45 + 24 ∧ c34.cycles ≤ 174 + 24)
        hstepR
        (fun s3 rRes c2 ⟨c2', ⟨hs3_pc, hs3_22, hs3_24, hs3_25, hs3_14, hs3_15, hs3_16, hregsR, hmfR, hstkR, htsR, hc1R, hc2R, hc3R, hstR, hcyR⟩, _, hc2_eq⟩ _ => by
          -- 4. Merge `lRes.1` (from `TSTACK[k]`, preserved by `htsR`!) and `rRes.1` via `wireH`
          have hts_k := htsR k le_rfl (by omega)
          have hregs_0_3 : RegsPreserved hbtBodyClob s s3 := hregs_0_2.trans hregsR (by decide) (by decide)
          have hmf_0_3 : HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s s3 := hmf_0_2.trans hmfR
          have hmerge := hbtMerge_spec lay layer tree height k baseIdx lRes.1 rRes.1 hl hh1 hh2 hk_lt hbi2_lt
            s3 hs3_pc (by rw [hregs_0_3 .x9 (by decide), hs1]) (by rw [hregs_0_3 .x18 (by decide), hs2])
            (by rw [hregs_0_3 .x19 (by decide), hs3]) hs3_24 hs3_25 hs3_14 hs3_15 hs3_16.1 hs3_16.2.1
            (hts_k.1.trans hs2_t0) (hts_k.2.1.trans hs2_t8) (hts_k.2.2.trans hs2_t16)
          refine (SimRun.bind (m₂ := 24)
            (P₂ := fun _ _ _ t (res : Node × List Node × List Node) c4 =>
              t.pc = base + BitVec.ofNat 64 (4 * 141) ∧
              t.getReg .x22 = BitVec.ofNat 64 ((baseIdx + 1) * 2 ^ (k + 1) - 1) ∧
              t.getReg .x24 = BitVec.ofNat 64 (k + 1) ∧
              t.getReg .x25 = BitVec.ofNat 64 baseIdx ∧
              t.getReg .x14 = nodeLo0 res.1 ∧
              t.getReg .x15 = nodeLo1 res.1 ∧
              (t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧ t.getReg .x17 = hiMask (htNarrow layer (k + 1)) ∧
            (htNarrow layer (k + 1) = true → nodeHi res.1 = false)) ∧
              RegsPreserved hbtBodyClob s t ∧
              HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s t ∧
              StackSavedPreserved sp s t ∧
              TStackPreservedFrom (k + 1) s t ∧
              (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) = baseIdx →
                res.2.1.length = k + 1 ∧ res.2.2.length = htL layer ∧
                (∀ ci < htL layer, SigNodeAt t (sigBase + ci) (res.2.2.getD ci 0)) ∧
                (∀ h < k + 1, SigNodeAt t (sigBase + htL layer + h) (res.2.1.getD h 0)) ∧
                (∀ idx < TOTAL_NODES, (idx < sigBase ∨ sigBase + htL layer + (k + 1) ≤ idx) → SigSlotEq s t idx)) ∧
              (∀ tl, targetLeaf = some tl → k + 1 < height → tl / 2 ^ (k + 1) = baseIdx ^^^ 1 →
                SigNodeAt t (sigBase + htL layer + (k + 1)) res.1 ∧
                (∀ idx < TOTAL_NODES, idx ≠ sigBase + htL layer + (k + 1) → SigSlotEq s t idx)) ∧
              (∀ tl, targetLeaf = some tl → tl / 2 ^ (k + 1) ≠ baseIdx → ¬ (k + 1 < height ∧ tl / 2 ^ (k + 1) = baseIdx ^^^ 1) →
                ∀ idx < TOTAL_NODES, SigSlotEq s t idx) ∧
              ∃ kA, kA ≤ 24 ∧ c4 = ⟨kA, kA, 0, 0⟩)
            hmerge (fun s4 mAns c3 ⟨hs4_pc, hs4_14, hs4_15, hs4_16, hs4_24, hs4_25, hregsM, hmemM, hc3⟩ _ => by
            -- 5. Auth-check at height `k + 1`, node `baseIdx`
            have hmfM : HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s3 s4 :=
              HbtMemFrame.of_memEqOutside hmemM (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact ⟨(0x1000, 0x1180), by simp [htBuildTreeMem], le_rfl, by omega⟩
                · exact ⟨(0x1200, 0x1220), by simp [htBuildTreeMem], le_rfl, le_rfl⟩)
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide)
            have hslotM : ∀ idx < TOTAL_NODES, SigSlotEq s3 s4 idx := fun idx hidx =>
              SigSlotEq.of_memEqOutside hmemM (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide) hidx
            have hregs_0_4 : RegsPreserved hbtBodyClob s s4 := hregs_0_3.trans hregsM (by decide) (by decide)
            have hnot_in_children : ∀ tl, tl / 2 ^ (k + 1) ≠ baseIdx →
                tl / 2 ^ k ≠ 2 * baseIdx ∧ tl / 2 ^ k ≠ 2 * baseIdx + 1 := fun tl hne =>
              ⟨fun h => hne (by rw [hdiv_step, h]; omega), fun h => hne (by rw [hdiv_step, h]; omega)⟩
            obtain ⟨kA, t, hstA, hkA, htpc, hregsA, hhighA, htsA, hnoneA, hsigA, hslotA, hauthA⟩ :=
              hbtAuthCheck_spec lay layer height (k + 1) baseIdx sigBase targetLeaf (nz (htNarrow layer (k + 1)) (ansNode mAns))
                hh1 hh2 hk_le (by omega) htl_lt s4 hs4_pc
                (by rw [hregs_0_4 .x19 (by decide), hs3]) (by rw [hregs_0_4 .x20 (by decide), hs4])
                (by rw [hregs_0_4 .x21 (by decide), hs5]) hs4_24 hs4_25 (by rw [hregs_0_4 .x26 (by decide), hs10])
                hs4_14 hs4_15 hs4_16.1
                (fun tl htl => TabsAt.of_memEqOutside hmemM (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide)
                  (TabsAt.of_hbtFrame hmf_0_3 hsp_lo (htab tl htl)))
                (fun tl htl hk1_lt hmatch => by
                  obtain ⟨hsb, _, hhzSib, _⟩ := hsave tl htl
                  have hne_p : tl / 2 ^ (k + 1) ≠ baseIdx := by rw [nat_xor_one_symm hmatch]; exact nat_xor_one_ne baseIdx
                  obtain ⟨hneL, hneR⟩ := hnot_in_children tl hne_p
                  have hneL_xor : ¬ (k < height ∧ tl / 2 ^ k = (2 * baseIdx) ^^^ 1) := by
                    rw [two_mul_xor_one]; intro h; exact hneR h.2
                  have hneR_xor : ¬ (k < height ∧ tl / 2 ^ k = (2 * baseIdx + 1) ^^^ 1) := by
                    rw [two_mul_add_one_xor_one]; intro h; exact hneL h.2
                  have hidx : sigBase + htL layer + (k + 1) < TOTAL_NODES := by omega
                  have hslot_0_4 : SigSlotEq s s4 (sigBase + htL layer + (k + 1)) :=
                    ((hc3L tl htl hneL hneL_xor _ hidx).trans (hslotPush _ hidx)).trans
                      ((hc3R tl htl hneR hneR_xor _ hidx).trans (hslotM _ hidx))
                  exact ⟨hidx, hslot_0_4.hi_zero (hhzSib hk1_lt (nat_xor_one_symm hmatch)),
                    fun hn => by rw [hnarA tl htl (k + 1) hk1_lt] at hn; rw [nodeHi_nz, hn]; rfl⟩)
            -- Target pure value matching `treehashM`
            set root := nz (htNarrow layer (k + 1)) (ansNode mAns)
            set retVal := treehashMRet targetLeaf k baseIdx root lRes rRes
            change SimRun image s4 (match targetLeaf with
              | none => pure (root, [], [])
              | some tl =>
                  if tl / 2 ^ k = 2 * baseIdx then pure (root, lRes.2.1 ++ [rRes.1], lRes.2.2)
                  else if tl / 2 ^ k = 2 * baseIdx + 1 then pure (root, rRes.2.1 ++ [lRes.1], rRes.2.2)
                  else pure (root, [], [])) 24 _
            rw [treehashM_ret_eq targetLeaf k baseIdx root lRes rRes]
            refine (SimRun.of_steps_val retVal hstA).conseq (m₂ := 24) hkA ?_
            rintro t' res c4 ⟨ht', rfl, rfl⟩ _
            subst t'
            have hmfA : HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s4 t :=
              ⟨fun a hal hge hle _ => hhighA a hal hge hle (by simp), hnoneA, hsigA⟩
            have hstkM : StackSavedPreserved sp s3 s4 :=
              StackSavedPreserved.of_highMem (HighMemEqOutside.of_memEqOutside hmemM) hsp_al hsp_lo hsp_hi
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (left; omega))
            have hstkA : StackSavedPreserved sp s4 t :=
              StackSavedPreserved.of_highMem hhighA hsp_al hsp_lo hsp_hi (by simp)
            have htsM : TStackPreservedFrom (k + 1) s3 s4 :=
              TStackPreservedFrom.of_memEqOutside hmemM (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> decide)
            have hts_all : TStackPreservedFrom (k + 1) s t :=
              (((htsL.mono (by omega)).trans hts_1_2).trans (htsR.mono (by omega))).trans (htsM.trans (htsA.mono (Nat.zero_le _)))
            have hret1 : retVal.1 = root := by
              cases targetLeaf with | none => rfl | some tl => dsimp only [retVal, treehashMRet]; split_ifs <;> rfl
            refine ⟨htpc,
              by rw [hregsA .x22 (by decide), hregsM .x22 (by decide), hs3_22]
                 congr 1; rw [pow_succ']; ring_nf,
              by rw [hregsA .x24 (by decide), hs4_24], by rw [hregsA .x25 (by decide), hs4_25],
              by rw [hregsA .x14 (by decide), hs4_14, hret1],
              by rw [hregsA .x15 (by decide), hs4_15, hret1],
              ⟨by rw [hregsA .x16 (by decide), hs4_16.1, hret1], by rw [hregsA .x17 (by decide), hs4_16.2],
                by rw [hret1]; intro hn; show nodeHi (nz (htNarrow layer (k + 1)) (ansNode mAns)) = false
                   rw [nodeHi_nz, hn]; rfl⟩,
              hregs_0_4.trans hregsA (by decide) (by decide),
              (hmf_0_3.trans hmfM).trans hmfA,
              ((hstk_0_2.trans hstkR).trans hstkM).trans hstkA,
              hts_all, ?_, ?_, ?_, kA, hkA, rfl⟩
            · -- Case 1: `tl / 2^(k+1) = baseIdx`
              intro tl htl hP
              have hne_xor : baseIdx ≠ (tl / 2 ^ (k + 1)) ^^^ 1 := by rw [hP]; exact (nat_xor_one_ne baseIdx).symm
              have hslotA_all : ∀ idx < TOTAL_NODES, SigSlotEq s4 t idx := fun idx hidx =>
                hslotA idx hidx (fun tl' htl' _ hm => by rw [htl] at htl'; injection htl' with h'; subst h'; exact absurd hm hne_xor)
              have hsplit : tl / 2 ^ k = 2 * baseIdx ∨ tl / 2 ^ k = 2 * baseIdx + 1 := by
                rw [hdiv_step] at hP; omega
              obtain ⟨hsb, _, _⟩ := hsave tl htl
              rcases hsplit with hL | hR
              · -- `tl` in LEFT child, RIGHT child wrote auth `k`!
                have hret_eq : retVal = (root, lRes.2.1 ++ [rRes.1], lRes.2.2) := by
                  simp [retVal, treehashMRet, htl, hL]
                rw [hret_eq]
                obtain ⟨hlAuth, hlSv, hlCh, hlAu, hslotL'⟩ := hc1L tl htl hL
                obtain ⟨hrAu, hslotR'⟩ := hc2R tl htl hk_lt (by rw [two_mul_add_one_xor_one]; exact hL)
                refine ⟨by simp [hlAuth], hlSv, fun ci hci => ?_, fun h hh => ?_, fun idx hidx hout => ?_⟩
                · exact ((hslotPush _ (by omega)).trans ((hslotR' _ (by omega) (by omega)).trans
                    ((hslotM _ (by omega)).trans (hslotA_all _ (by omega))))).sigNodeAt (hlCh ci hci)
                · rw [getD_append_sing, hlAuth]
                  by_cases hhk : h < k
                  · simp only [hhk, ↓reduceIte]
                    exact ((hslotPush _ (by omega)).trans ((hslotR' _ (by omega) (by omega)).trans
                      ((hslotM _ (by omega)).trans (hslotA_all _ (by omega))))).sigNodeAt (hlAu h hhk)
                  · have heqk : h = k := by omega
                    subst heqk; simp only [lt_irrefl, ↓reduceIte]
                    exact ((hslotM _ (by omega)).trans (hslotA_all _ (by omega))).sigNodeAt hrAu
                · exact ((hslotL' idx hidx (by omega)).trans (hslotPush idx hidx)).trans
                    ((hslotR' idx hidx (by omega)).trans ((hslotM idx hidx).trans (hslotA_all idx hidx)))
              · -- `tl` in RIGHT child, LEFT child wrote auth `k`!
                have hneLR : tl / 2 ^ k ≠ 2 * baseIdx := by omega
                have hret_eq : retVal = (root, rRes.2.1 ++ [lRes.1], rRes.2.2) := by
                  simp [retVal, treehashMRet, htl, hneLR, hR]
                rw [hret_eq]
                obtain ⟨hlAu, hslotL'⟩ := hc2L tl htl hk_lt (by rw [two_mul_xor_one]; exact hR)
                obtain ⟨hrAuth, hrSv, hrCh, hrAu, hslotR'⟩ := hc1R tl htl hR
                refine ⟨by simp [hrAuth], hrSv, fun ci hci => ?_, fun h hh => ?_, fun idx hidx hout => ?_⟩
                · exact ((hslotM _ (by omega)).trans (hslotA_all _ (by omega))).sigNodeAt (hrCh ci hci)
                · rw [getD_append_sing, hrAuth]
                  by_cases hhk : h < k
                  · simp only [hhk, ↓reduceIte]
                    exact ((hslotM _ (by omega)).trans (hslotA_all _ (by omega))).sigNodeAt (hrAu h hhk)
                  · have heqk : h = k := by omega
                    subst heqk; simp only [lt_irrefl, ↓reduceIte]
                    exact ((hslotPush _ (by omega)).trans ((hslotR' _ (by omega) (by omega)).trans
                      ((hslotM _ (by omega)).trans (hslotA_all _ (by omega))))).sigNodeAt hlAu
                · exact ((hslotL' idx hidx (by omega)).trans (hslotPush idx hidx)).trans
                    ((hslotR' idx hidx (by omega)).trans ((hslotM idx hidx).trans (hslotA_all idx hidx)))
            · -- Case 2: `k + 1 < height ∧ tl / 2^(k+1) = baseIdx ^^^ 1`
              intro tl htl hk1_lt hSib
              have hne_p : tl / 2 ^ (k + 1) ≠ baseIdx := by rw [hSib]; exact nat_xor_one_ne baseIdx
              obtain ⟨hneL, hneR⟩ := hnot_in_children tl hne_p
              have hneL_xor : ¬ (k < height ∧ tl / 2 ^ k = (2 * baseIdx) ^^^ 1) := by
                rw [two_mul_xor_one]; intro h; exact hneR h.2
              have hneR_xor : ¬ (k < height ∧ tl / 2 ^ k = (2 * baseIdx + 1) ^^^ 1) := by
                rw [two_mul_add_one_xor_one]; intro h; exact hneL h.2
              refine ⟨by rw [hret1]; exact hauthA tl htl hk1_lt (nat_xor_one_symm hSib), fun idx hidx hne => ?_⟩
              exact ((hc3L tl htl hneL hneL_xor idx hidx).trans (hslotPush idx hidx)).trans
                ((hc3R tl htl hneR hneR_xor idx hidx).trans
                  ((hslotM idx hidx).trans (hslotA idx hidx (fun _ _ _ _ => hne))))
            · -- Case 3: Neither in subtree nor sibling
              intro tl htl hne_p hne_sib idx hidx
              obtain ⟨hneL, hneR⟩ := hnot_in_children tl hne_p
              have hneL_xor : ¬ (k < height ∧ tl / 2 ^ k = (2 * baseIdx) ^^^ 1) := by
                rw [two_mul_xor_one]; intro h; exact hneR h.2
              have hneR_xor : ¬ (k < height ∧ tl / 2 ^ k = (2 * baseIdx + 1) ^^^ 1) := by
                rw [two_mul_add_one_xor_one]; intro h; exact hneL h.2
              exact ((hc3L tl htl hneL hneL_xor idx hidx).trans (hslotPush idx hidx)).trans
                ((hc3R tl htl hneR hneR_xor idx hidx).trans
                  ((hslotM idx hidx).trans (hslotA idx hidx (fun tl' htl' hk1_lt hm => by
                    rw [htl] at htl'; injection htl' with h'; subst h'; exact absurd ⟨hk1_lt, nat_xor_one_symm hm⟩ hne_sib)))))).conseq (m₂ := 45 + 24) le_rfl ?_
          rintro t res c34 ⟨s4, mAns, c3, c4, ⟨_, _, _, _, _, _, _, _, hc3⟩, _,
            ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3', kA, hkA, rfl⟩, _, rfl⟩ _
          exact ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3',
            by rw [hc3]; simp only [ExecCost.add]; omega,
            by rw [hc3]; simp only [ExecCost.add]; omega⟩)).conseq (m₂ := 13 + subtreeMaxSteps k + (45 + 24)) le_rfl ?_
      rintro t res c234 ⟨s3, rRes, c2, c34, ⟨c2', ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hstR, hcyR⟩, _, rfl⟩, _,
        ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3', hst34, hcy34⟩, _, rfl⟩ _
      exact ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3',
        by simp only [ExecCost.add]; omega,
        by simp only [ExecCost.add]; omega⟩)).conseq
      (m₂ := subtreeMaxSteps (k + 1)) (by dsimp only [subtreeMaxSteps]; omega) ?_
    rintro t res c ⟨s1, lRes, c1, c234, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hstL, hcyL⟩, _,
      ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3', hst234, hcy234⟩, _, rfl⟩ _
    exact ⟨htpc, h22, h24, h25, h14, h15, h16, hr, hmf, hstk, hts, hc1, hc2, hc3',
      by simp only [ExecCost.add, subtreeMaxSteps]; omega,
      by simp only [ExecCost.add, subtreeMaxCycles]; omega⟩

/-! ============================================================================
    SECTION 5: Top-Level `htBuildTree_spec` (`rel 0..202` ↔ `Scheme.treehashM`)
    ============================================================================ -/

/-- Step upper bound for a full `ht_build_tree` call of height `height`. -/
def htBuildTreeMaxSteps (height : Nat) : Nat := subtreeMaxSteps height + 20

/-- Cycle upper bound for a full `ht_build_tree` call of height `height`. -/
def htBuildTreeMaxCycles (height : Nat) : Nat := subtreeMaxCycles height + 20

private theorem hbtBodyClob_of_htBuildTreeClob (r : Reg)
    (hr : r ∉ htBuildTreeClob) (h1 : r ≠ .x1) (h2 : r ≠ .x2) (h22 : r ≠ .x22)
    (h23 : r ≠ .x23) (h24 : r ≠ .x24) (h25 : r ≠ .x25) : r ∉ hbtBodyClob := by
  cases r <;> simp_all [hbtBodyClob, htBuildTreeClob]

/-- Complete specification of the shared `ht_build_tree` RV64IM subroutine (valid for both
    `keygenImage` via `htBuildTreeLayout_keygen` and `signImage` via `htBuildTreeLayout_sign`,
    and for both `targetLeaf = none` and `targetLeaf = some tl`). -/
theorem htBuildTree_spec {image : Image} {base rcBase wsnBase : Word}
    (lay : HtBuildTreeLayout image base rcBase wsnBase)
    (skSeed : BitVec 128) (layer tree height sigBase : Nat)
    (targetLeaf : Option Nat) (saveV : Option (Nat → Nat))
    (hl : layer < 4) (hh1 : 1 ≤ height) (hh2 : height ≤ 10)
    (htl_lt : ∀ tl, targetLeaf = some tl → tl < 2 ^ height)
    (s : MachineState) (hpc : s.pc = base)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x2e00 ≤ (s.getReg .x2).toNat - 48)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 layer)
    (hs2 : s.getReg .x18 = BitVec.ofNat 64 tree)
    (hs3 : s.getReg .x19 = BitVec.ofNat 64 height)
    (hs4 : s.getReg .x20 = targetLeafWord targetLeaf)
    (hs5 : s.getReg .x21 = BitVec.ofNat 64 sigBase)
    (hs10 : s.getReg .x26 = BitVec.ofNat 64 (htL layer))
    (hs11 : s.getReg .x27 = BitVec.ofNat 64 (htW layer - 1))
    (hsk0 : s.getMem 16#64 = skSeed.extractLsb' 0 64)
    (hsk1 : s.getMem 24#64 = skSeed.extractLsb' 64 64)
    (htab : ∀ tl, targetLeaf = some tl → TabsAt s)
    (hnarC : ∀ tl, targetLeaf = some tl → ∀ ci < htL layer, sigNarrow (sigBase + ci) = false)
    (hnarA : ∀ tl, targetLeaf = some tl → ∀ h < height, sigNarrow (sigBase + htL layer + h) = htNarrow layer h)
    (hsave : ∀ tl, targetLeaf = some tl →
      sigBase + htL layer + height ≤ TOTAL_NODES ∧
      SigHiZeroRange sigBase (sigBase + htL layer + height) s ∧
      ∃ vf, saveV = some vf ∧ ∀ ci < htL layer, vf ci ≤ htW layer - 1 ∧
        (s.getByte (ADDR_DIGITS + BitVec.ofNat 64 ci)).toNat = vf ci) :
    SimRun image s (treehashM skSeed layer tree targetLeaf saveV height 0)
      (htBuildTreeMaxSteps height)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved htBuildTreeClob s t ∧
        HbtMemFrame (s.getReg .x2) targetLeaf sigBase (sigBase + htL layer + height) s t ∧
        (∀ tl, targetLeaf = some tl →
          res.2.1.length = height ∧
          res.2.2.length = htL layer ∧
          (∀ ci < htL layer, SigNodeAt t (sigBase + ci) (res.2.2.getD ci 0)) ∧
          (∀ h < height, SigNodeAt t (sigBase + htL layer + h) (res.2.1.getD h 0))) ∧
        cost.steps ≤ htBuildTreeMaxSteps height ∧
        cost.cycles ≤ htBuildTreeMaxCycles height) := by
  set sp := s.getReg .x2
  have hsp_sub_nat : ∀ k : Nat, k ≤ 48 → (sp - 48#64 + BitVec.ofNat 64 k).toNat = sp.toNat - 48 + k := fun k hk => by
    have h48 : (sp - 48#64).toNat = sp.toNat - 48 := by
      rw [BitVec.toNat_sub, show (48#64 : Word).toNat = 48 from rfl]; unfold MEMORY_BYTES at hsp_hi; omega
    rw [BitVec.toNat_add, h48, bv_ofNat_toNat_small (by omega)]; unfold MEMORY_BYTES at hsp_hi; omega
  have hsp_m16 : s.getReg .x2 + 0xfffffffffffffff0#64 = sp - 48#64 + 32#64 := by change sp + _ = _; bv_omega
  have hsp_m24 : s.getReg .x2 + 0xffffffffffffffe8#64 = sp - 48#64 + 24#64 := by change sp + _ = _; bv_omega
  have hsp_m32 : s.getReg .x2 + 0xffffffffffffffe0#64 = sp - 48#64 + 16#64 := by change sp + _ = _; bv_omega
  have hsp_m40 : s.getReg .x2 + 0xffffffffffffffd8#64 = sp - 48#64 + 8#64 := by change sp + _ = _; bv_omega
  have hsp_m48 : s.getReg .x2 + 0xffffffffffffffd0#64 = sp - 48#64 := by change sp + _ = _; bv_omega
  have hsubPro := lay.seg0_sub 0 9 (by decide)
  have hsubNA0 := lay.seg5_sub 0 1 (by decide)
  have hsubEpi := lay.seg5_sub 55 6 (by decide)
  have hoblPro : hbtSymPrologue.res.obligs s := by
    simp only [Result.obligs, hbtSymPrologue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hsp_m16, hsp_m24, hsp_m32, hsp_m40, hsp_m48]
    refine ⟨accessValid_of_nat _ 8 (by rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, hsp_sub_nat 32 (by omega)]; omega)
              (by rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, hsp_sub_nat 32 (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, hsp_sub_nat 24 (by omega)]; omega)
        (by rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, hsp_sub_nat 24 (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hsp_sub_nat 16 (by omega)]; omega)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hsp_sub_nat 16 (by omega)]; omega),
      accessValid_of_nat _ 8 (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hsp_sub_nat 8 (by omega)]; omega)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hsp_sub_nat 8 (by omega)]; omega),
      accessValid_of_nat _ 8 (by have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)
        (by have := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at this; omega)⟩
  have hstPro : Steps image s 9 9 _ :=
    Steps.of_eq (symRun_reloc hbtSymPrologue hbtIndepPrologue hsubPro s (by simpa using hpc) hoblPro) rfl rfl
  set s1 := hbtSymPrologue.res.st.toState s (hbtSymPrologue.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 0) - 0x1000#64))
  have hpc1 : s1.pc = base + BitVec.ofNat 64 (4 * 9) := by
    simp only [s1, SymState.toState_pc, hbtSymPrologue.res, E.eval]
    simpa using bv_reloc_idx base 0 9
  have hregsPro : RegsPreserved [.x2, .x22, .x23] s s1 := SymState.regsPreserved hbtPresPrologue s _
  have hmemPro : MemEqOutside [(sp.toNat - 48, sp.toNat)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha; have h1 := ha (sp.toNat - 48, sp.toNat) (by simp)
    simp only [hbtSymPrologue.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl
    · simp only [Addr.eval, E.eval, BinOp.eval, hsp_m16]; intro heq
      rw [heq, show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, hsp_sub_nat 32 (by omega)] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hsp_m24]; intro heq
      rw [heq, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, hsp_sub_nat 24 (by omega)] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hsp_m32]; intro heq
      rw [heq, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hsp_sub_nat 16 (by omega)] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hsp_m40]; intro heq
      rw [heq, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hsp_sub_nat 8 (by omega)] at h1; omega
    · simp only [Addr.eval, E.eval, BinOp.eval, hsp_m48]; intro heq
      have h0 := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h0
      rw [heq, h0] at h1; omega
  have hmfPro : HbtMemFrame sp targetLeaf sigBase (sigBase + htL layer + height) s s1 :=
    HbtMemFrame.of_memEqOutside_single hmemPro ⟨(sp.toNat - 48, sp.toNat), by simp [htBuildTreeMem], le_rfl, le_rfl⟩ (by omega)
  have hsp_saved : s1.getMem (sp - 48#64) = s.getReg .x1 ∧
      s1.getMem (sp - 48#64 + 8#64) = s.getReg .x22 ∧
      s1.getMem (sp - 48#64 + 16#64) = s.getReg .x23 ∧
      s1.getMem (sp - 48#64 + 24#64) = s.getReg .x24 ∧
      s1.getMem (sp - 48#64 + 32#64) = s.getReg .x25 := by
    have hne : ∀ a b : Nat, a ≤ 32 → b ≤ 32 → a ≠ b → sp - 48#64 + BitVec.ofNat 64 a ≠ sp - 48#64 + BitVec.ofNat 64 b := fun a b ha hb hab heq => by
      have := congrArg BitVec.toNat heq; rw [hsp_sub_nat a (by omega), hsp_sub_nat b (by omega)] at this; omega
    have hstk_ne0 : ∀ (c : Word) (b : Nat), 0 < b → b ≤ 32 →
        s.getReg .x2 + c = sp - 48#64 + BitVec.ofNat 64 b →
        sp - 48#64 ≠ Addr.eval s ⟨some (.reg .x2), c⟩ := fun c b hb1 hb2 hc => by
      dsimp only [Addr.eval, E.eval]; rw [hc]
      have h := hne 0 b (by omega) hb2 (by omega)
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
    have hstk_ne : ∀ (a : Nat) (c : Word) (b : Nat), a ≤ 32 → b ≤ 32 → a ≠ b →
        s.getReg .x2 + c = sp - 48#64 + BitVec.ofNat 64 b →
        sp - 48#64 + BitVec.ofNat 64 a ≠ Addr.eval s ⟨some (.reg .x2), c⟩ := fun a c b ha hb hab hc => by
      dsimp only [Addr.eval, E.eval]; rw [hc]; exact hne a b ha hb hab
    have hstk_eq0 : sp - 48#64 = Addr.eval s ⟨some (.reg .x2), 0xffffffffffffffd0#64⟩ := by
      dsimp only [Addr.eval, E.eval]; exact hsp_m48.symm
    have hstk_eq : ∀ (a : Nat) (c : Word),
        s.getReg .x2 + c = sp - 48#64 + BitVec.ofNat 64 a →
        sp - 48#64 + BitVec.ofNat 64 a = Addr.eval s ⟨some (.reg .x2), c⟩ := fun a c hc => by
      dsimp only [Addr.eval, E.eval]; exact hc.symm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [hbtSymPrologue.res, memEval]
      rw [if_neg (hstk_ne0 _ 32 (by omega) (by omega) hsp_m16),
          if_neg (hstk_ne0 _ 24 (by omega) (by omega) hsp_m24),
          if_neg (hstk_ne0 _ 16 (by omega) (by omega) hsp_m32),
          if_neg (hstk_ne0 _ 8 (by omega) (by omega) hsp_m40),
          if_pos hstk_eq0]; rfl
    · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [hbtSymPrologue.res, memEval]
      rw [if_neg (hstk_ne 8 _ 32 (by omega) (by omega) (by omega) hsp_m16),
          if_neg (hstk_ne 8 _ 24 (by omega) (by omega) (by omega) hsp_m24),
          if_neg (hstk_ne 8 _ 16 (by omega) (by omega) (by omega) hsp_m32),
          if_pos (hstk_eq 8 _ hsp_m40)]; rfl
    · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [hbtSymPrologue.res, memEval]
      rw [if_neg (hstk_ne 16 _ 32 (by omega) (by omega) (by omega) hsp_m16),
          if_neg (hstk_ne 16 _ 24 (by omega) (by omega) (by omega) hsp_m24),
          if_pos (hstk_eq 16 _ hsp_m32)]; rfl
    · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [hbtSymPrologue.res, memEval]
      rw [if_neg (hstk_ne 24 _ 32 (by omega) (by omega) (by omega) hsp_m16),
          if_pos (hstk_eq 24 _ hsp_m24)]; rfl
    · dsimp only [s1]; rw [SymState.toState_getMem]; dsimp only [hbtSymPrologue.res, memEval]
      rw [if_pos (hstk_eq 32 _ hsp_m16)]; rfl
  have hs1_2 : s1.getReg .x2 = sp - 48#64 := by
    simp only [s1, SymState.toState_getReg, hbtSymPrologue.res, RegFile.get, E.eval, BinOp.eval, hsp_m48]
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 (0 * 2 ^ height) := by
    simp [s1, hbtSymPrologue.res, RegFile.get, E.eval]
  have hs1_23 : s1.getReg .x23 = BitVec.ofNat 64 (2 ^ height) := by
    simp only [s1, SymState.toState_getReg, hbtSymPrologue.res, RegFile.get, E.eval, BinOp.eval, hs3]
    rw [bv_ofNat_toNat_small (by omega), Nat.mod_eq_of_lt (by omega : height < 64),
      show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_shl, Nat.one_mul]
  have hsub := hbtSubtree_spec lay skSeed layer tree height sigBase targetLeaf saveV sp
    hl hh1 hh2 htl_lt hsp_al hsp_lo hsp_hi hnarC hnarA height 0 s1 le_rfl (by simp) hpc1
    hs1_2 (by rw [hregsPro .x9 (by decide), hs1]) (by rw [hregsPro .x18 (by decide), hs2])
    (by rw [hregsPro .x19 (by decide), hs3]) (by rw [hregsPro .x20 (by decide), hs4])
    (by rw [hregsPro .x21 (by decide), hs5]) hs1_22 hs1_23
    (by rw [hregsPro .x26 (by decide), hs10]) (by rw [hregsPro .x27 (by decide), hs11])
    (by rw [hmfPro.getMem_skSeed.1, hsk0]) (by rw [hmfPro.getMem_skSeed.2, hsk1])
    (fun tl htl => TabsAt.of_hbtFrame hmfPro hsp_lo (htab tl htl))
    (fun tl htl => by
      obtain ⟨hsb, hhz, vf, hvf, hdigs⟩ := hsave tl htl
      refine ⟨hsb, fun _ idx h1 h2 h3 => ?_, fun hlt => absurd hlt (lt_irrefl _), vf, hvf, fun ci hci =>
        ⟨(hdigs ci hci).1, by rw [hmfPro.getByte_digits hsp_lo (lt_of_lt_of_le hci (htL_le_23 layer))]; exact (hdigs ci hci).2⟩⟩
      exact (SigSlotEq.of_memEqOutside hmemPro (fun r hr => by simp at hr; rw [hr]; omega) h3).hi_zero (hhz idx h1 h2 h3))
  have hpro_sub := SimRun.steps_then hstPro hsub
  have hfinal := SimRun.then_steps hpro_sub
    (f := fun s2 =>
      let s3 := hbtSymNoAuth0.res.st.toState s2 (hbtSymNoAuth0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 141) - 0x1000#64))
      let s4 := hbtSymEpilogue.res.st.toState s3 (hbtSymEpilogue.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 196) - 0x1000#64))
      s4.setPC (s4.getReg .x1 &&& ~~~1#64))
    (k := 8) (cyc := 8)
    (fun s2 _ _ ⟨_, ⟨hs2_pc, _, hs2_24, _, _, _, _, hregsS, _, _, _, _, _, _, _, _⟩, _, _⟩ _ => by
      have hstNA0 := symRun_reloc hbtSymNoAuth0 hbtIndepNoAuth0 hsubNA0 s2 hs2_pc trivial
      set s3 := hbtSymNoAuth0.res.st.toState s2 (hbtSymNoAuth0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 141) - 0x1000#64))
      have hpc3 : s3.pc = base + BitVec.ofNat 64 (4 * 196) := by
        simp only [s3, SymState.toState_pc, hbtSymNoAuth0.res, E.eval, CmpOp.eval,
          hs2_24, hregsS .x19 (by decide), hregsPro .x19 (by decide), hs3, beq_self_eq_true, ↓reduceIte]
        exact bv_reloc_idx base 141 55
      have hs3_2 : s3.getReg .x2 = sp - 48#64 := by
        rw [SymState.regsPreserved hbtPresNoAuth0 s2 _ .x2 (by simp), hregsS .x2 (by decide), hs1_2]
      have hoblEpi : hbtSymEpilogue.res.obligs s3 := by
        simp only [Result.obligs, hbtSymEpilogue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hs3_2, BitVec.add_zero]
        exact ⟨accessValid_of_nat _ 8 (by rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, hsp_sub_nat 32 (by omega)]; omega)
            (by rw [show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, hsp_sub_nat 32 (by omega)]; omega),
          accessValid_of_nat _ 8 (by rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, hsp_sub_nat 24 (by omega)]; omega)
            (by rw [show (24#64 : Word) = BitVec.ofNat 64 24 from rfl, hsp_sub_nat 24 (by omega)]; omega),
          accessValid_of_nat _ 8 (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hsp_sub_nat 16 (by omega)]; omega)
            (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hsp_sub_nat 16 (by omega)]; omega),
          accessValid_of_nat _ 8 (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hsp_sub_nat 8 (by omega)]; omega)
            (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hsp_sub_nat 8 (by omega)]; omega),
          accessValid_of_nat _ 8 (by have h0 := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h0; omega)
            (by have h0 := hsp_sub_nat 0 (by omega); simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h0; omega)⟩
      have hstEpi := symRun_reloc hbtSymEpilogue hbtIndepEpilogue hsubEpi s3 hpc3 hoblEpi
      set s4 := hbtSymEpilogue.res.st.toState s3 (hbtSymEpilogue.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 196) - 0x1000#64))
      have hpc4 : s4.pc = base + BitVec.ofNat 64 (4 * 202) := by
        simp only [s4, SymState.toState_pc, hbtSymEpilogue.res, E.eval]; exact bv_reloc_idx base 196 6
      have hstRet := Steps.of_ret lay.hSeg5 61 hbtSeg5_61 s4
        (by rw [hpc4, BitVec.add_assoc, bv_ofNat_add])
      exact Steps.of_eq ((hstNA0.trans hstEpi).trans hstRet) rfl rfl)
  refine hfinal.conseq (m₂ := htBuildTreeMaxSteps height) (by unfold htBuildTreeMaxSteps; omega) ?_
  rintro t res c ⟨s2, c1, ⟨cSub, ⟨_, _, _, _, hs2_14, hs2_15, hs2_16, hregsS, hmfS, hstkS, _, hc1S, _, _, hstS, hcyS⟩, _, rfl⟩, _, rfl, rfl⟩ _
  set s3 := hbtSymNoAuth0.res.st.toState s2 (hbtSymNoAuth0.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 141) - 0x1000#64))
  set s4 := hbtSymEpilogue.res.st.toState s3 (hbtSymEpilogue.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 196) - 0x1000#64))
  have hregsNA0 : RegsPreserved [] s2 s3 := SymState.regsPreserved hbtPresNoAuth0 s2 _
  have hmemNA0 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil hbtMemNilNoAuth0 s2 _
  have hregsEpi : RegsPreserved [.x1, .x2, .x22, .x23, .x24, .x25] s3 s4 := SymState.regsPreserved hbtPresEpilogue s3 _
  have hmemEpi : ∀ a, s4.getMem a = s2.getMem a := fun a => (SymState.memEq_of_nil hbtMemNilEpilogue s3 _ a).trans (hmemNA0 a)
  have hs3_2 : s3.getReg .x2 = sp - 48#64 := by rw [hregsNA0 .x2 (by simp), hregsS .x2 (by decide), hs1_2]
  have hs4_ra : s4.getReg .x1 = s.getReg .x1 := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, hs3_2, hmemNA0]
    have := hstkS 0#64 (by simp); simp only [BitVec.add_zero] at this; rw [this, hsp_saved.1]
  have hs4_sp : s4.getReg .x2 = sp := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hs3_2]
    bv_omega
  have hs4_22 : s4.getReg .x22 = s.getReg .x22 := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hs3_2, hmemNA0]
    rw [hstkS 8#64 (by simp), hsp_saved.2.1]
  have hs4_23 : s4.getReg .x23 = s.getReg .x23 := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hs3_2, hmemNA0]
    rw [hstkS 16#64 (by simp), hsp_saved.2.2.1]
  have hs4_24 : s4.getReg .x24 = s.getReg .x24 := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hs3_2, hmemNA0]
    rw [hstkS 24#64 (by simp), hsp_saved.2.2.2.1]
  have hs4_25 : s4.getReg .x25 = s.getReg .x25 := by
    simp only [s4, SymState.toState_getReg, hbtSymEpilogue.res, RegFile.get, E.eval, BinOp.eval, hs3_2, hmemNA0]
    rw [hstkS 32#64 (by simp), hsp_saved.2.2.2.2]
  have hmem_s2_t : ∀ a, (s4.setPC (s4.getReg .x1 &&& ~~~1#64)).getMem a = s2.getMem a := fun a => by
    rw [MachineState.getMem_setPC, hmemEpi a]
  refine ⟨by change s4.getReg .x1 &&& ~~~1#64 = _; rw [hs4_ra],
    by rw [MachineState.getReg_setPC, hregsEpi .x14 (by decide), hregsNA0 .x14 (by simp), hs2_14],
    by rw [MachineState.getReg_setPC, hregsEpi .x15 (by decide), hregsNA0 .x15 (by simp), hs2_15],
    by rw [MachineState.getReg_setPC, hregsEpi .x16 (by decide), hregsNA0 .x16 (by simp), hs2_16.1],
    ?_, (hmfPro.trans hmfS).trans (HbtMemFrame.of_eq hmem_s2_t), ?_,
    by simp only [ExecCost.add, htBuildTreeMaxSteps]; omega,
    by simp only [ExecCost.add, htBuildTreeMaxCycles]; omega⟩
  · intro r hr
    rw [MachineState.getReg_setPC]
    by_cases h1 : r = .x1; · subst h1; exact hs4_ra
    by_cases h2 : r = .x2; · subst h2; exact hs4_sp
    by_cases h22 : r = .x22; · subst h22; exact hs4_22
    by_cases h23 : r = .x23; · subst h23; exact hs4_23
    by_cases h24 : r = .x24; · subst h24; exact hs4_24
    by_cases h25 : r = .x25; · subst h25; exact hs4_25
    have hnotE : r ∉ ([.x1, .x2, .x22, .x23, .x24, .x25] : List Reg) := by simp [h1, h2, h22, h23, h24, h25]
    have hnotB : r ∉ hbtBodyClob := hbtBodyClob_of_htBuildTreeClob r hr h1 h2 h22 h23 h24 h25
    have hnotP : r ∉ ([.x2, .x22, .x23] : List Reg) := by simp [h2, h22, h23]
    rw [hregsEpi r hnotE, hregsNA0 r (by simp), hregsS r hnotB, hregsPro r hnotP]
  · intro tl htl
    have hdiv0 : tl / 2 ^ height = 0 := Nat.div_eq_of_lt (htl_lt tl htl)
    obtain ⟨hlA, hlS, hCh, hAu, _⟩ := hc1S tl htl hdiv0
    exact ⟨hlA, hlS,
      fun ci hci => (SigSlotEq.of_eq hmem_s2_t (sigBase + ci)).sigNodeAt (hCh ci hci),
      fun h hh => (SigSlotEq.of_eq hmem_s2_t (sigBase + htL layer + h)).sigNodeAt (hAu h hh)⟩

/-! ============================================================================
    SECTION 6: Complete `keygen` Verification (`Certificate` Exports)
    ============================================================================ -/

private theorem pc_writeBytesAsWords (s : MachineState) (base : Word) (bs : List (BitVec 8)) :
    (s.writeBytesAsWords base bs).pc = s.pc := by
  induction bs using WellFounded.induction (measure List.length).wf generalizing s base with
  | h bs ih =>
    cases bs with
    | nil => unfold MachineState.writeBytesAsWords; rfl
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      exact (ih _ (show ((b :: bs').drop 8).length < (b :: bs').length by simp) _ _).trans rfl

private theorem calls_eq_hashCalls {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    calls h p = hashCalls h p := rfl

private theorem qBlocks_eq_compBlocks {α : Type} (h : Hash) (p : OracleComp HashSpec α) :
    qBlocks h p = compBlocks h p := rfl

private theorem initialState_keygen_props (sk : SecretKey) :
    let s0 := initialState submission .keygen sk
    s0.pc = 0x1000#64 ∧
    s0.getReg .x2 = BitVec.ofNat 64 MEMORY_BYTES ∧
    s0.getMem 16#64 = (skSeedOf sk).extractLsb' 0 64 ∧
    s0.getMem 24#64 = (skSeedOf sk).extractLsb' 64 64 := by
  have hdata : Riscv.dataBase keygenImage = MEMORY_BYTES := by decide
  have hbytes : ∀ i < 32,
      (initialState submission .keygen sk).getByte (0#64 + BitVec.ofNat 64 i) = sk.extractLsb' (8 * i) 8 := by
    intro i hi
    unfold initialState inputBuffers
    simp only [submission, bgs4Layout, LAYOUT_SK, List.foldl_cons, List.foldl_nil,
      show keygenImage.data = [] from rfl, MachineState.writeBytesAsWords]
    rw [show (BitVec.ofNat 64 0 : Word) = 0#64 from rfl]
    change ((Riscv.initialMachine.writeBytesAsWords 0#64 (bytes sk)).setReg .x2 _).getByte _ = _
    unfold MachineState.getByte
    rw [MachineState.getMem_setReg]
    exact getByte_writeBytesAsWords_bytes Riscv.initialMachine 0#64 sk (by decide) (by decide) i hi
  have hsk0 : (initialState submission .keygen sk).getMem 16#64 = (skSeedOf sk).extractLsb' 0 64 := by
    have h1 := getMem_of_getByte (initialState submission .keygen sk) 0#64 sk (by decide) (by decide) hbytes 2 (by omega)
    rw [show (0#64 + BitVec.ofNat 64 (8 * 2) : Word) = 16#64 by decide] at h1
    rw [h1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [skSeedOf, hi, show i < 128 by omega]
  have hsk1 : (initialState submission .keygen sk).getMem 24#64 = (skSeedOf sk).extractLsb' 64 64 := by
    have h1 := getMem_of_getByte (initialState submission .keygen sk) 0#64 sk (by decide) (by decide) hbytes 3 (by omega)
    rw [show (0#64 + BitVec.ofNat 64 (8 * 3) : Word) = 24#64 by decide] at h1
    rw [h1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [skSeedOf, hi, show 64 + i < 128 by omega, show 128 + (64 + i) = 192 + i by omega]
  refine ⟨?_, ?_, hsk0, hsk1⟩
  · unfold initialState inputBuffers
    simp only [submission, bgs4Layout, LAYOUT_SK, List.foldl_cons, List.foldl_nil,
      show keygenImage.data = [] from rfl]
    change ((Riscv.initialMachine.writeBytesAsWords _ []).writeBytesAsWords _ _).pc = 0x1000#64
    rw [pc_writeBytesAsWords, pc_writeBytesAsWords]; rfl
  · unfold initialState
    simp only [submission, hdata]
    exact MachineState.getReg_setReg_eq (by decide)

private theorem readBuffer_pk_eq_nodeLo (s : MachineState) (root : Node)
    (h0 : s.getMem 32#64 = nodeLo0 root) (h1 : s.getMem 40#64 = nodeLo1 root) :
    readBuffer s LAYOUT_PK 16 = nodeLo root := by
  have hrb := readBuffer_eq_packWords s 32#64 2 (by decide) (by decide)
  rw [show (32#64 : Word).toNat = LAYOUT_PK from rfl] at hrb
  rw [hrb]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_cast]
  by_cases h64 : i < 64
  · have hu := Wire.unpackWord_packWords 2 (fun j => s.getMem (32#64 + BitVec.ofNat 64 (8 * j))) (j := 0) (by decide)
    have hb := congrArg (fun w : Word => w.getLsbD i) hu
    simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb', Nat.mul_zero, Nat.zero_add,
      h64, decide_true, Bool.true_and, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h0] at hb
    rw [hb]; simp [nodeLo0, nodeLo, h64, hi]
  · have hu := Wire.unpackWord_packWords 2 (fun j => s.getMem (32#64 + BitVec.ofNat 64 (8 * j))) (j := 1) (by decide)
    have hb := congrArg (fun w : Word => w.getLsbD (i - 64)) hu
    simp only [Wire.unpackWord, BitVec.getLsbD_extractLsb',
      show i - 64 < 64 by omega, decide_true, Bool.true_and,
      show 64 * 1 + (i - 64) = i by omega, show (32#64 + BitVec.ofNat 64 (8 * 1) : Word) = 40#64 by decide, h1] at hb
    rw [hb]; simp [nodeLo1, nodeLo, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega, hi]

theorem keygen_execSim (sk : SecretKey) :
    ExecSim
      (fun exec out blks _ =>
        exec.exit = .success ∧
        exec.cycles < CYCLE_LIMIT ∧
        exec.compressions = blks ∧
        out = some (readOutput bgs4Sizes bgs4Layout .keygen exec.state))
      (Riscv.execute keygenImage CYCLE_LIMIT (initialState submission .keygen sk))
      (keygenIdeal sk) := by
  obtain ⟨hpc0, hsp0, hsk0, hsk1⟩ := initialState_keygen_props sk
  set s0 := initialState submission .keygen sk
  have hsubPre : CodeAt keygenImage 0x1000#64 kgBlkPre :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hsubPost : CodeAt keygenImage 0x1020#64 kgBlkPost :=
    CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have hstPre := symRun_reloc kgSymPre kgIndepPre hsubPre s0 hpc0 trivial
  set s1 := kgSymPre.res.st.toState s0 (kgSymPre.res.pc.eval s0 + (0x1000#64 - 0x1000#64))
  have hpc1 : s1.pc = 0x101c#64 := by simp [s1, kgSymPre.res, E.eval]
  have hregsPre : RegsPreserved [.x9, .x18, .x19, .x20, .x21, .x26, .x27] s0 s1 :=
    SymState.regsPreserved kgPresPre s0 _
  have hmemPre : ∀ a, s1.getMem a = s0.getMem a := SymState.memEq_of_nil kgMemNilPre s0 _
  have hstCall : Steps keygenImage s1 1 1 ((s1.setReg .x1 0x1020#64).setPC KG_PC_ht_build_tree) :=
    jal_step_of_word (w := 0x0d8000ef#32) (off := 0x000d8#21)
      (fetch_at_word (idx := 7) rfl s1 (by simpa using hpc1) (by decide))
      rfl hpc1 (by decide) (by decide)
  set s2 := (s1.setReg .x1 0x1020#64).setPC KG_PC_ht_build_tree
  have hregs_1_2 : RegsPreserved [.x1] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hhbt := htBuildTree_spec htBuildTreeLayout_keygen (skSeedOf sk) 3 0 (htHeight 3) 0 none none
    (by decide) (by decide) (by decide) (fun _ h => nomatch h) s2 rfl
    (by rw [hregs_1_2 .x2 (by decide), hregsPre .x2 (by decide), hsp0, bv_ofNat_toNat_small (by unfold MEMORY_BYTES; omega)]; unfold MEMORY_BYTES; omega)
    (by rw [hregs_1_2 .x2 (by decide), hregsPre .x2 (by decide), hsp0, bv_ofNat_toNat_small (by unfold MEMORY_BYTES; omega)]; unfold MEMORY_BYTES; omega)
    (by rw [hregs_1_2 .x2 (by decide), hregsPre .x2 (by decide), hsp0, bv_ofNat_toNat_small (by unfold MEMORY_BYTES; omega)])
    (by rw [hregs_1_2 .x9 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval])
    (by rw [hregs_1_2 .x18 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval])
    (by rw [hregs_1_2 .x19 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval, htHeight])
    (by rw [hregs_1_2 .x20 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval, targetLeafWord])
    (by rw [hregs_1_2 .x21 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval])
    (by rw [hregs_1_2 .x26 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval, htL])
    (by rw [hregs_1_2 .x27 (by decide)]; simp [s1, kgSymPre.res, RegFile.get, E.eval, htW])
    (by change s1.getMem 16#64 = _; rw [hmemPre, hsk0])
    (by change s1.getMem 24#64 = _; rw [hmemPre, hsk1])
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ h => nomatch h)
  have hpre_hbt := SimRun.steps_then (Steps.of_eq (hstPre.trans hstCall) rfl rfl : Steps keygenImage s0 8 8 s2) hhbt
  have hpost := SimRun.then_steps hpre_hbt
    (f := fun s3 => kgSymPost.res.st.toState s3 (kgSymPost.res.pc.eval s3 + (0x1020#64 - 0x1000#64)))
    (k := 4) (cyc := 4)
    (fun s3 _ _ ⟨_, ⟨hs3_pc, _, _, _, _, _, _, _, _⟩, _, _⟩ _ => by
      have hs3_pc' : s3.pc = 0x1020#64 := by
        rw [hs3_pc]; change ((s1.setReg .x1 0x1020#64).setPC _).getReg .x1 &&& ~~~1#64 = _
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)]; decide
      have hoblPost : kgSymPost.res.obligs s3 := by
        simp [Result.obligs, kgSymPost.res, Oblig.all]
      exact Steps.of_eq (symRun_reloc kgSymPost kgIndepPost hsubPost s3 hs3_pc' hoblPost) rfl rfl)
  have hkg := hpost.map (fun r => some (nodeLo r.1))
  have hideal_eq : (fun r : Node × List Node × List Node => some (nodeLo r.1)) <$>
      treehashM (skSeedOf sk) 3 0 none none (htHeight 3) 0 = keygenIdeal sk := by
    unfold keygenIdeal
    rw [map_eq_bind_pure_comp]
    congr 1
  rw [hideal_eq] at hkg
  have hstep_lim : 8 + htBuildTreeMaxSteps (htHeight 3) + 4 + 1 ≤ CYCLE_LIMIT := by
    rw [show htHeight 3 = 8 from rfl]
    simp only [htBuildTreeMaxSteps, subtreeMaxSteps, CYCLE_LIMIT]; omega
  refine hkg.halt (fuel := CYCLE_LIMIT) hstep_lim ?_
  rintro t out c ⟨r, ⟨s3, c1, ⟨cHbt, ⟨_, hs3_14, hs3_15, _, _, _, _, _, hcyHbt⟩, _, rfl⟩, _, rfl, rfl⟩, rfl⟩ _
  have ht_pc : (kgSymPost.res.st.toState s3 (kgSymPost.res.pc.eval s3 + (0x1020#64 - 0x1000#64))).pc = 0x1030#64 := by
    simp [kgSymPost.res, E.eval]
  have hfHalt : fetch keygenImage (kgSymPost.res.st.toState s3 (kgSymPost.res.pc.eval s3 + (0x1020#64 - 0x1000#64))) =
      some (.base .ECALL) := by
    rw [fetch_at_word (idx := 12) rfl _ (by simpa using ht_pc) (by decide), decode_ecall]
  have ht_t0 : (kgSymPost.res.st.toState s3 (kgSymPost.res.pc.eval s3 + (0x1020#64 - 0x1000#64))).getReg .x5 = 1#64 := by
    simp [kgSymPost.res, RegFile.get, E.eval]
  have ht_a0 : (kgSymPost.res.st.toState s3 (kgSymPost.res.pc.eval s3 + (0x1020#64 - 0x1000#64))).getReg .x10 = 0#64 := by
    simp [kgSymPost.res, RegFile.get, E.eval]
  have ht_pk0 : (kgSymPost.res.st.toState s3 (kgSymPost.res.pc.eval s3 + (0x1020#64 - 0x1000#64))).getMem 32#64 = nodeLo0 r.1 := by
    simp [kgSymPost.res, memEval, Addr.eval, E.eval, hs3_14]
  have ht_pk1 : (kgSymPost.res.st.toState s3 (kgSymPost.res.pc.eval s3 + (0x1020#64 - 0x1000#64))).getMem 40#64 = nodeLo1 r.1 := by
    simp [kgSymPost.res, memEval, Addr.eval, E.eval, hs3_15]
  refine ⟨hfHalt, ht_t0, ?_, ?_, rfl, ?_⟩
  · dsimp only
    rw [show (0 : Word) = 0#64 from rfl, ht_a0]
    rfl
  · simp only [ExecCost.add]
    have hlim : htBuildTreeMaxCycles (htHeight 3) + 13 < CYCLE_LIMIT := by
      rw [show htHeight 3 = 8 from rfl]
      simp only [htBuildTreeMaxCycles, subtreeMaxCycles, CYCLE_LIMIT]; omega
    omega
  · simp only [readOutput, bgs4Layout, readBuffer_pk_eq_nodeLo _ r.1 ht_pk0 ht_pk1]
    rfl

theorem keygen_output (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).output =
      evalWithAnswerFn h (idealProgram .keygen sk) := by
  have hev := (keygen_execSim sk).eval h
  obtain ⟨hexit, _, _, hout⟩ := hev
  unfold Submission.run
  rw [show submission.image .keygen = keygenImage from rfl, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  dsimp only
  rw [if_pos hexit, show submission.sizes = bgs4Sizes from rfl, show submission.layout = bgs4Layout from rfl,
    ← hout, show idealProgram .keygen sk = keygenIdeal sk from rfl]

/-! Field lemmas for `Submission.run`, stated for an abstract `sub` so that no defeq check can
unfold the concrete RISC-V execution (doing so on `submission` blows past 10 GiB RSS). -/

private theorem evalWithAnswerFn_run_keygen_compressions (h : Hash) (sub : Submission) (sk : SecretKey) :
    (evalWithAnswerFn h (sub.run .keygen sk)).compressions =
      (evalWithAnswerFn h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk))).compressions := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem evalWithAnswerFn_run_keygen_cycles (h : Hash) (sub : Submission) (sk : SecretKey) :
    (evalWithAnswerFn h (sub.run .keygen sk)).cycles =
      (evalWithAnswerFn h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk))).cycles := by
  unfold Submission.run
  rw [evalWithAnswerFn_bind, evalWithAnswerFn_pure]

private theorem calls_run_keygen (h : Hash) (sub : Submission) (sk : SecretKey) :
    calls h (sub.run .keygen sk) =
      hashCalls h (Riscv.execute (sub.image .keygen) CYCLE_LIMIT (initialState sub .keygen sk)) := by
  unfold Submission.run
  rw [Security.FiniteTable.calls_bind]
  simp only [Security.FiniteTable.calls_pure, Nat.add_zero]
  exact calls_eq_hashCalls h _

private theorem idealProgram_keygen (sk : SecretKey) :
    idealProgram .keygen sk = keygenIdeal sk := rfl

theorem keygen_compressions (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).compressions =
      compBlocks h (idealProgram .keygen sk) := by
  obtain ⟨_, _, hcomp, _⟩ := (keygen_execSim sk).eval h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [evalWithAnswerFn_run_keygen_compressions h submission sk, himg, hcomp, idealProgram_keygen]
  exact qBlocks_eq_compBlocks h (keygenIdeal sk)

theorem keygen_calls (h : Hash) (sk : SecretKey) :
    calls h (idealProgram .keygen sk) ≤ calls h (submission.run .keygen sk) := by
  have heq := (keygen_execSim sk).hashCalls_eq h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [calls_eq_hashCalls, idealProgram_keygen, calls_run_keygen h submission sk, himg, heq]

theorem keygen_termination (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (submission.run .keygen sk)).cycles < CYCLE_LIMIT := by
  obtain ⟨_, hcyc, _, _⟩ := (keygen_execSim sk).eval h
  have himg : submission.image .keygen = keygenImage := rfl
  rw [evalWithAnswerFn_run_keygen_cycles h submission sk, himg]
  exact hcyc

end ShrincsGolfCandidate.Bgs4.Machine.BuildTree
