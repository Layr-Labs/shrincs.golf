import ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignTail
import ShrincsGolfCandidate.M167_2832.Machine.HtTreeSignProof
import ShrincsGolfCandidate.M167_2832.Machine.SgHtSignBody

/-!
# Compact HT Sign Subtree & Leaf-Skip Body Shard (`GolfHtSignBody.lean`)

Proves `ghs_body_l012_spec` (`100..145`) and `ghs_body_l3_spec` (`97..99`, `112..133`, `146..155`)
for `CODE_golf_ht_sign` (`165` insns at `SG_PC_ht_sign = 0x2d04#64`), composing `htSubtree_spec` /
`htLeafSkip_spec` with `GolfHtSignTail.{ghs_split_chains_spec, ghs_auth_l012_spec, ghs_auth_l3_spec}`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignBody

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Wire
open ShrincsGolfCandidate.M167_2832.WotsCode
open ShrincsGolfCandidate.M167_2832.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.LeafHashSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.HtTreeSignProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignBody
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignHelpers
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignGrind
open ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignTail

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Symbolic Basic Blocks (`97..111`) -/

private def ghsDoL3ArgBlk  : List (BitVec 32) := (CODE_golf_ht_sign.drop 97).take 1
private def ghsL012InitBlk : List (BitVec 32) := (CODE_golf_ht_sign.drop 100).take 5
private def ghsSubArgBlk   : List (BitVec 32) := (CODE_golf_ht_sign.drop 105).take 1
private def ghsSubStArgBlk : List (BitVec 32) := (CODE_golf_ht_sign.drop 107).take 1
private def ghsSubNextBlk  : List (BitVec 32) := (CODE_golf_ht_sign.drop 109).take 3

shrincs_block ghsDoL3ArgSym  := symRun {} ghsDoL3ArgBlk  0x1000#64 4
shrincs_block ghsL012InitSym := symRun {} ghsL012InitBlk 0x1000#64 8
shrincs_block ghsSubArgSym   := symRun {} ghsSubArgBlk   0x1000#64 4
shrincs_block ghsSubStArgSym := symRun {} ghsSubStArgBlk 0x1000#64 4
shrincs_block ghsSubNextSym  := symRun {} ghsSubNextBlk  0x1000#64 6

private theorem ghsIndepDoL3Arg  : allPcIndep ghsDoL3ArgBlk  = true := rfl
private theorem ghsIndepL012Init : allPcIndep ghsL012InitBlk = true := rfl
private theorem ghsIndepSubArg   : allPcIndep ghsSubArgBlk   = true := rfl
private theorem ghsIndepSubStArg : allPcIndep ghsSubStArgBlk = true := rfl
private theorem ghsIndepSubNext  : allPcIndep ghsSubNextBlk  = true := rfl

private theorem ghsPresDoL3Arg  : regFilePreserved [.x10] ghsDoL3ArgSym.res.st.regs = true := rfl
private theorem ghsPresL012Init : regFilePreserved [.x5, .x8, .x9, .x11, .x18] ghsL012InitSym.res.st.regs = true := rfl
private theorem ghsPresSubArg   : regFilePreserved [.x10] ghsSubArgSym.res.st.regs = true := rfl
private theorem ghsPresSubStArg : regFilePreserved [.x6] ghsSubStArgSym.res.st.regs = true := rfl
private theorem ghsPresSubNext  : regFilePreserved [.x8, .x11] ghsSubNextSym.res.st.regs = true := rfl

private theorem ghsMemDoL3Arg  : ghsDoL3ArgSym.res.st.mem  = [] := rfl
private theorem ghsMemL012Init : ghsL012InitSym.res.st.mem = [] := rfl
private theorem ghsMemSubArg   : ghsSubArgSym.res.st.mem   = [] := rfl
private theorem ghsMemSubStArg : ghsSubStArgSym.res.st.mem = [] := rfl
private theorem ghsMemSubNext  : ghsSubNextSym.res.st.mem  = [] := rfl

/-! ### Shared Footprint -/

def ghsBodyRange (ly : Nat) (sp176 : Word) : List (Nat × Nat) :=
  [(0x1000, 0x1060),
   (0x1600, 0x1780),
   (0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24),
   (0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 1)),
   (0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + hsLayerMerkleLen ly)),
   (0x5c600, 0x5cac0),
   (sp176.toNat - 768, sp176.toNat + 56)]

/-! ### Part 1: `ghs_body_l012_spec` (`100..145`) -/

private theorem ghs_l012_pre_step {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_golf_ht_sign)
    (ly : Nat) (hly : ly < 3) (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x190#64)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (htL ly)) :
    ∃ s1 : MachineState,
      Steps image s 7 7 s1 ∧
      s1.pc = SG_PC_ht_subtree ∧
      s1.getReg .x1  = SG_PC_ht_sign + 0x1ac#64 ∧
      s1.getReg .x8  = 32#64 ∧
      s1.getReg .x9  = BitVec.ofNat 64 (htHeight ly - 1) ∧
      s1.getReg .x10 = BitVec.ofNat 64 (htHeight ly - 1) ∧
      s1.getReg .x11 = 0#64 ∧
      s1.getReg .x18 = BitVec.ofNat 64 (2 ^ (htHeight ly - 1)) ∧
      RegsPreserved [.x1, .x5, .x8, .x9, .x10, .x11, .x18] s s1 ∧
      (∀ a, s1.getMem a = s.getMem a) := by
  have h13 := ghs_htL_sub13_eq ly hly
  have hhalf : 1#64 <<< ((BitVec.ofNat 64 (htHeight ly - 1)).toNat % 64) = BitVec.ofNat 64 (2 ^ (htHeight ly - 1)) := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hstI := symRun_reloc ghsL012InitSym ghsIndepL012Init (CodeAt.sub hs 100 5 (by decide)) s hpc (by trivial)
  set s0 := ghsL012InitSym.res.st.toState s (ghsL012InitSym.res.pc.eval s + ((SG_PC_ht_sign + 0x190#64) - 0x1000#64))
  have hs0pc : s0.pc = SG_PC_ht_sign + 0x1a4#64 := by
    rw [SymState.toState_pc]; dsimp only [ghsL012InitSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x190#64 0x1014#64 0x1a4#64 (by decide)
  have hs0pr : RegsPreserved [.x5, .x8, .x9, .x11, .x18] s s0 := regsPreserved_of_sym ghsPresL012Init s _
  have hs0m : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemL012Init s _
  have hs0_9 : s0.getReg .x9 = BitVec.ofNat 64 (htHeight ly - 1) := by
    simp only [s0, SymState.toState_getReg, ghsL012InitSym.res, RegFile.get, E.eval, BinOp.eval, h25]; exact h13
  have hs0_18 : s0.getReg .x18 = BitVec.ofNat 64 (2 ^ (htHeight ly - 1)) := by
    simp only [s0, SymState.toState_getReg, ghsL012InitSym.res, RegFile.get, E.eval, BinOp.eval, h25, h13]; exact hhalf
  have hstA := symRun_reloc ghsSubArgSym ghsIndepSubArg (CodeAt.sub hs 105 1 (by decide)) s0 hs0pc (by trivial)
  set s0a := ghsSubArgSym.res.st.toState s0 (ghsSubArgSym.res.pc.eval s0 + ((SG_PC_ht_sign + 0x1a4#64) - 0x1000#64))
  have hs0apc : s0a.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 106) := by
    rw [SymState.toState_pc]; dsimp only [ghsSubArgSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x1a4#64 0x1004#64 (BitVec.ofNat 64 (4 * 106)) (by decide)
  have hs0apr : RegsPreserved [.x10] s0 s0a := regsPreserved_of_sym ghsPresSubArg s0 _
  have hs0am : ∀ a, s0a.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil ghsMemSubArg s0 _ a).trans (hs0m a)
  have hjal := sg_jal hs 106 0xb65ff0ef#32 0x1ffb64#21 rfl rfl s0a hs0apc
  set s1 := (s0a.setReg .x1 (s0a.pc + 4#64)).setPC (s0a.pc + signExtend21 0x1ffb64#21)
  refine ⟨s1, Steps.of_eq ((hstI.trans hstA).trans hjal) (by simp [ghsL012InitSym.res, ghsSubArgSym.res]) (by simp [ghsL012InitSym.res, ghsSubArgSym.res]),
    by dsimp only [s1, MachineState.setPC]; rw [hs0apc]; decide,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs0apc]; decide,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0apr .x8 (by decide)]
       simp only [s0, SymState.toState_getReg, ghsL012InitSym.res, RegFile.get, E.eval],
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0apr .x9 (by decide), hs0_9],
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s0a, SymState.toState_getReg, ghsSubArgSym.res, RegFile.get, E.eval, hs0_9],
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0apr .x11 (by decide)]
       simp only [s0, SymState.toState_getReg, ghsL012InitSym.res, RegFile.get, E.eval],
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0apr .x18 (by decide), hs0_18],
    fun r hr => by
      have h1 : r ≠ .x1 := by revert hr; cases r <;> decide
      have h10 : r ≠ .x10 := by revert hr; cases r <;> decide
      have h0 : r ∉ [.x5, .x8, .x9, .x11, .x18] := by revert hr; cases r <;> decide
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1.symm, hs0apr r (by simp [h10]), hs0pr r h0],
    fun a => by dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs0am]⟩

private theorem ghs_l012_mid_step {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_golf_ht_sign)
    (lTop : Node) (sp176 : Word)
    (hsp8 : sp176.toNat % 8 = 0) (hspHi : sp176.toNat + 176 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x1ac#64)
    (hsp : s.getReg .x2 = sp176) (h8 : s.getReg .x8 = 32#64)
    (h10 : s.getReg .x10 = nodeLo0 lTop) (h11 : s.getReg .x11 = nodeLo1 lTop)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit lTop)) :
    ∃ s1 : MachineState,
      Steps image s 12 12 s1 ∧
      s1.pc = SG_PC_ht_subtree ∧
      s1.getReg .x1  = SG_PC_ht_sign + 0x1ac#64 ∧
      s1.getReg .x8  = 0#64 ∧
      s1.getReg .x10 = s.getReg .x9 ∧
      s1.getReg .x11 = s.getReg .x18 ∧
      RegsPreserved [.x1, .x6, .x8, .x10, .x11, .x31] s s1 ∧
      MemEqOutside [(sp176.toNat + 32, sp176.toNat + 56)] s s1 ∧
      NodeAt s1 (sp176 + 32#64) lTop := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have h32N : (sp176 + 32#64).toNat = sp176.toNat + 32 := by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hstSt := symRun_reloc ghsSubStArgSym ghsIndepSubStArg (CodeAt.sub hs 107 1 (by decide)) s hpc (by trivial)
  set s0 := ghsSubStArgSym.res.st.toState s (ghsSubStArgSym.res.pc.eval s + ((SG_PC_ht_sign + 0x1ac#64) - 0x1000#64))
  have hs0pc : s0.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 108) := by
    rw [SymState.toState_pc]; dsimp only [ghsSubStArgSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x1ac#64 0x1004#64 (BitVec.ofNat 64 (4 * 108)) (by decide)
  have hs0pr : RegsPreserved [.x6] s s0 := regsPreserved_of_sym ghsPresSubStArg s _
  have hs0m : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemSubStArg s _
  have hjalT6 := ghs_jal_t6 hs 108 0x0d000fef#32 0xd0#21 rfl rfl s0 hs0pc
  set s0a := (s0.setReg .x31 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 0xd0#21)
  have hs0apc : s0a.pc = SG_PC_ht_sign + 0x280#64 := by dsimp only [s0a, MachineState.setPC]; rw [hs0pc]; decide
  have hs0a_31 : s0a.getReg .x31 = SG_PC_ht_sign + 0x1b4#64 := by
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs0pc]; decide
  have hs0a_6 : s0a.getReg .x6 = sp176 + 32#64 := by
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [s0, SymState.toState_getReg, ghsSubStArgSym.res, RegFile.get, E.eval, BinOp.eval, hsp, h8]
  obtain ⟨s0b, hstSN, hs0bpc, _, hs0bpr, hs0bm, hm0, hm8, hm16⟩ :=
    ghs_storeNode_spec hs (sp176 + 32#64) (by rw [h32N]; omega) (by rw [h32N]; omega) s0a hs0apc hs0a_6
  have hs0bpc' : s0b.pc = SG_PC_ht_sign + 0x1b4#64 := by rw [hs0bpc, hs0a_31]; decide
  have hs0b_r : RegsPreserved [.x6, .x31] s s0b := fun r hr => by
    have h6 : r ≠ .x6 := by revert hr; cases r <;> decide
    have h31 : r ≠ .x31 := by revert hr; cases r <;> decide
    rw [hs0bpr r (by simp [h6])]; dsimp only [s0a]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h31.symm, hs0pr r (by simp [h6])]
  have hstNx := symRun_reloc ghsSubNextSym ghsIndepSubNext (CodeAt.sub hs 109 3 (by decide)) s0b hs0bpc' (by trivial)
  set s0c := ghsSubNextSym.res.st.toState s0b (ghsSubNextSym.res.pc.eval s0b + ((SG_PC_ht_sign + 0x1b4#64) - 0x1000#64))
  have hs0cpc : s0c.pc = SG_PC_ht_sign + 0x1a4#64 := by
    rw [SymState.toState_pc]; dsimp only [ghsSubNextSym.res]
    rw [sgEval_ite_true (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs0b_r .x8 (by decide), h8]; decide)]
    dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x1b4#64 0xff0#64 0x1a4#64 (by decide)
  have hs0cpr : RegsPreserved [.x8, .x11] s0b s0c := regsPreserved_of_sym ghsPresSubNext s0b _
  have hs0cm : ∀ a, s0c.getMem a = s0b.getMem a := SymState.memEq_of_nil ghsMemSubNext s0b _
  have hstA := symRun_reloc ghsSubArgSym ghsIndepSubArg (CodeAt.sub hs 105 1 (by decide)) s0c hs0cpc (by trivial)
  set s0d := ghsSubArgSym.res.st.toState s0c (ghsSubArgSym.res.pc.eval s0c + ((SG_PC_ht_sign + 0x1a4#64) - 0x1000#64))
  have hs0dpc : s0d.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 106) := by
    rw [SymState.toState_pc]; dsimp only [ghsSubArgSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x1a4#64 0x1004#64 (BitVec.ofNat 64 (4 * 106)) (by decide)
  have hs0dpr : RegsPreserved [.x10] s0c s0d := regsPreserved_of_sym ghsPresSubArg s0c _
  have hs0dm : ∀ a, s0d.getMem a = s0b.getMem a := fun a => (SymState.memEq_of_nil ghsMemSubArg s0c _ a).trans (hs0cm a)
  have hjal := sg_jal hs 106 0xb65ff0ef#32 0x1ffb64#21 rfl rfl s0d hs0dpc
  set s1 := (s0d.setReg .x1 (s0d.pc + 4#64)).setPC (s0d.pc + signExtend21 0x1ffb64#21)
  have hs0a_10 : s0a.getReg .x10 = nodeLo0 lTop := by
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0pr .x10 (by decide), h10]
  have hs0a_11 : s0a.getReg .x11 = nodeLo1 lTop := by
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0pr .x11 (by decide), h11]
  have hs0a_12 : s0a.getReg .x12 = BitVec.ofNat 64 (nodeHiBit lTop) := by
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0pr .x12 (by decide), h12]
  refine ⟨s1, Steps.of_eq (((((hstSt.trans hjalT6).trans hstSN).trans hstNx).trans hstA).trans hjal)
      (by simp [ghsSubStArgSym.res, ghsSubNextSym.res, ghsSubArgSym.res])
      (by simp [ghsSubStArgSym.res, ghsSubNextSym.res, ghsSubArgSym.res]),
    by dsimp only [s1, MachineState.setPC]; rw [hs0dpc]; decide,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs0dpc]; decide,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0dpr .x8 (by decide)]
       simp only [s0c, SymState.toState_getReg, ghsSubNextSym.res, RegFile.get, E.eval, BinOp.eval, hs0b_r .x8 (by decide), h8]; decide,
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s0d, SymState.toState_getReg, ghsSubArgSym.res, RegFile.get, E.eval, hs0cpr .x9 (by decide), hs0b_r .x9 (by decide)],
    by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0dpr .x11 (by decide)]
       simp only [s0c, SymState.toState_getReg, ghsSubNextSym.res, RegFile.get, E.eval, hs0b_r .x18 (by decide)],
    fun r hr => by
      have h1 : r ≠ .x1 := by revert hr; cases r <;> decide
      have h10' : r ≠ .x10 := by revert hr; cases r <;> decide
      have h811 : r ∉ [.x8, .x11] := by revert hr; cases r <;> decide
      have h631 : r ∉ [.x6, .x31] := by revert hr; cases r <;> decide
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1.symm,
        hs0dpr r (by simp [h10']), hs0cpr r h811, hs0b_r r h631],
    fun a ha => by
      dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs0dm a, hs0bm a (by simpa [h32N] using ha)]
      dsimp only [s0a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs0m a],
    ⟨by dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs0dm, hm0, hs0a_10],
     by dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs0dm, hm8, hs0a_11],
     by dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs0dm, hm16, hs0a_12]⟩⟩

private theorem ghs_l012_post_step {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_golf_ht_sign)
    (rTop : Node) (sp176 : Word)
    (hsp8 : sp176.toNat % 8 = 0) (hspHi : sp176.toNat + 176 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x1ac#64)
    (hsp : s.getReg .x2 = sp176) (h8 : s.getReg .x8 = 0#64)
    (h10 : s.getReg .x10 = nodeLo0 rTop) (h11 : s.getReg .x11 = nodeLo1 rTop)
    (h12 : s.getReg .x12 = BitVec.ofNat 64 (nodeHiBit rTop)) :
    ∃ s1 : MachineState,
      Steps image s 10 10 s1 ∧
      s1.pc = SG_PC_ht_sign + 0x1c0#64 ∧
      RegsPreserved [.x6, .x8, .x11, .x31] s s1 ∧
      MemEqOutside [(sp176.toNat, sp176.toNat + 24)] s s1 ∧
      NodeAt s1 sp176 rTop := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have hstSt := symRun_reloc ghsSubStArgSym ghsIndepSubStArg (CodeAt.sub hs 107 1 (by decide)) s hpc (by trivial)
  set s0 := ghsSubStArgSym.res.st.toState s (ghsSubStArgSym.res.pc.eval s + ((SG_PC_ht_sign + 0x1ac#64) - 0x1000#64))
  have hs0pc : s0.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 108) := by
    rw [SymState.toState_pc]; dsimp only [ghsSubStArgSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x1ac#64 0x1004#64 (BitVec.ofNat 64 (4 * 108)) (by decide)
  have hs0pr : RegsPreserved [.x6] s s0 := regsPreserved_of_sym ghsPresSubStArg s _
  have hs0m : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemSubStArg s _
  have hjalT6 := ghs_jal_t6 hs 108 0x0d000fef#32 0xd0#21 rfl rfl s0 hs0pc
  set s0a := (s0.setReg .x31 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 0xd0#21)
  have hs0apc : s0a.pc = SG_PC_ht_sign + 0x280#64 := by dsimp only [s0a, MachineState.setPC]; rw [hs0pc]; decide
  have hs0a_31 : s0a.getReg .x31 = SG_PC_ht_sign + 0x1b4#64 := by
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs0pc]; decide
  have hs0a_6 : s0a.getReg .x6 = sp176 := by
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
    simp only [s0, SymState.toState_getReg, ghsSubStArgSym.res, RegFile.get, E.eval, BinOp.eval, hsp, h8, BitVec.add_zero]
  obtain ⟨s0b, hstSN, hs0bpc, _, hs0bpr, hs0bm, hm0, hm8, hm16⟩ :=
    ghs_storeNode_spec hs sp176 hsp8 (by omega) s0a hs0apc hs0a_6
  have hs0bpc' : s0b.pc = SG_PC_ht_sign + 0x1b4#64 := by rw [hs0bpc, hs0a_31]; decide
  have hs0b_r : RegsPreserved [.x6, .x31] s s0b := fun r hr => by
    have h6 : r ≠ .x6 := by revert hr; cases r <;> decide
    have h31 : r ≠ .x31 := by revert hr; cases r <;> decide
    rw [hs0bpr r (by simp [h6])]; dsimp only [s0a]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h31.symm, hs0pr r (by simp [h6])]
  have hstNx := symRun_reloc ghsSubNextSym ghsIndepSubNext (CodeAt.sub hs 109 3 (by decide)) s0b hs0bpc' (by trivial)
  set s1 := ghsSubNextSym.res.st.toState s0b (ghsSubNextSym.res.pc.eval s0b + ((SG_PC_ht_sign + 0x1b4#64) - 0x1000#64))
  have hs1pr : RegsPreserved [.x8, .x11] s0b s1 := regsPreserved_of_sym ghsPresSubNext s0b _
  have hs1m : ∀ a, s1.getMem a = s0b.getMem a := SymState.memEq_of_nil ghsMemSubNext s0b _
  have hs0a_10 : s0a.getReg .x10 = nodeLo0 rTop := by
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0pr .x10 (by decide), h10]
  have hs0a_11 : s0a.getReg .x11 = nodeLo1 rTop := by
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0pr .x11 (by decide), h11]
  have hs0a_12 : s0a.getReg .x12 = BitVec.ofNat 64 (nodeHiBit rTop) := by
    dsimp only [s0a]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0pr .x12 (by decide), h12]
  refine ⟨s1, Steps.of_eq (((hstSt.trans hjalT6).trans hstSN).trans hstNx)
      (by simp [ghsSubStArgSym.res, ghsSubNextSym.res]) (by simp [ghsSubStArgSym.res, ghsSubNextSym.res]),
    by rw [SymState.toState_pc]; dsimp only [ghsSubNextSym.res]
       rw [sgEval_ite_false (by dsimp only [CmpOp.eval, E.eval, BinOp.eval]; rw [hs0b_r .x8 (by decide), h8]; decide)]
       dsimp only [E.eval]; exact bv_reloc_off SG_PC_ht_sign 0x1b4#64 0x100c#64 0x1c0#64 (by decide),
    (hs0b_r.sgWeaken (by decide)).sgComp (hs1pr.sgWeaken (by decide)),
    fun a ha => by rw [hs1m a, hs0bm a ha]; dsimp only [s0a]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs0m a],
    ⟨(hs1m _).trans (hm0.trans hs0a_10), (hs1m _).trans (hm8.trans hs0a_11), (hs1m _).trans (hm16.trans hs0a_12)⟩⟩

private theorem ghs_hts_sub (ly h1 : Nat) (sp176 : Word) (hh1 : h1 ≤ 9) (b : Bool) :
    ∀ r ∈ htsRange sp176 h1 b, ∃ r' ∈ ghsBodyRange ly sp176, r'.1 ≤ r.1 ∧ r.2 ≤ r'.2 := by
  intro r hr
  have hm0 : (0x1000, 0x1060) ∈ ghsBodyRange ly sp176 := by unfold ghsBodyRange; simp only [List.mem_cons, true_or, or_true]
  have hm1 : (0x1600, 0x1780) ∈ ghsBodyRange ly sp176 := by unfold ghsBodyRange; simp only [List.mem_cons, true_or, or_true]
  have hm5 : (0x5c600, 0x5cac0) ∈ ghsBodyRange ly sp176 := by unfold ghsBodyRange; simp only [List.mem_cons, true_or, or_true]
  have hm6 : (sp176.toNat - 768, sp176.toNat + 56) ∈ ghsBodyRange ly sp176 := by unfold ghsBodyRange; simp only [List.mem_cons, true_or, or_true]
  cases b <;> (simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr)
  · rcases hr with rfl | rfl | rfl
    · exact ⟨_, hm0, le_rfl, le_rfl⟩
    · exact ⟨_, hm1, le_rfl, le_rfl⟩
    · exact ⟨_, hm6, by omega, by omega⟩
  · rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, hm0, le_rfl, le_rfl⟩
    · exact ⟨_, hm1, le_rfl, le_rfl⟩
    · exact ⟨_, hm5, le_rfl, by omega⟩
    · exact ⟨_, hm5, by decide, le_rfl⟩
    · exact ⟨_, hm6, by omega, by omega⟩

theorem ghs_body_l012_spec {image : Image} (hc : GolfHtSignCode image)
    (skSeed : BitVec 128) (ly tree lf : Nat) (wdigs : WotsDigits) (auth0 : Node) (sp176 : Word)
    (hly : ly < 3) (hlf : lf < htN ly)
    (hdigB : ∀ c < htL ly, wotsNat wdigs c ≤ htW ly - 1)
    (hsp8 : sp176.toNat % 8 = 0) (hspLo : 0x100000 + 768 ≤ sp176.toNat) (hspHi : sp176.toNat + 176 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x190#64)
    (hro : RodataAt s) (hsk : SkSeedInMem s skSeed) (hdigs : WotsDigsInMem s wdigs (htL ly))
    (hs1i : s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs))
    (hauth0 : NodeAt s ADDR_AUTH0 auth0)
    (hsp : s.getReg .x2 = sp176) (h19 : s.getReg .x19 = 0x1000#64)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h23 : s.getReg .x23 = BitVec.ofNat 64 (lf ^^^ 1))
    (h24 : s.getReg .x24 = BitVec.ofNat 64 (htN ly)) (h25 : s.getReg .x25 = BitVec.ofNat 64 (htL ly))
    (h26 : s.getReg .x26 = BitVec.ofNat 64 (htW ly - 1))
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * ly)) :
    let h := htHeight ly
    let half := 2 ^ (h - 1)
    let sib := lf ^^^ 1
    SimRun image s
      (do
        let (lTop, lAuth, lCh) ← htSubtreeM skSeed ly tree lf wdigs sib auth0 (h - 1) 0
        let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs sib auth0 (h - 1) half
        let layerAuth := (if lf < half then lAuth else rAuth) ++ [if lf < half then rTop else lTop]
        let layerChs := (if lf < half then lCh else rCh).getD []
        let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
        pure (s1Nd, restChs, layerAuth.drop 1, lTop, rTop))
      (hsBodyStepBound ly)
      (fun t res c =>
        t.pc = SG_PC_ht_sign + 0x60#64 ∧
        t.getReg .x20 = BitVec.ofNat 64 (ly + 1) ∧
        t.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * (ly + 1)) ∧
        RegsPreserved (.x20 :: .x27 :: hsBodyClob) s t ∧
        MemEqOutside (ghsBodyRange ly sp176) s t ∧
        NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) res.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) res.2.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) res.2.2.1 ∧
        ghsCurPair t sp176 res.2.2.2.1 res.2.2.2.2 ∧
        c.steps ≤ hsBodyStepBound ly ∧
        c.cycles ≤ hsBodyCycBound ly) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set h := htHeight ly
  set h1 := h - 1
  set half := 2 ^ h1
  set sib := lf ^^^ 1
  have hh1 : h1 ≤ 9 ∧ h1 + 1 = h ∧ half + half = 2 ^ h ∧ 2 ^ h ≤ 1024 := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hN_le : htN ly ≤ 2 ^ h := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  have hlfPow : lf < 2 ^ h := lt_of_lt_of_le hlf hN_le
  have hsib_ne : sib ≠ lf := by
    intro heq; have hbit := congrArg (fun x => x.testBit 0) heq
    simp [sib, Nat.testBit_xor] at hbit; omega
  have hsib_lt : sib < 1024 := Nat.xor_lt_two_pow (by omega : lf < 2 ^ 10) (by decide : 1 < 2 ^ 10)
  have hsubC : HtSubtreeCode image := ⟨hc.htl, hc.hts⟩
  have hspOff : ∀ off : Nat, off ≤ 56 → (sp176 + BitVec.ofNat 64 off).toNat = sp176.toNat + off := fun off ho => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hw_hts := ghs_hts_sub ly h1 sp176 hh1.1
  have hhts_bnd : 2 * htsStepBound (htW ly - 1) h1 + 650 ≤ hsBodyStepBound ly ∧
      2 * htsCycBound (htW ly - 1) h1 + 650 ≤ hsBodyCycBound ly := by
    rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  obtain ⟨s1, hstPre, hs1pc, hs1_1, hs1_8, hs1_9, hs1_10, hs1_11, hs1_18, hs1pr, hs1m⟩ :=
    ghs_l012_pre_step hc.hs ly hly s hpc h25
  have hsubL := htSubtree_spec hsubC skSeed ly tree lf wdigs sib auth0 hly hlf hsib_ne hsib_lt hdigB
    h1 hh1.1 0 sp176 s1 (by omega) hsp8 (by omega) (by omega) hs1pc
    ((hs1pr .x2 (by decide)).trans hsp) hs1_10 hs1_11
    ((hs1pr .x20 (by decide)).trans h20) ((hs1pr .x21 (by decide)).trans h21)
    ((hs1pr .x22 (by decide)).trans h22) ((hs1pr .x23 (by decide)).trans h23)
    ((hs1pr .x24 (by decide)).trans h24) ((hs1pr .x25 (by decide)).trans h25)
    ((hs1pr .x26 (by decide)).trans h26)
    ⟨(hs1m _).trans hsk.1, (hs1m _).trans hsk.2⟩
    (fun c hc' => (hs1m _).trans (hdigs c hc'))
    ⟨(hs1m _).trans hauth0.1, (hs1m _).trans hauth0.2.1, (hs1m _).trans hauth0.2.2⟩
  have hrunL := SimRun.steps_then hstPre hsubL
  have hbindL := hrunL.bind
    (ideal₂ := fun lRes => do
      let (rTop, rAuth, rCh) ← htSubtreeM skSeed ly tree lf wdigs sib auth0 h1 half
      let layerAuth := (if lf < half then lRes.2.1 else rAuth) ++ [if lf < half then rTop else lRes.1]
      let layerChs := (if lf < half then lRes.2.2 else rCh).getD []
      let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
      pure (s1Nd, restChs, layerAuth.drop 1, lRes.1, rTop))
    (m₂ := htsStepBound (htW ly - 1) h1 + 610)
    (P₂ := fun _ _ _ t res c2 =>
      t.pc = SG_PC_ht_sign + 0x60#64 ∧
      t.getReg .x20 = BitVec.ofNat 64 (ly + 1) ∧
      t.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * (ly + 1)) ∧
      RegsPreserved (.x20 :: .x27 :: hsBodyClob) s t ∧
      MemEqOutside (ghsBodyRange ly sp176) s t ∧
      NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) res.1 ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) res.2.1 ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) res.2.2.1 ∧
      ghsCurPair t sp176 res.2.2.2.1 res.2.2.2.2 ∧
      c2.steps ≤ htsStepBound (htW ly - 1) h1 + 610 ∧
      c2.cycles ≤ htsCycBound (htW ly - 1) h1 + 610)
    (fun s2 lRes _ hP2 _ => by
      obtain ⟨c2', ⟨hs2pc, hs2_10, hs2_11, hs2_12, hs2In, _, hs2pr1, hs2m1, _, _⟩, _, rfl⟩ := hP2
      have hs2pc' : s2.pc = SG_PC_ht_sign + 0x1ac#64 := by rw [hs2pc, hs1_1]; decide
      have hs2m_s : MemEqOutside (htsRange sp176 h1 (decide (0 ≤ lf ∧ lf < 0 + half))) s s2 :=
        fun a ha => (hs2m1 a ha).trans (hs1m a)
      obtain ⟨hs2sk, hs2digs, hs2a0⟩ := hts_preserve_inputs hs2m_s (by omega) hly hsk hdigs hauth0
      have hs2_2 : s2.getReg .x2 = sp176 := (hs2pr1 .x2 (by decide)).trans ((hs1pr .x2 (by decide)).trans hsp)
      obtain ⟨s3, hstMid, hs3pc, hs3_1, hs3_8, hs3_10, hs3_11, hs3pr2, hs3m2, hs3lTop⟩ :=
        ghs_l012_mid_step hc.hs lRes.1 sp176 hsp8 hspHi s2 hs2pc' hs2_2
          ((hs2pr1 .x8 (by decide)).trans hs1_8) hs2_10 hs2_11 hs2_12
      have hs3_r : RegsPreserved hsBodyClob s s3 :=
        ((hs1pr.sgWeaken (by decide)).sgComp (hs2pr1.sgWeaken (by decide))).sgComp (hs3pr2.sgWeaken (by decide))
      have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 h1 := (hs3pr2 .x9 (by decide)).trans ((hs2pr1 .x9 (by decide)).trans hs1_9)
      have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 half := (hs3pr2 .x18 (by decide)).trans ((hs2pr1 .x18 (by decide)).trans hs1_18)
      have hsubR := htSubtree_spec hsubC skSeed ly tree lf wdigs sib auth0 hly hlf hsib_ne hsib_lt hdigB
        h1 hh1.1 half sp176 s3 (by omega) hsp8 (by omega) (by omega) hs3pc
        ((hs3_r .x2 (by decide)).trans hsp)
        (hs3_10.trans ((hs2pr1 .x9 (by decide)).trans hs1_9))
        (hs3_11.trans ((hs2pr1 .x18 (by decide)).trans hs1_18))
        ((hs3_r .x20 (by decide)).trans h20) ((hs3_r .x21 (by decide)).trans h21)
        ((hs3_r .x22 (by decide)).trans h22) ((hs3_r .x23 (by decide)).trans h23)
        ((hs3_r .x24 (by decide)).trans h24) ((hs3_r .x25 (by decide)).trans h25)
        ((hs3_r .x26 (by decide)).trans h26)
        (hs2sk.of_memEqOutside hs3m2 (fun r hr => by simp at hr; subst hr; left; omega) (fun r hr => by simp at hr; subst hr; left; omega))
        (hs2digs.of_memEqOutside hs3m2 (fun c hc' r hr => by simp at hr; subst hr; left; have hc22 : c < 22 := lt_of_lt_of_le hc' (htL_le_22 ly); rw [hts_wotsDigs_toNat c hc22]; omega))
        (hs2a0.of_memEqOutside hs3m2 (fun r hr => by simp at hr; subst hr; left; simp [ADDR_AUTH0]; omega)
          (fun r hr => by simp at hr; subst hr; left; simp [ADDR_AUTH0]; omega)
          (fun r hr => by simp at hr; subst hr; left; simp [ADDR_AUTH0]; omega))
      have hrunR := SimRun.steps_then hstMid hsubR
      have hbindR := hrunR.bind
        (ideal₂ := fun rRes =>
          let layerAuth := (if lf < half then lRes.2.1 else rRes.2.1) ++ [if lf < half then rRes.1 else lRes.1]
          let layerChs := (if lf < half then lRes.2.2 else rRes.2.2).getD []
          let (s1Nd, restChs) := splitStep1Chain ly wdigs layerChs
          pure (s1Nd, restChs, layerAuth.drop 1, lRes.1, rRes.1))
        (m₂ := 590)
        (P₂ := fun _ _ _ t res c3 =>
          t.pc = SG_PC_ht_sign + 0x60#64 ∧
          t.getReg .x20 = BitVec.ofNat 64 (ly + 1) ∧
          t.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * (ly + 1)) ∧
          RegsPreserved (.x20 :: .x27 :: hsBodyClob) s t ∧
          MemEqOutside (ghsBodyRange ly sp176) s t ∧
          NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) res.1 ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) res.2.1 ∧
          NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff ly)) (hsLayerMerkleLen ly) res.2.2.1 ∧
          ghsCurPair t sp176 res.2.2.2.1 res.2.2.2.2 ∧
          c3.steps ≤ 590 ∧ c3.cycles ≤ 590)
        (fun s4 rRes _ hP4 _ => by
          obtain ⟨c4', ⟨hs4pc, hs4_10, hs4_11, hs4_12, hs4In, _, hs4pr3, hs4m3, _, _⟩, _, rfl⟩ := hP4
          have hs4pc' : s4.pc = SG_PC_ht_sign + 0x1ac#64 := by rw [hs4pc, hs3_1]; decide
          have hs4m_s : MemEqOutside (ghsBodyRange ly sp176) s s4 :=
            (hs2m_s.sgWeaken (hw_hts _)).trans
            ((hs3m2.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨(sp176.toNat - 768, sp176.toNat + 56), by unfold ghsBodyRange; simp only [List.mem_cons, true_or, or_true], by omega, le_rfl⟩)).trans
              (hs4m3.sgWeaken (hw_hts _)))
          have hs4_r : RegsPreserved hsBodyClob s s4 := hs3_r.sgComp (hs4pr3.sgWeaken (by decide))
          obtain ⟨s5, hstPost, hs5pc, hs5pr4, hs5m4, hs5rTop⟩ :=
            ghs_l012_post_step hc.hs rRes.1 sp176 hsp8 hspHi s4 hs4pc'
              ((hs4_r .x2 (by decide)).trans hsp) ((hs4pr3 .x8 (by decide)).trans hs3_8)
              hs4_10 hs4_11 hs4_12
          have h40 : sp176 + 32#64 + 8#64 = sp176 + 40#64 := by bv_omega
          have h48 : sp176 + 32#64 + 16#64 = sp176 + 48#64 := by bv_omega
          have hs4_lTop : NodeAt s4 (sp176 + 32#64) lRes.1 := by
            have hcp : ∀ off : Nat, 32 ≤ off → off ≤ 48 → s4.getMem (sp176 + BitVec.ofNat 64 off) = s3.getMem (sp176 + BitVec.ofNat 64 off) :=
              fun off h1' h2' => hs4m3 _ (fun r hr => by
                rw [hspOff off (by omega)]
                cases hdec : decide (half ≤ lf ∧ lf < half + half) <;>
                  (rw [hdec] at hr; simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr)
                · rcases hr with rfl | rfl | rfl <;> omega
                · rcases hr with rfl | rfl | rfl | rfl | rfl <;> omega)
            exact ⟨(hcp 32 (by omega) (by omega)).trans hs3lTop.1,
              by rw [h40]; exact (hcp 40 (by omega) (by omega)).trans (by rw [← h40]; exact hs3lTop.2.1),
              by rw [h48]; exact (hcp 48 (by omega) (by omega)).trans (by rw [← h48]; exact hs3lTop.2.2)⟩
          have hs5_cur : ghsCurPair s5 sp176 lRes.1 rRes.1 := by
            have hcp : ∀ off : Nat, 32 ≤ off → off ≤ 48 → s5.getMem (sp176 + BitVec.ofNat 64 off) = s4.getMem (sp176 + BitVec.ofNat 64 off) :=
              fun off h1' h2' => hs5m4 _ (fun r hr => by simp at hr; subst hr; right; rw [hspOff off (by omega)]; omega)
            exact ⟨⟨(hcp 32 (by omega) (by omega)).trans hs4_lTop.1,
              by rw [h40]; exact (hcp 40 (by omega) (by omega)).trans (by rw [← h40]; exact hs4_lTop.2.1),
              by rw [h48]; exact (hcp 48 (by omega) (by omega)).trans (by rw [← h48]; exact hs4_lTop.2.2)⟩, hs5rTop⟩
          set subAuth := if lf < half then lRes.2.1 else rRes.2.1
          set layerChs := (if lf < half then lRes.2.2 else rRes.2.2).getD []
          have hs4_auth_ch : NodeArrayAt s4 ADDR_SG_AUTH h1 subAuth ∧ layerChs.length = htL ly ∧ SgChainsInMem s4 layerChs := by
            by_cases hlt : lf < half
            · simp only [subAuth, layerChs, hlt, ↓reduceIte]
              obtain ⟨hA2, chs, hchEq, hchsLen, hC2⟩ := hs2In ⟨Nat.zero_le lf, by omega⟩
              have hdecF : decide (half ≤ lf ∧ lf < half + half) = false := decide_eq_false (by omega)
              rw [hdecF] at hs4m3
              have hs4m2 : MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (sp176.toNat - (64 * h1 + 144), sp176.toNat), (sp176.toNat + 32, sp176.toNat + 56)] s2 s4 :=
                (hs3m2.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨_, by simp, le_rfl, le_rfl⟩)).trans
                  (hs4m3.sgWeaken (fun r hr => by
                    simp only [htsRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
                    rcases hr with rfl | rfl | rfl <;> exact ⟨_, by simp, le_rfl, le_rfl⟩))
              refine ⟨hA2.of_memEqOutside hs4m2 (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl | rfl | rfl <;> (simp only [ADDR_SG_AUTH, BitVec.toNat_ofNat]; omega)),
                by simp [hchEq, hchsLen], ?_⟩
              simp only [hchEq, Option.getD_some]; intro j hj
              have hj22 : j < 22 := lt_of_lt_of_le (by omega) (htL_le_22 ly)
              exact (hC2 j hj).of_memEqOutside hs4m2
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
                (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega))
            · simp only [subAuth, layerChs, hlt, ↓reduceIte]
              obtain ⟨hA4, chs, hchEq, hchsLen, hC4⟩ := hs4In ⟨by omega, by omega⟩
              exact ⟨hA4, by simp [hchEq, hchsLen], by simp only [hchEq, Option.getD_some]; exact hC4⟩
          have hchHi : htChainNarrOff ly + htL ly - 1 ≤ 134 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
          have hmkHi : htMerkleNarrOff ly + hsLayerMerkleLen ly ≤ 171 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
          have hLle22 : 1 ≤ htL ly ∧ htL ly ≤ 22 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
          have hs5m_s : MemEqOutside (ghsBodyRange ly sp176) s s5 :=
            hs4m_s.trans (hs5m4.sgWeaken (fun r hr => by simp at hr; subst hr; exact ⟨(sp176.toNat - 768, sp176.toNat + 56), by unfold ghsBodyRange; simp only [List.mem_cons, true_or, or_true], by omega, by omega⟩))
          have hs5_ro : RodataAt s5 := hro.of_memEqOutside hs5m_s (fun r hr => by
            simp only [ghsBodyRange, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega)
          have hs5_s1i : s5.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx ly wdigs) := by
            have htn : (ADDR_WOTS_DIGS + 176#64).toNat = 0x1310 := by decide
            rw [hs5m_s _ (fun r hr => by
              simp only [ghsBodyRange, List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (rw [htn]; omega))]; exact hs1i
          have hs5_chs : SgChainsInMem s5 layerChs := fun j hj =>
            (hs4_auth_ch.2.2 j hj).of_memEqOutside hs5m4
              (fun r hr => by simp at hr; subst hr; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
              (fun r hr => by simp at hr; subst hr; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
              (fun r hr => by simp at hr; subst hr; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_SG_CHAINS]; omega)
          have hs5_r : RegsPreserved hsBodyClob s s5 := hs4_r.sgComp (hs5pr4.sgWeaken (by decide))
          obtain ⟨stS, s6, hstS, hstSLe, hs6pc, hs6_30, hs6pr5, hs6m5, hs6S1, hs6Chs⟩ :=
            ghs_split_chains_spec hc ly wdigs layerChs (by omega) hs4_auth_ch.2.1 s5 hs5pc hs5_ro hs5_s1i hs5_chs
              ((hs5_r .x19 (by decide)).trans h19) ((hs5_r .x20 (by decide)).trans h20)
              ((hs5_r .x25 (by decide)).trans h25) ((hs5_r .x27 (by decide)).trans h27)
          have hs6_ro : RodataAt s6 := hs5_ro.of_memEqOutside hs6m5 (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> omega)
          have hs6_auth : NodeArrayAt s6 ADDR_SG_AUTH h1 subAuth :=
            (hs4_auth_ch.1.of_memEqOutside hs5m4 (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by simp at hr; subst hr; simp [ADDR_SG_AUTH]; omega)).of_memEqOutside
              hs6m5 (by simp [ADDR_SG_AUTH]; omega) (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (simp [ADDR_SG_AUTH]; omega))
          have hs6_cur : ghsCurPair s6 sp176 lRes.1 rRes.1 := by
            have hcp : ∀ off : Nat, off ≤ 48 → s6.getMem (sp176 + BitVec.ofNat 64 off) = s5.getMem (sp176 + BitVec.ofNat 64 off) :=
              fun off ho => hs6m5 _ (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (right; rw [hspOff off (by omega)]; omega))
            have h0 : s6.getMem sp176 = s5.getMem sp176 := by simpa using hcp 0 (by omega)
            exact ⟨⟨(hcp 32 (by omega)).trans hs5_cur.1.1,
              by rw [h40]; exact (hcp 40 (by omega)).trans (by rw [← h40]; exact hs5_cur.1.2.1),
              by rw [h48]; exact (hcp 48 (by omega)).trans (by rw [← h48]; exact hs5_cur.1.2.2)⟩,
             ⟨h0.trans hs5_cur.2.1, (hcp 8 (by omega)).trans hs5_cur.2.2.1, (hcp 16 (by omega)).trans hs5_cur.2.2.2⟩⟩
          obtain ⟨stA, t, hstA, hstALe, htpc, ht20, ht27, htpr6, htm6, htMk⟩ :=
            ghs_auth_l012_spec hc ly lf subAuth lRes.1 rRes.1 sp176 hly hlfPow hs4_auth_ch.1.1 hsp8 (by omega) hspHi
              s6 hs6pc hs6_ro ((hs6pr5 .x2 (by decide)).trans ((hs5_r .x2 (by decide)).trans hsp))
              ((hs6pr5 .x9 (by decide)).trans ((hs5pr4 .x9 (by decide)).trans ((hs4pr3 .x9 (by decide)).trans hs3_9)))
              ((hs6pr5 .x18 (by decide)).trans ((hs5pr4 .x18 (by decide)).trans ((hs4pr3 .x18 (by decide)).trans hs3_18)))
              ((hs6pr5 .x20 (by decide)).trans ((hs5_r .x20 (by decide)).trans h20))
              ((hs6pr5 .x22 (by decide)).trans ((hs5_r .x22 (by decide)).trans h22))
              ((hs6pr5 .x25 (by decide)).trans ((hs5_r .x25 (by decide)).trans h25))
              ((hs6pr5 .x27 (by decide)).trans ((hs5_r .x27 (by decide)).trans h27))
              hs6_30 hs6_auth hs6_cur
          have hdisj : htChainNarrOff ly + htL ly - 1 ≤ htMerkleNarrOff ly ∧ 1 + ly + 1 ≤ htMerkleNarrOff ly := by
            rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
          have htS1 : NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * (1 + ly))) (splitStep1Chain ly wdigs layerChs).1 :=
            hs6S1.of_memEqOutside htm6
              (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega)
              (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega)
              (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega)
          have htChs : NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff ly)) (htL ly - 1) (splitStep1Chain ly wdigs layerChs).2 :=
            hs6Chs.of_memEqOutside htm6 (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega)
              (fun r hr => by simp at hr; subst hr; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega)
          have htCur : ghsCurPair t sp176 lRes.1 rRes.1 := by
            have hcp : ∀ off : Nat, off ≤ 48 → t.getMem (sp176 + BitVec.ofNat 64 off) = s6.getMem (sp176 + BitVec.ofNat 64 off) :=
              fun off ho => htm6 _ (fun r hr => by simp at hr; subst hr; right; rw [hspOff off (by omega)]; simp only [hsLayerMerkleLen, hly, ↓reduceIte] at hmkHi; omega)
            have h0 : t.getMem sp176 = s6.getMem sp176 := by simpa using hcp 0 (by omega)
            exact ⟨⟨(hcp 32 (by omega)).trans hs6_cur.1.1,
              by rw [h40]; exact (hcp 40 (by omega)).trans (by rw [← h40]; exact hs6_cur.1.2.1),
              by rw [h48]; exact (hcp 48 (by omega)).trans (by rw [← h48]; exact hs6_cur.1.2.2)⟩,
             ⟨h0.trans hs6_cur.2.1, (hcp 8 (by omega)).trans hs6_cur.2.2.1, (hcp 16 (by omega)).trans hs6_cur.2.2.2⟩⟩
          have htm_s : MemEqOutside (ghsBodyRange ly sp176) s t :=
            hs5m_s.trans
              ((hs6m5.sgWeaken (fun r hr => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact ⟨(0x2000 + 32 * (1 + ly), 0x2000 + 32 * (1 + ly) + 24), by unfold ghsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, le_rfl⟩
                · exact ⟨(0x2000 + 32 * htChainNarrOff ly, 0x2000 + 32 * (htChainNarrOff ly + htL ly - 1)), by unfold ghsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, le_rfl⟩)).trans
               (htm6.sgWeaken (fun r hr => by
                simp at hr; subst hr
                exact ⟨(0x2000 + 32 * htMerkleNarrOff ly, 0x2000 + 32 * (htMerkleNarrOff ly + hsLayerMerkleLen ly)),
                  by unfold ghsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, by simp [hsLayerMerkleLen, hly]; omega⟩)))
          refine (SimRun.of_steps_val ((splitStep1Chain ly wdigs layerChs).1, (splitStep1Chain ly wdigs layerChs).2,
              (subAuth ++ [if lf < half then rRes.1 else lRes.1]).drop 1, lRes.1, rRes.1)
            ((hstPost.trans hstS).trans hstA)).conseq (by omega) ?_
          rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _; rw [ht'eq]
          refine ⟨htpc, ht20, ht27,
            ((hs5_r.sgWeaken (by decide)).sgComp (hs6pr5.sgWeaken (by decide))).sgComp (htpr6.sgWeaken (by decide)),
            htm_s, htS1, htChs, by simp only [hsLayerMerkleLen, hly, ↓reduceIte]; exact htMk, htCur,
            by dsimp only; omega, by dsimp only; omega⟩)
      refine hbindR.conseq (by omega) ?_
      rintro t res c ⟨_, rRes, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
        ⟨htpc, ht20, ht27, htpr, htm, htS1, htChs, htMk, htCur, hst2, hcyc2⟩, _, rfl⟩ _
      exact ⟨htpc, ht20, ht27, htpr, htm, htS1, htChs, htMk, htCur,
        by dsimp only [ExecCost.add] at *; omega, by dsimp only [ExecCost.add] at *; omega⟩)
  refine hbindL.conseq (by omega) ?_
  rintro t res c ⟨_, lRes, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
    ⟨htpc, ht20, ht27, htpr, htm, htS1, htChs, htMk, htCur, hst2, hcyc2⟩, _, rfl⟩ _
  exact ⟨htpc, ht20, ht27, htpr, htm, htS1, htChs, htMk, htCur,
    by dsimp only [ExecCost.add] at *; omega, by dsimp only [ExecCost.add] at *; omega⟩

/-! ### Part 2: `ghs_body_l3_spec` (`97..99`, `112..133`, `146..155`) -/

theorem ghs_body_l3_spec {image : Image} (hc : GolfHtSignCode image)
    (skSeed : BitVec 128) (l3Heap : L3Heap) (lf : Nat) (wdigs : WotsDigits) (sp176 : Word)
    (hlf : lf < 512) (hdigB : ∀ c < 22, wotsNat wdigs c ≤ 42)
    (hsp8 : sp176.toNat % 8 = 0) (hspLo : 0x100000 + 768 ≤ sp176.toNat) (hspHi : sp176.toNat + 176 ≤ RODATA_LO)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x184#64)
    (hro : RodataAt s) (hsk : SkSeedInMem s skSeed) (hl3 : L3HeapInMem s l3Heap)
    (hdigs : WotsDigsInMem s wdigs 22)
    (hs1i : s.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx 3 wdigs))
    (hsp : s.getReg .x2 = sp176)
    (h9Gt : htL 3 < (s.getReg .x9).toNat)
    (h19 : s.getReg .x19 = 0x1000#64) (h20 : s.getReg .x20 = 3#64)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h25 : s.getReg .x25 = 22#64)
    (h27 : s.getReg .x27 = DATA_BASE + BitVec.ofNat 64 (128 * 3)) :
    SimRun image s
      (do
        let layerChs ← htLeafSkipM skSeed 3 0 lf wdigs
        let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
        pure (s1Nd, restChs, l3Heap.authMid lf, (0 : Node), (0 : Node)))
      (hsBodyStepBound 3)
      (fun t res c =>
        t.pc = SG_PC_ht_sign + 0x270#64 ∧
        t.getReg .x10 = 0xffffffffffffffff#64 ∧
        RegsPreserved hsBodyClob s t ∧
        MemEqOutside (ghsBodyRange 3 sp176) s t ∧
        NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 4)) res.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff 3)) 21 res.2.1 ∧
        NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff 3)) 7 res.2.2.1 ∧
        c.steps ≤ hsBodyStepBound 3 ∧
        c.cycles ≤ hsBodyCycBound 3) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  have hstA := symRun_reloc ghsDoL3ArgSym ghsIndepDoL3Arg (CodeAt.sub hc.hs 97 1 (by decide)) s hpc (by trivial)
  set s0 := ghsDoL3ArgSym.res.st.toState s (ghsDoL3ArgSym.res.pc.eval s + ((SG_PC_ht_sign + 0x184#64) - 0x1000#64))
  have hs0pc : s0.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 98) := by
    rw [SymState.toState_pc]; dsimp only [ghsDoL3ArgSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x184#64 0x1004#64 (BitVec.ofNat 64 (4 * 98)) (by decide)
  have hs0pr : RegsPreserved [.x10] s s0 := regsPreserved_of_sym ghsPresDoL3Arg s _
  have hs0m : ∀ a, s0.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemDoL3Arg s _
  have hjal := sg_jal hc.hs 98 0xce5ff0ef#32 0x1ffce4#21 rfl rfl s0 hs0pc
  set s1 := (s0.setReg .x1 (s0.pc + 4#64)).setPC (s0.pc + signExtend21 0x1ffce4#21)
  have hs1pc : s1.pc = SG_PC_ht_leaf_skip := by dsimp only [s1, MachineState.setPC]; rw [hs0pc]; decide
  have hs1_1 : s1.getReg .x1 = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 99) := by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs0pc]; decide
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs0m a]
  have hhlsC : HtLeafSkipCode image := ⟨by simpa [SG_PC_hout_nodem, SG_PC_run_chain] using hc.htl.rc, hc.hls⟩
  have hhls := htLeafSkip_spec hhlsC skSeed lf wdigs hlf hdigB sp176 hsp8 (by omega) (by omega) s1 hs1pc
    (by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hs0pr .x2 (by decide), hsp])
    (by dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
        simp only [s0, SymState.toState_getReg, ghsDoL3ArgSym.res, RegFile.get, E.eval, h22])
    ⟨(hs1m _).trans hsk.1, (hs1m _).trans hsk.2⟩ (fun c hc' => (hs1m _).trans (hdigs c hc'))
  have hrunL := SimRun.steps_then (hstA.trans hjal) hhls
  have hbind := hrunL.bind
    (ideal₂ := fun layerChs =>
      let (s1Nd, restChs) := splitStep1Chain 3 wdigs layerChs
      pure (s1Nd, restChs, l3Heap.authMid lf, (0 : Node), (0 : Node)))
    (m₂ := 520)
    (P₂ := fun _ _ _ t res c2 =>
      t.pc = SG_PC_ht_sign + 0x270#64 ∧
      t.getReg .x10 = 0xffffffffffffffff#64 ∧
      RegsPreserved hsBodyClob s t ∧
      MemEqOutside (ghsBodyRange 3 sp176) s t ∧
      NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 4)) res.1 ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff 3)) 21 res.2.1 ∧
      NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htMerkleNarrOff 3)) 7 res.2.2.1 ∧
      c2.steps ≤ 520 ∧ c2.cycles ≤ 520)
    (fun s2 layerChs _ hP2 _ => by
      obtain ⟨c2', ⟨hs2pc, hchLen, hs2chs, hs2pr1, hs2m1, _, _⟩, _, rfl⟩ := hP2
      have hs2pc' : s2.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 99) := by rw [hs2pc, hs1_1]; decide
      have hj := hts_j hc.hs 99 0x0340006f#32 0x34#21 rfl rfl s2 hs2pc'
      set s2j := s2.setPC (s2.pc + signExtend21 0x34#21)
      have hs2jpc : s2j.pc = SG_PC_ht_sign + 0x1c0#64 := by dsimp only [s2j, MachineState.setPC]; rw [hs2pc']; decide
      have hs2m_s : MemEqOutside (hlsRange sp176) s s2j := fun a ha => by
        dsimp only [s2j]; rw [MachineState.getMem_setPC, hs2m1 a ha, hs1m a]
      have hs2_r : RegsPreserved callerClob s s2j := fun r hr => by
        have h1 : r ≠ .x1 := by revert hr; cases r <;> decide
        have h10 : r ≠ .x10 := by revert hr; cases r <;> decide
        dsimp only [s2j]; rw [MachineState.getReg_setPC, hs2pr1 r hr]; dsimp only [s1]
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1.symm, hs0pr r (by simp [h10])]
      have hs2_ro : RodataAt s2j := hro.of_memEqOutside hs2m_s (fun r hr => by
        simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> omega)
      have hs2_s1i : s2j.getMem (ADDR_WOTS_DIGS + 176#64) = BitVec.ofNat 64 (step1Idx 3 wdigs) := by
        have htn : (ADDR_WOTS_DIGS + 176#64).toNat = 0x1310 := by decide
        rw [hs2m_s _ (fun r hr => by simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (rw [htn]; omega))]
        exact hs1i
      have hs2_chs : SgChainsInMem s2j layerChs := fun j hj' =>
        ⟨(MachineState.getMem_setPC ..).trans (hs2chs j hj').1,
         (MachineState.getMem_setPC ..).trans (hs2chs j hj').2.1,
         (MachineState.getMem_setPC ..).trans (hs2chs j hj').2.2⟩
      obtain ⟨stS, s3, hstS, hstSLe, hs3pc, hs3_30, hs3pr2, hs3m2, hs3S1, hs3Chs⟩ :=
        ghs_split_chains_spec hc 3 wdigs layerChs (by decide) hchLen s2j hs2jpc hs2_ro hs2_s1i hs2_chs
          ((hs2_r .x19 (by decide)).trans h19) ((hs2_r .x20 (by decide)).trans h20)
          ((hs2_r .x25 (by decide)).trans h25) ((hs2_r .x27 (by decide)).trans h27)
      have hL3 : htL 3 = 22 := rfl
      have hch3 : htChainNarrOff 3 = 113 := rfl
      have hs3_ro : RodataAt s3 := hs2_ro.of_memEqOutside hs3m2 (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (simp only [hch3, hL3, hroLo]; omega))
      have hl3_2 : L3HeapInMem s2j l3Heap := ⟨hl3.1, fun lv hlv => ⟨(hl3.2 lv hlv).1, fun idx hidx =>
        ((hl3.2 lv hlv).2 idx hidx).of_memEqOutside hs2m_s
          (fun r hr => by simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega))
          (fun r hr => by simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega))
          (fun r hr => by simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega))⟩⟩
      have hl3_3 : L3HeapInMem s3 l3Heap := ⟨hl3_2.1, fun lv hlv => ⟨(hl3_2.2 lv hlv).1, fun idx hidx =>
        ((hl3_2.2 lv hlv).2 idx hidx).of_memEqOutside hs3m2
          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP, hch3, hL3]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega))
          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP, hch3, hL3]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega))
          (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> (simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_L3_HEAP, hch3, hL3]; have : 2 ^ (9 - lv) ≤ 512 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 9 - lv ≤ 9); omega))⟩⟩
      obtain ⟨t, hstA3, htpc, ht10, htpr3, htm3, htMk⟩ :=
        ghs_auth_l3_spec hc l3Heap lf hlf s3 hs3pc hs3_ro hl3_3
          (by rw [hs3pr2 .x9 (by decide), hs2_r .x9 (by decide)]; exact h9Gt)
          ((hs3pr2 .x20 (by decide)).trans ((hs2_r .x20 (by decide)).trans h20))
          ((hs3pr2 .x22 (by decide)).trans ((hs2_r .x22 (by decide)).trans h22))
          ((hs3pr2 .x25 (by decide)).trans ((hs2_r .x25 (by decide)).trans h25))
          ((hs3pr2 .x27 (by decide)).trans ((hs2_r .x27 (by decide)).trans h27)) hs3_30
      have htS1 : NodeAt t (ADDR_NARR + BitVec.ofNat 64 (32 * 4)) (splitStep1Chain 3 wdigs layerChs).1 :=
        hs3S1.of_memEqOutside htm3
          (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega)
          (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega)
          (fun r hr => by simp at hr; subst hr; left; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR]; omega)
      have htChs : NodeArrayAt t (ADDR_NARR + BitVec.ofNat 64 (32 * htChainNarrOff 3)) 21 (splitStep1Chain 3 wdigs layerChs).2 :=
        hs3Chs.of_memEqOutside htm3 (by simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR, hch3, hL3]; omega)
          (fun r hr => by simp at hr; subst hr; simp only [BitVec.toNat_add, BitVec.toNat_ofNat, ADDR_NARR, hch3, hL3]; omega)
      have htm_s : MemEqOutside (ghsBodyRange 3 sp176) s t :=
        (hs2m_s.sgWeaken (fun r hr => by
          simp only [hlsRange, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact ⟨(0x1000, 0x1060), by unfold ghsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, le_rfl⟩
          · exact ⟨(0x5c600, 0x5cac0), by unfold ghsBodyRange; simp only [List.mem_cons, true_or, or_true], by decide, le_rfl⟩
          · exact ⟨(sp176.toNat - 768, sp176.toNat + 56), by unfold ghsBodyRange; simp only [List.mem_cons, true_or, or_true], by omega, by omega⟩)).trans
        ((hs3m2.sgWeaken (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨(0x2000 + 32 * (1 + 3), 0x2000 + 32 * (1 + 3) + 24), by unfold ghsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, le_rfl⟩
          · exact ⟨(0x2000 + 32 * htChainNarrOff 3, 0x2000 + 32 * (htChainNarrOff 3 + htL 3 - 1)), by unfold ghsBodyRange; simp only [List.mem_cons, true_or, or_true], le_rfl, le_rfl⟩)).trans
         (htm3.sgWeaken (fun r hr => by
          simp at hr; subst hr
          exact ⟨(0x2000 + 32 * htMerkleNarrOff 3, 0x2000 + 32 * (htMerkleNarrOff 3 + hsLayerMerkleLen 3)),
            by unfold ghsBodyRange; simp only [List.mem_cons, true_or, or_true], by decide, by decide⟩)))
      refine (SimRun.of_steps_val ((splitStep1Chain 3 wdigs layerChs).1, (splitStep1Chain 3 wdigs layerChs).2, l3Heap.authMid lf, (0 : Node), (0 : Node))
        ((hj.trans hstS).trans hstA3)).conseq (by omega) ?_
      rintro t' _ _ ⟨ht'eq, rfl, rfl⟩ _; rw [ht'eq]
      exact ⟨htpc, ht10,
        ((hs2_r.sgWeaken (by decide)).sgComp (hs3pr2.sgWeaken (by decide))).sgComp (htpr3.sgWeaken (by decide)),
        htm_s, htS1, htChs, htMk, by dsimp only; omega, by dsimp only; omega⟩)
  have hO : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
  refine hbind.conseq (by change (ghsDoL3ArgSym.res.steps + 1 + 19400) + 520 ≤ 20000; dsimp only [ghsDoL3ArgSym.res]; omega) ?_
  rintro t res c ⟨_, layerChs, c1, c2, ⟨c1', ⟨_, _, _, _, _, hst1, hcyc1⟩, _, rfl⟩, _,
    ⟨htpc, ht10, htpr, htm, htS1, htChs, htMk, hst2, hcyc2⟩, _, rfl⟩ _
  exact ⟨htpc, ht10, htpr, htm, htS1, htChs, htMk,
    by change _ ≤ 20000; dsimp only [ExecCost.add, ghsDoL3ArgSym.res] at *; omega,
    by change _ ≤ 150000; dsimp only [ExecCost.add, ghsDoL3ArgSym.res] at *; rw [hO] at *; omega⟩

end ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignBody
