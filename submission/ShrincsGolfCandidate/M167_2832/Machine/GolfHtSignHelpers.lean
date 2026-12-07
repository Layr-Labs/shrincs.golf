import ShrincsGolfCandidate.M167_2832.Machine.SgHtSignAuth0
import ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase

/-!
# Compact Drop-In HT Signing Helpers (`GolfHtSignHelpers.lean`)

Defines `CODE_golf_ht_sign` (`165` insns = `660 B`, saving `91` insns = `364 B` vs `CODE_ht_sign`'s
`256` insns = `1,024 B`) at `SG_PC_ht_sign = 0x2d04#64`, `GolfHtSignCode`, and proves:
1. Local helper specs: `ghs_loadNode_spec` (`CODE_ht_subtree[4..7]` at `0x2a20`),
   `ghs_storeNode_spec` (`160..164`), `ghs_copyNode_spec` (`158..164`).
2. Shared-code gadget specs reusing existing `signImage` slices:
   - `ghs_htsNotPre_auth0_spec`: `CODE_ht_subtree[8..27]` at `0x2a30` (`auth0` leaf via `ht_leaf`)
   - `ghs_hashMergeM_hwots0_spec`: `CODE_hash_merge_m[0..19]` at `0x133c` (`H_wots` `ctr = 0`)
   - `ghs_hashMergeM_ecall_spec`: `CODE_hash_merge_m[13..19]` at `0x1370` (`H_wots` `ctr ≥ 1`)
   - `ghs_uwmRestore_spec`: `CODE_unrank_wots_mitm[227..241]` at `0x2234` (epilogue tail-jump)
3. Algebraic bit-packing & shift lemmas for incremental `posNat`, `H_wots` header, and `ly < 3` vs `ly = 3`.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignHelpers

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
open ShrincsGolfCandidate.M167_2832.Machine.LeafMathSpecs
open ShrincsGolfCandidate.M167_2832.Machine.MemPreds
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafChain
open ShrincsGolfCandidate.M167_2832.Machine.HtLeafProof
open ShrincsGolfCandidate.M167_2832.Machine.SgUnrankCwProof
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsCommon
open ShrincsGolfCandidate.M167_2832.Machine.SgBgsSignR11
open ShrincsGolfCandidate.M167_2832.Machine.SgHtLeafSkipProof
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSubtreeBase
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignGrind
open ShrincsGolfCandidate.M167_2832.Machine.SgHtSignAuth0

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-! ### Compact `CODE_golf_ht_sign` (`165` insns = `660 B`) & Code Bundle -/

def CODE_golf_ht_sign : List (BitVec 32) := [
  0xf5010113#32, 0x04113023#32, 0x04813423#32, 0x04913823#32, 0x05213c23#32, 0x07313023#32, 0x07413423#32, 0x07513823#32,
  0x07613c23#32, 0x09713023#32, 0x09813423#32, 0x09913823#32, 0x09a13c23#32, 0x0bb13023#32, 0x02010313#32, 0x24400fef#32,
  0x00d13023#32, 0x00e13423#32, 0x00f13823#32, 0x00000a13#32, 0x000019b7#32, 0x01000db7#32, 0xbf0d8d93#32, 0x0e09ba83#32,
  0x000db383#32, 0x407002b3#32, 0x005a9b33#32, 0x005b5b33#32, 0x007adab3#32, 0x001b4b93#32, 0x008dbc03#32, 0x018dbc83#32,
  0x020dbd03#32, 0xfffd0d13#32, 0x00300293#32, 0x005a1c63#32, 0x005b9293#32, 0x000543b7#32, 0x005382b3#32, 0xc81ff0ef#32,
  0x0140006f#32, 0x000b8593#32, 0xc85ff0ef#32, 0x36098313#32, 0x1d000fef#32, 0x030db603#32, 0xc3dfe0ef#32, 0x004a1293#32,
  0x005982b3#32, 0x0aa2b023#32, 0x0ab2b423#32, 0x00060413#32, 0x004b1513#32, 0x01456533#32, 0x00851513#32, 0x00456513#32,
  0x000a8593#32, 0x02013603#32, 0x02813683#32, 0x03013703#32, 0x00871713#32, 0x00013783#32, 0x00813803#32, 0x01013883#32,
  0x00889893#32, 0xd34fe0ef#32, 0x00038493#32, 0x00000913#32, 0x048db683#32, 0x050db703#32, 0x058db783#32, 0x038db803#32,
  0x040db883#32, 0x0180006f#32, 0x01891293#32, 0x0054e2b3#32, 0x0059b023#32, 0x00098313#32, 0xd34fe0ef#32, 0x04098293#32,
  0xbddff0ef#32, 0xb4dfe0ef#32, 0x01157863#32, 0x030db303#32, 0x026573b3#32, 0x00838a63#32, 0x00190913#32, 0xfd0966e3#32,
  0x000a0513#32, 0x10c0006f#32, 0x003a1293#32, 0x005982b3#32, 0x0722b823#32, 0x000a0513#32, 0x82cff0ef#32, 0x00300293#32,
  0x005a1863#32, 0x000b0513#32, 0xce5ff0ef#32, 0x0340006f#32, 0xff3c8493#32, 0x00100293#32, 0x00929933#32, 0x02000413#32,
  0x00000593#32, 0x00048513#32, 0xb65ff0ef#32, 0x00810333#32, 0x0d000fef#32, 0x00090593#32, 0xfe040413#32, 0xfe0404e3#32,
  0x3109b383#32, 0x0005d2b7#32, 0x80028293#32, 0x00002f37#32, 0x070dbe83#32, 0x005e9e93#32, 0x01df0eb3#32, 0x00000e13#32,
  0x000e8313#32, 0x020e8e93#32, 0x007e1a63#32, 0xfe0e8e93#32, 0x001a0313#32, 0x00531313#32, 0x006f0333#32, 0x07c00fef#32,
  0x001e0e13#32, 0xfd9e6ee3#32, 0x078db283#32, 0x00529293#32, 0x005f0333#32, 0x029cea63#32, 0x0005c2b7#32, 0x62028293#32,
  0xfff48493#32, 0x00049863#32, 0x00010293#32, 0x012b6463#32, 0x02010293#32, 0x04400fef#32, 0xfe0494e3#32, 0x080d8d93#32,
  0x001a0a13#32, 0xe1dff06f#32, 0x200b0393#32, 0x0013d393#32, 0x00050eb7#32, 0x0013c293#32, 0x00529293#32, 0x005e82b3#32,
  0x01800fef#32, 0x0013d393#32, 0xfe7a66e3#32, 0xfff00513#32, 0x04010113#32, 0xabcff06f#32, 0xaa5ff0ef#32, 0x02028293#32,
  0x00a33023#32, 0x00b33423#32, 0x00c33823#32, 0x02030313#32, 0x000f8067#32
]

theorem CODE_golf_ht_sign_length : CODE_golf_ht_sign.length = 165 := by decide

structure GolfHtSignCode (image : Image) : Prop where
  htl   : HtLeafCode image SG_PC_hout_nodem
  hts   : CodeAt image SG_PC_ht_subtree CODE_ht_subtree
  hls   : CodeAt image SG_PC_ht_leaf_skip CODE_ht_leaf_skip
  dm144 : CodeAt image SG_PC_divmod_144_nhtx CODE_divmod_144_nhtx
  dm128 : CodeAt image SG_PC_divmod_128_64 CODE_divmod_128_64
  uwm   : CodeAt image SG_PC_unrank_wots_mitm CODE_unrank_wots_mitm
  hs    : CodeAt image SG_PC_ht_sign CODE_golf_ht_sign

/-! ### `jal t6` & `jalr zero, 0(t6)` Step Lemmas -/

private theorem decode_ret_t6 : decodeInstruction 0x000f8067#32 = some (.base (.JALR .x0 .x31 0#12)) := rfl

theorem ghs_jal_t6 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hc : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x31 imm)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg .x31 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)) := by
  have hf : fetch image s = some (.base (.JAL .x31 imm)) := by
    rw [CodeAt.fetch_at hc idx w hw s hpc, hdec]
  have hs : ordinaryStep s (.base (.JAL .x31 imm)) =
      some ((s.setReg .x31 (s.pc + 4#64)).setPC (s.pc + signExtend21 imm)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]
  exact Steps.step hf hs (Steps.refl _)

theorem ghs_ret_t6 {image : Image} {base : Word} {code : List (BitVec 32)}
    (hc : CodeAt image base code) (idx : Nat) (hw : code[idx]? = some 0x000f8067#32)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
  have hf : fetch image s = some (.base (.JALR .x0 .x31 0#12)) := by
    rw [CodeAt.fetch_at hc idx _ hw s hpc, decode_ret_t6]
  have hs : ordinaryStep s (.base (.JALR .x0 .x31 0#12)) =
      some (s.setPC (s.getReg .x31 &&& ~~~1#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, signExtend12, MachineState.setReg]
  exact Steps.step hf hs (Steps.refl _)

/-! ### 1. Local & Shared Node Helpers (`0x2a20`, `store_node`, `copy_node`) -/

private def ghsLoadNodeBlk  : List (BitVec 32) := (CODE_ht_subtree.drop 4).take 3
private def ghsStoreNodeBlk : List (BitVec 32) := (CODE_golf_ht_sign.drop 160).take 4
private def ghsCopyAddBlk   : List (BitVec 32) := (CODE_golf_ht_sign.drop 159).take 1

shrincs_block ghsLoadNodeSym  := symRun {} ghsLoadNodeBlk  0x1000#64 6
shrincs_block ghsStoreNodeSym := symRun {} ghsStoreNodeBlk 0x1000#64 8
shrincs_block ghsCopyAddSym   := symRun {} ghsCopyAddBlk   0x1000#64 4

private theorem ghsIndepLoadNode  : allPcIndep ghsLoadNodeBlk  = true := rfl
private theorem ghsIndepStoreNode : allPcIndep ghsStoreNodeBlk = true := rfl
private theorem ghsIndepCopyAdd   : allPcIndep ghsCopyAddBlk   = true := rfl

private theorem ghsPresLoadNode  : regFilePreserved [.x10, .x11, .x12] ghsLoadNodeSym.res.st.regs  = true := rfl
private theorem ghsPresStoreNode : regFilePreserved [.x6]              ghsStoreNodeSym.res.st.regs = true := rfl
private theorem ghsPresCopyAdd   : regFilePreserved [.x5]              ghsCopyAddSym.res.st.regs   = true := rfl

private theorem ghsMemLoadNode : ghsLoadNodeSym.res.st.mem = [] := rfl
private theorem ghsMemCopyAdd  : ghsCopyAddSym.res.st.mem  = [] := rfl

/-- Calling `CODE_ht_subtree[4..7]` (`0x2a20`) loads 3 aligned words from `t0` into `a0, a1, a2` and returns. -/
theorem ghs_loadNode_spec {image : Image} (hts : CodeAt image SG_PC_ht_subtree CODE_ht_subtree)
    (addr : Word) (h8 : addr.toNat % 8 = 0) (hhi : addr.toNat + 24 ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_subtree + 16#64) (ht0 : s.getReg .x5 = addr) :
    ∃ t : MachineState,
      Steps image s 4 4 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = s.getMem addr ∧
      t.getReg .x11 = s.getMem (addr + 8#64) ∧
      t.getReg .x12 = s.getMem (addr + 16#64) ∧
      RegsPreserved [.x10, .x11, .x12] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hoff : ∀ off : Nat, off ≤ 16 → (addr + BitVec.ofNat 64 off).toNat = addr.toNat + off := fun off ho => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hv0 : accessValid addr 8 = true := bgsAccessValid8 (by omega) h8
  have hv8 : accessValid (addr + 8#64) 8 = true :=
    bgsAccessValid8 (by rw [hoff 8 (by omega)]; omega) (by rw [hoff 8 (by omega)]; omega)
  have hv16 : accessValid (addr + 16#64) 8 = true :=
    bgsAccessValid8 (by rw [hoff 16 (by omega)]; omega) (by rw [hoff 16 (by omega)]; omega)
  have hst := symRun_reloc ghsLoadNodeSym ghsIndepLoadNode (CodeAt.sub hts 4 3 (by decide)) s hpc
    (by simp only [Result.obligs, Oblig.all, ghsLoadNodeSym.res, Oblig.holds, Addr.eval, E.eval,
          ht0, BitVec.add_zero, hv0, hv8, hv16, and_self])
  set u := ghsLoadNodeSym.res.st.toState s (ghsLoadNodeSym.res.pc.eval s + ((SG_PC_ht_subtree + 16#64) - 0x1000#64))
  have hupc : u.pc = SG_PC_ht_subtree + BitVec.ofNat 64 (4 * 7) := by
    rw [SymState.toState_pc]; dsimp only [ghsLoadNodeSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_subtree 16#64 0x100c#64 (BitVec.ofNat 64 (4 * 7)) (by decide)
  have hret := Steps.of_ret hts 7 rfl u hupc
  have hpr : RegsPreserved [.x10, .x11, .x12] s u := regsPreserved_of_sym ghsPresLoadNode s _
  refine ⟨u.setPC (u.getReg .x1 &&& ~~~1#64), Steps.of_eq (hst.trans hret) (by simp [ghsLoadNodeSym.res]) (by simp [ghsLoadNodeSym.res]),
    by rw [MachineState.setPC, hpr .x1 (by decide)],
    by simp only [u, MachineState.getReg_setPC, SymState.toState_getReg, ghsLoadNodeSym.res, RegFile.get, E.eval, Addr.eval, ht0, BitVec.add_zero],
    by simp only [u, MachineState.getReg_setPC, SymState.toState_getReg, ghsLoadNodeSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, ht0],
    by simp only [u, MachineState.getReg_setPC, SymState.toState_getReg, ghsLoadNodeSym.res, RegFile.get, E.eval, Addr.eval, BinOp.eval, ht0],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hpr r hr,
    fun a => by rw [MachineState.getMem_setPC]; exact SymState.memEq_of_nil ghsMemLoadNode s _ a⟩

/-- Calling `store_node` (`CODE_golf_ht_sign[160..164]` at `SG_PC_ht_sign + 0x280`) stores `(a0, a1, a2)`
    at `t1 + {0, 8, 16}`, advances `t1 += 32`, and returns via `jalr zero, 0(t6)`. -/
theorem ghs_storeNode_spec {image : Image} (hs : CodeAt image SG_PC_ht_sign CODE_golf_ht_sign)
    (dst : Word) (h8 : dst.toNat % 8 = 0) (hhi : dst.toNat + 24 ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x280#64) (ht1 : s.getReg .x6 = dst) :
    ∃ t : MachineState,
      Steps image s 5 5 t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      t.getReg .x6 = dst + 32#64 ∧
      RegsPreserved [.x6] s t ∧
      MemEqOutside [(dst.toNat, dst.toNat + 24)] s t ∧
      t.getMem dst = s.getReg .x10 ∧
      t.getMem (dst + 8#64) = s.getReg .x11 ∧
      t.getMem (dst + 16#64) = s.getReg .x12 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hoff : ∀ off : Nat, off ≤ 16 → (dst + BitVec.ofNat 64 off).toNat = dst.toNat + off := fun off ho => by
    rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hne8 : dst ≠ dst + 8#64 := fun h => by have := congrArg BitVec.toNat h; rw [hoff 8 (by omega)] at this; omega
  have hne16 : dst ≠ dst + 16#64 := fun h => by have := congrArg BitVec.toNat h; rw [hoff 16 (by omega)] at this; omega
  have hne8_16 : dst + 8#64 ≠ dst + 16#64 := fun h => by
    have := congrArg BitVec.toNat h; rw [hoff 16 (by omega), hoff 8 (by omega)] at this; omega
  have hv0 : accessValid dst 8 = true := bgsAccessValid8 (by omega) h8
  have hv8 : accessValid (dst + 8#64) 8 = true :=
    bgsAccessValid8 (by rw [hoff 8 (by omega)]; omega) (by rw [hoff 8 (by omega)]; omega)
  have hv16 : accessValid (dst + 16#64) 8 = true :=
    bgsAccessValid8 (by rw [hoff 16 (by omega)]; omega) (by rw [hoff 16 (by omega)]; omega)
  have hst := symRun_reloc ghsStoreNodeSym ghsIndepStoreNode (CodeAt.sub hs 160 4 (by decide)) s hpc
    (by simp only [Result.obligs, Oblig.all, ghsStoreNodeSym.res, Oblig.holds, Addr.eval, E.eval,
          ht1, BitVec.add_zero, hv0, hv8, hv16, and_self])
  set u := ghsStoreNodeSym.res.st.toState s (ghsStoreNodeSym.res.pc.eval s + ((SG_PC_ht_sign + 0x280#64) - 0x1000#64))
  have hupc : u.pc = SG_PC_ht_sign + BitVec.ofNat 64 (4 * 164) := by
    rw [SymState.toState_pc]; dsimp only [ghsStoreNodeSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x280#64 0x1010#64 (BitVec.ofNat 64 (4 * 164)) (by decide)
  have hret := ghs_ret_t6 hs 164 rfl u hupc
  have hpr : RegsPreserved [.x6] s u := regsPreserved_of_sym ghsPresStoreNode s _
  have hm : MemEqOutside [(dst.toNat, dst.toNat + 24)] s u := by
    apply SymState.memEqOutside; intro kv hkv a ha
    have h0 := ha (dst.toNat, dst.toNat + 24) (List.mem_cons_self ..)
    dsimp only [ghsStoreNodeSym.res] at hkv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl
    · intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval, E.eval] at this
      rw [ht1, hoff 16 (by omega)] at this; omega
    · intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval, E.eval] at this
      rw [ht1, hoff 8 (by omega)] at this; omega
    · intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval, E.eval] at this
      rw [ht1, BitVec.add_zero] at this; omega
  refine ⟨u.setPC (u.getReg .x31 &&& ~~~1#64), Steps.of_eq (hst.trans hret) (by simp [ghsStoreNodeSym.res]) (by simp [ghsStoreNodeSym.res]),
    by rw [MachineState.setPC, hpr .x31 (by decide)],
    by simp only [u, MachineState.getReg_setPC, SymState.toState_getReg, ghsStoreNodeSym.res, RegFile.get, E.eval, BinOp.eval, ht1],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hpr r hr,
    fun a ha => by rw [MachineState.getMem_setPC]; exact hm a ha,
    by simp only [u, MachineState.getMem_setPC, SymState.toState_getMem, ghsStoreNodeSym.res, memEval, Addr.eval, E.eval,
         ht1, BitVec.add_zero, hne16, hne8, ↓reduceIte],
    by simp only [u, MachineState.getMem_setPC, SymState.toState_getMem, ghsStoreNodeSym.res, memEval, Addr.eval, E.eval,
         ht1, hne8_16, ↓reduceIte],
    by simp only [u, MachineState.getMem_setPC, SymState.toState_getMem, ghsStoreNodeSym.res, memEval, Addr.eval, E.eval,
         ht1, ↓reduceIte]⟩

/-- Calling `copy_node` (`CODE_golf_ht_sign[158..164]` at `SG_PC_ht_sign + 0x278`) copies a `Node`
    from `t0` to `t1`, advances both `t0 += 32` and `t1 += 32`, and returns via `jalr zero, 0(t6)`. -/
theorem ghs_copyNode_spec {image : Image}
    (hts : CodeAt image SG_PC_ht_subtree CODE_ht_subtree)
    (hs : CodeAt image SG_PC_ht_sign CODE_golf_ht_sign)
    (src dst : Word) (nd : Node)
    (hs8 : src.toNat % 8 = 0) (hsHi : src.toNat + 24 ≤ MEMORY_BYTES)
    (hd8 : dst.toNat % 8 = 0) (hdHi : dst.toNat + 24 ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_sign + 0x278#64)
    (ht0 : s.getReg .x5 = src) (ht1 : s.getReg .x6 = dst) (hnd : NodeAt s src nd) :
    ∃ t : MachineState,
      Steps image s 11 11 t ∧
      t.pc = s.getReg .x31 &&& ~~~1#64 ∧
      t.getReg .x5 = src + 32#64 ∧
      t.getReg .x6 = dst + 32#64 ∧
      RegsPreserved [.x1, .x5, .x6, .x10, .x11, .x12] s t ∧
      MemEqOutside [(dst.toNat, dst.toNat + 24)] s t ∧
      NodeAt t dst nd := by
  have hjal := sg_jal hs 158 0xaa5ff0ef#32 0x1ffaa4#21 rfl rfl s hpc
  set s1 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x1ffaa4#21)
  have hs1pc : s1.pc = SG_PC_ht_subtree + 16#64 := by dsimp only [s1, MachineState.setPC]; rw [hpc]; decide
  have hs1_1 : s1.getReg .x1 = SG_PC_ht_sign + 0x27c#64 := by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hpc]; decide
  have hs1_5 : s1.getReg .x5 = src := by
    dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), ht0]
  obtain ⟨s2, hstLd, hs2pc, hs2_10, hs2_11, hs2_12, hs2pr, hs2m⟩ := ghs_loadNode_spec hts src hs8 hsHi s1 hs1pc hs1_5
  have hs2pc' : s2.pc = SG_PC_ht_sign + 0x27c#64 := by rw [hs2pc, hs1_1]; decide
  have hstAdd := symRun_reloc ghsCopyAddSym ghsIndepCopyAdd (CodeAt.sub hs 159 1 (by decide)) s2 hs2pc' (by trivial)
  set s3 := ghsCopyAddSym.res.st.toState s2 (ghsCopyAddSym.res.pc.eval s2 + ((SG_PC_ht_sign + 0x27c#64) - 0x1000#64))
  have hs3pc : s3.pc = SG_PC_ht_sign + 0x280#64 := by
    rw [SymState.toState_pc]; dsimp only [ghsCopyAddSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_sign 0x27c#64 0x1004#64 0x280#64 (by decide)
  have hs3pr : RegsPreserved [.x5] s2 s3 := regsPreserved_of_sym ghsPresCopyAdd s2 _
  have hs3m : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil ghsMemCopyAdd s2 _
  have hs3_6 : s3.getReg .x6 = dst := by
    rw [hs3pr .x6 (by decide), hs2pr .x6 (by decide)]; dsimp only [s1]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), ht1]
  obtain ⟨t, hstSt, htpc, ht6, htpr, htm, htm0, htm8, htm16⟩ := ghs_storeNode_spec hs dst hd8 hdHi s3 hs3pc hs3_6
  have hs1m : ∀ a, s1.getMem a = s.getMem a := fun a => by
    dsimp only [s1]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs3_10 : s3.getReg .x10 = nodeLo0 nd := by rw [hs3pr .x10 (by decide), hs2_10, hs1m, hnd.1]
  have hs3_11 : s3.getReg .x11 = nodeLo1 nd := by rw [hs3pr .x11 (by decide), hs2_11, hs1m, hnd.2.1]
  have hs3_12 : s3.getReg .x12 = BitVec.ofNat 64 (nodeHiBit nd) := by rw [hs3pr .x12 (by decide), hs2_12, hs1m, hnd.2.2]
  have hs3_31 : s3.getReg .x31 = s.getReg .x31 := by
    rw [hs3pr .x31 (by decide), hs2pr .x31 (by decide)]; dsimp only [s1]
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
  refine ⟨t, Steps.of_eq (((hjal.trans hstLd).trans hstAdd).trans hstSt) (by simp [ghsCopyAddSym.res]) (by simp [ghsCopyAddSym.res]),
    by rw [htpc, hs3_31],
    by rw [htpr .x5 (by decide), SymState.toState_getReg]; dsimp only [ghsCopyAddSym.res, RegFile.get, E.eval, BinOp.eval]; rw [hs2pr .x5 (by decide), hs1_5],
    ht6,
    fun r hr => by
      have h1 : r ≠ .x1 := fun h => hr (h ▸ by simp)
      have h5 : r ≠ .x5 := fun h => hr (h ▸ by simp)
      have h6 : r ≠ .x6 := fun h => hr (h ▸ by simp)
      have hld : r ∉ [.x10, .x11, .x12] := fun h => hr (by simp [h])
      rw [htpr r (by simp [h6]), hs3pr r (by simp [h5]), hs2pr r hld]
      dsimp only [s1]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h1.symm],
    fun a ha => by rw [htm a ha, hs3m a, hs2m a, hs1m a],
    ⟨htm0.trans hs3_10, htm8.trans hs3_11, htm16.trans hs3_12⟩⟩

/-! ### 2. Shared-Code Gadget: `CODE_ht_subtree[8..27]` (`0x2a30`) for `auth0` -/

private theorem ghs_htsNotPre_pro {image : Image}
    (hts : CodeAt image SG_PC_ht_subtree CODE_ht_subtree)
    (ly tree lf sib : Nat) (sp : Word)
    (hly : ly < 3) (hlfLt : lf < htN ly) (hsibLt : sib < htN ly) (hsibNe : sib ≠ lf)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 + 16 ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_subtree + 32#64)
    (hsp : s.getReg .x2 = sp) (ha1 : s.getReg .x11 = BitVec.ofNat 64 sib)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h24 : s.getReg .x24 = BitVec.ofNat 64 (htN ly))
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (htL ly)) (h26 : s.getReg .x26 = BitVec.ofNat 64 (htW ly - 1)) :
    ∃ s4 : MachineState,
      Steps image s 11 11 s4 ∧
      s4.pc = SG_PC_hout_nodem + 0x138#64 ∧
      s4.getReg .x1 = SG_PC_ht_subtree + BitVec.ofNat 64 (4 * 20) ∧
      s4.getReg .x2 = sp + 0xfffffffffffffff0#64 ∧
      s4.getReg .x10 = BitVec.ofNat 64 ly ∧
      s4.getReg .x11 = BitVec.ofNat 64 tree ∧
      s4.getReg .x12 = BitVec.ofNat 64 sib ∧
      s4.getReg .x13 = 0#64 ∧
      s4.getReg .x14 = BitVec.ofNat 64 (htL ly) ∧
      s4.getReg .x15 = BitVec.ofNat 64 (htW ly - 1) ∧
      s4.getMem (sp + 0xfffffffffffffff0#64) = s.getReg .x1 ∧
      RegsPreserved (.x2 :: callerClob) s s4 ∧
      MemEqOutside [(sp.toNat - 144, sp.toNat)] s s4 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hNle : htN ly ≤ 992 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  set sp16 := sp + 0xfffffffffffffff0#64
  have hsp16_n : sp16.toNat = sp.toNat - 16 := by
    have h := hts_sp_off sp 16 0xfffffffffffffff0#64 (by omega) hspHi (by decide) 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hsp16_8 : sp16.toNat % 8 = 0 := by omega
  have hltU : (BitVec.ofNat 64 sib).ult (BitVec.ofNat 64 (htN ly)) = true := by
    simp only [BitVec.ult, bv_ofNat_toNat_of_lt (by omega : sib < 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : htN ly < 2 ^ 64), decide_eq_true_eq]; exact hsibLt
  have hneLf : (BitVec.ofNat 64 sib == BitVec.ofNat 64 lf) = false := by
    rw [beq_eq_false_iff_ne]; intro heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_ofNat_toNat_of_lt (by omega : sib < 2 ^ 64), bv_ofNat_toNat_of_lt (by omega : lf < 2 ^ 64)] at h1
    exact hsibNe h1
  have hv16 : accessValid sp16 8 = true := bgsAccessValid8 (by rw [hsp16_n]; omega) hsp16_8
  have hstPro := symRun_reloc htsBProSym htsIndepBPro (CodeAt.sub hts 8 3 (by decide)) s hpc
    (by simp only [Result.obligs, Oblig.all, htsBProSym.res, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hsp]; exact hv16)
  set s1 := htsBProSym.res.st.toState s (htsBProSym.res.pc.eval s + ((SG_PC_ht_subtree + 32#64) - 0x1000#64))
  have hs1pc : s1.pc = SG_PC_ht_subtree + 44#64 := by
    simp only [s1, SymState.toState_pc, htsBProSym.res, E.eval, CmpOp.eval, ha1, h24, hltU,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_off SG_PC_ht_subtree 32#64 0x100c#64 44#64 (by decide)
  have hs1pr : RegsPreserved [.x2] s s1 := regsPreserved_of_sym htsPresBPro s _
  have hs1_2 : s1.getReg .x2 = sp16 := by
    simp only [s1, SymState.toState_getReg, htsBProSym.res, RegFile.get, E.eval, BinOp.eval, hsp, sp16]
  have hs1_ra : s1.getMem sp16 = s.getReg .x1 := by
    rw [SymState.toState_getMem]; dsimp only [htsBProSym.res, memEval]
    rw [if_pos (by simp only [Addr.eval, E.eval, BinOp.eval, hsp, BitVec.add_zero, sp16])]; rfl
  have hs1m : MemEqOutside [(sp.toNat - 144, sp.toNat)] s s1 := by
    apply SymState.memEqOutside; intro kv hkv a ha
    have h0 := ha (sp.toNat - 144, sp.toNat) (List.mem_cons_self ..)
    dsimp only [htsBProSym.res] at hkv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; intro heq; have := congrArg BitVec.toNat heq; dsimp only [Addr.eval, E.eval, BinOp.eval] at this
    rw [hsp] at this; change a.toNat = sp16.toNat at this; rw [hsp16_n] at this; omega
  have hstSel := symRun_reloc htsBSelSym htsIndepBSel (CodeAt.sub hts 11 2 (by decide)) s1 hs1pc (by trivial)
  set s2 := htsBSelSym.res.st.toState s1 (htsBSelSym.res.pc.eval s1 + ((SG_PC_ht_subtree + 44#64) - 0x1000#64))
  have hs2pc : s2.pc = SG_PC_ht_subtree + 56#64 := by
    simp only [s2, SymState.toState_pc, htsBSelSym.res, E.eval, CmpOp.eval,
      hs1pr .x11 (by decide), ha1, hs1pr .x22 (by decide), h22, bne, hneLf, Bool.not_false, ↓reduceIte]
    exact bv_reloc_off SG_PC_ht_subtree 44#64 0x100c#64 56#64 (by decide)
  have hs2pr : RegsPreserved [.x13] s1 s2 := regsPreserved_of_sym htsPresBSel s1 _
  have hs2m : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil htsMemBSel s1 _
  have hs2_13 : s2.getReg .x13 = 0#64 := by
    simp only [s2, SymState.toState_getReg, htsBSelSym.res, RegFile.get, E.eval]
  have hstArg := symRun_reloc htsBLfArgSym htsIndepBLfArg (CodeAt.sub hts 14 5 (by decide)) s2 hs2pc (by trivial)
  set s3 := htsBLfArgSym.res.st.toState s2 (htsBLfArgSym.res.pc.eval s2 + ((SG_PC_ht_subtree + 56#64) - 0x1000#64))
  have hs3pc : s3.pc = SG_PC_ht_subtree + BitVec.ofNat 64 (4 * 19) := by
    rw [SymState.toState_pc]; dsimp only [htsBLfArgSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_subtree 56#64 0x1014#64 (BitVec.ofNat 64 (4 * 19)) (by decide)
  have hs3pr : RegsPreserved [.x10, .x11, .x12, .x14, .x15] s2 s3 := regsPreserved_of_sym htsPresBLfArg s2 _
  have hs3m : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil htsMemBLfArg s2 _
  have hjal := sg_jal hts 19 0x9e5fe0ef#32 0x1fe9e4#21 rfl rfl s3 hs3pc
  set s4 := (s3.setReg .x1 (s3.pc + 4#64)).setPC (s3.pc + signExtend21 0x1fe9e4#21)
  have hs4m_s1 : ∀ a, s4.getMem a = s1.getMem a := fun a => by
    dsimp only [s4]; rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hs3m, hs2m]
  refine ⟨s4,
    Steps.of_eq (((hstPro.trans hstSel).trans hstArg).trans hjal)
      (by dsimp only [htsBProSym.res, htsBSelSym.res, htsBLfArgSym.res])
      (by dsimp only [htsBProSym.res, htsBSelSym.res, htsBLfArgSym.res]),
    by dsimp only [s4, MachineState.setPC]; rw [hs3pc]; decide,
    by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs3pc]; decide,
    by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
         hs3pr .x2 (by decide), hs2pr .x2 (by decide), hs1_2],
    by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
       dsimp only [htsBLfArgSym.res, RegFile.get, E.eval]; rw [hs2pr .x20 (by decide), hs1pr .x20 (by decide), h20],
    by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
       dsimp only [htsBLfArgSym.res, RegFile.get, E.eval]; rw [hs2pr .x21 (by decide), hs1pr .x21 (by decide), h21],
    by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
       dsimp only [htsBLfArgSym.res, RegFile.get, E.eval]; rw [hs2pr .x11 (by decide), hs1pr .x11 (by decide), ha1],
    by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide),
         hs3pr .x13 (by decide), hs2_13],
    by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
       dsimp only [htsBLfArgSym.res, RegFile.get, E.eval]; rw [hs2pr .x25 (by decide), hs1pr .x25 (by decide), h25],
    by dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), SymState.toState_getReg]
       dsimp only [htsBLfArgSym.res, RegFile.get, E.eval]; rw [hs2pr .x26 (by decide), hs1pr .x26 (by decide), h26],
    (hs4m_s1 _).trans hs1_ra,
    ?_,
    fun a ha => (hs4m_s1 a).trans (hs1m a ha)⟩
  have hp12 : RegsPreserved (.x2 :: callerClob) s s2 :=
    (hs1pr.sgWeaken (by decide)).sgComp (hs2pr.sgWeaken (by decide))
  have hp13 : RegsPreserved (.x2 :: callerClob) s s3 := hp12.sgComp (hs3pr.sgWeaken (by decide))
  intro r hr
  have hne1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
  dsimp only [s4]; rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne1.symm, hp13 r hr]

private theorem ghs_htsNotPre_ep {image : Image}
    (hts : CodeAt image SG_PC_ht_subtree CODE_ht_subtree)
    (sp raVal : Word)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 + 16 ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES)
    (s5 : MachineState) (hpc : s5.pc = SG_PC_ht_subtree + BitVec.ofNat 64 (4 * 20))
    (hsp : s5.getReg .x2 = sp + 0xfffffffffffffff0#64)
    (hra : s5.getMem (sp + 0xfffffffffffffff0#64) = raVal) :
    ∃ t : MachineState,
      Steps image s5 4 4 t ∧
      t.pc = raVal &&& ~~~1#64 ∧
      t.getReg .x2 = sp ∧
      RegsPreserved [.x1, .x2] s5 t ∧
      (∀ a, t.getMem a = s5.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  set sp16 := sp + 0xfffffffffffffff0#64
  have hsp16_n : sp16.toNat = sp.toNat - 16 := by
    have h := hts_sp_off sp 16 0xfffffffffffffff0#64 (by omega) hspHi (by decide) 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  have hv16 : accessValid sp16 8 = true := bgsAccessValid8 (by rw [hsp16_n]; omega) (by omega)
  have hj := hts_j hts 20 0x0140006f#32 0x14#21 rfl rfl s5 hpc
  set s6 := s5.setPC (s5.pc + signExtend21 0x14#21)
  have hs6pc : s6.pc = SG_PC_ht_subtree + 100#64 := by dsimp only [s6, MachineState.setPC]; rw [hpc]; decide
  have hs6_2 : s6.getReg .x2 = sp16 := by rw [MachineState.getReg_setPC, hsp]
  have hstRet := symRun_reloc htsBRetSym htsIndepBRet (CodeAt.sub hts 25 2 (by decide)) s6 hs6pc
    (by simp only [Result.obligs, Oblig.all, htsBRetSym.res, Oblig.holds, Addr.eval, E.eval, hs6_2, BitVec.add_zero]; exact hv16)
  set s7 := htsBRetSym.res.st.toState s6 (htsBRetSym.res.pc.eval s6 + ((SG_PC_ht_subtree + 100#64) - 0x1000#64))
  have hs7pc : s7.pc = SG_PC_ht_subtree + BitVec.ofNat 64 (4 * 27) := by
    rw [SymState.toState_pc]; dsimp only [htsBRetSym.res, E.eval]
    exact bv_reloc_off SG_PC_ht_subtree 100#64 0x1008#64 (BitVec.ofNat 64 (4 * 27)) (by decide)
  have hret := Steps.of_ret hts 27 rfl s7 hs7pc
  have hs7pr : RegsPreserved [.x1, .x2] s6 s7 := regsPreserved_of_sym htsPresBRet s6 _
  have hs7m : ∀ a, s7.getMem a = s6.getMem a := SymState.memEq_of_nil htsMemBRet s6 _
  have hs7_1 : s7.getReg .x1 = raVal := by
    simp only [s7, SymState.toState_getReg, htsBRetSym.res, RegFile.get, E.eval, Addr.eval,
      hs6_2, BitVec.add_zero, s6, MachineState.getMem_setPC, hra]
  have hs7_2 : s7.getReg .x2 = sp := by
    simp only [s7, SymState.toState_getReg, htsBRetSym.res, RegFile.get, E.eval, BinOp.eval, hs6_2]
    change sp + 0xfffffffffffffff0#64 + 16#64 = sp; bv_omega
  refine ⟨s7.setPC (s7.getReg .x1 &&& ~~~1#64),
    Steps.of_eq ((hj.trans hstRet).trans hret) (by dsimp only [htsBRetSym.res]) (by dsimp only [htsBRetSym.res]),
    by change s7.getReg .x1 &&& ~~~1#64 = _; rw [hs7_1],
    by rw [MachineState.getReg_setPC, hs7_2],
    fun r hr => by rw [MachineState.getReg_setPC, hs7pr r hr, MachineState.getReg_setPC],
    fun a => by rw [MachineState.getMem_setPC, hs7m, MachineState.getMem_setPC]⟩

/-- Calling `CODE_ht_subtree[8..27]` (`0x2a30`) with `a1 = sib < htN` and `sib ≠ lf` computes
    `htLeafM skSeed ly tree sib none` and returns `merkleNodeOf raw` in `(a0, a1, a2)`. -/
theorem ghs_htsNotPre_auth0_spec {image : Image}
    (htl : HtLeafCode image SG_PC_hout_nodem) (hts : CodeAt image SG_PC_ht_subtree CODE_ht_subtree)
    (skSeed : BitVec 128) (ly tree lf sib : Nat) (sp : Word)
    (hly : ly < 3) (hlfLt : lf < htN ly) (hsibLt : sib < htN ly) (hsibNe : sib ≠ lf)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100000 + 16 ≤ sp.toNat) (hspHi : sp.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_ht_subtree + 32#64)
    (hsk : SkSeedInMem s skSeed)
    (hsp : s.getReg .x2 = sp) (ha1 : s.getReg .x11 = BitVec.ofNat 64 sib)
    (h20 : s.getReg .x20 = BitVec.ofNat 64 ly) (h21 : s.getReg .x21 = BitVec.ofNat 64 tree)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 lf) (h24 : s.getReg .x24 = BitVec.ofNat 64 (htN ly))
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (htL ly)) (h26 : s.getReg .x26 = BitVec.ofNat 64 (htW ly - 1)) :
    SimRun image s (do let (raw, _) ← htLeafM skSeed ly tree sib none; pure (merkleNodeOf raw)) 25000
      (fun t auth0 c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = nodeLo0 auth0 ∧
        t.getReg .x11 = nodeLo1 auth0 ∧
        t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit auth0) ∧
        auth0.toNat < 2 ^ 128 ∧
        RegsPreserved callerClob s t ∧
        MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (sp.toNat - 144, sp.toNat)] s t ∧
        c.steps ≤ 25000 ∧
        c.cycles ≤ 180000) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hNle : htN ly ≤ 992 := by rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
  set sp16 := sp + 0xfffffffffffffff0#64
  have hsp16_n : sp16.toNat = sp.toNat - 16 := by
    have h := hts_sp_off sp 16 0xfffffffffffffff0#64 (by omega) hspHi (by decide) 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.add_zero] at h; exact h
  obtain ⟨s4, hpreSteps, hs4pc, hs4_1, hs4_2, hs4_10, hs4_11, hs4_12, hs4_13, hs4_14, hs4_15, hs4_ra, hs4pr, hs4m⟩ :=
    ghs_htsNotPre_pro hts ly tree lf sib sp hly hlfLt hsibLt hsibNe hsp8 hspLo hspHi s hpc hsp ha1 h20 h21 h22 h24 h25 h26
  have hs4_sk : SkSeedInMem s4 skSeed :=
    ⟨(hs4m _ (by simp; omega)).trans hsk.1, (hs4m _ (by simp; omega)).trans hsk.2⟩
  have hleaf := SimRun.steps_then hpreSteps
    (htLeaf_spec htl skSeed ly tree sib none (by omega) (by omega) sp16 (by omega) (by omega) (by omega)
      s4 hs4pc hs4_2 hs4_10 hs4_11 hs4_12 (by simpa using hs4_13) hs4_14 hs4_15 hs4_sk (by simp))
  have hbind := hleaf.bind
    (ideal₂ := fun res => pure (merkleNodeOf res.1)) (m₂ := 4)
    (P₂ := fun _ _ _ t auth0 c2 =>
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = nodeLo0 auth0 ∧ t.getReg .x11 = nodeLo1 auth0 ∧
      t.getReg .x12 = BitVec.ofNat 64 (nodeHiBit auth0) ∧ auth0.toNat < 2 ^ 128 ∧
      RegsPreserved callerClob s t ∧
      MemEqOutside [(0x1000, 0x1060), (0x1600, 0x1780), (sp.toNat - 144, sp.toNat)] s t ∧
      c2.steps ≤ 4 ∧ c2.cycles ≤ 4)
    (fun s5 res _ hP5 _ => by
      obtain ⟨c5, ⟨hs5pc, hs5_10, hs5_11, hs5_12, _, _, _, _, _, _, hs5pr, hs5m, _, _, _, _⟩, _, rfl⟩ := hP5
      have hs5pc' : s5.pc = SG_PC_ht_subtree + BitVec.ofNat 64 (4 * 20) := by rw [hs5pc, hs4_1]; decide
      have hs5_2 : s5.getReg .x2 = sp16 := (hs5pr .x2 (by decide)).trans hs4_2
      have hs5_ra : s5.getMem sp16 = s.getReg .x1 := by
        rw [hs5m sp16 (fun r hr => by
          simp only [htlRange, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl <;> (rw [hsp16_n]; omega)), hs4_ra]
      obtain ⟨t, htot, htpc, ht2, htpr, htm⟩ := ghs_htsNotPre_ep hts sp (s.getReg .x1) hsp8 hspLo hspHi s5 hs5pc' hs5_2 hs5_ra
      refine (SimRun.of_steps_val (merkleNodeOf res.1) htot).conseq le_rfl ?_
      rintro t' _ _ ⟨rfl, rfl, rfl⟩ _
      refine ⟨htpc, (htpr .x10 (by decide)).trans hs5_10, (htpr .x11 (by decide)).trans hs5_11,
        (htpr .x12 (by decide)).trans hs5_12, merkleNodeOf_lt128 res.1,
        fun r hr => by
          by_cases hr2 : r = .x2
          · subst hr2; rw [ht2, hsp]
          · have hr1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
            rw [htpr r (by simp [hr1, hr2]), hs5pr r hr, hs4pr r (by simp [hr2, hr])],
        fun a ha => by
          rw [htm a]
          have ha_htl : ∀ r ∈ htlRange sp16 false, a.toNat < r.1 ∨ r.2 ≤ a.toNat := fun r hr => by
            simp only [htlRange, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl
            · exact ha (0x1000, 0x1060) (by simp)
            · exact ha (0x1600, 0x1780) (by simp)
            · have h2 := ha (sp.toNat - 144, sp.toNat) (by simp); rw [hsp16_n]; omega
          rw [hs5m a ha_htl, hs4m a (fun r hr => by simp at hr; subst hr; exact ha (sp.toNat - 144, sp.toNat) (by simp))],
        le_rfl, le_rfl⟩)
  have hBnd : 11 + (220 + 11 * (260 + 38 * (htW ly - 1))) + 4 ≤ 25000 ∧
      11 + (220 + 11 * (260 + (42 + 2 * ORACLE_QUERY_RISCV_CYCLES) * (htW ly - 1) + ORACLE_QUERY_RISCV_CYCLES) +
        6 * ORACLE_QUERY_RISCV_CYCLES) + 4 ≤ 180000 := by
    have hW : htW ly ≤ 53 := by
      rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide
    have hO : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
    rw [hO]; omega
  refine hbind.conseq (by omega) ?_
  rintro t auth0 c ⟨_, res, c1, c2, ⟨c1', ⟨_, _, _, _, _, _, _, _, _, _, _, _, hst1, hcyc1, _, _⟩, _, rfl⟩, _,
    ⟨h1, h2, h3, h4, h5, h6, h7, hst2, hcyc2⟩, _, rfl⟩ _
  exact ⟨h1, h2, h3, h4, h5, h6, h7,
    by dsimp only [ExecCost.add] at *; omega,
    by dsimp only [ExecCost.add] at *; omega⟩

/-! ### 3. Shared-Code Gadgets: `CODE_hash_merge_m` (`0x133c` & `0x1370`) -/

private def ghsHmmFullBlk : List (BitVec 32) := CODE_hash_merge_m.take 18
private def ghsHmmEcBlk   : List (BitVec 32) := (CODE_hash_merge_m.drop 13).take 5

shrincs_block ghsHmmFullSym := symRun {} ghsHmmFullBlk 0x1000#64 24
shrincs_block ghsHmmEcSym   := symRun {} ghsHmmEcBlk   0x1000#64 8

private theorem ghsIndepHmmFull : allPcIndep ghsHmmFullBlk = true := rfl
private theorem ghsIndepHmmEc   : allPcIndep ghsHmmEcBlk   = true := rfl
private theorem ghsPresHmmFull  : regFilePreserved hashMergeMClob ghsHmmFullSym.res.st.regs = true := rfl
private theorem ghsPresHmmEc    : regFilePreserved [.x5, .x10, .x11, .x12] ghsHmmEcSym.res.st.regs = true := rfl
private theorem ghsMemHmmEc     : ghsHmmEcSym.res.st.mem = [] := rfl

/-- Algebraic identity: `((lf << 4) | ly) << 8 | 4` combined with `CODE_hash_merge_m`'s high-bit packing
    equals `hWotsBaseHdr ly lf curL curR`. -/
theorem ghs_hwots_hdr0_eq (ly lf : Nat) (curL curR : Node) (hly : ly < 4) (hlf : lf < 1024) :
    (((((BitVec.ofNat 64 lf <<< 4) ||| BitVec.ofNat 64 ly) <<< 8) ||| 4#64) |||
      ((((BitVec.ofNat 64 (nodeHiBit curR) <<< 8) <<< 1) ||| (BitVec.ofNat 64 (nodeHiBit curL) <<< 8)) <<< 40)) =
      hWotsBaseHdr ly lf curL curR := by
  have h1 : (((BitVec.ofNat 64 lf <<< 4) ||| BitVec.ofNat 64 ly) <<< 8) ||| 4#64 =
      (4#64 ||| (BitVec.ofNat 64 ly <<< 8)) ||| (BitVec.ofNat 64 lf <<< 12) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8, show i < 12 by omega]
    · by_cases h12 : i < 12
      · simp [h8, h12, show i - 8 < 4 by omega, show i - 8 < 64 by omega, Bool.or_comm]
      · simp [h8, h12, show ¬ (i - 8 < 4) by omega, show i - 8 < 64 by omega, show i - 12 < 64 by omega,
          show i - 8 - 4 = i - 12 by omega, Bool.or_assoc, Bool.or_comm]
  have h2 : ((((BitVec.ofNat 64 (nodeHiBit curR) <<< 8) <<< 1) ||| (BitVec.ofNat 64 (nodeHiBit curL) <<< 8)) <<< 40) =
      (BitVec.ofNat 64 (nodeHiBit curL) <<< 48) ||| (BitVec.ofNat 64 (nodeHiBit curR) <<< 49) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    by_cases h40 : i < 40
    · simp [h40, show i < 48 by omega, show i < 49 by omega]
    · by_cases h48 : i < 48
      · simp [h40, h48, show i < 49 by omega, show i - 40 < 8 by omega, show i - 40 - 1 < 8 by omega]
      · by_cases h49 : i < 49
        · simp [h40, h48, h49, show ¬ (i - 40 < 8) by omega, show i - 40 - 1 < 8 by omega,
            show i - 40 < 64 by omega, show i - 48 < 64 by omega, show i - 40 - 8 = i - 48 by omega]
        · simp [h40, h48, h49, show ¬ (i - 40 < 8) by omega, show ¬ (i - 40 = 0) by omega,
            show ¬ (i - 40 - 1 < 8) by omega, show i - 40 < 64 by omega, show i - 40 - 1 < 64 by omega,
            show i - 48 < 64 by omega, show i - 49 < 64 by omega,
            show i - 40 - 8 = i - 48 by omega, show i - 40 - 1 - 8 = i - 49 by omega, Bool.or_comm]
  rw [h1, h2, ← BitVec.or_assoc]
  exact hWotsBaseHdr_build ly lf curL curR hly hlf

/-- Calling `CODE_hash_merge_m[0..19]` (`0x133c`) for `H_wots` `ctr = 0`:
    fills `HBUF[0..56]`, executes the `ctr = 0` `hQuery`, leaves `HWotsHbufTail` intact,
    and returns `t2 = hWotsBaseHdr ly lf curL curR`. -/
theorem ghs_hashMergeM_hwots0_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_m) (s : MachineState) (hpc : s.pc = base)
    (ly tree lf : Nat) (curL curR : Node) (hly : ly < 4) (hlf : lf < 1024)
    (ha0 : s.getReg .x10 = ((((BitVec.ofNat 64 lf <<< 4) ||| BitVec.ofNat 64 ly) <<< 8) ||| 4#64))
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 tree)
    (ha2 : s.getReg .x12 = nodeLo0 curL)
    (ha3 : s.getReg .x13 = nodeLo1 curL)
    (ha4 : s.getReg .x14 = BitVec.ofNat 64 (nodeHiBit curL) <<< 8)
    (ha5 : s.getReg .x15 = nodeLo0 curR)
    (ha6 : s.getReg .x16 = nodeLo1 curR)
    (ha7 : s.getReg .x17 = BitVec.ofNat 64 (nodeHiBit curR) <<< 8) :
    SimRun image s (hQuery (wireHWots ly tree lf 0 curL curR)) 20
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x7 = hWotsBaseHdr ly lf curL curR ∧
        HWotsHbufTail t tree curL curR ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved hashMergeMClob s t ∧
        MemEqOutside hashBufRange s t ∧
        c = ⟨20, 19 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hsub : CodeAt image base ghsHmmFullBlk := by
    simpa [ghsHmmFullBlk] using CodeAt.sub hcode 0 18 (by decide)
  have hst1 := symRun_reloc ghsHmmFullSym ghsIndepHmmFull hsub s hpc (by trivial)
  set u := ghsHmmFullSym.res.st.toState s (ghsHmmFullSym.res.pc.eval s + (base - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [hu, SymState.toState_pc, ghsHmmFullSym.res, E.eval]; exact bv_reloc_eq base _ _ rfl
  have hregs1 : RegsPreserved hashMergeMClob s u := regsPreserved_of_sym ghsPresHmmFull s _
  have hmem1 : MemEqOutside hashBufRange s u := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    simp only [ghsHmmFullSym.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (intro heq; have := congrArg BitVec.toNat heq; simp [Addr.eval] at this; omega)
  have hhdr_eq : (s.getReg .x10 ||| ((((s.getReg .x17 <<< 1) ||| s.getReg .x14) <<< 40))) =
      hWotsBaseHdr ly lf curL curR := by
    rw [ha0, ha4, ha7]; exact ghs_hwots_hdr0_eq ly lf curL curR hly hlf
  have hu7 : u.getReg .x7 = hWotsBaseHdr ly lf curL curR := by
    simp only [hu, SymState.toState_getReg, ghsHmmFullSym.res, RegFile.get, E.eval, BinOp.eval]
    exact hhdr_eq
  have hutail : HWotsHbufTail u tree curL curR := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hu, SymState.toState_getMem, ghsHmmFullSym.res, memEval, Addr.eval, E.eval, ADDR_HBUF, ha1, ha2, ha3, ha5, ha6]
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 18 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5 : u.getReg .x5 = 0#64 := by simp [hu, ghsHmmFullSym.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, ghsHmmFullSym.res, RegFile.get, E.eval, ADDR_HBUF]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, ghsHmmFullSym.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, ghsHmmFullSym.res, RegFile.get, E.eval, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = wireHWots ly tree lf 0 curL curR := by
    unfold wireHWots
    apply hashInput_eq_mkQuery u ADDR_HBUF 1 (by decide) _ hu10 hu11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero,
        hu, SymState.toState_getMem, ghsHmmFullSym.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ADDR_HBUF, BitVec.reduceEq, ↓reduceIte]
      rw [show (1#64 : Word).toNat % 64 = 1 from rfl, show (40#64 : Word).toNat % 64 = 40 from rfl, hhdr_eq]
      have h0 := hWotsBaseHdr_or_ctr ly lf 0 curL curR hly hlf (by decide)
      simpa using h0
    · exact hutail.1
    · exact hutail.2.1
    · exact hutail.2.2.1
    · exact hutail.2.2.2.1
    · exact hutail.2.2.2.2.1
    · exact hutail.2.2.2.2.2.1
    · exact hutail.2.2.2.2.2.2
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 19) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 19 rfl (writeHash u ans) hpc2)
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans; rw [hu12] at hw
  have hwh_ne : ∀ off : Nat, off < 64 → (writeHash u ans).getMem (ADDR_HBUF + BitVec.ofNat 64 off) = u.getMem (ADDR_HBUF + BitVec.ofNat 64 off) :=
    fun off hoff => writeHash_getMem_ne u ans _
      (by rw [hu12]; intro h; have := congrArg BitVec.toNat h; simp [ADDR_HBUF, ADDR_HOUT] at this; omega)
      (by rw [hu12]; intro h; have := congrArg BitVec.toNat h; simp [ADDR_HBUF, ADDR_HOUT] at this; omega)
      (by rw [hu12]; intro h; have := congrArg BitVec.toNat h; simp [ADDR_HBUF, ADDR_HOUT] at this; omega)
      (by rw [hu12]; intro h; have := congrArg BitVec.toNat h; simp [ADDR_HBUF, ADDR_HOUT] at this; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _; rw [writeHash_getReg, hregs1 .x1 (by decide)]
  · rw [MachineState.getReg_setPC, writeHash_getReg, hu7]
  · refine ⟨(by rw [MachineState.getMem_setPC]; exact (hwh_ne 8 (by omega)).trans hutail.1),
      (by rw [MachineState.getMem_setPC]; exact (hwh_ne 16 (by omega)).trans hutail.2.1),
      (by rw [MachineState.getMem_setPC]; exact (hwh_ne 24 (by omega)).trans hutail.2.2.1),
      (by rw [MachineState.getMem_setPC]; exact (hwh_ne 32 (by omega)).trans hutail.2.2.2.1),
      (by rw [MachineState.getMem_setPC]; exact (hwh_ne 40 (by omega)).trans hutail.2.2.2.2.1),
      (by rw [MachineState.getMem_setPC]; exact (hwh_ne 48 (by omega)).trans hutail.2.2.2.2.2.1),
      (by rw [MachineState.getMem_setPC]; exact (hwh_ne 56 (by omega)).trans hutail.2.2.2.2.2.2)⟩
  · rw [MachineState.getMem_setPC]; exact hw.1
  · rw [MachineState.getMem_setPC]; exact hw.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.2
  · intro reg hreg; rw [MachineState.getReg_setPC, writeHash_getReg]; exact hregs1 reg hreg
  · intro a ha
    have h0 := ha (0x1000, 0x1060) (by simp [hashBufRange])
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact hmem1 a ha
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, wireHWots, mkQuery_blocks]; decide

/-- Calling `CODE_hash_merge_m[13..19]` (`base + 52 = 0x1370`) with `t1 = ADDR_HBUF` executes the
    64-byte `wireHWots` ECALL and returns, preserving `a3..a7` and `s0..s11`! -/
theorem ghs_hashMergeM_ecall_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_hash_merge_m) (s : MachineState) (hpc : s.pc = base + 52#64)
    (ly tree lf ctr : Nat) (curL curR : Node) (hly : ly < 4) (hlf : lf < 1024) (hctr : ctr < 2 ^ 24)
    (ht1 : s.getReg .x6 = ADDR_HBUF)
    (hm0 : s.getMem ADDR_HBUF = hWotsBaseHdr ly lf curL curR ||| (BitVec.ofNat 64 ctr <<< 24))
    (htail : HWotsHbufTail s tree curL curR) :
    SimRun image s (hQuery (wireHWots ly tree lf ctr curL curR)) 7
      (fun t ans c =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getMem ADDR_HOUT = ans.extractLsb' 0 64 ∧
        t.getMem (ADDR_HOUT + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (ADDR_HOUT + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (ADDR_HOUT + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved [.x5, .x10, .x11, .x12] s t ∧
        MemEqOutside [(0x1040, 0x1060)] s t ∧
        c = ⟨7, 6 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  have hsub : CodeAt image (base + 52#64) ghsHmmEcBlk := by
    simpa [ghsHmmEcBlk] using CodeAt.sub hcode 13 5 (by decide)
  have hst1 := symRun_reloc ghsHmmEcSym ghsIndepHmmEc hsub s hpc (by trivial)
  set u := ghsHmmEcSym.res.st.toState s (ghsHmmEcSym.res.pc.eval s + ((base + 52#64) - 0x1000#64)) with hu
  have hupc : u.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [hu, SymState.toState_pc, ghsHmmEcSym.res, E.eval]
    exact bv_reloc_off base 52#64 0x1014#64 (BitVec.ofNat 64 (4 * 18)) (by decide)
  have hreg1 : RegsPreserved [.x5, .x10, .x11, .x12] s u := regsPreserved_of_sym ghsPresHmmEc s _
  have hmem1 : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil ghsMemHmmEc s _
  have hf_ec : fetch image u = some (.base .ECALL) := by
    rw [CodeAt.fetch_at hcode 18 0x00000073#32 rfl u hupc, decode_ecall]
  have hu5  : u.getReg .x5  = 0#64 := by simp [hu, ghsHmmEcSym.res, RegFile.get, E.eval]
  have hu10 : u.getReg .x10 = ADDR_HBUF := by simp [hu, ghsHmmEcSym.res, RegFile.get, E.eval, ht1]
  have hu11 : u.getReg .x11 = 64#64 := by simp [hu, ghsHmmEcSym.res, RegFile.get, E.eval]
  have hu12 : u.getReg .x12 = ADDR_HOUT := by simp [hu, ghsHmmEcSym.res, RegFile.get, E.eval, ADDR_HOUT]
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u ADDR_HBUF ADDR_HOUT 1 hu10 hu11 hu12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = wireHWots ly tree lf ctr curL curR := by
    unfold wireHWots
    apply hashInput_eq_mkQuery u ADDR_HBUF 1 (by decide) _ hu10 hu11 (by decide) (by decide)
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero, hmem1, hm0]
      exact hWotsBaseHdr_or_ctr ly lf ctr curL curR hly hlf hctr
    · rw [hmem1]; exact htail.1
    · rw [hmem1]; exact htail.2.1
    · rw [hmem1]; exact htail.2.2.1
    · rw [hmem1]; exact htail.2.2.2.1
    · rw [hmem1]; exact htail.2.2.2.2.1
    · rw [hmem1]; exact htail.2.2.2.2.2.1
    · rw [hmem1]; exact htail.2.2.2.2.2.2
  have hhash := SimRun.of_hash hf_ec hu5 hv hq
  have hcomb := (SimRun.steps_then hst1 hhash).then_steps
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (k := 1) (cyc := 1) (fun t ans c hP _ => by
      obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hP
      have hpc2 : (writeHash u ans).pc = base + BitVec.ofNat 64 (4 * 19) := by
        rw [writeHash_pc, hupc, BitVec.add_assoc]; rfl
      exact Steps.of_ret hcode 19 rfl (writeHash u ans) hpc2)
  refine hcomb.conseq (by decide) ?_
  rintro t ans c ⟨v, c1, ⟨c2, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words u ans; rw [hu12] at hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (writeHash u ans).getReg .x1 &&& ~~~1#64 = _; rw [writeHash_getReg, hreg1 .x1 (by decide)]
  · rw [MachineState.getMem_setPC]; exact hw.1
  · rw [MachineState.getMem_setPC]; exact hw.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.1
  · rw [MachineState.getMem_setPC]; exact hw.2.2.2
  · intro reg hreg; rw [MachineState.getReg_setPC, writeHash_getReg]; exact hreg1 reg hreg
  · intro a ha
    have h0 := ha (0x1040, 0x1060) (by simp)
    rw [MachineState.getMem_setPC, writeHash_getMem_ne u ans a]
    · exact hmem1 a
    all_goals (rw [hu12]; intro heq; have := congrArg BitVec.toNat heq; simp [ADDR_HOUT] at this; omega)
  · simp [ExecCost.add, wireHWots, mkQuery_blocks]; decide

/-! ### 4. Shared-Code Gadget: `CODE_unrank_wots_mitm[227..241]` (`0x2234`) Epilogue -/

def GhsSavedSlots112 (s u : MachineState) (sp112 : Word) : Prop :=
  u.getMem sp112 = s.getReg .x1 ∧ u.getMem (sp112 + 8#64) = s.getReg .x8 ∧
  u.getMem (sp112 + 16#64) = s.getReg .x9 ∧ u.getMem (sp112 + 24#64) = s.getReg .x18 ∧
  u.getMem (sp112 + 32#64) = s.getReg .x19 ∧ u.getMem (sp112 + 40#64) = s.getReg .x20 ∧
  u.getMem (sp112 + 48#64) = s.getReg .x21 ∧ u.getMem (sp112 + 56#64) = s.getReg .x22 ∧
  u.getMem (sp112 + 64#64) = s.getReg .x23 ∧ u.getMem (sp112 + 72#64) = s.getReg .x24 ∧
  u.getMem (sp112 + 80#64) = s.getReg .x25 ∧ u.getMem (sp112 + 88#64) = s.getReg .x26 ∧
  u.getMem (sp112 + 96#64) = s.getReg .x27

theorem ghsSavedSlots112_of_memEqOutside {ranges : List (Nat × Nat)} {s u v : MachineState} {sp112 : Word}
    (hhi : sp112.toNat + 112 ≤ MEMORY_BYTES)
    (hsav : GhsSavedSlots112 s u sp112) (hm : MemEqOutside ranges u v)
    (hout : ∀ r ∈ ranges, r.2 ≤ sp112.toNat ∨ sp112.toNat + 104 ≤ r.1) :
    GhsSavedSlots112 s v sp112 := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hget : ∀ off : Nat, off ≤ 96 → v.getMem (sp112 + BitVec.ofNat 64 off) = u.getMem (sp112 + BitVec.ofNat 64 off) :=
    fun off ho => hm _ (fun r hr => by
      have htn : (sp112 + BitVec.ofNat 64 off).toNat = sp112.toNat + off := by
        rw [BitVec.toNat_add, bv_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [htn]; rcases hout r hr with h | h <;> omega)
  have h0 : v.getMem sp112 = u.getMem sp112 := by
    have h := hget 0 (by omega); rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h; exact h
  exact ⟨h0.trans hsav.1, (hget 8 (by omega)).trans hsav.2.1, (hget 16 (by omega)).trans hsav.2.2.1,
    (hget 24 (by omega)).trans hsav.2.2.2.1, (hget 32 (by omega)).trans hsav.2.2.2.2.1,
    (hget 40 (by omega)).trans hsav.2.2.2.2.2.1, (hget 48 (by omega)).trans hsav.2.2.2.2.2.2.1,
    (hget 56 (by omega)).trans hsav.2.2.2.2.2.2.2.1, (hget 64 (by omega)).trans hsav.2.2.2.2.2.2.2.2.1,
    (hget 72 (by omega)).trans hsav.2.2.2.2.2.2.2.2.2.1, (hget 80 (by omega)).trans hsav.2.2.2.2.2.2.2.2.2.2.1,
    (hget 88 (by omega)).trans hsav.2.2.2.2.2.2.2.2.2.2.2.1, (hget 96 (by omega)).trans hsav.2.2.2.2.2.2.2.2.2.2.2.2⟩

private def ghsUwmRestoreBlk : List (BitVec 32) := (CODE_unrank_wots_mitm.drop 227).take 14
shrincs_block ghsUwmRestoreSym := symRun {} ghsUwmRestoreBlk 0x1000#64 20
private theorem ghsIndepUwmRestore : allPcIndep ghsUwmRestoreBlk = true := rfl
private theorem ghsMemUwmRestore   : ghsUwmRestoreSym.res.st.mem = [] := rfl
private theorem ghsPresUwmRestore  :
    regFilePreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]
      ghsUwmRestoreSym.res.st.regs = true := rfl

def ghsAllClob : List Reg :=
  .x2 :: .x8 :: .x9 :: .x18 :: .x19 :: .x20 :: .x21 :: .x22 :: .x23 :: .x24 :: .x25 :: .x26 :: .x27 :: callerClob

/-- Tail-calling `CODE_unrank_wots_mitm[227..241]` (`0x2234`) restores `ra, s0..s11`, adds `112` to `sp`,
    preserves `a0`, and returns to `s.getReg .x1 &&& ~~~1#64`. -/
theorem ghs_uwmRestore_spec {image : Image} {sp : Word}
    (huwm : CodeAt image SG_PC_unrank_wots_mitm CODE_unrank_wots_mitm)
    (hsp8 : sp.toNat % 8 = 0) (hspLo : 0x100400 ≤ sp.toNat) (hspHi : sp.toNat ≤ RODATA_LO)
    (s u : MachineState)
    (hx2s : s.getReg .x2 = sp)
    (hx2u : u.getReg .x2 = sp + 0xffffffffffffff90#64)
    (hsav : GhsSavedSlots112 s u (sp + 0xffffffffffffff90#64))
    (hregPre : RegsPreserved ghsAllClob s u)
    (hpc : u.pc = SG_PC_unrank_wots_mitm + BitVec.ofNat 64 (4 * 227)) :
    ∃ t : MachineState,
      Steps image u 15 15 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = u.getReg .x10 ∧
      RegsPreserved callerClob s t ∧
      (∀ a, t.getMem a = u.getMem a) := by
  have hms : MEMORY_BYTES = 0x1000000 := rfl
  have hroLo : RODATA_LO = 0xfffbf0 := rfl
  set sp112 := sp + 0xffffffffffffff90#64
  have hsp112_off : ∀ off : Nat, off ≤ 112 → (sp112 + BitVec.ofNat 64 off).toNat = sp.toNat - 112 + off :=
    fun off ho => hts_sp_off sp 112 0xffffffffffffff90#64 (by omega) (by omega) (by decide) off ho
  have hval : ∀ k < 13, accessValid (sp112 + BitVec.ofNat 64 (8 * k)) 8 = true := fun k hk =>
    bgsAccessValid8 (by rw [hsp112_off (8 * k) (by omega)]; omega) (by rw [hsp112_off (8 * k) (by omega)]; omega)
  have hstRes := symRun_reloc ghsUwmRestoreSym ghsIndepUwmRestore (CodeAt.sub huwm 227 14 (by decide)) u hpc
    (by simp only [Result.obligs, ghsUwmRestoreSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hx2u, BitVec.add_zero, show accessValid sp112 8 = true by simpa using hval 0 (by decide),
          hval 1 (by decide), hval 2 (by decide), hval 3 (by decide), hval 4 (by decide),
          hval 5 (by decide), hval 6 (by decide), hval 7 (by decide), hval 8 (by decide),
          hval 9 (by decide), hval 10 (by decide), hval 11 (by decide), hval 12 (by decide), and_self])
  set u2 := ghsUwmRestoreSym.res.st.toState u (ghsUwmRestoreSym.res.pc.eval u + ((SG_PC_unrank_wots_mitm + BitVec.ofNat 64 (4 * 227)) - 0x1000#64)) with hu2
  have hu2pc : u2.pc = SG_PC_unrank_wots_mitm + BitVec.ofNat 64 (4 * 241) := by
    simp only [hu2, SymState.toState_pc, ghsUwmRestoreSym.res, E.eval]
    exact bv_reloc_off SG_PC_unrank_wots_mitm (BitVec.ofNat 64 (4 * 227)) 0x1038#64 (BitVec.ofNat 64 (4 * 241)) (by decide)
  have hret := Steps.of_ret huwm 241 rfl u2 hu2pc
  have hregRes : RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] u u2 :=
    regsPreserved_of_sym ghsPresUwmRestore u _
  have hu2_ra : u2.getReg .x1 = s.getReg .x1 := by
    simp only [hu2, SymState.toState_getReg, ghsUwmRestoreSym.res, RegFile.get, E.eval, Addr.eval, hx2u, BitVec.add_zero]
    exact hsav.1
  refine ⟨u2.setPC (u2.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hstRes.trans hret) (by simp [ghsUwmRestoreSym.res]) (by simp [ghsUwmRestoreSym.res]),
    by rw [MachineState.setPC, hu2_ra],
    by rw [MachineState.getReg_setPC, hregRes .x10 (by decide)],
    ?_,
    fun a => by rw [MachineState.getMem_setPC, SymState.memEq_of_nil ghsMemUwmRestore]⟩
  intro r hr; rw [MachineState.getReg_setPC]
  by_cases hr2 : r = .x2
  · subst hr2; simp only [hu2, SymState.toState_getReg, ghsUwmRestoreSym.res, RegFile.get, E.eval, BinOp.eval, hx2u]
    rw [hx2s]; change sp + 0xffffffffffffff90#64 + 112#64 = sp; bv_omega
  · by_cases hrs : r ∈ ([.x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrs
      rcases hrs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [hu2, SymState.toState_getReg, ghsUwmRestoreSym.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.1
      · simp only [hu2, SymState.toState_getReg, ghsUwmRestoreSym.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghsUwmRestoreSym.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghsUwmRestoreSym.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghsUwmRestoreSym.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghsUwmRestoreSym.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghsUwmRestoreSym.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghsUwmRestoreSym.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghsUwmRestoreSym.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghsUwmRestoreSym.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghsUwmRestoreSym.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.2.2.2.2.2.2.1
      · simp only [hu2, SymState.toState_getReg, ghsUwmRestoreSym.res, RegFile.get, E.eval, Addr.eval, hx2u]; exact hsav.2.2.2.2.2.2.2.2.2.2.2.2
    · have hr1 : r ≠ .x1 := fun h => hr (h ▸ by decide)
      have hnotR : r ∉ ([.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Reg) := by
        intro h; simp at h; rcases h with rfl | rfl | h
        · exact hr1 rfl
        · exact hr2 rfl
        · exact hrs (by simp [h])
      have hnotAll : r ∉ ghsAllClob := by
        intro h; simp only [ghsAllClob, List.mem_cons] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
        · exact hr2 rfl
        · exact hrs (by simp)
        · exact hrs (by simp)
        · exact hrs (by simp)
        · exact hrs (by simp)
        · exact hrs (by simp)
        · exact hrs (by simp)
        · exact hrs (by simp)
        · exact hrs (by simp)
        · exact hrs (by simp)
        · exact hrs (by simp)
        · exact hrs (by simp)
        · exact hrs (by simp)
        · exact hr h
      rw [hregRes r hnotR, hregPre r hnotAll]

/-! ### 5. Arithmetic Lemmas for Incremental `posNat` & Layer Dispatch -/

/-- Remaining shifted position word entering layer `ly`: `gd.posNat >>> htBitOffset ly`. -/
def ghsPosRem (gd : GoodDigest) (ly : Nat) : Nat :=
  gd.posNat >>> htBitOffset ly

theorem ghsPosRem_zero (gd : GoodDigest) : ghsPosRem gd 0 = gd.posNat := by
  simp [ghsPosRem, htBitOffset]

theorem ghsPosRem_step (gd : GoodDigest) (ly : Nat) (hly : ly < 4) :
    let rem := BitVec.ofNat 64 (ghsPosRem gd ly)
    let sh  := (0#64 - BitVec.ofNat 64 (htHeight ly)).toNat % 64
    ((rem <<< sh) >>> sh) = BitVec.ofNat 64 (gd.htLeafAt ly) ∧
    (rem >>> ((BitVec.ofNat 64 (htHeight ly)).toNat % 64)) = BitVec.ofNat 64 (htTree ly gd.posNat) ∧
    (ly < 3 → htTree ly gd.posNat = ghsPosRem gd (ly + 1)) := by
  have h0 : gd.lf0.val < 1024 := lt_trans gd.lf0.isLt (by decide)
  have h1 : gd.lf1.val < 1024 := lt_trans gd.lf1.isLt (by decide)
  have h2 : gd.lf2.val < 512 := gd.lf2.isLt
  have h3 : gd.lf3.val < 512 := lt_trans gd.lf3.isLt (by decide)
  have hposEq : gd.posNat = gd.lf0.val + gd.lf1.val * 2 ^ 10 + gd.lf2.val * 2 ^ 20 + gd.lf3.val * 2 ^ 29 := rfl
  have hsh10 : (0#64 - BitVec.ofNat 64 10).toNat % 64 = 54 := by decide
  have hsh9  : (0#64 - BitVec.ofNat 64 9).toNat % 64  = 55 := by decide
  have hmod10 : (BitVec.ofNat 64 10).toNat % 64 = 10 := by decide
  have hmod9  : (BitVec.ofNat 64 9).toNat % 64  = 9 := by decide
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl
  · refine ⟨?_, ?_, fun _ => by simp [ghsPosRem, htTree, htBitOffset, htHeight, Nat.shiftRight_eq_div_pow]⟩
    · apply BitVec.eq_of_toNat_eq
      simp only [ghsPosRem, htBitOffset, htHeight, GoodDigest.htLeafAt, hposEq, Nat.shiftRight_zero, hsh10,
        BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    · apply BitVec.eq_of_toNat_eq
      simp only [ghsPosRem, htBitOffset, htHeight, htTree, hposEq, Nat.shiftRight_zero, hmod10]
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      omega
  · refine ⟨?_, ?_, fun _ => by simp [ghsPosRem, htTree, htBitOffset, htHeight, Nat.shiftRight_eq_div_pow]⟩
    · apply BitVec.eq_of_toNat_eq
      simp only [ghsPosRem, htBitOffset, htHeight, GoodDigest.htLeafAt, hposEq, Nat.shiftRight_eq_div_pow, hsh10,
        BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    · apply BitVec.eq_of_toNat_eq
      simp only [ghsPosRem, htBitOffset, htHeight, htTree, hposEq, Nat.shiftRight_eq_div_pow, hmod10]
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      omega
  · refine ⟨?_, ?_, fun _ => by simp [ghsPosRem, htTree, htBitOffset, htHeight, Nat.shiftRight_eq_div_pow]⟩
    · apply BitVec.eq_of_toNat_eq
      simp only [ghsPosRem, htBitOffset, htHeight, GoodDigest.htLeafAt, hposEq, Nat.shiftRight_eq_div_pow, hsh9,
        BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    · apply BitVec.eq_of_toNat_eq
      simp only [ghsPosRem, htBitOffset, htHeight, htTree, hposEq, Nat.shiftRight_eq_div_pow, hmod9]
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      omega
  · refine ⟨?_, ?_, fun h => by omega⟩
    · apply BitVec.eq_of_toNat_eq
      simp only [ghsPosRem, htBitOffset, htHeight, GoodDigest.htLeafAt, hposEq, Nat.shiftRight_eq_div_pow, hsh9,
        BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    · apply BitVec.eq_of_toNat_eq
      simp only [ghsPosRem, htBitOffset, htHeight, htTree, hposEq, Nat.shiftRight_eq_div_pow, hmod9]
      simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
      omega

theorem ghs_htL_sub13_eq (ly : Nat) (hly : ly < 3) :
    BitVec.ofNat 64 (htL ly) + 0xfffffffffffffff3#64 = BitVec.ofNat 64 (htHeight ly - 1) := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide

theorem ghs_htW_sub1_eq (ly : Nat) (hly : ly < 4) :
    BitVec.ofNat 64 (htW ly) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (htW ly - 1) := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 ∨ ly = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

theorem ghs_l3_hdr_gt_htL (lf : Nat) (curL curR : Node) (hlf : lf < 1024) :
    (BitVec.ofNat 64 (htL 3)).ult (hWotsBaseHdr 3 lf curL curR) = true := by
  have hbL := nodeHiBit_lt2 curL; have hbR := nodeHiBit_lt2 curR
  have hlt : TAG_H_WOTS + 3 * 2 ^ 8 + lf * 2 ^ 12 + nodeHiBit curL * 2 ^ 48 + nodeHiBit curR * 2 ^ 49 < 2 ^ 64 := by
    unfold TAG_H_WOTS; omega
  simp only [BitVec.ult, hWotsBaseHdr, htL, bv_ofNat_toNat_of_lt hlt, BitVec.toNat_ofNat, decide_eq_true_eq]
  unfold TAG_H_WOTS; omega

theorem ghs_l012_h_lt_htL (ly : Nat) (hly : ly < 3) :
    (BitVec.ofNat 64 (htL ly)).ult (BitVec.ofNat 64 (htHeight ly - 1)) = false := by
  rcases (show ly = 0 ∨ ly = 1 ∨ ly = 2 by omega) with rfl | rfl | rfl <;> decide

end ShrincsGolfCandidate.M167_2832.Machine.GolfHtSignHelpers
