import ShrincsGolfCandidate.Match.Machine.ImgSign
import ShrincsGolfCandidate.Match.Machine.SrShared
import ShrincsGolfCandidate.S2795.Machine.TreeLeafBlocks

/-! # The two return layouts of the matched search -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv

set_option maxRecDepth 8000

private def FrameJump (image : Image) (entry target : Word) : Prop :=
  ∃ w off, CodeAt image entry [w] ∧ decodeInstruction w = some (.base (.JAL .x0 off)) ∧ entry + signExtend21 off = target

private theorem jal0_step {image : Image} {b tgt : Word} {w : BitVec 32} {off : BitVec 21}
    (hc : CodeAt image b [w]) (hd : decodeInstruction w = some (.base (.JAL .x0 off)))
    (ht : b + signExtend21 off = tgt) (s : MachineState) (hpc : s.pc = b) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = tgt ∧
      (∀ r, t.getReg r = s.getReg r) ∧ ∀ a, t.getMem a = s.getMem a := by
  have hf : fetch image s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (by rw [hpc]; simp), hd]
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := rfl
  refine ⟨_, Steps.of_eq (Steps.step hf hs (Steps.refl _)) rfl rfl, ?_,
    fun r => MachineState.getReg_setPC .., fun a => MachineState.getMem_setPC ..⟩
  change s.pc + signExtend21 off = tgt
  rw [hpc, ht]

private def searchInlineTail := CODE_ms_search.drop 346
private def searchInlineBody := searchInlineTail.take 14
private abbrev searchSignerSuffix := ShrincsGolfCandidate.S2795.Machine.Img.CODE_restore
private def searchSignerBody := searchSignerSuffix.take 14
private def searchSignerPre : List (BitVec 32) := [0x09010293#32]
shrincs_block searchInlineBodySym := symRun {} searchInlineBody 0x1000#64 32
shrincs_block searchSignerBodySym := symRun {} searchSignerBody 0x1000#64 32
shrincs_block searchSignerPreSym := symRun {} searchSignerPre 0x1000#64 8

private theorem search_signer_suffix_run {image : Image} {entry : Word} (hc : CodeAt image entry searchSignerSuffix)
    (s : MachineState) (F : Nat) (hpc : s.pc = entry) (hsp : s.getReg .x2 = BitVec.ofNat 64 F)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 (F + 144)) (hF8 : F % 8 = 0) (hFhi : F + 144 ≤ MEMORY_BYTES) :
    ∃ t, Steps image s 15 15 t ∧ t.pc = t.getReg .x1 &&& ~~~1#64 ∧
      RegsPreserved (.x2 :: searchSave.map Prod.fst) s t ∧ (∀ a, t.getMem a = s.getMem a) ∧
      t.getReg .x2 = BitVec.ofNat 64 (F + 144) ∧
      ∀ p ∈ searchSave, t.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
  unfold MEMORY_BYTES at hFhi
  have sub : CodeAt image entry searchSignerBody := by
    simpa [searchSignerBody] using CodeAt.sub hc 0 14 (by decide)
  have h1 := symRun_reloc searchSignerBodySym rfl sub s hpc (by
    simp only [Result.obligs, searchSignerBodySym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    oblw)
  let t := searchSignerBodySym.res.st.toState s (searchSignerBodySym.res.pc.eval s + (entry - 0x1000#64))
  have hp : t.pc = entry + 56#64 := by
    simp only [t, SymState.toState_pc, searchSignerBodySym.res, E.eval]
    exact bv_reloc_eq entry _ _ rfl
  have h2 := Steps.of_ret hc 14 rfl t hp
  refine ⟨_, h1.trans h2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := .x2 :: searchSave.map Prod.fst) rfl s _ r hr
  · rw [MachineState.getMem_setPC]
    exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]
    simp only [t, SymState.toState_getReg, searchSignerBodySym.res, RegFile.get, E.eval, hx5]
  · simp only [searchSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      MachineState.getReg_setPC, t, SymState.toState_getReg, searchSignerBodySym.res, RegFile.get, E.eval, BinOp.eval, hsp,
      BitVec.ofNat_add, BitVec.add_zero]

theorem searchInlineRestore_of {image : Image} {entry : Word} (hc : CodeAt image entry searchInlineTail)
    : FrameReturn image entry 144 17 searchSave := by
  intro s F hpc hsp hF8 hFhi
  unfold MEMORY_BYTES at hFhi
  have sub : CodeAt image entry searchInlineBody := by
    simpa [searchInlineBody] using CodeAt.sub hc 0 14 (by decide)
  have h1 := symRun_reloc searchInlineBodySym rfl sub s hpc (by
    simp only [Result.obligs, searchInlineBodySym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    oblw)
  let t := searchInlineBodySym.res.st.toState s (searchInlineBodySym.res.pc.eval s + (entry - 0x1000#64))
  have hp : t.pc = entry + 56#64 := by
    simp only [t, SymState.toState_pc, searchInlineBodySym.res, E.eval]
    exact bv_reloc_eq entry _ _ rfl
  have h2 := Steps.of_ret hc 14 rfl t hp
  refine ⟨_, 15, by decide, h1.trans h2, rfl, fun r hr => ?_, fun a => ?_, ?_, ?_⟩
  · rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := .x2 :: searchSave.map Prod.fst) rfl s _ r (fun h => hr (List.mem_cons_of_mem _ h))
  · rw [MachineState.getMem_setPC]
    exact SymState.memEq_of_nil rfl s _ a
  · rw [MachineState.getReg_setPC]
    simp only [t, SymState.toState_getReg, searchInlineBodySym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add]
  · simp only [searchSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      MachineState.getReg_setPC, t, SymState.toState_getReg, searchInlineBodySym.res, RegFile.get, E.eval, BinOp.eval, hsp,
      BitVec.ofNat_add, BitVec.add_zero]

theorem searchSignerRestore_of {image : Image} {entry target : Word} (hp : CodeAt image entry searchSignerPre)
    (hj : FrameJump image (entry + 4#64) target) (hc : CodeAt image target searchSignerSuffix) :
    FrameReturn image entry 144 17 searchSave := by
  intro s F hpc hsp hF8 hFhi
  have h1 := symRun_reloc searchSignerPreSym rfl hp s hpc trivial
  let u := searchSignerPreSym.res.st.toState s (searchSignerPreSym.res.pc.eval s + (entry - 0x1000#64))
  have hu : u.pc = entry + 4#64 := by
    simp only [u, SymState.toState_pc, searchSignerPreSym.res, E.eval]
    exact bv_reloc_eq entry _ _ rfl
  have hru : RegsPreserved [.x5] s u := SymState.regsPreserved rfl s _
  have hmu : ∀ a, u.getMem a = s.getMem a := SymState.memEq_of_nil rfl s _
  have hframe : u.getReg .x5 = BitVec.ofNat 64 (F + 144) := by
    simp only [u, SymState.toState_getReg, searchSignerPreSym.res, RegFile.get, E.eval, BinOp.eval, hsp, BitVec.ofNat_add]
  obtain ⟨w, off, hJ, hD, hT⟩ := hj
  obtain ⟨v, h2, hpcv, hv, mv⟩ := jal0_step hJ hD hT u hu
  obtain ⟨t, h3, ht, rt, mt, sp, hs⟩ := search_signer_suffix_run hc v F hpcv
    ((hv _).trans ((hru _ (by decide)).trans hsp)) ((hv _).trans hframe) hF8 hFhi
  refine ⟨t, 17, le_rfl, (h1.trans h2).trans h3, ht, ?_, fun a => (mt a).trans ((mv a).trans (hmu a)), sp, ?_⟩
  · intro r hr
    exact (rt r (fun h => hr (List.mem_cons_of_mem _ h))).trans
      ((hv r).trans (hru r (fun h => hr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h))))))
  · intro q hq
    exact (hs q hq).trans ((mv _).trans (hmu _))

theorem keygenSearchBody : CodeAt keygenImage KG_PC_ms_search (CODE_ms_search.take 346) :=
  CodeAt.sub codeAt_KG_ms_search 0 346 (by decide)

theorem keygenSearchRestore : FrameReturn keygenImage (ad KG_PC_ms_search 346) 144 17 searchSave :=
  searchInlineRestore_of (codeAt_KG_ms_search.piece 346 15 (by decide))

/-- The signer returns through the existing common frame restore. -/
theorem signSearchRestore : FrameReturn signImage (ad SG_PC_ms_search 346) 144 17 searchSave :=
  searchSignerRestore_of
    (codeAt_SG_ms_exit.piece 0 1 (by decide))
    ⟨0x0510106f#32, _, codeAt_SG_ms_exit.piece 1 1 (by decide), rfl, by decide⟩ codeAt_SG_restore

end ShrincsGolfCandidate.S2769.Machine.Sr
