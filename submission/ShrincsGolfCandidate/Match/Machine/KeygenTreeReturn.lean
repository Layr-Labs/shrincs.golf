import ShrincsGolfCandidate.Match.Machine.ImgKeygen
import ShrincsGolfCandidate.Match.Machine.TreeLeafLay

/-! The keygen leaf and tree share eight frame loads and the return. -/

namespace ShrincsGolfCandidate.S2769.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.TreeT

set_option maxRecDepth 8000

private abbrev treeBody := (CODE_KG_ht_tree.drop 74).take 13
private abbrev leafEntry := (CODE_ht_leaf.drop 97).take 4
private abbrev commonBody := (CODE_KG_ht_tree.drop 78).take 9

shrincs_block treeSym := symRun {} treeBody (KG_PC_ht_tree + 0x128#64) 16
shrincs_block leafSym := symRun {} leafEntry (KG_PC_ht_leaf + 0x184#64) 8
shrincs_block commonSym := symRun {} commonBody (KG_PC_ht_tree + 0x138#64) 12

theorem treeX_KG : FrameExit keygenImage (KG_PC_ht_tree + 0x128#64) 112 14 treeSave := by
  intro s F hpc hsp hF8 hFhi
  unfold MEMORY_BYTES at hFhi
  have a := symRun_sound treeSym (codeAt_KG_ht_tree.piece 74 13 (by decide +kernel)) s hpc (by
    simp only [Result.obligs, treeSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    oblw)
  let u := treeSym.res.toState s
  have b := Steps.of_ret codeAt_KG_ht_tree 87 rfl u rfl
  refine ⟨_, 14, le_rfl, a.trans b, rfl, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [MachineState.getReg_setPC]
    exact SymState.regsPreserved (clob := .x5 :: .x2 :: treeSave.map Prod.fst) rfl s _ r hr
  · intro addr
    rw [MachineState.getMem_setPC]
    exact SymState.memEq_of_nil rfl s _ addr
  · simp only [MachineState.getReg_setPC, u, Result.toState_getReg, treeSym.res, RegFile.get,
      E.eval, BinOp.eval, hsp, BitVec.ofNat_add]
  · simp only [treeSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      MachineState.getReg_setPC, u, Result.toState_getReg, treeSym.res, RegFile.get, E.eval, BinOp.eval,
      hsp, BitVec.ofNat_add, BitVec.add_zero]

theorem leafX_KG : FrameExit keygenImage (KG_PC_ht_leaf + 0x184#64) 128 14 leafSave := by
  intro s F hpc hsp hF8 hFhi
  unfold MEMORY_BYTES at hFhi
  have a := symRun_sound leafSym (codeAt_KG_ht_leaf.piece 97 4 (by decide +kernel)) s hpc (by
    simp only [Result.obligs, leafSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    oblw)
  let u := leafSym.res.toState s
  have up : u.pc = KG_PC_ht_tree + 0x138#64 := rfl
  have ur : RegsPreserved [.x5, .x24, .x27] s u := SymState.regsPreserved rfl s _
  have um : ∀ addr, u.getMem addr = s.getMem addr := SymState.memEq_of_nil rfl s _
  have usp := (ur .x2 (by decide)).trans hsp
  have b := symRun_sound commonSym (codeAt_KG_ht_tree.piece 78 9 (by decide +kernel)) u up (by
    simp only [Result.obligs, commonSym.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, usp]
    oblw)
  let v := commonSym.res.toState u
  have c := Steps.of_ret codeAt_KG_ht_tree 87 rfl v rfl
  have vr : RegsPreserved [.x2, .x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22] u v :=
    SymState.regsPreserved rfl u _
  have vm : ∀ addr, v.getMem addr = u.getMem addr := SymState.memEq_of_nil rfl u _
  have restored : ∀ p ∈ leafSave, v.getReg p.1 = s.getMem (BitVec.ofNat 64 (F + p.2)) := by
    simp only [leafSave, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      v, Result.toState_getReg, commonSym.res, RegFile.get, E.eval, BinOp.eval, usp, um,
      u, leafSym.res, Result.toState_getMem, memEval, hsp, BitVec.ofNat_add, BitVec.add_zero]
  have sp : v.getReg .x2 = BitVec.ofNat 64 (F + 128) := by
    simp only [v, Result.toState_getReg, commonSym.res, RegFile.get, E.eval, u, leafSym.res,
      BinOp.eval, hsp, BitVec.ofNat_add]
  have kept : RegsPreserved (.x5 :: .x2 :: leafSave.map Prod.fst) s v :=
    ur.trans vr (by decide) (by decide)
  refine ⟨_, 14, le_rfl, (a.trans b).trans c, rfl, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [MachineState.getReg_setPC]
    exact kept r hr
  · intro addr
    rw [MachineState.getMem_setPC, vm, um]
  · rw [MachineState.getReg_setPC, sp]
  · intro p hp
    rw [MachineState.getReg_setPC, restored p hp]

end ShrincsGolfCandidate.S2769.Machine.TreeT
