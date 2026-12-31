import ShrincsGolfCandidate.S2795.Machine.Defs
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2795.Machine.TreeT
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
set_option maxRecDepth 8000
def headQ {β : Type} : OracleComp HashSpec β → Option (Query × (BitVec 256 → OracleComp HashSpec β))
  | .pure _ => none
  | .liftBind q c => some (q, c)
theorem call_step {image : Image} {pc target : Word} (h : CallAt image pc target) (s : MachineState) (hpc : s.pc = pc) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = target ∧ t.getReg .x1 &&& ~~~1#64 = pc + 4#64 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w, off, hc, hd, ht⟩ := h
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (by rw [hpc]; exact (BitVec.add_zero pc).symm), hd]
  refine ⟨_, Steps.of_jal_ra hf, by change s.pc + signExtend21 off = target; rw [hpc, ht], ?_, ?_, fun a => VfCommonHelpers.jal_getMem _ _ _ _⟩
  · rw [VfCommonHelpers.jal_getReg_x1, hpc]
    exact bv_ret_align hc 1
  · intro r hr
    exact VfCommonHelpers.jal_getReg_ne _ _ _ (by simpa using hr)
macro "mout" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega))
end ShrincsGolfCandidate.S2795.Machine.TreeT
