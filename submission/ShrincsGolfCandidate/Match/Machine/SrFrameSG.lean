import ShrincsGolfCandidate.Match.Machine.SrTopBlk

/-! # Tree search: the frame of `ms_search` in the sign image (`SrFrameSG.lean`)

Sign keeps the full `ms_search` (thirteen stores at the entry, thirteen loads at the exit), so the base of the proofs of its body is
its entry, and `enter_old`, `leave_old` give its two ends. `tEs` (words 14 to 17, in both images) is used by the short keygen frame. -/

namespace ShrincsGolfCandidate.S2769.Machine

/-- Where word 0 of `ms_search` is in the sign image: its entry. -/
abbrev SG_B_ms_search : BitVec 64 := SG_PC_ms_search

namespace Sr

theorem searchAt_sg : SearchAt signImage SG_B_ms_search := SearchAt.of_full codeAt_SG_ms_search

end Sr

end ShrincsGolfCandidate.S2769.Machine

namespace ShrincsGolfCandidate.S2769.Machine.Sr.Top

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem enter_sg : Enter signImage SG_B_ms_search SG_PC_ms_search 18 := enter_old codeAt_SG_ms_search
theorem leave_sg : Leave signImage SG_B_ms_search 15 := leave_old codeAt_SG_ms_search

shrincs_block kEs := symRun {} (bS 14 4) 0x1000#64 4
/-- Words 14 to 17 of `ms_search`: the store of `a0` at `104(sp)` and the three copies, in both images. -/
theorem tEs {image : Image} {b : Word} (hc : SearchAt image b) (s : MachineState) (hpc : s.pc = ad b 14) (h0 : Ok (s.getReg .x2 + 104#64)) :
    ∃ t, Stp image b 4 18 [.x9, .x18, .x19] s t ∧
      t.getReg .x9 = s.getReg .x10 ∧
      t.getReg .x18 = s.getReg .x12 ∧
      t.getReg .x19 = s.getReg .x11 ∧
      ∀ a, t.getMem a = if a = s.getReg .x2 + 104#64 then s.getReg .x10 else s.getMem a := by
  refine ⟨_, ⟨symRun_reloc kEs rfl (hc.sub 14 4 (by decide)) s hpc (by simp only [Result.obligs, kEs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BitVec.add_zero]; exact h0), ?_, SymState.regsPreserved rfl s _⟩,
    (rfl), (rfl), (rfl), fun a => by simp only [SymState.toState_getMem, kEs.res, memEval, Addr.eval, E.eval, BitVec.add_zero] <;> rfl⟩
  rw [SymState.toState_pc]; dsimp only [kEs.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl

end ShrincsGolfCandidate.S2769.Machine.Sr.Top
