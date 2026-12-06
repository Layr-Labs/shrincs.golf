import ShrincsGolfCandidate.F139_2846.Machine.Base

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenMerge

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 8000

private abbrev requestAddress : Word := 0x1000#64
private abbrev answerAddress : Word := 0x1180#64

shrincs_block mergePrefix := symRun {} keygen_block_12f8 keygen_pc_merge_m 15

/-- The concrete keygen merge block issues one eight-word request. At
    return, its four answer limbs occupy the aligned HASH output buffer. -/
theorem merge (s : MachineState) (header : Word) (left right : NodeM)
    (hpc : s.pc = keygen_pc_merge_m)
    (hheader : s.getReg .x10 = header)
    (hleft0 : s.getReg .x11 = (packNodeM left).1)
    (hleft1 : s.getReg .x12 = (packNodeM left).2)
    (hright0 : s.getReg .x13 = (packNodeM right).1)
    (hright1 : s.getReg .x14 = (packNodeM right).2) :
    SimRun keygenImage s
      (qQuery (qBlock1 header 0 (packNodeM left).1 (packNodeM left).2
        (packNodeM right).1 (packNodeM right).2 0 0)) 15 (fun t ans cost =>
        t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getMem answerAddress = ans.extractLsb' 0 64 ∧
        t.getMem (answerAddress + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (answerAddress + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (answerAddress + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved [.x5, .x10, .x11, .x12, .x15] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧
        cost = ⟨15, 144, 1, 1⟩) := by
  let u := mergePrefix.res.toState s
  have hob : mergePrefix.res.obligs s := by
    simp [Result.obligs, mergePrefix.res, Oblig.all]
  have hsteps := symRun_sound mergePrefix codeAt_keygen_block_12f8 s hpc hob
  change Steps keygenImage s 13 13 u at hsteps
  have hf := symRun_ecall mergePrefix codeAt_keygen_block_12f8 s hob rfl
  have ht0 : u.getReg .x5 = 0#64 := rfl
  have hu0 : u.getReg .x10 = requestAddress := rfl
  have hu1 : u.getReg .x11 = 64#64 := rfl
  have hu2 : u.getReg .x12 = answerAddress := rfl
  have hv := hashArgumentsValid_of u requestAddress answerAddress 1 hu0 hu1 hu2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = qBlock1 header 0 (packNodeM left).1 (packNodeM left).2
      (packNodeM right).1 (packNodeM right).2 0 0 := by
    apply hashInput_eq_qBlock1 u requestAddress hu0 hu1 (by decide) (by decide) <;>
      simp (config := { decide := true }) [u, mergePrefix.res, memEval, Addr.eval, E.eval,
        requestAddress, hheader, hleft0, hleft1, hright0, hright1]
  have hop := SimRun.steps_then hsteps (SimRun.of_hash hf ht0 hv hq)
  have hret (t : MachineState) (ans : BitVec 256) (cost : ExecCost)
      (hp : ∃ c', (t = writeHash u ans ∧
        c' = ⟨1, ORACLE_QUERY_RISCV_CYCLES *
          (qBlock1 header 0 (packNodeM left).1 (packNodeM left).2
            (packNodeM right).1 (packNodeM right).2 0 0).blocks,
          (qBlock1 header 0 (packNodeM left).1 (packNodeM left).2
            (packNodeM right).1 (packNodeM right).2 0 0).blocks, 1⟩) ∧
        c'.steps ≤ 1 ∧ cost = (ExecCost.mk 13 13 0 0).add c') (_ : cost.steps ≤ 14) :
      Steps keygenImage t 1 1 (t.setPC (t.getReg .x1 &&& ~~~1#64)) := by
    obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hp
    exact Steps.of_ret codeAt_keygen_block_1330 0 rfl _ rfl
  have hrun := SimRun.then_steps hop hret
  refine hrun.conseq le_rfl ?_
  rintro t ans cost ⟨v, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  obtain ⟨hm0, hm1, hm2, hm3⟩ := writeHash_getMem_words u ans
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rfl
  · exact hm0
  · exact hm1
  · exact hm2
  · exact hm3
  · intro r hr
    rw [MachineState.getReg_setPC, writeHash_getReg]
    exact Base.SymState.regsPreserved (st := mergePrefix.res.st) rfl s _ r hr
  · have hFrame : MemEqOutside [(0x1000, 0x1040)] s u := by
      apply SymState.memEqOutside
      simp only [mergePrefix.res, List.mem_cons, List.not_mem_nil, or_false]
      intro kv hk w hw
      have h := hw (0x1000, 0x1040) (by simp)
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Addr.eval, E.eval] <;> intro he <;> simpa [he] using h
    exact hFrame.append (writeHash_memEqOutside u ans answerAddress hu2 (by decide))

end ShrincsGolfCandidate.F139_2846.Machine.KeygenMerge
