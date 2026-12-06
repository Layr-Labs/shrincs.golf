import ShrincsGolfCandidate.F139_2846.Machine.Base
import ShrincsGolfCandidate.F139_2846.Machine.VerifyMergeChain

namespace ShrincsGolfCandidate.F139_2846.Machine.SignMerge

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 8000

private abbrev requestAddress : Word := 0x1000#64
private abbrev answerAddress : Word := 0x1180#64

shrincs_block mergePrefix := symRun {} sign_block_2ac8 sign_pc_merge_m 15

/-- The concrete signing merge block issues one eight-word request. At
    return, its four answer limbs occupy the aligned HASH output buffer. -/
theorem merge (s : MachineState) (header tree : Word) (left right : NodeM)
    (hpc : s.pc = sign_pc_merge_m)
    (hheader : s.getReg .x10 = header)
    (htree : s.getReg .x11 = tree)
    (hleft0 : s.getReg .x12 = (packNodeM left).1)
    (hleft1 : s.getReg .x13 = (packNodeM left).2)
    (hright0 : s.getReg .x14 = (packNodeM right).1)
    (hright1 : s.getReg .x15 = (packNodeM right).2) :
    SimRun signImage s
      (qQuery (qBlock1 header tree (packNodeM left).1 (packNodeM left).2
        (packNodeM right).1 (packNodeM right).2 0 0)) 15 (fun t ans cost =>
        t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x2 = s.getReg .x2 ∧
        t.getMem answerAddress = ans.extractLsb' 0 64 ∧
        t.getMem (answerAddress + 8#64) = ans.extractLsb' 64 64 ∧
        t.getMem (answerAddress + 16#64) = ans.extractLsb' 128 64 ∧
        t.getMem (answerAddress + 24#64) = ans.extractLsb' 192 64 ∧
        RegsPreserved [.x5, .x10, .x11, .x12, .x16] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧
        cost = ⟨15, 144, 1, 1⟩) := by
  let u := mergePrefix.res.toState s
  have hob : mergePrefix.res.obligs s := by
    simp [Result.obligs, mergePrefix.res, Oblig.all]
  have hsteps := symRun_sound mergePrefix codeAt_sign_block_2ac8 s hpc hob
  change Steps signImage s 13 13 u at hsteps
  have hf := symRun_ecall mergePrefix codeAt_sign_block_2ac8 s hob rfl
  have ht0 : u.getReg .x5 = 0#64 := rfl
  have hu0 : u.getReg .x10 = requestAddress := rfl
  have hu1 : u.getReg .x11 = 64#64 := rfl
  have hu2 : u.getReg .x12 = answerAddress := rfl
  have hv := hashArgumentsValid_of u requestAddress answerAddress 1 hu0 hu1 hu2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = qBlock1 header tree (packNodeM left).1 (packNodeM left).2
      (packNodeM right).1 (packNodeM right).2 0 0 := by
    apply hashInput_eq_qBlock1 u requestAddress hu0 hu1 (by decide) (by decide) <;>
      simp (config := { decide := true }) [u, mergePrefix.res, memEval, Addr.eval, E.eval,
        requestAddress, hheader, htree, hleft0, hleft1, hright0, hright1]
  have hop := SimRun.steps_then hsteps (SimRun.of_hash hf ht0 hv hq)
  have hret (t : MachineState) (ans : BitVec 256) (cost : ExecCost)
      (hp : ∃ c', (t = writeHash u ans ∧
        c' = ⟨1, ORACLE_QUERY_RISCV_CYCLES *
          (qBlock1 header tree (packNodeM left).1 (packNodeM left).2
            (packNodeM right).1 (packNodeM right).2 0 0).blocks,
          (qBlock1 header tree (packNodeM left).1 (packNodeM left).2
            (packNodeM right).1 (packNodeM right).2 0 0).blocks, 1⟩) ∧
        c'.steps ≤ 1 ∧ cost = (ExecCost.mk 13 13 0 0).add c') (_ : cost.steps ≤ 14) :
      Steps signImage t 1 1 (t.setPC (t.getReg .x1 &&& ~~~1#64)) := by
    obtain ⟨c', ⟨rfl, _⟩, _, _⟩ := hp
    exact Steps.of_ret codeAt_sign_block_2b00 0 rfl _ rfl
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
        simp only [Addr.eval] <;> intro he <;> (rw [he] at h; exact h.elim (by decide) (by decide))
    exact hFrame.append (writeHash_memEqOutside u ans answerAddress hu2 (by decide))


/-- The signer merges two ordered chain nodes from their three-word slots. -/
theorem merge_chain (s : MachineState) (p q header tree : Word) (left right : NodeC)
    (hpc : s.pc = sign_pc_merge_c)
    (hp : KeygenChainStep.SlotValid p) (hq : KeygenChainStep.SlotValid q)
    (hpa : s.getReg .x12 = p) (hqa : s.getReg .x13 = q)
    (hls : KeygenChainStep.SlotAt s p left) (hrs : KeygenChainStep.SlotAt s q right)
    (hh : s.getReg .x10 = header) (hlim : header.toNat < 2 ^ 60) (ht : s.getReg .x11 = tree) :
    SimRun signImage s (qQuery (VerifyMergeChain.request header tree left right)) 25
      (fun t ans c => t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ KeygenMerkleAnswer.AnswerAt t ans ∧
        RegsPreserved VerifyMergeChain.clobbers s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧ c = ⟨25, 154, 1, 1⟩) :=
  VerifyMergeChain.merge VerifyMergeChain.signCode codeAt_sign_block_31fc rfl
    s p q header tree left right hpc hp hq hpa hqa hls hrs hh hlim ht

end ShrincsGolfCandidate.F139_2846.Machine.SignMerge
