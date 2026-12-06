import ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer
import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyMerge

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

set_option maxRecDepth 8000

private abbrev requestAddress : Word := 0x1000#64
private abbrev answerAddress : Word := 0x1180#64

shrincs_block branch := symRun {} verify_block_26b4 0x26b4#64 2
shrincs_block swap := symRun {} verify_block_26b8 0x26b8#64 4
shrincs_block keep := symRun {} verify_block_26c4 0x26c4#64 5
shrincs_block hash := symRun {} verify_block_26d4 0x26d4#64 15

private def OrderedArgs (s : MachineState) (l r : NodeM) : Prop :=
  s.getReg .x14 = (packNodeM l).1 ∧ s.getReg .x15 = (packNodeM l).2 ∧
  s.getReg .x16 = (packNodeM r).1 ∧ s.getReg .x17 = (packNodeM r).2

private theorem order (s : MachineState) (cur sib : NodeM) (flip : Bool)
    (hpc : s.pc = verify_pc_merge_m)
    (hcur0 : s.getReg .x12 = (packNodeM cur).1) (hcur1 : s.getReg .x13 = (packNodeM cur).2)
    (hsib0 : s.getReg .x14 = (packNodeM sib).1) (hsib1 : s.getReg .x15 = (packNodeM sib).2)
    (hSide : s.getReg .x16 = if flip then 1#64 else 0#64) :
    ∃ t, Steps verifyImage s (if flip then 4 else 5) (if flip then 4 else 5) t ∧
      t.pc = 0x26d4#64 ∧ OrderedArgs t (if flip then sib else cur) (if flip then cur else sib) ∧
      RegsPreserved [.x14, .x15, .x16, .x17] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  let u := branch.res.toState s
  have h0 : branch.res.obligs s := by simp [Result.obligs, branch.res, Oblig.all]
  have hStep := symRun_sound branch codeAt_verify_block_26b4 s hpc h0
  have huReg : RegsPreserved [.x14, .x15, .x16, .x17] s u :=
    Base.SymState.regsPreserved (st := branch.res.st) rfl s _
  have huPc : u.pc = if flip then 0x26b8#64 else 0x26c4#64 := by
    cases flip <;> simp [u, branch.res, E.eval, CmpOp.eval, hSide] <;> rfl
  cases flip
  · have h1 : keep.res.obligs u := by simp [Result.obligs, keep.res, Oblig.all]
    let t := keep.res.toState u
    exact ⟨t, hStep.trans (symRun_sound keep codeAt_verify_block_26c4 u huPc h1),
      rfl, ⟨hcur0, hcur1, hsib0, hsib1⟩,
      huReg.trans (Base.SymState.regsPreserved (st := keep.res.st) rfl u _)
        (fun _ x => x) (fun _ x => x), fun _ => rfl⟩
  · have h1 : swap.res.obligs u := by simp [Result.obligs, swap.res, Oblig.all]
    let t := swap.res.toState u
    exact ⟨t, hStep.trans (symRun_sound swap codeAt_verify_block_26b8 u huPc h1),
      rfl, ⟨hsib0, hsib1, hcur0, hcur1⟩,
      huReg.trans (Base.SymState.regsPreserved (st := swap.res.st) rfl u _)
        (fun _ x => x) (fun _ x => x), fun _ => rfl⟩

abbrev clobbers : List Reg := [.x5, .x10, .x11, .x12, .x14, .x15, .x16, .x17]

def mergeRequest (header tree : Word) (l r : NodeM) : Query :=
  qBlock1 header tree (packNodeM l).1 (packNodeM l).2 (packNodeM r).1 (packNodeM r).2 0 0

private theorem query (s : MachineState) (header tree : Word) (left right : NodeM)
    (hpc : s.pc = 0x26d4#64)
    (hHeader : s.getReg .x10 = header) (hTree : s.getReg .x11 = tree)
    (hArgs : OrderedArgs s left right) :
    SimRun verifyImage s (qQuery (mergeRequest header tree left right)) 15 (fun t ans c =>
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ AnswerAt t ans ∧ RegsPreserved clobbers s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧ c = ⟨15, 144, 1, 1⟩) := by
  let u := hash.res.toState s
  have ho : hash.res.obligs s := by simp [Result.obligs, hash.res, Oblig.all]
  have hSteps := symRun_sound hash codeAt_verify_block_26d4 s hpc ho
  change Steps verifyImage s 13 13 u at hSteps
  have hf := symRun_ecall hash codeAt_verify_block_26d4 s ho rfl
  have ht0 : u.getReg .x5 = 0#64 := rfl
  have hu0 : u.getReg .x10 = requestAddress := rfl
  have hu1 : u.getReg .x11 = 64#64 := rfl
  have hu2 : u.getReg .x12 = answerAddress := rfl
  have hv := hashArgumentsValid_of u requestAddress answerAddress 1 hu0 hu1 hu2
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hq : hashInput u = mergeRequest header tree left right := by
    unfold mergeRequest
    obtain ⟨h0, h1, h2, h3⟩ := hArgs
    apply hashInput_eq_qBlock1 u requestAddress hu0 hu1 (by decide) (by decide) <;>
      simp (config := {decide := true}) [u, hash.res, memEval, Addr.eval, E.eval,
        requestAddress, hHeader, hTree, h0, h1, h2, h3]
  have hFrame : MemEqOutside [(0x1000, 0x1040)] s u := by
    apply SymState.memEqOutside
    simp only [hash.res, List.mem_cons, List.not_mem_nil, or_false]
    intro kv hk w hw
    have h := hw (0x1000, 0x1040) (by simp)
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Addr.eval] <;> intro he <;> simpa [he] using h
  have hPrefix := SimRun.steps_then hSteps (SimRun.of_hash hf ht0 hv hq)
  have hRun := hPrefix.then_steps (k := 1) (cyc := 1)
    (f := fun t => t.setPC (t.getReg .x1 &&& ~~~1#64)) (by
      rintro t a c ⟨_, ⟨rfl, _⟩, _, _⟩ _
      exact Steps.of_ret codeAt_verify_block_270c 0 rfl _ rfl)
  refine hRun.conseq le_rfl ?_
  rintro t ans cost ⟨_, _, ⟨_, ⟨rfl, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  refine ⟨rfl, ?_, ?_, hFrame.append (writeHash_memEqOutside u ans answerAddress hu2 (by decide)), rfl⟩
  · exact writeHash_getMem_words u ans
  · intro r hr
    rw [MachineState.getReg_setPC, writeHash_getReg]
    exact Base.SymState.regsPreserved (st := hash.res.st) rfl s _ r hr

/-- Order a verification merge by its side bit and return the raw hash answer. -/
theorem merge (s : MachineState) (header tree : Word) (cur sib : NodeM) (flip : Bool)
    (hpc : s.pc = verify_pc_merge_m)
    (hHeader : s.getReg .x10 = header) (hTree : s.getReg .x11 = tree)
    (hcur0 : s.getReg .x12 = (packNodeM cur).1) (hcur1 : s.getReg .x13 = (packNodeM cur).2)
    (hsib0 : s.getReg .x14 = (packNodeM sib).1) (hsib1 : s.getReg .x15 = (packNodeM sib).2)
    (hSide : s.getReg .x16 = if flip then 1#64 else 0#64) :
    SimRun verifyImage s (qQuery (mergeRequest header tree
        (if flip then sib else cur) (if flip then cur else sib))) 20 (fun t ans c =>
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧ AnswerAt t ans ∧ RegsPreserved clobbers s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧
      c = ⟨(if flip then 4 else 5) + 15, (if flip then 4 else 5) + 144, 1, 1⟩) := by
  obtain ⟨u, hSteps, huPc, huArgs, huReg, huMem⟩ :=
    order s cur sib flip hpc hcur0 hcur1 hsib0 hsib1 hSide
  refine (SimRun.steps_then hSteps (query u header tree _ _ huPc
    ((huReg .x10 (by decide)).trans hHeader) ((huReg .x11 (by decide)).trans hTree) huArgs)).conseq
    (by cases flip <;> decide) ?_
  rintro t ans c ⟨_, ⟨htPc, htAns, htReg, htMem, rfl⟩, _, rfl⟩ _
  refine ⟨by rw [htPc, huReg .x1 (by decide)], htAns,
    huReg.trans htReg (fun _ x => reg_mem_of_subset (by decide) x) (fun _ x => x),
    fun a ha => (htMem a ha).trans (huMem a), rfl⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyMerge
