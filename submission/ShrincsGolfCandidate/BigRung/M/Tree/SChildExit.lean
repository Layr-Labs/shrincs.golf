import ShrincsGolfCandidate.BigRung.M.Lib.HN

namespace ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open ShrincsGolfCandidate.BigRung.M.Lib
open ShrincsGolfCandidate.BigRung.Rv (Reaches RegsPreserved Frame read128 t128 NB)

structure ExitBlocks (image : Image) where
  entry : Word
  hn : HN.Blocks image
  fpk : ∀ s : MachineState, s.pc = entry + 340 → ∃ t, Steps image s 3 3 t ∧ t.pc = hn.entry ∧
    t.getReg .x10 = 576 ∧ t.getReg .x11 = 128 ∧ t.getReg .x31 = entry + 352 ∧
    (∀ r, r ≠ .x10 → r ≠ .x11 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
    ∀ a, t.getMem a = s.getMem a
  ret : ∀ s : MachineState, s.pc = entry + 352 → fetch image s = some (.base (.JALR .x0 .x4 0))
  even : (entry + 352).toNat % 2 = 0

def fpkInput (s : MachineState) : Query := queryOfWords 1 (s.readWords 576 16)

theorem finish {image : Image} (B : ExitBlocks image) (H : Hash) (s : MachineState)
    (pc : s.pc = B.entry + 340) (link : (s.getReg .x4).toNat % 2 = 0) :
    ∃ t, Reaches H image s t 8 267 [fpkInput s] ∧ t.pc = s.getReg .x4 ∧
      t.getReg .x31 = B.entry + 352 ∧ read128 t 200 = t128 (H (fpkInput s)) ∧
      Frame s t (NB.sub 8 32) ∧ RegsPreserved s t [.x5, .x10, .x11, .x12, .x31] := by
  obtain ⟨mid, step, ep, addr, len, retpc, regs, mem⟩ := B.fpk s pc
  have pre : HN.Pre mid := ⟨by rw [len]; decide, by rw [len]; decide, by rw [addr]; decide,
    by rw [addr, len]; decide, by rw [retpc]; exact B.even⟩
  obtain ⟨out, reached, outpc, post⟩ := HN.contract B.hn H mid ep pre
  have blocks : HN.blocks mid = 1 := by rw [HN.blocks, len]; rfl
  have query : HN.query mid = fpkInput s := by
    rw [HN.query, fpkInput, blocks, addr]
    exact congrArg (queryOfWords 1) (ShrincsGolfCandidate.BigRung.Rv.readWords_congr _ _ (fun j _ => mem _))
  have jr := ShrincsGolfCandidate.BigRung.Rv.Steps.ret (B.ret out (outpc.trans retpc))
  have run := ((Reaches.of_steps step).trans reached).trans (Reaches.of_steps jr)
  refine ⟨_, run.of_eq rfl (by simp only [blocks]) (by simp [query]), ?_, ?_, ?_, ?_, ?_⟩
  · show out.getReg .x4 &&& ~~~1#64 = _
    rw [post.regs .x4 (by decide), regs .x4 (by decide) (by decide) (by decide)]
    exact ShrincsGolfCandidate.BigRung.Rv.and_not_one_of_even link
  · exact (post.regs .x31 (by decide)).trans retpc
  · exact (post.node).trans (by rw [query])
  · intro a ha
    exact (post.frame a ha).trans (mem a)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (post.regs r (by simp [hr.1, hr.2.2.2.1])).trans (regs r hr.2.1 hr.2.2.1 hr.2.2.2.2)

end ShrincsGolfCandidate.BigRung.M.Tree.SCHILD

#print axioms ShrincsGolfCandidate.BigRung.M.Tree.SCHILD.finish
