import ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeMerge
import ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeFinish

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeMerge
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeBase
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeFrame
open ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeReturn
open ShrincsGolfCandidate.F139_2846.Machine.KeygenMerkleAnswer

private theorem saved_after_merge (s t caller : MachineState) (p : Word)
    (hv : StackValid p) (hSaved : SavedAt s p caller)
    (hMem : MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t) :
    SavedAt t p caller := by
  intro j
  rw [hMem _]
  · exact hSaved j
  · intro r hr
    have hLow := hv.1
    have hHigh := hv.2.2
    have hj := j.isLt
    unfold MEMORY_BYTES at hHigh
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> right <;>
      simp only [Prod.snd, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

theorem merge_return (s caller : MachineState) (p : Word) (lf h : Nat) (left right : NodeM)
    (hv : StackValid p) (hl : lf < 256) (hh : h ≤ 8) (hpc : s.pc = 0x10bc#64)
    (hsp : s.getReg .x2 = p) (hSaved : SavedAt s p caller)
    (hFirst : s.getReg .x8 = BitVec.ofNat 64 lf) (hHeight : s.getReg .x9 = BitVec.ofNat 64 h)
    (hl0 : s.getReg .x20 = (packNodeM left).1) (hl1 : s.getReg .x21 = (packNodeM left).2)
    (hr0 : s.getReg .x10 = (packNodeM right).1) (hr1 : s.getReg .x11 = (packNodeM right).2) :
    SimRun keygenImage s (qQuery (reqXmssNode 3 h (lf / 2 ^ h) 0 left right)) 59 (fun t ans c =>
      t.pc = (caller.getReg .x1 &&& ~~~1#64) ∧ t.getReg .x2 = p + 64#64 ∧
      AnswerAt t ans ∧ t.getReg .x10 = (merkleWords ans).1 ∧ t.getReg .x11 = (merkleWords ans).2 ∧
      (∀ j : Fin 7, t.getReg (savedReg j) = caller.getReg (savedReg j)) ∧
      RegsPreserved (callClobbers ++ restored) s t ∧
      MemEqOutside [(0x1000, 0x1040), (0x1180, 0x11a0)] s t ∧ c = ⟨59, 197, 1, 1⟩) := by
  have hMerge := run s lf h left right hl hh hpc hFirst hHeight hl0 hl1 hr0 hr1
  refine hMerge.then_steps_var (M := 33) ?_
  rintro t ans c ⟨htPc, htAns, htReg, htMem, rfl⟩ _
  obtain ⟨u, hWords, huPc, hu0, hu1, huReg, huMem⟩ := tree_words t ans htPc htAns
  have huSp : u.getReg .x2 = p :=
    (huReg .x2 (by decide)).trans ((htReg .x2 (by decide)).trans hsp)
  have huSaved : SavedAt u p caller := fun j =>
    (huMem _).trans (saved_after_merge s t caller p hv hSaved htMem j)
  obtain ⟨v, hRet, hvPc, hvSp, hvSaved, hvReg, hvMem⟩ := finish u caller p hv huPc huSp huSaved
  have hvAns : AnswerAt v ans := by
    exact ⟨(hvMem _).trans ((huMem _).trans htAns.1),
      (hvMem _).trans ((huMem _).trans htAns.2.1),
      (hvMem _).trans ((huMem _).trans htAns.2.2.1),
      (hvMem _).trans ((huMem _).trans htAns.2.2.2)⟩
  refine ⟨33, 42, v, le_rfl, hWords.trans hRet, hvPc, hvSp, hvAns,
    (hvReg .x10 (by decide)).trans hu0, (hvReg .x11 (by decide)).trans hu1, hvSaved, ?_, ?_, rfl⟩
  · intro r hr
    have h1 : r ∉ KeygenTreeMerge.clobbers := by simp at hr ⊢; tauto
    have h2 : r ∉ radixClobbers := by simp at hr ⊢; tauto
    have h3 : r ∉ .x5 :: restored := by simp at hr ⊢; tauto
    exact (hvReg r h3).trans ((huReg r h2).trans (htReg r h1))
  · exact fun a ha => (hvMem a).trans ((huMem a).trans (htMem a ha))

end ShrincsGolfCandidate.F139_2846.Machine.KeygenTreeFinish
