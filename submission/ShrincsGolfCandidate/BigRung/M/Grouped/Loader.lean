import ShrincsGolfCandidate.BigRung.M.Grouped.LoaderData
import ShrincsGolfCandidate.BigRung.M.Grouped.LoaderPad
import ShrincsGolfCandidate.BigRung.M.Grouped.WireBridge

namespace ShrincsGolfCandidate.BigRung.M.Grouped

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv

/-- The actual verifier writes its data table (startup code, 631 instructions) and then initializes its
    logical long input in 93 deterministic instructions. The retained frame includes the full public inputs,
    data table and cleared work memory. -/
theorem load_grouped (msg : Message) (pk : PublicKey) (s : GroupedWire.Short) :
    ∃ t, Steps Image.verifyImage (shortInit msg pk s) 724 910 t ∧ t.pc = 0x1014 ∧
      t.getReg .x9 = 5328 ∧ Ver.Start.Keep ⟨msg,pk,GroupedWire.expand0 s⟩ t := by
  have low : ∀ x ∈ inputBuffers Image.groupedSubmission.sizes Image.groupedSubmission.layout .verify (msg,pk,s),
      x.1 + 8 * ((x.2.length + 7)/8) ≤ 5360 := by
    intro x hx
    change x ∈ [(0,bytes msg),(64,bytes pk),(2048,bytes s)] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp [bytes] <;> decide
  have reset := Lib.ZeroReset.of_initial Image.groupedSubmission .verify (msg,pk,s) (by rfl) low
  obtain ⟨q,sq,pq,spq,mq⟩ := table_run (shortInit msg pk s) (short_pc ..) reset
  obtain ⟨p,st,pc,x9,sp,mem⟩ := expand_run q pq
  have buf := expand_buffer mem
  rw [table_read msg pk s q mq] at buf
  have keep := keep_of_expanded msg pk s q p (sp.trans spq) mq mem buf
  obtain ⟨t,done,pt,x9t,spt,mt⟩ := pad_after _ _ pc x9 mem
  exact ⟨t,(sq.trans st).trans done,pt,x9t,keep.same ⟨spt,mt⟩⟩

end ShrincsGolfCandidate.BigRung.M.Grouped
