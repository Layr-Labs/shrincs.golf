import ShrincsGolfCandidate.BigRung.M.Grouped.LoaderData
import ShrincsGolfCandidate.BigRung.M.Grouped.LoaderPad
import ShrincsGolfCandidate.BigRung.M.Grouped.WireBridge

namespace ShrincsGolfCandidate.BigRung.M.Grouped

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv

/-- The actual verifier writes the table prefix and initializes its logical long input in 225 deterministic
    instructions.
    The retained frame includes the full public inputs, data table and cleared work memory. -/
theorem load_grouped (msg : Message) (pk : PublicKey) (s : GroupedWire.Short) :
    ∃ t, Steps Image.verifyImage (shortInit msg pk s) 225 225 t ∧ t.pc = 0x1014 ∧
      t.getReg .x9 = 5328 ∧ Ver.Start.Keep ⟨msg,pk,GroupedWire.expand0 s⟩ t := by
  obtain ⟨p,st,pc,x9,sp,mem⟩ := expand_run (shortInit msg pk s) (short_pc ..)
  have buf := expand_buffer mem
  rw [short_read] at buf
  have keep := keep_of_expanded msg pk s p sp mem buf
  obtain ⟨t,done,pt,x9t,spt,mt⟩ := pad_after _ _ pc x9 mem
  exact ⟨t,st.trans done,pt,x9t,keep.same ⟨spt,mt⟩⟩

end ShrincsGolfCandidate.BigRung.M.Grouped
