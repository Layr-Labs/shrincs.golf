import ShrincsGolfCandidate.BigRung.M.Grouped.LoaderData
import ShrincsGolfCandidate.BigRung.M.Grouped.LoaderPad
import ShrincsGolfCandidate.BigRung.M.Grouped.WireBridge

namespace ShrincsGolfCandidate.BigRung.M.Grouped

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv

/-- The actual verifier initializes its logical long input in 94 deterministic instructions.
    The retained frame includes the full public inputs, data table and cleared work memory. -/
theorem load_grouped (msg : Message) (pk : PublicKey) (s : GroupedWire.Short) :
    ∃ t, Steps Image.verifyImage (shortInit msg pk s) 1439 1478 t ∧ t.pc = 0x1014 ∧
      t.getReg .x9 = 5328 ∧ Ver.Start.Keep ⟨msg,pk,GroupedWire.expand0 s⟩ t := by
  obtain ⟨u,su,pu,spu,tabu,memu⟩ := init_run (shortInit msg pk s) (short_pc ..) (short_zero msg pk s)
  obtain ⟨p,st,pc,x9,sp,mem⟩ := expand_run u pu
  have buf := expand_buffer mem
  rw [read_congr (by decide) memu, short_read] at buf
  have psp : p.getReg .x2 = Ver.Start.W Rv.DATA.base := by
    rw [sp, spu, short_sp]; rfl
  have keep := keep_of_expanded msg pk s u p psp memu tabu mem buf
  obtain ⟨t,done,pt,x9t,spt,mt⟩ := pad_after _ _ pc x9 mem
  exact ⟨t,(su.trans st).trans done,pt,x9t,keep.same ⟨spt,mt⟩⟩

end ShrincsGolfCandidate.BigRung.M.Grouped
