import ShrincsGolfCandidate.BigRung.M.Grouped.LoaderData
import ShrincsGolfCandidate.BigRung.M.Grouped.LoaderPad
import ShrincsGolfCandidate.BigRung.M.Grouped.WireBridge

namespace ShrincsGolfCandidate.BigRung.M.Grouped

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv

/-- The actual verifier initializes its logical long input in 895 deterministic instructions.
    The retained frame includes the full public inputs, data table and cleared work memory. -/
theorem load_grouped (msg : Message) (pk : PublicKey) (s : GroupedWire.Short) :
    ∃ t, Steps Image.verifyImage (shortInit msg pk s) 895 1042 t ∧ t.pc = 0x1014 ∧
      t.getReg .x9 = 5328 ∧ Ver.Start.Keep ⟨msg,pk,GroupedWire.expand0 s⟩ t := by
  obtain ⟨p,st,pc,x9,sp,mem⟩ := expand_run (shortInit msg pk s) (short_pc ..)
  have buf := expand_buffer mem
  rw [short_read] at buf
  have raw := memory_of_expanded msg pk s p mem buf
  obtain ⟨q,table,pcq,rg9,spq,mt⟩ := grouped_table_run p pc
  let v : Ver.Start.Inputs := ⟨msg,pk,GroupedWire.expand0 s⟩
  have same : ∀ a, q.getMem a = Lib.Table.mem v.init a :=
    fun a => (mt a).trans (grouped_table_mem_congr p v.init raw a)
  have keep : Ver.Start.Keep v q := Ver.Start.Keep.init v spq same
  have low : q.getMem 5352 = expandMemory (shortInit msg pk s) 5352 :=
    (mt 5352).trans ((Lib.Table.frame p 5352 (by decide)).trans (mem 5352))
  obtain ⟨t,done,pt,x9t,spt,mt'⟩ := pad_after _ _ pcq (rg9.trans x9) low
  exact ⟨t,(st.trans table).trans done,pt,x9t,keep.same ⟨spt,mt'⟩⟩

end ShrincsGolfCandidate.BigRung.M.Grouped
