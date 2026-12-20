import ShrincsGolfCandidate.Match.Machine.WotsDpRows
import ShrincsGolfCandidate.Match.Machine.VdpStart
namespace ShrincsGolfCandidate.S2769.Machine.FoldGen
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt)
theorem dataAt_drop {xs ys : List Byte} {base : Nat} {s : MachineState} (h : DataAt (xs ++ ys) base s)
    (hx : xs.length % 8=0) : DataAt ys (base+xs.length) s:=by
  intro i hi
  have:=h (xs.length / 8+i) (by rw [List.length_append];omega)
  rw [show base+8*(xs.length / 8+i)=base+xs.length+8*i by omega,
    show 8*(xs.length / 8+i)=xs.length+8*i by omega,← List.drop_drop,List.drop_left] at this
  exact this
end ShrincsGolfCandidate.S2769.Machine.FoldGen
