import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRowBlocksA
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestRowBlocksB
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestOuter
open VerifyWotsStart (pinWord pinWord_entry)
set_option maxHeartbeats 800000
set_option maxRecDepth 18000
def prog : Fin 11→Result := ![load0.res,load1.res,load2.res,load3.res,load4.res,load5.res,load6.res,load7.res,load8.res,load9.res,load10.res]
theorem actual (s : MachineState) (l : Fin 11) (h : Start s l) :
    let t:=(prog l).toState s
    Steps Images.verifyImage s (prog l).steps (prog l).cycles t ∧ t.pc=0x1868 ∧
      (prog l).steps≤59 ∧ (prog l).cycles≤62 := by
  let e:=entered s l h
  fin_cases l
  · exact ⟨path_steps load0 trivial e,rfl,by decide,by decide⟩
  · exact ⟨path_steps load1 trivial e,rfl,by decide,by decide⟩
  · exact ⟨path_steps load2 trivial e,rfl,by decide,by decide⟩
  · exact ⟨path_steps load3 trivial e,rfl,by decide,by decide⟩
  · exact ⟨path_steps load4 trivial e,rfl,by decide,by decide⟩
  · exact ⟨path_steps load5 trivial e,rfl,by decide,by decide⟩
  · exact ⟨path_steps load6 trivial e,rfl,by decide,by decide⟩
  · exact ⟨path_steps load7 trivial e,rfl,by decide,by decide⟩
  · exact ⟨path_steps load8 trivial e,rfl,by decide,by decide⟩
  · exact ⟨path_steps load9 trivial e,rfl,by decide,by decide⟩
  · exact ⟨path_steps load10 trivial e,rfl,by decide,by decide⟩
structure Loaded (s t : MachineState) (l : Fin 11) : Prop where
  edge : t.getReg .x28=(s.getWord32 (edgeAddr l.val)).signExtend 64
  owner : t.getReg .x1=((s.getWord32 (ownerAddr l.val)).signExtend 64 <<< 48) + s.getMem reader
  rem : t.getReg .x24=BitVec.ofNat 64 (depth l.val)
  low : t.getReg .x10=s.getMem (recordAddr l.val (depth l.val))
  high : t.getReg .x11=s.getMem (recordAddr l.val (depth l.val)+8)
  bit : t.getReg .x12=s.getMem (recordAddr l.val (depth l.val)+16)
  val : t.getReg .x14=(s.getWord32 (wordAddr l.val (depth l.val))).signExtend 64
  cap : t.getReg .x5=if l.val=10 then 11 else 6
  layer : t.getReg .x27=BitVec.ofNat 64 l.val
  base18 : t.getReg .x18=BitVec.ofNat 64 (4096*l.val)
  prior : t.getReg .x30=BitVec.ofNat 64 l.val - 10
  initFrame : t.getMem 0xffe850=t.getReg .x1
  zero4 : t.getMem 0xffe868=0
  zero5 : t.getMem 0xffe870=0
  zero6 : t.getMem 0xffe878=0
  zero7 : t.getMem 0xffe880=0

end ShrincsGolfCandidate.Sparse2928.VerifyForestRows
