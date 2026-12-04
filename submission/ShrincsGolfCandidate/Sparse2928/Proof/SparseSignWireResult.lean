import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireStream
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireMemory
namespace ShrincsGolfCandidate.Sparse2928.SignWireState
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open SignWireBit (W origin)
set_option maxRecDepth 14000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 30000

theorem written_buffer (s : MachineState) (w : Wire.Signature) (pad:w.extractLsb' 23422 2=0)
    (done : Stream s w 362 23422) : readBuffer s origin 2928=w := by
  have all (n : Fin 366) : s.getMem (outWord n.val)=w.extractLsb' (64*n.val) 64 := by
    by_cases lo:n.val<362
    · exact done.lows _ lo
    · apply BitVec.eq_of_getLsbD_eq;intro k hk
      let q:=64*n.val+k
      have left:23168≤q:=by dsimp [q];omega
      have right:q<23424:=by dsimp [q];omega
      have l:=done.bits q left right
      have loc:SignWireBit.addr q=outWord n.val:=congrArg outWord (by dsimp [q];omega)
      have idx:q%64=k:=by dsimp [q];omega
      rw [loc,idx] at l
      change (s.mem (outWord n.val)).getLsbD k=_
      rw [l,BitVec.getLsbD_extractLsb']
      simp only [hk,decide_true,Bool.true_and]
      change (decide (q<23422) && w.getLsbD q)=w.getLsbD q
      by_cases yes:q<23422
      · simp [yes]
      · have endBit:=congrArg (fun x : BitVec 2=>x.getLsbD (q-23422)) pad
        have e:23422+(q-23422)=q:=by omega
        simp (disch:=omega) only [BitVec.getLsbD_extractLsb',show q-23422<2 by omega,decide_true,
          Bool.true_and,e,BitVec.getLsbD_zero] at endBit
        simp [yes,endBit]
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  change i<23424 at hi
  let n:Fin 366:=⟨i/64,by omega⟩
  have h : (readBuffer s origin 2928).extractLsb' (64*n.val) 64=w.extractLsb' (64*n.val) 64 := by
    rw [SignCommon.readBuffer_extract_word s origin 2928 n.val (by omega),SignCommon.readBuffer_word _ _
      (by unfold origin;omega) (by unfold origin;omega)]
    exact all n
  have bit:=congrArg (fun x : Word=>x.getLsbD (i%64)) h
  have pos:64*n.val+i%64=i:=by dsimp [n];omega
  simpa only [BitVec.getLsbD_extractLsb',show i%64<64 by omega,decide_true,Bool.true_and,pos] using bit

end ShrincsGolfCandidate.Sparse2928.SignWireState
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireState.written_buffer
