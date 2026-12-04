import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireZero
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireState
namespace ShrincsGolfCandidate.Sparse2928.SignWireMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open SignWireCopy (W written)
set_option maxRecDepth 10000
theorem zero_word {s t dst len} (z : SignWireZero.Cleared s t dst len) (a : Nat)
    (align : a%8=0) (in0:dst≤a) (in1:a+8≤dst+len) (bound:a+8≤2^64) : t.getMem (W a)=0 := by
  rw [←SignCommon.readBuffer_word t a align bound]
  apply SignCommon.buffer_ext;intro j hj
  rw [SignCommon.readBuffer_byte _ _ _ _ hj,z.mem,if_pos]
  · simp
  · unfold written;change _≤(W (a+j)).toNat ∧ _
    have fix:(W (a+j)).toNat=a+j:=Nat.mod_eq_of_lt (by omega)
    rw [fix];omega
theorem other_word {s t src len} (z:SignWireZero.Cleared s t src len) (a:Nat) (align:a%8=0)
    (bound:a+8≤2^64) (ne:a+8≤src ∨ src+len≤a) : t.getMem (W a)=s.getMem (W a) := by
  rw [←SignCommon.readBuffer_word t a align bound,←SignCommon.readBuffer_word s a align bound]
  apply SignCommon.buffer_ext;intro j hj
  rw [SignCommon.readBuffer_byte _ _ _ _ hj,SignCommon.readBuffer_byte _ _ _ _ hj,z.mem,if_neg]
  unfold written;change ¬(_≤(W (a+j)).toNat ∧ _)
  have fix:(W (a+j)).toNat=a+j:=Nat.mod_eq_of_lt (by omega)
  rw [fix];omega
theorem copied_word {s t src dst len} (copy:SignWireCopy.Copied s t src dst len) (j:Nat)
    (p : j+8≤len) (sa:(src+j)%8=0) (da:(dst+j)%8=0) (sl:src+len≤2^64) (dl:dst+len≤2^24) :
    t.getMem (W (dst+j))=s.getMem (W (src+j)) := by
  rw [←SignCommon.readBuffer_word t _ da (by omega),←SignCommon.readBuffer_word s _ sa (by omega)]
  have h:=congrArg (fun b : Bytes len=>b.extractLsb' (8*j) (8*8)) (copy.buffer dl)
  simpa only [SignCommon.readBuffer_extract _ _ _ _ _ p] using h
end ShrincsGolfCandidate.Sparse2928.SignWireMemory
