import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireCounterCode
namespace ShrincsGolfCandidate.Sparse2928.VerifyWireCounterBits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon VerifyWireFields VerifyWireCounterCode
set_option maxHeartbeats 500000
set_option maxRecDepth 14000
set_option exponentiation.threshold 30000

theorem bit (s : MachineState) (w : Wire.Signature) (mem : PublicWords s w) (k : Nat) (inside : k<23424) :
    (bitE k).eval s=(w.extractLsb' k 1).setWidth 64 := by
  let off : Fin 8:=⟨k%8,by omega⟩
  let n : Fin 366:=⟨k/64,by omega⟩
  have addrEq : BitVec.ofNat 64 (80+k/64*8)=BitVec.ofNat 64 (80+8*n.val) := by dsimp [n];congr 1;omega
  change single (extractByte (s.getMem (BitVec.ofNat 64 (80+k/64*8))) (k/8%8)) off=_
  rw [addrEq,mem n,single_bit]
  change (((w.extractLsb' (64*(k/64)) 64).extractLsb' ((k/8%8)*8) 8).extractLsb' (k%8) 1).setWidth 64=(w.extractLsb' k 1).setWidth 64
  simp (disch:=omega) only [Wire.composeSlice]
  congr 2 <;> omega

private theorem shift (x : BitVec 1) (k : Fin 25) :
    BinOp.eval (.w .sll) (x.setWidth 64) (BitVec.ofNat 64 k.val)=(x.setWidth 64 <<< k.val) := by
  have all : ∀ x : Fin 2,∀ k : Fin 25, BinOp.eval (.w .sll) ((⟨x⟩ : BitVec 1).setWidth 64) (BitVec.ofNat 64 k.val) =
      (((⟨x⟩ : BitVec 1).setWidth 64) <<< k.val) := by decide +kernel
  exact all x.toFin k

theorem insert (w : Wire.Signature) (pos n : Nat) (hn : n<25) :
    (((w.extractLsb' (pos+n) 1).setWidth 64 <<< n) ||| (w.extractLsb' pos n).setWidth 64) =
      (w.extractLsb' pos (n+1)).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq;intro j hj
  rcases (show j<n ∨ j=n ∨ n<j from by omega) with lt|eq|gt
  · simp [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_extractLsb',hj,lt,show j<n+1 by omega,show ¬n≤j by omega]
  · subst j;simp [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_extractLsb',hj]
  · simp [BitVec.getLsbD_shiftLeft,BitVec.getLsbD_extractLsb',hj,show ¬j<n by omega,
      show ¬j<n+1 by omega,show ¬j-n<1 by omega]

theorem read (s : MachineState) (w : Wire.Signature) (mem : PublicWords s w) (pos n : Nat)
    (small : n≤25) (inside : pos+n≤23424) : (accum pos n).eval s=(w.extractLsb' pos n).setWidth 64 := by
  induction n with
  | zero => rw [BitVec.of_length_zero (x := w.extractLsb' pos 0)]; rfl
  | succ n ih =>
    change BinOp.eval (.w .sll) ((bitE (pos+n)).eval s) (BitVec.ofNat 64 n) ||| (accum pos n).eval s=_
    rw [bit s w mem _ (by omega),ih (by omega) (by omega),shift _ ⟨n,by omega⟩]
    exact insert w pos n (by omega)

end ShrincsGolfCandidate.Sparse2928.VerifyWireCounterBits
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWireCounterBits.read
