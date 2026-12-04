import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerTransport
namespace ShrincsGolfCandidate.Sparse2928.SignController
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign
set_option maxRecDepth 15000
set_option maxHeartbeats 850000

private theorem counter_width {v n:Nat}(small:v<2^n):
    BitVec.ofNat 32 v = (BitVec.ofNat n v).setWidth 32:=by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth,Nat.mod_eq_of_lt small]
private theorem addr0(i:Fin 180):SignWirePayload.src i=SignHtWalk.lane i 0:=by revert i;decide +kernel
private theorem addr1(i:Fin 180):SignWirePayload.src i+8=SignHtWalk.lane i 1:=by revert i;decide +kernel
private theorem addr2(i:Fin 180):SignWirePayload.src i+16=SignHtWalk.lane i 2:=by revert i;decide +kernel

theorem struct (s:MachineState)(sk:SecretKey)(r:BitVec 128)(f:Nat)(a:Acc)
   (low:f<2^25)(high:∀j:Fin 4,a.counters j<SignWotsCall.cap j)(pa:Partial s sk r f a 180):
    SignWireComplete.Struct s (decoded r f a):=by
  constructor
  · exact pa.fixed.nonce
  · intro i;rw [addr0];exact pa.nodes i i.isLt 0
  · intro i;rw [addr1];exact pa.nodes i i.isLt 1
  · intro i;rw [addr2,pa.nodes i i.isLt 2]
    change (topBit64 (outputNode a.nodes i).2.2).getLsbD 0=_
    simp [topBit64,decoded]
  · intro j;fin_cases j
    · exact pa.fixed.digest.trans (counter_width low)
    · exact (pa.ctrs 0).trans (counter_width (high 0))
    · exact (pa.ctrs 1).trans (counter_width (high 1))
    · exact (pa.ctrs 2).trans (counter_width (high 2))
    · exact (pa.ctrs 3).trans (counter_width (high 3))

theorem write (s:MachineState)(sk:SecretKey)(r:BitVec 128)(f:Nat)(a:Acc)
    (pc:s.pc=0x2ab4)(sp:s.getReg .x2=0xffdee0)(low:f<2^25)(high:∀j:Fin 4,a.counters j<SignWotsCall.cap j)(pa:Partial s sk r f a 180):
    ∃ t k c,Steps Images.signImage s k c t ∧ k≤44515 ∧ c≤44515 ∧ SignWireReturn.GoodEnd t (Wire.encodeNodes (decoded r f a)):=by
  obtain ⟨u,front,next,sp',out,mem⟩:=returned s pc sp pa.fixed.ra pa.fixed.out
  have atU:=partial_mem mem pa
  obtain ⟨k,c,t,tail,kb,cb,good⟩:=SignWireComplete.serializer u _ next sp' out atU.fixed.finalRa (struct u sk r f a low high atU)
  exact ⟨t,_,_,front.trans tail,by omega,by omega,good⟩
end ShrincsGolfCandidate.Sparse2928.SignController
#print axioms ShrincsGolfCandidate.Sparse2928.SignController.write
