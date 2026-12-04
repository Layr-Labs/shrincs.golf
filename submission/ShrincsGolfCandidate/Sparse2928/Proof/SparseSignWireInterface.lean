import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignWireComplete
namespace ShrincsGolfCandidate.Sparse2928.SignWireComplete
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open SignWireState
open SignWireBit (W)
set_option maxRecDepth 18000
/-- The C++ Signature struct just returned by the signing calculation. Each packed
high need only agree in its low bit, the single bit consumed by the serializer. -/
structure Struct (s : MachineState) (p : Wire.Decoded) : Prop where
  nonce (i : Fin 2) : s.getMem (W (input+8*i.val))=p.nonce.extractLsb' (64*i.val) 64
  low (i : Fin 180) : s.getMem (SignWirePayload.src i)=(p.nodes i).1
  high (i : Fin 180) : s.getMem (SignWirePayload.src i+8)=(p.nodes i).2.1
  top (i : Fin 180) : (s.getMem (SignWirePayload.src i+16)).getLsbD 0=(p.nodes i).2.2.getLsbD 0
  ctrs (j : Fin 5) : s.getWord32 (W (0xfff258+4*j.val))=VerifyWireCounters.counter p j

theorem Struct.raw {s : MachineState} {p : Wire.Decoded} (data : Struct s p) : Raw s (Wire.encodeNodes p) := by
  let w:=Wire.encodeNodes p
  have h:Wire.rawView w = p:= Wire.decoded_view (Wire.decode_encode_nodes p)
  change Raw s w
  constructor
  · intro j
    rw [data.nonce j,←h,Wire.raw_nonce,Wire.composeSlice _ _ _ _ _ (by omega)]
    rw [Nat.zero_add]
  · intro i;rw [h];exact data.low i
  · intro i;rw [h];exact data.high i
  · intro i;rw [h];exact data.top i
  · intro i;unfold counter;rw [h];exact data.ctrs i

theorem serializer (s : MachineState) (p : Wire.Decoded) (pc:s.pc=0x2df8)
    (sp:s.getReg .x2=SignWireReturn.wrapperSP) (out:s.getReg .x8=80) (ret:s.getMem 0xfffde8=0x1010)
    (data:Struct s p) : ∃ k c t,Steps Images.signImage s k c t ∧ k≤44500 ∧ c≤44500 ∧
      SignWireReturn.GoodEnd t (Wire.encodeNodes p) :=
  nodes s p pc sp out ret data.raw
end ShrincsGolfCandidate.Sparse2928.SignWireComplete
#print axioms ShrincsGolfCandidate.Sparse2928.SignWireComplete.serializer
