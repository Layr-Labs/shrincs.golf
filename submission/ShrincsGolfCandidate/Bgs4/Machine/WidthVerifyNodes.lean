import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyInterface
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyNodes
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base Wire Scheme WidthPublic
open private expanded_bit from ShrincsGolfCandidate.Bgs4.WidthPrefix
set_option exponentiation.threshold 30000
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

theorem storedBit (s : MachineState) (i : Nat) (hi : i<184) :
    (s.getByte (BitVec.ofNat 64 (3040+i/8))).getLsbD (i%8)=WidthEmit.atBit s.getMem 3040 i := by
  have a : alignToDword (BitVec.ofNat 64 (3040+i/8))=BitVec.ofNat 64 (3040+8*(i/64)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat];omega
  have o : byteOffset (BitVec.ofNat 64 (3040+i/8))=i/8%8 := by
    rw [byteOffset_eq,BitVec.toNat_ofNat];omega
  rw [MachineState.getByte,a,o,extractByte_getLsbD]
  simp only [decide_eq_true (Nat.mod_lt i (by decide : 0<8)),Bool.true_and,WidthEmit.atBit]
  congr 1;omega

theorem parsed_low (sig : WidthWire.Short) (fs : List Bool) (j : Fin TOTAL_NODES) (k : Nat) (hk : k<2) :
    ((parsed fs sig).nodes j).extractLsb' (64*k) 64 = (WidthWire.short sig).1.extractLsb' (128+128*j.val+64*k) 64 := by
  have hj : j.val<184 := j.isLt
  apply BitVec.eq_of_getLsbD_eq;intro i hi
  change ((mkNode ((WidthWire.expand fs sig).extractLsb' (128+128*j.val) 128)
    ((WidthWire.expand fs sig).getLsbD (23680+j.val))).extractLsb' (64*k) 64).getLsbD i=_
  simp (disch:=omega) only [mkNode,BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,expanded_bit,
    decide_eq_true,decide_true,Bool.true_and,if_pos]
  congr 1;omega

theorem parsed_high (sig : WidthWire.Short) (fs : List Bool) (j : Fin TOTAL_NODES) :
    nodeHi ((parsed fs sig).nodes j)=(WidthBits.scatter fs (WidthWire.short sig).2.1.toNat).testBit j.val := by
  have hj : j.val<184 := j.isLt
  change nodeHi (mkNode _ _) = _
  rw [nodeHi_mkNode]
  change (WidthWire.expand fs sig).getLsbD (23680+j.val)=_
  simp (disch:=omega) only [expanded_bit,if_neg,if_pos,Nat.add_sub_cancel_left,
    BitVec.getLsbD_ofNat,decide_eq_true,decide_true,Bool.true_and]

theorem all_nodes {sig pk fs s} (h : WidthVerifyInterface.HtInputs sig pk fs s) (j : Fin TOTAL_NODES) :
    SigNodeAt s j.val ((parsed fs sig).nodes j) := by
  refine ⟨?_,?_,?_⟩
  · exact (h.lows j 0 (by decide)).trans (parsed_low sig fs j 0 (by decide)).symm
  · exact (h.lows j 1 (by decide)).trans (parsed_low sig fs j 1 (by decide)).symm
  · exact (storedBit s j.val j.isLt).trans ((h.highs j.val j.isLt).trans (parsed_high sig fs j).symm)
#print axioms all_nodes
end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyNodes
