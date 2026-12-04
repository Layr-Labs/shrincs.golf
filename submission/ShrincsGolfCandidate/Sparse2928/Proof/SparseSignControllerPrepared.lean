import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignPreparedPacket
namespace ShrincsGolfCandidate.Sparse2928.SignFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignDigestCommon SignDecodeDivWord SignSaltMemcpy
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
local instance (a:Word):Decidable (SignPrep.beyond a):=by unfold SignPrep.beyond SignClear.outside;infer_instance
local instance (a:Word):Decidable (SignPacket.outside a):=by unfold SignPacket.outside;infer_instance
theorem prepared_carry (sk : SecretKey) (m : Message) :
    ∃ k c t,Steps Images.signImage (loaded sk m) k c t ∧ k≤18650 ∧ c≤18650 ∧ SignSalt.Pre t sk m ∧
      t.getReg .x18=0 ∧ t.getMem (SignPrep.address 0)=0x2df8 ∧ t.getMem (SignPrep.address 1)=80 ∧
      (∀ i : Fin 4,t.getMem (W (8*i.val))=sk.extractLsb' (64*i.val) 64) ∧ SignController.PreparedCarry t := by
  obtain ⟨s,p0,h,w,ret,savedOut,finalRa⟩:=start_ra sk m
  obtain ⟨k1,c1,v,p1,kb,cb,pc,held,ptr,fr⟩:=SignPrep.clear_ptr s h
  have vw:SignPacket.Words v sk m:=by
    constructor
    · intro i;exact (fr.mem _ (by fin_cases i <;> decide +kernel)).trans (w.key i)
    · intro i;exact (fr.mem _ (by fin_cases i <;> decide +kernel)).trans (w.msg i)
    · intro a ha;exact (fr.mem _ (by unfold SignPrep.beyond SignClear.outside;omega)).trans (w.data a ha)
  obtain ⟨k2,c2,t,p2,kb2,cb2,pre,seed,carry,frame⟩:=SignPacket.bridge_carry v sk m pc held vw ptr ((fr.mem _ (by decide +kernel)).trans finalRa)
  have save (i:Fin 13):t.getMem (SignPrep.address i)=s.getReg (SignPrep.saved i) :=
    (frame _ (by fin_cases i <;> decide +kernel)).trans (fr.saves i)
  refine ⟨_,_,t,(p0.trans p1).trans p2,?_,?_,pre,seed,(save 0).trans ret,(save 1).trans savedOut,fun i=>(frame _ (by fin_cases i <;> decide +kernel)).trans (vw.key i),carry⟩
  · have hh:launch.res.steps≤30 :=by decide +kernel
    omega
  · have hh:launch.res.cycles≤30 :=by decide +kernel
    omega

end ShrincsGolfCandidate.Sparse2928.SignFront
