import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyHash
import ShrincsGolfCandidate.Bgs4.Machine.WidthInitABI
import ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyNodes
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyArgs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base WidthImages WidthVerifyPublic WidthVerifySetup WidthVerifyStart
open Wire Scheme WidthCounter
open private expanded_bit from ShrincsGolfCandidate.Bgs4.WidthPrefix
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 30000

theorem prefix_word (sig : WidthWire.Short) (j : Nat) (h : j+64≤23680) :
    sig.extractLsb' j 64=(WidthWire.short sig).1.extractLsb' j 64 := by
  obtain ⟨⟨p,hi,c⟩,rfl⟩ := WidthWire.short.symm.surjective sig
  simp only [Equiv.apply_symm_apply]
  change (((c ++ hi) ++ p).extractLsb' j 64) = _
  apply BitVec.eq_of_getLsbD_eq;intro k hk
  simp (disch:=omega) only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_append,if_pos]

theorem parsed_r (sig : WidthWire.Short) (j : Nat) (h : j<2) :
    sig.extractLsb' (64*j) 64=((WidthPublic.parsed [] sig).r).extractLsb' (64*j) 64 := by
  rw [prefix_word sig _ (by omega)]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change _=(((WidthWire.expand [] sig).extractLsb' 0 128).extractLsb' (64*j) 64).getLsbD i
  simp (disch:=omega) only [BitVec.getLsbD_extractLsb',expanded_bit,Nat.zero_add,if_pos,
    decide_eq_true,decide_true,Bool.true_and]

theorem sig_word (sig : WidthWire.Short) (s : MachineState) (hs : SigBytes s sig) (j : Nat) (h : 8*j+8≤2989) :
    s.getMem (BitVec.ofNat 64 (80+8*j))=sig.extractLsb' (64*j) 64 := by
  rw [←bv_ofNat_add]
  apply getMem_of_getByte s (BitVec.ofNat 64 80) sig (by decide) (by decide) _ j h
  intro i hi
  rw [bv_ofNat_add]
  exact hs i hi

theorem pre_mem (s : MachineState) (a : Word) : (input s).getMem a=s.getMem a := rfl

private theorem res_mem (s : MachineState) (a : Word) : (resume_code.res.toState s).getMem a=s.getMem a := rfl

theorem good_output (s : MachineState) (a : Word) : (good s).getMem a=(WidthInit.output (input s)).getMem a := by
  unfold good
  rw [res_mem,MachineState.getMem_setPC,WidthInit.retState,MachineState.getMem_setPC]

theorem good_mem (s : MachineState) (a : Word) (h : a∉WidthInit.frameWords) : (good s).getMem a=s.getMem a := by
  rw [good_output,WidthInit.output_frame (input s) a h,pre_mem]

theorem good_bytes (s : MachineState) (a : Nat) (ha : a<3040) :
    (good s).getMem (BitVec.ofNat 64 a)=s.getMem (BitVec.ofNat 64 a) := by
  apply good_mem
  intro h
  have ht := List.mem_map_of_mem (f:=BitVec.toNat) h
  change (BitVec.ofNat 64 a).toNat ∈ ([3040,3048,3056,4944,4952,4960,4968,4976,131072,131080,131088,131096,131104] : List Nat) at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false,BitVec.toNat_ofNat] at ht
  omega

theorem f_wire (sig : WidthWire.Short) :
    (WidthPublic.parsed [] sig).ctrFts.zeroExtend 64=BitVec.ofNat 64 (decoded (WidthWire.short sig).2.2).1 := by
  let v := (WidthWire.short sig).2.2
  have read : (WidthPublic.parsed [] sig).ctrFts=(longTail (decoded v)).extractLsb' 0 26 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((WidthWire.expand [] sig).extractLsb' 23864 26).getLsbD i=_
    simp (disch:=omega) only [BitVec.getLsbD_extractLsb',expanded_bit,if_neg,decide_eq_true,
      Bool.true_and,Nat.zero_add,show 23864+i-23680-184=i by omega]
    rfl
  rw [read]
  change ((longTail (decoded v)).extractLsb' 0 26).zeroExtend 64=BitVec.ofNat 64 (decoded v).1
  clear read
  generalize hv : v=u
  obtain ⟨⟨f,a,b,c,d,r⟩,rfl⟩ := compact.symm.surjective u
  simp only [decoded,Equiv.apply_symm_apply]
  change ((((plain.symm (_,_,_,_,_)).extractLsb' 0 26).zeroExtend 64)) = BitVec.ofNat 64 f.toNat
  rw [show ∀ x : plainT, (plain.symm x).extractLsb' 0 26=x.1 from fun x=>congrArg Prod.fst (plain.apply_symm_apply x)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  have := f.isLt;omega

theorem ready (msg : Message) (pk : PublicKey) (sig : WidthWire.Short) (s : MachineState)
    (setup : Setup (initialState submission .verify (msg,pk,sig)) s) (bytes : SigBytes s sig) :
    WidthVerifyHash.Ready msg (WidthPublic.parsed [] sig) (good s) := by
  refine ⟨?_,?_,?_,?_⟩
  · change (resume_code.res.toState _).pc=0x100c
    exact (show ∀ t : MachineState, (resume_code.res.toState t).pc=0x100c from fun _=>rfl) _
  · rw [f_wire]
    rw [good_output]
    rw [(WidthInit.low_counter (input s)).1]
    rw [pre_mem,pre_mem]
    have hp := public_load sig s bytes 1
    have hq := public_load sig s bytes 2
    change s.getMem 3048=_ at hp
    change s.getMem 3056=_ at hq
    rw [hp,hq]
    exact WidthInit.f_spec _ _ _
  · intro j hj
    rw [good_bytes _ _ (by omega),sig_word sig s bytes j (by omega)]
    exact parsed_r sig j hj
  · intro j hj
    rw [good_bytes _ _ (by omega),setup.inputs _ (by rw [BitVec.toNat_ofNat];omega)]
    exact initialState_verify_msg msg pk sig j hj

end ShrincsGolfCandidate.Bgs4.Machine.WidthVerifyArgs
