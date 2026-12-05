import ShrincsGolfCandidate.Bgs4.CarryMachine.VerifyGateProof

namespace ShrincsGolfCandidate.Bgs4.CarryMachine.VerifyProof
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4 Scheme Wire Codebook
open Machine.Rv Machine.Base Machine.BgsTree Machine.TablesAndCtrs Machine.CodebookHelpers Machine.SigCodec
open CarryMachine.Images CarryMachine.VerTree CarryMachine.VerHtLoop CarryMachine.BgsVerify CarryMachine.SigUnpack
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem verify_phase2 (s₀ : MachineState) (pk : PublicKey)
    (hpk₀ : ∀ k < 2, s₀.getMem (BitVec.ofNat 64 (LAYOUT_PK + 8 * k)) = pk.extractLsb' (64 * k) 64)
    (p : ParsedSig) (hp : Encodable p) (hctrs : ∀ l : Fin D_LAYERS, p.ctrsHt l < 2 ^ 24) (ans : BitVec 256)
    (s : MachineState) (hpc : s.pc = TP 27) (hsp : s.getReg .x2 = SP_INIT)
    (hdig : DigValid ans s) (hinv : HtInv p s) (hccap : CCapTableAt s) (hdp : BgsDpTableAt s)
    (hsel : SelTableAt s) (hinp : InputsIntact s₀ s) (hz : s.getByte 2971#64 = 0#8) :
    SimRun verifyImage s (CarryVerifyShape.afterHMsg pk p ans) 140800
      (fun t out c => HaltOut t out ∧ c.cycles ≤ 478100) := by
  have hj := vrCallChk s hpc
  set u := (s.setReg .x1 (TP 28)).setPC (WeakGate.PC 0)
  have hmu : ∀ a, u.getMem a = s.getMem a := fun _ => rfl
  have hzu : u.getByte 2971#64 = 0#8 := hz
  have hn := hinv.1 180 (by decide)
  change NarrAt s 180 (p.merkle ⟨39,by decide⟩) at hn
  obtain ⟨v,hpre,hpv,hrv,hmv⟩ := WeakGate.prefix_spec ans (p.merkle ⟨39,by decide⟩) u rfl hzu hdig.2.1 hn.2.1
  have hmv' : ∀ a, v.getMem a = WeakGate.memWord s ans (p.merkle ⟨39,by decide⟩) a := by
    intro a; simpa only [WeakGate.memWord,hmu] using hmv a
  have hdv : DigValid (HMsgCarry.setByte ans 0) v := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [hmv']; change s.getMem ADDR_DIG = _
      simpa only [GateBits.word0_clear] using hdig.1
    · rw [hmv']; rfl
    · rw [hmv']; change s.getMem (ADDR_DIG+16#64) = _
      simpa only [GateBits.word2_clear] using hdig.2.2.1
    · rw [hmv']; change s.getMem (ADDR_DIG+24#64) = _
      simpa only [GateBits.word3_clear] using hdig.2.2.2
  obtain ⟨k,c,t,hk,hc,hchk,hpt,ha0,hrt,hmt⟩ := bgsCheckHMsg_spec
    CarryMachine.CodeAt.codeAt_bgsCheckHMsg_verify (HMsgCarry.setByte ans 0) v hpv
      hdv.1 hdv.2.1 hdv.2.2.1 hdv.2.2.2
  have hm : ∀ a, t.getMem a = WeakGate.memWord s ans (p.merkle ⟨39,by decide⟩) a :=
    fun a => (hmt a).trans (hmv' a)
  have hframe := RestoreInv.mem_frame hm
  have hpcT : t.pc = TP 28 := by
    rw [hpt,hrv .x1 (by decide)]
    change (TP 28 &&& ~~~1#64)=TP 28; decide
  have hspT : t.getReg .x2 = SP_INIT :=
    (hrt .x2 (by unfold bgsCheckHMsgClob; decide)).trans ((hrv .x2 (by decide)).trans hsp)
  have hdT : DigValid (HMsgCarry.setByte ans 0) t := hdv.of_memEq hmt
  have hp' := CarryVerifyShape.encodable_restore p hp (HMsgCarry.answerByte ans)
  have hctrs' : ∀ l : Fin D_LAYERS, (CarryRestore.parsed p (HMsgCarry.answerByte ans)).ctrsHt l < 2^24 := hctrs
  have hal : ∀ rng ∈ RestoreInv.ranges, rng.1 % 8=0 ∧ rng.2 % 8=0 := by unfold RestoreInv.ranges; decide
  have ht := verify_phase2_checked s₀ pk hpk₀ (CarryRestore.parsed p (HMsgCarry.answerByte ans)) hp' hctrs'
    (HMsgCarry.setByte ans 0) t hpcT ha0 hspT hdT (RestoreInv.ht_restore p ans hinv hm)
    (ccap_of_memEqOutside hccap hframe hal (by unfold RestoreInv.ranges; decide))
    (dp_of_memEqOutside hdp hframe hal (by unfold RestoreInv.ranges; decide))
    (hsel.of_memEqOutside hframe (by unfold RestoreInv.ranges SEL_LO; decide))
    (hinp.of_memEqOutside hframe (by unfold RestoreInv.ranges; decide))
  have hall : Steps verifyImage s (22+k) (22+c) t := Steps.of_eq (hj.trans (hpre.trans hchk)) (by omega) (by omega)
  apply (SimRun.steps_then hall ht).conseq (by omega)
  rintro w out cost ⟨c',⟨ho,hcy⟩,_,rfl⟩ _
  exact ⟨ho,by simp only [ExecCost.add]; omega⟩

end ShrincsGolfCandidate.Bgs4.CarryMachine.VerifyProof
