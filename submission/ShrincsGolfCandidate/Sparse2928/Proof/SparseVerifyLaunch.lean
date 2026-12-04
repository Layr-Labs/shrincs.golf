import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyTail
namespace ShrincsGolfCandidate.Sparse2928.VerifyLaunch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open VerifyWireEntry VerifyWireStep VerifyWirePayload
set_option maxRecDepth 15000
set_option maxHeartbeats 650000

structure Frame (s : MachineState) (p : Wire.Decoded) (pk : PublicKey) : Prop where
  ret : VerifyTail.Return s
  pubKeyPtr : s.getReg .x8=32
  signature : s.getReg .x9=0xffecb8
  counterPtr : s.getReg .x20=0xfffda8
  pubKey (j : Fin 2) : s.getMem (BitVec.ofNat 64 (32+8*j.val))=pk.extractLsb' (64*j.val) 64
  values (j : Fin 180) : At s p j
  counters (j : Fin 5) : VerifyWireCounterRun.tail s j=VerifyWireCounters.counter p j
  data : VerifyDecodeData.Present s

private theorem frame (s t : MachineState) (m : Message) (pk : PublicKey) (p : Wire.Decoded)
    (a : VerifyFront.Parsed s m pk p) (f : VerifyCaller.Caller s t) : Frame t p pk := by
  refine ⟨⟨f.stack,(f.saves 0).trans a.ra,(f.outer _ (Or.inr (by decide))).trans a.outerRet⟩,
    f.pk.trans a.pkPtr,f.sig,f.ctr,?_,?_,?_,?_⟩
  · intro j;apply (f.outer _ (Or.inl (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).trans (a.pubKey j)
  · intro j
    obtain ⟨lo,hi,top⟩:=a.values j
    have bounds:=addresses j
    have loAddr : 0xffecb0≤(slot j).toNat := by rw [bounds.2.2.1];unfold startAt;omega
    have hiAddr : 0xffecb0≤(slot j+8).toNat := by rw [bounds.2.2.2.1];unfold startAt;omega
    have topAddr : 0xffecb0≤(slot j+16).toNat := by rw [bounds.2.2.2.2];unfold startAt;omega
    exact ⟨(f.outer _ (Or.inr loAddr)).trans lo,(f.outer _ (Or.inr hiAddr)).trans hi,(f.outer _ (Or.inr topAddr)).trans top⟩
  · intro j
    have addr : ∀ k : Fin 5,0xffecb0≤(BitVec.ofNat 64 (0xfffda8+8*(k.val/2))).toNat := by decide
    apply Eq.trans _ (a.counters j)
    exact congrArg (fun w=>extractWord32 w (j.val%2)) (f.outer _ (Or.inr (addr j)))
  · exact fun addr ge=>(f.outer addr (Or.inr (by omega))).trans (a.data addr ge)

theorem accepted_wire (answer : Tape) (i : Nat) (m : Message) (pk : PublicKey) (w : Wire.Signature)
    (p : Wire.Decoded) (ok : Wire.decodeNodes w=some p) :
    let a:=answer i (_root_.Sparse2928.digestQ p.forest.toNat p.nonce m)
    ∃ k c t,Trace Images.verifyImage answer i (loaded m pk w) k c 1 1 t ∧ k≤42113 ∧ c≤42243 ∧
        match DigestGate.read a with
        | none => fetch Images.verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧ t.getReg .x10=1
        | some d => VerifyCaller.Forest t d ∧ Frame t p pk := by
  intro a
  obtain ⟨k,c,s,wire,hk,hc,fields⟩:=VerifyFront.read m pk w p ok
  obtain ⟨k',c',t,hash,hk',hc',common,out⟩:=VerifyCaller.run answer i s m p fields.entry fields.data
  have saved:=frame s t m pk p fields common
  have before:=Trace.ordinary wire hash
  change (match DigestGate.read a with | none => _ | some _=>_) at out
  cases d:DigestGate.read a with
  | none =>
    rw [d] at out
    obtain ⟨kf,cf,z,last,hkf,hcf,halt,svc,fail⟩:=VerifyTail.run t out.1 saved.ret false out.2
    exact ⟨_,_,z,before.trans (Trace.ofSteps last),by omega,by omega,halt,svc,fail⟩
  | some x =>
    rw [d] at out
    exact ⟨_,_,t,before,by omega,by omega,out,saved⟩

theorem invalid_wire (m : Message) (pk : PublicKey) (w : Wire.Signature) (no : Wire.decodeNodes w=none) :
    ∃ k c t,Steps Images.verifyImage (loaded m pk w) k c t ∧ k≤64 ∧ c≤64 ∧
      fetch Images.verifyImage t=some (.base .ECALL) ∧ t.getReg .x5=1 ∧ t.getReg .x10=1 := by
  apply PublicPadding.rejected
  cases h:Wire.decode w with
  | none => rfl
  | some p => simp [Wire.decodeNodes,h] at no

end ShrincsGolfCandidate.Sparse2928.VerifyLaunch
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyLaunch.accepted_wire
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyLaunch.invalid_wire
