import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyForestGeometry
namespace ShrincsGolfCandidate.Sparse2928.VerifyForestPublic
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests VerifyForestBlocks VerifyForestPairs VerifyForestRows VerifyForestClose
open VerifyForestItinerary (publicSafe)
set_option maxRecDepth 16000
set_option maxHeartbeats 650000

structure Ready (s:MachineState) (co:DigestGate.Coordinates) (p:Wire.Decoded) (pk:PublicKey) (v:Node129) : Prop where
  pc : s.pc=0x2128
  frame : VerifyLaunch.Frame s p pk
  fields : VerifyDecodeView.Reader s co
  root : Stored s v
  rootTop : s.getMem 0xffeaf8=0

theorem returned {s t:MachineState} {co:DigestGate.Coordinates} {p:Wire.Decoded} {pk:PublicKey} {v:Node129}
    (o:VerifyCaller.Forest s co) (f:VerifyLaunch.Frame s p pk) (out:VerifyForestPhysical.Return s t v) (nv:v.2.2=0) :
    Ready t co p pk v := by
  have high : ∀a:Word,0xffeb08≤a.toNat →t.getMem a=s.getMem a := by
    intro a hi
    apply out.mem;change (a.toNat<0xffe7a0 ∨ 0xffea70≤a.toNat) ∧ (a.toNat<0xffeae8 ∨ 0xffeb00≤a.toNat);omega
  have d:Source t co p:=SourceMove ⟨o.fields,f.values⟩ high
  have saved:VerifyLaunch.Frame t p pk := by
    refine ⟨⟨out.stack,(high _ (by decide)).trans f.ret.innermost,(high _ (by decide)).trans f.ret.outermost⟩,
      (out.regs .x8 704 rfl).trans f.pubKeyPtr,(out.regs .x9 696 rfl).trans f.signature,(out.regs .x20 672 rfl).trans f.counterPtr,
      ?_,d.signatureNodes,?_,?_⟩
    · intro j;exact (out.mem _ (by revert j;unfold publicSafe;decide +kernel)).trans (f.pubKey j)
    · intro j
      have lim : ∀ j:Fin 5,0xffeb08≤(BitVec.ofNat 64 (0xfffda8+8*(j.val/2))).toNat :=by decide +kernel
      exact (congrArg (fun w=>extractWord32 w (j.val%2)) (high _ (lim j))).trans (f.counters j)
    · intro a ge
      exact (high _ (by omega)).trans (f.data _ ge)
  exact ⟨out.pc,saved,d.readerFields,out.root,by rw [show t.getMem 0xffeaf8=topBit64 v.2.2 from out.root.2.2,nv];rfl⟩

theorem fromForest (h:Hash) (n:Nat) (s:MachineState) (co:DigestGate.Coordinates) (p:Wire.Decoded) (pk:PublicKey)
    (entry:VerifyCaller.Forest s co) (f:VerifyLaunch.Frame s p pk) :
    ∃ t k c,Trace Images.verifyImage (fun _=>h) n s k c 457 457 t ∧ k≤13312 ∧ c≤77974 ∧
      Ready t co p pk (evalWithAnswerFn h (PublicVerify.forest (SampleTape.expand co) p)) := by
  obtain ⟨t,k,c,tr,ks,cs,out⟩:=VerifyForestPhysical.run (fun _=>h) n s co p pk entry f
  refine ⟨t,k,c,tr,ks,cs,?_⟩
  rw [VerifyForestGeometry.root_eq h n co p]
  exact returned entry f out (VerifyForestPhysical.narrow _ _ _ _)

theorem launch (answer:Tape) (n:Nat) (m:Message) (pk:PublicKey) (w:Wire.Signature) (p:Wire.Decoded) (co:DigestGate.Coordinates)
    (wire:Wire.decodeNodes w=some p) (digest:DigestGate.read (answer n (_root_.Sparse2928.digestQ p.forest.toNat p.nonce m))=some co) :
    ∃ t k c, Trace Images.verifyImage answer n (VerifyWireEntry.loaded m pk w) k c 458 458 t ∧ k≤55425 ∧ c≤120217 ∧
      Ready t co p pk (VerifyForestPhysical.nativeRoot answer (n+1) co p) := by
  obtain ⟨k,c,s,decode,kb,cb,valid⟩:=VerifyLaunch.accepted_wire answer n m pk w p wire
  rw [digest] at valid
  obtain ⟨t,k',c',forest,ks,cs,res⟩:=VerifyForestPhysical.run answer (n+1) s co p pk valid.1 valid.2
  exact ⟨t,_,_,decode.trans forest,by omega,by omega,returned valid.1 valid.2 res (VerifyForestPhysical.narrow _ _ _ _)⟩

theorem launchFixed (h:Hash) (m:Message) (pk:PublicKey) (w:Wire.Signature) (p:Wire.Decoded) (co:DigestGate.Coordinates)
    (wire:Wire.decodeNodes w=some p) (digest:DigestGate.read (h (_root_.Sparse2928.digestQ p.forest.toNat p.nonce m))=some co) :
    ∃ t k c, Trace Images.verifyImage (fun _=>h) 0 (VerifyWireEntry.loaded m pk w) k c 458 458 t ∧ k≤55425 ∧ c≤120217 ∧
      Ready t co p pk (evalWithAnswerFn h (PublicVerify.forest (SampleTape.expand co) p)) := by
  rw [VerifyForestGeometry.root_eq h 1 co p]
  exact launch (fun _=>h) 0 m pk w p co wire digest

end ShrincsGolfCandidate.Sparse2928.VerifyForestPublic
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestPublic.launchFixed
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyForestPublic.launch
