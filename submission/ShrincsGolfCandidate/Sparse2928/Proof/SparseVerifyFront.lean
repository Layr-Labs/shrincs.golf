import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWireEntry
namespace ShrincsGolfCandidate.Sparse2928.VerifyFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open VerifyWireFields VerifyWireEntry VerifyWireStep VerifyWirePayload
set_option maxHeartbeats 700000
set_option maxRecDepth 14000
set_option exponentiation.threshold 30000

structure Parsed (s : MachineState) (m : Message) (pk : PublicKey) (p : Wire.Decoded) : Prop where
  entry : VerifyHmsgSetup.Init s m p
  data : VerifyDecodeData.Present s
  pkPtr : s.getReg .x11=32
  pubKey (j : Fin 2) : s.getMem (BitVec.ofNat 64 (32+8*j.val))=pk.extractLsb' (64*j.val) 64
  values (j : Fin 180) : At s p j
  counters (j : Fin 5) : VerifyWireCounterRun.tail s j=VerifyWireCounters.counter p j
  ra : s.getReg .x1=0x26a8
  outerRet : s.getMem 0xfffdf8=0x1014

private theorem inRange : ∀ i : Fin 180, VerifyWireCounterRun.touched (slot i) ∧
    VerifyWireCounterRun.touched (slot i+8) ∧ VerifyWireCounterRun.touched (slot i+16) := by
  unfold VerifyWireCounterRun.touched;decide +kernel

theorem read (m : Message) (pk : PublicKey) (w : Wire.Signature) (p : Wire.Decoded) (decoded : Wire.decodeNodes w=some p) :
    ∃ k c t,Steps Images.verifyImage (loaded m pk w) k c t ∧ k≤33581 ∧ c≤33581 ∧ Parsed t m pk p := by
  have found:=Wire.decoded_view decoded
  subst p
  obtain ⟨g,gr,gIn,gRet,gMem⟩:=guard m pk w _ decoded
  obtain ⟨k0,c0,s0,r0,hk0,hc0,loop0,nonceLo,nonceHi,mem0⟩:=VerifyWirePrep.run g gIn
  have raw (a : Word) (h : a.toNat<0xffecb0) : s0.getMem a=(loaded m pk w).getMem a :=
    (mem0 a (Or.inl h)).trans (gMem a (Or.inl h))
  have pub : PublicWords s0 w := by
    intro i
    apply (raw _ (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega)).trans (public_start m pk w i)
  obtain ⟨kn,cn,sn,rn,hkn,hcn,loopN,pubN,nodes,memN⟩:=VerifyWireNodes.run w s0 loop0 pub
  obtain ⟨kc,cc,t,rc,hkc,hcc,ret⟩:=VerifyWireCounters.run sn w loopN pubN
  have saved (a : Word) (h : VerifyWirePrep.keep a) : t.getMem a=g.getMem a := by
    apply (ret.frame a (by unfold VerifyWireCounterRun.touched;unfold VerifyWirePrep.keep at h;omega)).trans
    exact (memN a (by unfold Outside startAt;unfold VerifyWirePrep.keep at h;omega)).trans (mem0 a h)
  have orig (a : Word) (h : publicLocation a) : t.getMem a=(loaded m pk w).getMem a :=
    (saved a (by unfold VerifyWirePrep.keep;unfold publicLocation at h;omega)).trans (gMem a h)
  have dt : VerifyDecodeData.Present t:=fun a ge=>(orig a (Or.inr ge)).trans (data m pk w a ge)
  have n0 : t.getMem 0xffecb8=s0.getMem 0xffecb8 :=
    (ret.frame _ (Or.inl (by decide))).trans (memN _ (Or.inl (by decide)))
  have n1 : t.getMem 0xffecc0=s0.getMem 0xffecc0 :=
    (ret.frame _ (Or.inl (by decide))).trans (memN _ (Or.inl (by decide)))
  have nLo := n0.trans (nonceLo.trans ((gMem 80 (Or.inl (by decide))).trans (public_start m pk w 0)))
  have nHi := n1.trans (nonceHi.trans ((gMem 88 (Or.inl (by decide))).trans (public_start m pk w 1)))
  refine ⟨_,_,t,((gr.trans r0).trans rn).trans rc,by omega,by omega,⟨?_,dt,ret.pk,?_,?_,ret.counters,ret.ra,?_⟩⟩
  · refine ⟨ret.pc,ret.sp,ret.msg,ret.sig,ret.counters 0,?_,?_,?_,VerifyDecodeData.constants t dt⟩
    · exact nLo.trans (Wire.composeSlice w 0 128 0 64 (by decide)).symm
    · exact nHi.trans (Wire.composeSlice w 0 128 64 64 (by decide)).symm
    · intro i;apply (orig _ (Or.inl (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).trans (message m pk w i)
  · intro i;apply (orig _ (Or.inl (by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega))).trans (key m pk w i)
  · intro i;obtain ⟨lo,hi,top⟩:=nodes i;obtain ⟨a,b,c⟩:=inRange i
    exact ⟨(ret.frame _ a).trans lo,(ret.frame _ b).trans hi,(ret.frame _ c).trans top⟩
  · exact (saved 0xfffdf8 (Or.inr (by decide))).trans gRet

end ShrincsGolfCandidate.Sparse2928.VerifyFront
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyFront.read
