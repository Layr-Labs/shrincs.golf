import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignRowTransitions
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerConfig
namespace ShrincsGolfCandidate.Sparse2928.SignRowsFrame
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign
set_option maxRecDepth 12000
set_option maxHeartbeats 750000
def keep(a:Word):Prop:=a.toNat<0xffa9c0 ∨ (0xffdee0≤a.toNat ∧ (a.toNat<0xffe178 ∨ 0xfff258≤a.toNat))
local instance(a:Word):Decidable (keep a):=by unfold keep;infer_instance
def preserve(s t:MachineState):=∀a:Word,keep a→t.getMem a=s.getMem a
theorem frame {s t:MachineState}(r:SignOwnerConfig.Frame s t):preserve s t:=by
  intro a ha;apply r.mem;unfold keep SignOwnerConfig.lasting SignOwnerConfig.safe at *;repeat' constructor <;> omega
theorem started {s t:MachineState}(r:∀a:Word,SignRowStart.protect a→t.getMem a=s.getMem a):preserve s t:=by
  intro a ha;apply r;unfold keep SignRowStart.protect at *;omega
theorem continued {s t:MachineState}(r:∀a:Word,SignRowTransitions.important a→t.getMem a=s.getMem a):preserve s t:=by
  intro a ha;apply r;unfold keep SignRowTransitions.important SignForestCopyTable.outside SignRowConfig.outside SignForestCopyTable.dst at *;constructor <;> omega
theorem word {s t:MachineState}(p:preserve s t)(a:Word)(ha:keep (alignToDword a)):t.getWord32 a=s.getWord32 a:=
  congrArg (fun z=>extractWord32 z (byteOffset a/4)) (p _ ha)
theorem fixed {s t sk r f}(p:preserve s t)(v:SignController.Static s sk r f):SignController.Static t sk r f:=by
  refine ⟨(p _ (by decide)).trans v.keyPtr,(p _ (by decide)).trans v.ctrPtr,(p _ (by decide)).trans v.nodePtr,
    (p _ (by decide)).trans v.secretLo,(p _ (by decide)).trans v.secretHi,?_,(word p _ (by decide)).trans v.digest,
    (p _ (by decide)).trans v.ra,(p _ (by decide)).trans v.out,(p _ (by decide)).trans v.finalRa,?_⟩
  · intro j;exact (p _ (by clear * - j;revert j;decide +kernel)).trans (v.nonce j)
  · intro a h;apply (p a ?_).trans (v.data a h);unfold keep;omega

theorem fields {s t co}(p:preserve s t)(v:SignDecodeView.Reader s co):SignDecodeView.Reader t co:=by
  refine ⟨⟨(p _ (by decide)).trans v.pos,(congrArg BitVec.toNat (word p _ (by decide))).trans v.initial,?_,?_⟩,?_,?_⟩
  · intro j;apply (congrArg BitVec.toNat (word p _ ?_)).trans (v.owners j);clear * - j;revert j;decide +kernel
  · intro j;apply (congrArg BitVec.toNat (word p _ ?_)).trans (v.edges j);clear * - j;revert j;decide +kernel
  · intro j k;apply (congrArg BitVec.toNat (word p _ ?_)).trans (v.middle j k);clear * - j k;revert j k;decide +kernel
  · intro k;apply (congrArg BitVec.toNat (word p _ ?_)).trans (v.terminal k);clear * - k;revert k;decide +kernel
theorem zeros {s t:MachineState}(p:preserve s t)(v:∀j:Fin 4,s.getWord32 (SignWotsCall.addr j)=0):
    ∀j:Fin 4,t.getWord32 (SignWotsCall.addr j)=0:=by
  intro j;apply (word p _ ?_).trans (v j);clear * - j;revert j;decide +kernel

structure Common(s:MachineState)(sk:SecretKey)(r:BitVec 128)(f:Nat)(co:DigestGate.Coordinates):Prop where
  fixed:SignController.Static s sk r f
  counters:∀j:Fin 4,s.getWord32 (SignWotsCall.addr j)=0
  fields:SignDecodeView.Reader s co
theorem moved {s t sk r f co}(p:preserve s t)(c:Common s sk r f co):Common t sk r f co:=⟨fixed p c.fixed,zeros p c.counters,fields p c.fields⟩

structure Saved(s:MachineState):Prop where
  digit:s.getMem (SignRowConfig.slot 24)=0xffdffc
  edge:s.getMem (SignRowConfig.slot 32)=0xffdfd0
  owner:s.getMem (SignRowConfig.slot 40)=0xffdfa4
theorem saved {s t r}(cfg:SignRowConfig.Output s t r)(seed:SignRowConfig.Seed s r):Saved t:=
  ⟨(cfg.also 1).trans seed.digitBase,(cfg.also 2).trans seed.edgeBase,(cfg.also 3).trans seed.ownerBase⟩

theorem first (s:MachineState)(sk:SecretKey)(r:BitVec 128)(f:Nat)(co:DigestGate.Coordinates)
    (ent:SignForestEnter.Entry s sk r f co)(static:SignController.Static s sk r f)
    (ctr:∀j:Fin 4,s.getWord32 (SignWotsCall.addr j)=0):
    ∃ k c t,Steps Images.signImage s k c t ∧ k≤51900 ∧ c≤51920 ∧
      SignOwnerConfig.Base t sk co 10 (fun _=>zero) ∧ Common t sk r f co ∧ Saved t:=by
  obtain ⟨k,s0,path,lim,seed,fx0,prev,zz⟩:=SignRowStart.prepared_zero s sk r f co ent
  obtain ⟨q,c,t,p,ql,cl,cfg⟩:=SignRowConfig.run s0 10 seed
  have safe(a:Word)(hc:keep a):t.getMem a=s.getMem a:=by
    apply (cfg.stable _ ?_).trans (started prev a hc);unfold keep SignRowConfig.outside at *;omega
  have common:=moved safe (⟨static,ctr,ent.fields⟩:Common s sk r f co)
  refine ⟨_,_,t,path.trans p,by omega,by omega,⟨(cfg.fixed _ rfl).trans seed.stack,SignRowStart.fixed_after cfg fx0,
    common.fields,common.fixed.secretLo,common.fixed.secretHi,?_,⟨s0,cfg⟩⟩,common,saved cfg seed⟩
  · intro i k
    have ne:∀(i:Fin 256)(k:Fin 3),0xffaae8<(SignCrownPair.lane i.val k.val).toNat:=by decide +kernel
    apply (cfg.stable _ (Or.inr (ne i k))).trans
    apply (zz i i.isLt k).trans;fin_cases k <;> rfl
end ShrincsGolfCandidate.Sparse2928.SignRowsFrame
#print axioms ShrincsGolfCandidate.Sparse2928.SignRowsFrame.first
