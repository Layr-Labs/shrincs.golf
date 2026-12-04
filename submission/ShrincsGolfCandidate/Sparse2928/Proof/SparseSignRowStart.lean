import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignForestArrays
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignRowConfig
namespace ShrincsGolfCandidate.Sparse2928.SignRowStart
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
set_option maxHeartbeats 850000
set_option maxRecDepth 17000
abbrev W:=BitVec.ofNat 64
def protect(a:Word):=a.toNat<0xffa9c0 ∨ 0xffdee0≤a.toNat
def setupState:=pin (pin (pin SymState.init .x2 SignRowConfig.sp) .x20 0xffe168) .x23 0xffdf98
shrincs_block init:=pathRun {} Images.signImage 0x1840 24 0x17a4 setupState
structure Fixed(s:MachineState):Prop where
  chain:s.getReg .x21=0xffdcd8
  hash:s.getReg .x22=0xffdc98
  reader:s.getReg .x23=0xffdf98
  bitbase:s.getReg .x24=0x200000000
  output:s.getReg .x25=0xffab18
  scratch:s.getReg .x27=0xffdcf8
  savedReader:s.getMem (SignRowConfig.slot 64)=0xffdf98
  savedSig:s.getMem (SignRowConfig.slot 88)=0xffe178
  rootDst:s.getMem (SignRowConfig.slot 16)=0xffe0d8
  key:s.getMem (SignRowConfig.slot 144)=16
  returnPc:s.getMem 0xffded8=0x293c

theorem prepared_zero(s:MachineState)(sk:SecretKey)(r:BitVec 128)(f:Nat)(co:DigestGate.Coordinates)
    (h:SignForestEnter.Entry s sk r f co):
    ∃k t,Steps Images.signImage s k k t ∧ k≤51820 ∧ SignRowConfig.Seed t 10 ∧ Fixed t ∧
      (∀a:Word,protect a→t.getMem a=s.getMem a) ∧ SignForestTableZero.zeros t 256:=by
  let u:=SignForestArrays.setup.res.toState s
  obtain ⟨a,ur,b,ra,ptr,root,key,ret,fr⟩:=SignForestArrays.start s sk r f co h
  obtain ⟨v,path,pc,vr,vf,zeros⟩:=SignForestArrays.arrays_zero u ur b ra ptr
  let t:=init.res.toState v
  have last:=path_steps init (s:=v) trivial (pin_entry (pin_entry (pin_entry (init_entry v pc) vr.stack) vr.sig) vr.reader)
  have after(a:Word)(safe:a.toNat<0xffa9d8 ∨ 0xffaa20≤a.toNat):t.getMem a=v.getMem a:=
    result_frame_outside_constants init.res v 0xffa9d8 0xffaa20 a safe (by decide +kernel)
  have up(a:Word)(safe:protect a):SignForestArrays.outside a:=by unfold protect SignForestArrays.outside at *;omega
  have none(a:Word)(safe:protect a):a.toNat<0xffa9d8 ∨ 0xffaa20≤a.toNat:=by unfold protect at safe;omega
  have old(a:Word)(safe:protect a):t.getMem a=s.getMem a:=(after a (none a safe)).trans ((vf.mem a (up a safe)).trans (fr a safe))
  have all:=(a.trans path).trans last
  have price:SignForestArrays.setup.res.cycles+51733+init.res.cycles=SignForestArrays.setup.res.steps+51733+init.res.steps:=by decide +kernel
  refine ⟨_,t,all.of_eq rfl price,by decide +kernel,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨rfl,vr.buf,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩,old,?_⟩
  · exact (after _ (Or.inl (by decide))).trans ((vf.mem _ (Or.inl (by decide))).trans root)
  · exact (after _ (Or.inr (by decide))).trans ((vf.mem _ (Or.inl (by decide))).trans key)
  · exact (after _ (Or.inr (by decide))).trans ((vf.mem _ (Or.inr (by decide))).trans ret)

  · intro j hj k
    have safe:∀(j:Fin 256)(k:Fin 3),0xffaa20≤(SignCrownPair.lane j.val k.val).toNat:=by decide +kernel
    exact (after _ (Or.inr (safe j k))).trans (zeros j hj k)

theorem prepared(s:MachineState)(sk:SecretKey)(r:BitVec 128)(f:Nat)(co:DigestGate.Coordinates)
    (h:SignForestEnter.Entry s sk r f co):
    ∃k t,Steps Images.signImage s k k t ∧ k≤51820 ∧ SignRowConfig.Seed t 10 ∧ Fixed t ∧
      ∀a:Word,protect a→t.getMem a=s.getMem a:=by
  obtain ⟨k,t,p,lim,seed,fixed,fr,_⟩:=prepared_zero s sk r f co h
  exact ⟨k,t,p,lim,seed,fixed,fr⟩

theorem fixed_after {s t:MachineState}{r:Fin 11}(cfg:SignRowConfig.Output s t r)(h:Fixed s):Fixed t:=by
  exact ⟨(cfg.fixed _ rfl).trans h.chain,(cfg.fixed _ rfl).trans h.hash,(cfg.fixed _ rfl).trans h.reader,
    (cfg.fixed _ rfl).trans h.bitbase,(cfg.fixed _ rfl).trans h.output,(cfg.fixed _ rfl).trans h.scratch,
    (cfg.also 4).trans h.savedReader,(cfg.also 5).trans h.savedSig,(cfg.also 0).trans h.rootDst,(cfg.also 6).trans h.key,
    (cfg.stable _ (Or.inr (by decide))).trans h.returnPc⟩

theorem run(s:MachineState)(sk:SecretKey)(r:BitVec 128)(f:Nat)(co:DigestGate.Coordinates)
    (e:SignForestEnter.Entry s sk r f co):
    ∃k c t v,Steps Images.signImage s k c t ∧ k≤51900 ∧ c≤51920 ∧
      SignRowConfig.Output v t 10 ∧ Fixed t ∧ ∀a:Word,protect a→t.getMem a=s.getMem a:=by
  obtain ⟨k,v,b,limit,seed,fx,mem⟩:=prepared s sk r f co e
  obtain ⟨j,c,t,p,js,cs,fields⟩:=SignRowConfig.run v 10 seed
  refine ⟨_,_,t,v,b.trans p,by omega,by omega,fields,fixed_after fields fx,?_⟩
  intro a safe;apply (fields.stable a ?_).trans (mem a safe);unfold protect SignRowConfig.outside at *;omega
theorem run_zero(s:MachineState)(sk:SecretKey)(r:BitVec 128)(f:Nat)(co:DigestGate.Coordinates)
    (e:SignForestEnter.Entry s sk r f co):
    ∃k c t v,Steps Images.signImage s k c t ∧ k≤51900 ∧ c≤51920 ∧
      SignRowConfig.Output v t 10 ∧ Fixed t ∧ (∀a:Word,protect a→t.getMem a=s.getMem a) ∧ SignForestTableZero.zeros t 256:=by
  obtain ⟨k,v,b,limit,seed,fx,mem,zeros⟩:=prepared_zero s sk r f co e
  obtain ⟨j,c,t,p,js,cs,fields⟩:=SignRowConfig.run v 10 seed
  refine ⟨_,_,t,v,b.trans p,by omega,by omega,fields,fixed_after fields fx,?_,?_⟩
  · intro a safe;apply (fields.stable a ?_).trans (mem a safe);unfold protect SignRowConfig.outside at *;omega
  · intro j hj k
    have safe:∀(j:Fin 256)(k:Fin 3),0xffaae8<(SignCrownPair.lane j.val k.val).toNat:=by decide +kernel
    exact (fields.stable _ (Or.inr (safe j k))).trans (zeros j hj k)
end ShrincsGolfCandidate.Sparse2928.SignRowStart
#print axioms ShrincsGolfCandidate.Sparse2928.SignRowStart.run
