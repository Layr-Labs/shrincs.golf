import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerConfig
namespace ShrincsGolfCandidate.Sparse2928.SignOwnerConfig
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignLeafClimb VerifyForestRows
set_option maxRecDepth 16000
set_option maxHeartbeats 950000
local instance (a:Word):Decidable (safe a):=by unfold safe;infer_instance
local instance (a:Word):Decidable (lasting a):=by unfold lasting safe;infer_instance
open private pEdge pOwner pDigit from ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerConfig
theorem start (s u:MachineState) (sk:SecretKey) (co:DigestGate.Coordinates) (r:Fin 11) (who:Fin 256) (src:PublicSign.Table)
    (base:Base s sk co r src) (rel:Frame s u) (pc:u.pc=0x19b4) (ix:u.getReg .x18=W who.val) (rd:u.getReg .x23=0xffdf98):
    ∃ v,Steps Images.signImage u 1568 1568 v ∧ SignOwnerBegin.Out u v r who (W co.1.val) (BitVec.ofNat 32 (VerifyDecodeRouteLow.owner co r)):=by
  obtain ⟨_,cfg⟩:=base.config
  have ow:s.getWord32 (SignOwnerBegin.ownerPtr r)=BitVec.ofNat 32 (VerifyDecodeRouteLow.owner co r):=by
    have p:=base.fields.owners r
    change (s.getWord32 (SignOwnerBegin.ownerPtr r)).toNat=VerifyDecodeRouteLow.owner co r at p
    rw [←p];simp
  exact SignOwnerBegin.run u r who _ _ pc ((rel.regs _ (by decide)).trans base.stack) rd ix
    ((rel.mem _ (by decide)).trans base.fields.pos) ((rel.mem _ (by decide)).trans cfg.ownerPtr)
    ((rel.word _ (pOwner r)).trans ow)
theorem chose (co:DigestGate.Coordinates) (r:Fin 11):(BitVec.ofNat 32 (VerifyDecodeRouteLow.owner co r)).zeroExtend 64=SignGuardGeometry.chosen co r:=by
  have small:VerifyDecodeRouteLow.owner co r<256 :=Owner.addr_lt _
  rw [BitVec.zeroExtend,BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)];rfl

theorem origins {s u v:MachineState} {sk:SecretKey} {co:DigestGate.Coordinates} {r:Fin 11} {who:Fin 256} {src:PublicSign.Table}
    (base:Base s sk co r src) (rel:Frame s u) (who0:u.getReg .x18=W who.val)
    (out:SignOwnerBegin.Out u v r who (W co.1.val) (BitVec.ofNat 32 (VerifyDecodeRouteLow.owner co r))):
    v.getReg .x18=W who.val ∧ v.getReg .x19=SignGuardGeometry.chosen co r:=
  ⟨(out.regs _ (by decide)).trans who0,out.chosen_.trans (chose co r)⟩

theorem entry {s u v:MachineState} {sk:SecretKey} {co:DigestGate.Coordinates} {r:Fin 11} {who:Fin 256} {src:PublicSign.Table}
    (base:Base s sk co r src) (rel:Frame s u)
    (out:SignOwnerBegin.Out u v r who (W co.1.val) (BitVec.ofNat 32 (VerifyDecodeRouteLow.owner co r))):
    SignOwnerSweep.Pre v sk (slot r) r (VerifyForestRowRun.index co r) (last r) (capLast r) (terminalDigit co r)
      who.val (two r) (SignGuardGeometry.address co who) (SignLeafGeometry.previous src who):=by
  obtain ⟨_,cfg⟩:=base.config
  obtain ⟨ed,dg,inc,cp⟩:=addrFit r
  constructor
  intro w j bound pc ix f
  have fr (k:Reg) (a:registers k=true) (b:SignOwnerBegin.held k=true) (c:SignLeafFinish.held k=true):w.getReg k=s.getReg k:=
    (f.regs k c).trans ((out.regs k b).trans (rel.regs k a))
  have mem (a:Word) (ok:lasting a):w.getMem a=s.getMem a:=
    (f.mem a (sweep_safe a ok.1) (notSlot a _ ok.1)).trans ((out.mem a (begin_safe ok.1)).trans (rel.mem a ok))
  have word (a:Word) (ok:lasting (alignToDword a)):w.getWord32 a=s.getWord32 a:=
    congrArg (fun z=>extractWord32 z (byteOffset a/4)) (mem _ ok)
  have edge:w.getMem 0xffaad8=SignGuardData.edgePtr r:=(mem _ (by decide)).trans (cfg.edgePtr.trans ed.symm)
  have dig:w.getMem 0xffaa28=coords r:=(mem _ (by decide)).trans (cfg.digitPtr.trans dg.symm)
  have zEdge:SignLeafFirst.zone (alignToDword (SignGuardData.edgePtr r)):=(sweep_safe _ (pEdge r).1).1.1
  have zDig:SignLeafFirst.zone (alignToDword (coords r)):=(sweep_safe _ (pDigit r (last r)).1).1.1
  have addr:=SignOwnerBegin.addressNat co.1.val who
  have r9:= (f.regs .x9 (by decide)).trans out.owner
  have capMem:w.getMem 0xffaad0=W (capLast r).val:=(mem _ (by decide)).trans (cfg.tipCap.trans (congrArg W cp.symm))
  have tag:w.getMem 0xffaa68=VerifyForestChain.base r.val 0 (last r).val 0:=(mem _ (by decide)).trans (cfg.leafTag.trans ((by decide +kernel:∀ r:Fin 11,W (768+4096*r.val+2^28*depth r.val)=VerifyForestChain.base r.val 0 (last r).val 0) r))
  have idxWord (n:Fin 8):SignOwnerSweep.safe (W (0xffaac8-8*n.val)) ∧ SignGuardData.before (W (0xffaac8-8*n.val)):=by
    clear * - n;unfold SignOwnerSweep.safe SignOwnerLeaf.protect SignLeafFirst.zone SignLeafFinish.zone SignGuardData.before;revert n;decide +kernel
  have edgeRead:w.getWord32 (SignGuardData.edgePtr r)=BitVec.ofNat 32 (VerifyForestRowRun.index co r).val:=by
    rw [word _ (pEdge r)];have p:=base.fields.edges r
    change (s.getWord32 (SignGuardData.edgePtr r)).toNat=(VerifyForestRowRun.index co r).val at p
    rw [←p];simp
  refine ⟨⟨⟨pc,(fr _ rfl rfl rfl).trans base.stack,(fr _ rfl rfl rfl).trans base.fixed.hash,ix,
    (mem _ (by decide)).trans cfg.seedTag,(mem _ (by decide)).trans cfg.tagByte,?_,(mem _ (by decide)).trans base.fixed.key,
    (mem _ (by decide)).trans base.key0,(mem _ (by decide)).trans base.key1⟩,
    (fr _ rfl rfl rfl).trans base.fixed.chain,(fr _ rfl rfl rfl).trans base.fixed.bitbase,r9.trans addr,
    (fr _ rfl rfl rfl).trans cfg.capture,edge.symm▸SignGuardData.edgeValid r,edge.symm▸zEdge,edge.symm▸edgeRead,
    dig.symm▸((by decide +kernel : ∀ r:Fin 11,accessValid (coords r) 4=true) r),dig.symm▸zDig,?_,capMem,tag⟩,
    (fr _ rfl rfl rfl).trans (cfg.inputCount.trans (congrArg W inc.symm)),(fr _ rfl rfl rfl).trans base.fixed.scratch,
    (fr _ rfl rfl rfl).trans base.fixed.output,(mem _ (by decide)).trans (cfg.clear.trans (by rw [inc])),
    (mem _ (by decide)).trans (cfg.vertex.trans ((by decide +kernel:∀ r:Fin 11,W (1024+4096*r.val)=VerifyForestPairs.raw 4 r.val 0 0) r)),
    ?_,(mem _ (by decide)).trans cfg.levels,?_⟩
  · intro n
    have m:=f.mem _ (idxWord n).1 (SignGuardData.beforeNonlane _ (idxWord n).2 _)
    exact (congrArg (fun z:Word=>z.truncate 8) m).trans ((out.key n).trans (congrArg (fun z:Word=>(z >>> (n.val*8)).truncate 8) addr))
  · rw [dig]
    exact (word (coords r) (pDigit r (last r))).trans (digit32 s co r (last r) (by rfl) base.fields)
  · apply (f.mem _ (by unfold SignOwnerSweep.safe SignOwnerLeaf.protect SignLeafFirst.zone SignLeafFinish.zone;decide)
      (SignGuardData.beforeNonlane _ (by unfold SignGuardData.before;decide) _)).trans out.bias
  · intro q
    let pos:Fin 256:=⟨SignLeafData.idx who.val j.val,Nat.mod_lt _ (by decide)⟩
    exact (mem _ (prev_safe pos q)).trans (base.previous pos q)
end ShrincsGolfCandidate.Sparse2928.SignOwnerConfig
#print axioms ShrincsGolfCandidate.Sparse2928.SignOwnerConfig.entry
