import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerPorts
namespace ShrincsGolfCandidate.Sparse2928.SignOwnerConfig
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignLeafClimb VerifyForestRows
set_option maxRecDepth 16000
set_option maxHeartbeats 900000
local instance (a:Word):Decidable (safe a):=by unfold safe;infer_instance
local instance (a:Word):Decidable (lasting a):=by unfold lasting safe;infer_instance
open private pEdge pDigit from ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerConfig
theorem inner {s u v w:MachineState} {sk:SecretKey} {co:DigestGate.Coordinates} {r:Fin 11} {who:Fin 256} {src:PublicSign.Table}
    (base:Base s sk co r src) (rel:Frame s u) (old:u.getReg .x18=W who.val)
    (out:SignOwnerBegin.Out u v r who (W co.1.val) (BitVec.ofNat 32 (VerifyDecodeRouteLow.owner co r)))
    (f:Nat→Node129×Option Node129) (sweep:SignOwnerSweep.After v w (slot r) (depth r.val) (2^depth r.val) f):
    SignGuardInner.Input w r (VerifyForestRowRun.index co r) (SignGuardGeometry.digit co r) (SignGuardGeometry.address co who)
      (W who.val) (SignGuardGeometry.chosen co r) (fun i=>(f i).1):=by
  have fr (k:Reg) (a:registers k=true) (b:SignOwnerBegin.held k=true) (c:SignLeafFinish.held k=true):w.getReg k=s.getReg k:=
    (sweep.frame.regs k c).trans ((out.regs k b).trans (rel.regs k a))
  have mem (a:Word) (ok:lasting a):w.getMem a=s.getMem a:=
    (sweep.frame.mem a (sweep_safe a ok.1) (notSlot a _ ok.1)).trans ((out.mem a (begin_safe ok.1)).trans (rel.mem a ok))
  have word (a:Word) (ok:lasting (alignToDword a)):w.getWord32 a=s.getWord32 a:=
    congrArg (fun z=>extractWord32 z (byteOffset a/4)) (mem _ ok)
  obtain ⟨_,cfg⟩:=base.config
  have pc:=sweep.pc.trans (if_neg (Nat.lt_irrefl _))
  have tup:=origins base rel old out
  have addr: w.getReg .x9=SignGuardGeometry.address co who:=
    (sweep.frame.regs _ (by decide)).trans (out.owner.trans (SignOwnerBegin.addressNat _ _))
  have ed:w.getWord32 (SignGuardData.edgePtr r)=(W (VerifyForestRowRun.index co r).val).truncate 32:=by
    rw [word _ (pEdge r)];have v:=base.fields.edges r
    change (s.getWord32 (SignGuardData.edgePtr r)).toNat=(VerifyForestRowRun.index co r).val at v
    rw [←v];simp [W,BitVec.truncate,SignGuardGeometry.digit]
  have cm:SignGuardData.Common (SignGuardInner.start w) r (VerifyForestRowRun.index co r) (SignGuardGeometry.digit co r)
      (SignGuardGeometry.address co who) (W who.val) (SignGuardGeometry.chosen co r):=by
    refine ⟨(fr _ rfl rfl rfl).trans base.stack,rfl,(fr _ rfl rfl rfl).trans base.fixed.hash,
      (fr _ rfl rfl rfl).trans base.fixed.chain,(fr _ rfl rfl rfl).trans base.fixed.bitbase,(fr _ rfl rfl rfl).trans base.fixed.output,
      addr,(sweep.frame.regs _ rfl).trans tup.1,(sweep.frame.regs _ rfl).trans tup.2,(mem _ (by decide)).trans cfg.row,
      (mem _ (by decide)).trans (cfg.edgePtr.trans (addrFit r).1.symm),ed,(mem _ (by decide)).trans cfg.upper,
      (mem _ (by decide)).trans cfg.firstDigit,(mem _ (by decide)).trans cfg.baseSlot,?_,?_⟩
    · exact (mem _ (by decide)).trans (cfg.guardTag.trans ((by decide +kernel:∀ r:Fin 11,W (768+4096*r.val)=VerifyForestChain.base r.val 0 0 0) r))
    · intro l
      change w.getWord32 (SignGuardRoute.digitPtr r l)=_
      change w.getWord32 (SignDecodePut.slot r.val l.castSucc.val)=_
      rw [word _ (pDigit r l.castSucc), digit32 s co r l.castSucc ((by decide +kernel:∀ r:Fin 11,∀ l:Fin 4,l.castSucc.val≤depth r.val) r l) base.fields]
      change BitVec.ofNat 32 _=(W _).truncate 32
      simp [W,BitVec.truncate,SignGuardGeometry.digit]
  exact ⟨pc,cm,(mem _ (by decide)).trans (cfg.par.trans ((by decide +kernel:∀ r:Fin 11,W (1280+4096*r.val+2^28*(depth r.val-1))=VerifyForestPairs.raw 5 r.val 0 (SignGuardRoute.upper r)) r)),
    (mem _ (by decide)).trans base.fixed.savedSig,sweep.table⟩
end ShrincsGolfCandidate.Sparse2928.SignOwnerConfig
#print axioms ShrincsGolfCandidate.Sparse2928.SignOwnerConfig.inner
