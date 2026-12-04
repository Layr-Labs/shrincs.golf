import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnerInner
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignOwnersContract
namespace ShrincsGolfCandidate.Sparse2928.SignOwnerRun
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicVerify PublicSign VerifyForestRows SignLeafClimb
open SignOwnerConfig (Base Frame safe lasting registers begin_safe sweep_safe guard_safe guard_away notSlot)
set_option maxRecDepth 17000
set_option maxHeartbeats 1300000
local instance (a:Word):Decidable (safe a):=by unfold SignOwnerConfig.safe;infer_instance
local instance (a:Word):Decidable (lasting a):=by unfold SignOwnerConfig.lasting SignOwnerConfig.safe;infer_instance
open private separate together from ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardReduce
private theorem slotOut (i:Fin 180) (q:Fin 3):SignOwnerBegin.protect (lane i q) ∧ SignOwnerSweep.safe (lane i q):=by
  unfold SignOwnerBegin.protect SignOwnerSweep.safe SignOwnerLeaf.protect SignLeafFirst.zone SignLeafFinish.zone;revert i q;decide +kernel
private theorem slotNot (i:Fin 180) (q:Fin 3) (owner:Fin 256):SignOwnerStore.foreign (lane i q) owner.val:=by
  intro z eq
  have v:=congrArg BitVec.toNat eq
  have a:0xffe178≤(lane i q).toNat:=(by decide +kernel : ∀ (i:Fin 180) (q:Fin 3),0xffe178≤(lane i q).toNat) i q
  have b:(SignOwnerStore.lane owner.val z.val).toNat<0xffc498:=(by decide +kernel:∀(j:Fin 256)(k:Fin 3),(SignOwnerStore.lane j.val k.val).toNat<0xffc498) owner z
  omega
structure After (s t:MachineState) (who:Fin 256) (r:Fin 11) (res:SignGuardReduce.RowResult):Prop where
  pc:t.pc=SignOwnerStore.go who.val (SignOwnerConfig.count r).val
  idx:t.getReg .x18=W (who.val+1)
  reader:t.getReg .x23=0xffdf98
  root:SignRowTransitions.openWord t who (res.plane 0)
  slots:SignGuardReduce.Slots s t res.values
  regs (j):registers j=true→t.getReg j=s.getReg j
  mem (a:Word):safe a→SignOwnerStore.foreign a who.val→t.getMem a=s.getMem a

theorem one (h:Hash) (off:Nat) (s u:MachineState) (sk:SecretKey) (co:DigestGate.Coordinates) (r:Fin 11)
    (who:Fin 256) (src:Table) (base:Base s sk co r src) (rel:SignOwnerConfig.Frame s u) (pc:u.pc=0x19b4) (who0:u.getReg .x18=W who.val) (rd:u.getReg .x23=0xffdf98):
    let model:=SignOwnerMeaning.model h off sk co r who src
    ∃ t k c,Trace Images.signImage (fun _=>h) off u k c (SignOwnerMeaning.price r) (SignOwnerMeaning.price r) t ∧ k≤160000 ∧ c≤160000 ∧ After u t who r model:=by
  intro model
  let slot:=SignOwnerConfig.slot r
  let edge:=VerifyForestRowRun.index co r
  let cap:=capLast r
  let digit:=terminalDigit co r
  let f:=SignLeafGeometry.fields h off sk co r who src
  let fresh:=SignGuardNodes.opening (fun i=>(f i).2) (2^depth r.val)
  let res:=SignGuardInner.result (fun _=>h) (off+SignOwnerMeaning.count r) r edge (SignGuardGeometry.digit co r)
    (SignGuardGeometry.address co who) (W who.val) (SignGuardGeometry.chosen co r) (fun i=>(f i).1)
  obtain ⟨v,activate,out⟩:=SignOwnerConfig.start s u sk co r who src base rel pc who0 rd
  have z:=SignOwnerConfig.origins base rel who0 out
  have pre:=SignOwnerConfig.entry base rel out
  have capOK:digit.val≤cap.val:=wordBound co r (last r) (by rfl)
  obtain ⟨w,k,c,tree,kb,cb,sw⟩:=SignOwnerSweep.sweep (fun _=>h) off v sk slot r edge (last r) cap digit who.val
    (SignOwnerConfig.two r) (SignGuardGeometry.address co who) (SignLeafGeometry.previous src who) capOK out.pc out.idx pre
    (2^depth r.val) (by rfl)
  have eqF:SignOwnerSweep.values (fun _=>h) off v sk r edge (last r) cap digit (SignOwnerConfig.two r) (SignGuardGeometry.address co who)
      (SignLeafGeometry.previous src who)=f:=by funext i;unfold SignOwnerSweep.values;rw [z.1,z.2];rfl
  rw [eqF] at sw
  have ins:=SignOwnerConfig.inner base rel who0 out f sw
  obtain ⟨x,k2,c2,hash,bk2,bc2,guard⟩:=SignGuardInner.run (fun _=>h) (off+SignOwnerMeaning.count r) w r edge
    (SignGuardGeometry.digit co r) (SignGuardGeometry.address co who) (W who.val) (SignGuardGeometry.chosen co r)
    (fun i=>(f i).1) (SignGuardGeometry.digit_ok co r) ins
  have prior (a:Word) (ok:safe a):x.getMem a=u.getMem a:=(guard.mem a (guard_safe ok) (guard_away ok)).trans
    ((sw.frame.mem a (sweep_safe a ok) (notSlot a slot ok)).trans (out.mem a (begin_safe ok)))
  obtain ⟨_,cfg⟩:=base.config
  have countLoc:x.getMem 0xffaa20=W (SignOwnerConfig.count r).val:=(prior _ (by decide)).trans ((rel.mem _ (by decide)).trans cfg.ownerCount)
  have readerLoc:x.getMem 0xffaa00=0xffdf98:=(prior _ (by decide)).trans ((rel.mem _ (by decide)).trans base.fixed.savedReader)
  obtain ⟨t,store,ep,idx,ready,rr,regs,mem⟩:=SignOwnerStore.run x who (SignOwnerConfig.count r) (res.plane 0)
    guard.pc guard.cfg.stack guard.cfg.owner countLoc readerLoc guard.root
  have path:=(Trace.ordinary activate tree).trans (hash.trans (Trace.ofSteps store))
  have lim:cap.val≤11:=by have:=cap.isLt;omega
  have size:2^depth r.val≤16:=(by decide +kernel:∀ r:Fin 11,2^depth r.val≤16) r
  have pack:SignGuardReduce.Slots u w (SignGuardReduce.saved slot fresh):=by
    intro i j
    by_cases ie:i=slot
    · subst i
      rw [SignGuardReduce.saved,if_pos rfl]
      have v0:=sw.selected j
      change w.getMem (lane slot j)=(match fresh with | none=>v.getMem (lane slot j) | some y=>which y j) at v0
      cases hv:fresh with
      | none=>rw [hv] at v0;exact v0.trans (out.mem _ (slotOut slot j).1)
      | some y=>rw [hv] at v0;exact v0
    · rw [SignGuardReduce.saved,if_neg ie]
      exact (sw.frame.mem _ (slotOut i j).2 (separate i slot ie j)).trans (out.mem _ (slotOut i j).1)
  have joined:=together pack (show SignGuardReduce.Slots w x res.values from guard.openings)
  refine ⟨t,_,_,path,?_,?_,ep,idx,ready,rr,fun i j=>(mem _ (slotNot i j who)).trans (joined i j),?_,
    fun a p avoid=>(mem a avoid).trans (prior a p)⟩
  · have a:288+28*cap.val≤596:=by omega
    have lim':(288+28*cap.val)*2^depth r.val≤596*16:=Nat.mul_le_mul a size
    omega
  · have a:548+157*cap.val≤2275:=by omega
    have lim':(548+157*cap.val)*2^depth r.val≤2275*16:=Nat.mul_le_mul a size
    omega
  · intro j ok
    have rg:SignOwnerStore.held j=true ∧ SignGuardData.kept j=true ∧ SignLeafFinish.held j=true ∧ SignOwnerBegin.held j=true:=by
      cases j <;> first | decide | cases (show false=true from ok)
    have keep:(SignGuardInner.start w).getReg j=w.getReg j:=by cases j <;> first | rfl | cases (show false=true from ok)
    exact (regs j rg.1).trans (((guard.regs j rg.2.1).trans keep).trans ((sw.frame.regs j rg.2.2.1).trans (out.regs j rg.2.2.2)))
end ShrincsGolfCandidate.Sparse2928.SignOwnerRun
#print axioms ShrincsGolfCandidate.Sparse2928.SignOwnerRun.one
