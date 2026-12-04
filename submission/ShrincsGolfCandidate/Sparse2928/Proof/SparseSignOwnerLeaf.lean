import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafFirst
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafFinish
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardNode
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardData
namespace ShrincsGolfCandidate.Sparse2928.SignOwnerLeaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignLeafClimb
set_option maxRecDepth 18000
set_option maxHeartbeats 850000
def protect (a:Word):= SignLeafFirst.zone a ∧ SignLeafFinish.zone a
def foreign (a:Word) (i:Nat):=∀q:Fin 3,a≠SignLeafStore.lane i q.val
local instance (a:Word):Decidable (SignLeafFirst.zone a):=by unfold SignLeafFirst.zone;infer_instance
local instance (r:Reg):Decidable (SignForestSeedHead.held r):=by unfold SignForestSeedHead.held;infer_instance
theorem slot_ok (slot:Fin 180) (q:Fin 3):protect (lane slot q):=by
  unfold protect SignLeafFirst.zone SignLeafFinish.zone;revert slot q;decide +kernel
private theorem inter (j:Fin 256) (q:Fin 3):SignLeafFirst.zone (SignLeafData.lane j.val q.val) ∧
    SignGuardData.before (SignLeafData.lane j.val q.val):=by
  unfold SignLeafFirst.zone SignGuardData.before;revert j q;decide +kernel
private theorem head (r:Fin 11) (i:Fin 16):VerifyForestPairs.raw 4 r.val 0 0+(W i.val <<< (16:Nat))=VerifyForestPairs.raw 4 r.val i.val 0:=by
  revert r i;decide +kernel
structure Input (s:MachineState) (sk:SecretKey) (slot:Fin 180) (row i edge depth cap digit who:Nat)
    (two:Bool) (addr:Word) (old:Node129):Prop extends toFirst : SignLeafFirst.Input s sk slot row i edge depth cap digit addr where
  limbs:s.getReg .x8=W (SignLeafGather.count two)
  endPtr:s.getReg .x27=0xffdcf8
  bank:s.getReg .x25=0xffab18
  cursor:s.getMem 0xffaa58=W (0xffdcc8+16*SignLeafGather.count two)
  raw:s.getMem 0xffaa60=VerifyForestPairs.raw 4 row 0 0
  shift:s.getMem 0xffaa88=W (16*who)
  depthReg:s.getMem 0xffaa80=W depth
  oldWords (q:Fin 3):s.getMem (SignLeafData.lane (SignLeafData.idx who i) q.val)=SignGuardPair.which old q

def model (ans:Tape) (off:Nat) (sk:SecretKey) (row i edge depth cap digit:Nat) (two:Bool) (addr own selected:Word) (old:Node129) :
    Node129×Option Node129 :=
  let pair:=SignLeafFirst.model ans off sk row i edge depth cap digit addr own selected
  let query:=VerifyForestLeaves.guardQuery row i addr pair.1 (SignLeafFinish.child two old)
  (loNode129 (ans (off+(1+cap)) query),pair.2)
structure Output (s t:MachineState) (slot:Fin 180) (i depth:Nat) (result:Node129×Option Node129):Prop where
  pc:t.pc=SignLeafStore.go i depth
  index:t.getReg .x23=W (i+1)
  words (q:Fin 3):t.getMem (SignLeafStore.lane i q.val)=SignGuardPair.which result.1 q
  opening (q:Fin 3):t.getMem (lane slot q)=match result.2 with | none=>s.getMem (lane slot q) | some a=>which a q
  regs (r:Reg):SignLeafFinish.held r=true→t.getReg r=s.getReg r
  mem (a:Word):protect a→nonlane a slot→foreign a i→t.getMem a=s.getMem a

theorem run (ans:Tape) (off:Nat) (s:MachineState) (sk:SecretKey) (slot:Fin 180) (row:Fin 11) (i edge:Fin 16)
    (depth:Fin 5) (cap digit:Fin 12) (who:Nat) (two:Bool) (addr:Word) (old:Node129) (hd:digit.val≤cap.val)
    (input:Input s sk slot row i edge depth cap digit who two addr old):
    let value:=model ans off sk row i edge depth cap digit two addr (s.getReg .x18) (s.getReg .x19) old
    ∃ t k c,Trace Images.signImage ans off s k c (cap.val+2) (cap.val+2) t ∧ k≤288+28*cap.val ∧ c≤548+157*cap.val ∧ Output s t slot i depth value:=by
  intro value
  let pair:=SignLeafFirst.model ans off sk row i edge depth cap digit addr (s.getReg .x18) (s.getReg .x19)
  obtain ⟨u,k,c,first,kb,cb,pre⟩:=SignLeafFirst.run ans off s sk slot row i edge depth cap digit addr hd input.toFirst
  have reg (r) (ok:SignForestSeedHead.held r):=pre.regs r ok
  have word (a:Word) (area:SignLeafFirst.zone a) (below:SignGuardData.before a):=
    pre.mem a area (SignGuardData.beforeNonlane a below slot)
  have fin:SignLeafFinish.Input u row.val i.val depth.val who two addr pair.1 old :=by
    refine ⟨⟨pre.pc,(reg _ (by decide)).trans input.sp_,(reg _ (by decide)).trans input.ind,
      (word _ (by decide) (by unfold SignGuardData.before;decide)).trans input.shift,pre.low,pre.high,pre.top,?_⟩,
      (reg _ (by decide)).trans input.limbs,(reg _ (by decide)).trans input.buf,(reg _ (by decide)).trans input.endPtr,
      (reg _ (by decide)).trans input.bank,(word _ (by decide) (by unfold SignGuardData.before;decide)).trans input.cursor,
      ?_,(reg _ (by decide)).trans input.addrReg,(word _ (by decide) (by unfold SignGuardData.before;decide)).trans input.depthReg⟩
    · intro q
      let ii:Fin 256:=⟨SignLeafData.idx who i.val,Nat.mod_lt _ (by decide)⟩
      exact (word _ (inter ii q).1 (inter ii q).2).trans (input.oldWords q)
    · rw [word _ (by decide) (by unfold SignGuardData.before;decide),pre.index,input.raw,head]
  obtain ⟨t,kk,cc,tail,bk,bc,stop⟩:=SignLeafFinish.run ans (off+(1+cap.val)) row i depth who two addr pair.1 old u fin
  have tr:=first.trans tail
  refine ⟨t,_,_,Trace.costs tr rfl rfl (by omega) (by omega),by omega,by omega,stop.pc,stop.index,stop.leaves,?_,?_,?_⟩
  · intro q
    exact (stop.mem _ (slot_ok slot q).2 (SignGuardNode.slot_distinct slot q i)).trans (pre.opening q)
  · intro r ok
    exact (stop.regs r ok).trans (reg r (by cases r <;> first | decide | cases (show false=true from ok)))
  · intro a area ns nt
    exact (stop.mem a area.2 nt).trans (pre.mem a area.1 ns)
end ShrincsGolfCandidate.Sparse2928.SignOwnerLeaf
#print axioms ShrincsGolfCandidate.Sparse2928.SignOwnerLeaf.run
