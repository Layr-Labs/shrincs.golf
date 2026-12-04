import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignLeafMeaning
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardNodes
namespace ShrincsGolfCandidate.Sparse2928.SignOwnerSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignLeafClimb
set_option maxHeartbeats 900000
set_option maxRecDepth 18000
def safe (a:Word):=SignOwnerLeaf.protect a ∧ (a.toNat<0xffab18 ∨ 0xffac98≤a.toNat)
structure Frame (s t:MachineState) (slot:Fin 180):Prop where
  regs (r:Reg):SignLeafFinish.held r=true→t.getReg r=s.getReg r
  mem (a:Word):safe a→nonlane a slot→t.getMem a=s.getMem a
theorem Frame.refl (s:MachineState) (slot:Fin 180):Frame s s slot:=⟨fun _ _=>rfl,fun _ _ _=>rfl⟩
open private different away from ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardNodes
private theorem lane_safe (j:Fin 16) (q:Fin 3):SignOwnerLeaf.protect (SignLeafStore.lane j.val q.val) ∧ SignGuardData.before (SignLeafStore.lane j.val q.val):=by
  unfold SignOwnerLeaf.protect SignLeafFirst.zone SignLeafFinish.zone SignGuardData.before;revert j q;decide +kernel

structure Pre (s:MachineState) (sk:SecretKey) (slot:Fin 180) (r:Fin 11) (edge:Fin 16) (d:Fin 5)
    (cap dg:Fin 12) (owner:Nat) (two:Bool) (addr:Word) (old:Nat→Node129):Prop where
  input (u:MachineState) (j:Fin 16) (jok:j.val<2^d.val) (pc:u.pc=0x1a24) (ind:u.getReg .x23=W j.val) (fr:Frame s u slot):
    SignOwnerLeaf.Input u sk slot r.val j.val edge.val d.val cap.val dg.val owner two addr (old j.val)

def values (ans:Tape) (off:Nat) (s:MachineState) (sk:SecretKey) (r:Fin 11) (edge:Fin 16) (d:Fin 5)
    (cap dg:Fin 12) (two:Bool) (addr:Word) (old:Nat→Node129) (i:Nat):Node129×Option Node129:=
  SignOwnerLeaf.model ans (off+(cap.val+2)*i) sk r.val i edge.val d.val cap.val dg.val two addr (s.getReg .x18) (s.getReg .x19) (old i)
structure After (s t:MachineState) (slot:Fin 180) (d j:Nat) (f:Nat→Node129×Option Node129):Prop where
  pc:t.pc=if j<2^d then 0x1a24 else 0x1cd0
  ix:t.getReg .x23=W j
  table (k:Nat):k<j→SignGuardParents.atNode t k (f k).1
  selected (q:Fin 3):t.getMem (lane slot q)=match SignGuardNodes.opening (fun i=>(f i).2) j with | none=>s.getMem (lane slot q) | some v=>which v q
  frame:Frame s t slot

theorem sweep (ans:Tape) (off:Nat) (s:MachineState) (sk:SecretKey) (slot:Fin 180) (r:Fin 11) (edge:Fin 16) (d:Fin 5)
    (cap dg:Fin 12) (owner:Nat) (two:Bool) (addr:Word) (old:Nat→Node129) (ok:dg.val≤cap.val)
    (pc:s.pc=0x1a24) (zero:s.getReg .x23=0) (pre:Pre s sk slot r edge d cap dg owner two addr old) (j:Nat) (bound:j≤2^d.val):
    let f:=values ans off s sk r edge d cap dg two addr old
    ∃ t k c,Trace Images.signImage ans off s k c ((cap.val+2)*j) ((cap.val+2)*j) t ∧
      k≤(288+28*cap.val)*j ∧ c≤(548+157*cap.val)*j ∧ After s t slot d.val j f:=by
  intro f
  induction j with
  | zero=>
    exact ⟨s,0,0,by simpa only [Nat.mul_zero] using Trace.empty (image:=Images.signImage) off s,by simp,by simp,
      (if_pos (by positivity : 0<2^d.val)).symm ▸ pc,zero,fun _ h=>False.elim (Nat.not_lt_zero _ h),fun _=>rfl,Frame.refl s slot⟩
  | succ j ih=>
    obtain ⟨u,k,c,prior,bk,bc,done⟩:=ih (by omega)
    have small:2^d.val≤16:= (by decide +kernel:∀ d:Fin 5,2^d.val≤16) d
    let ix:Fin 16:=⟨j,by omega⟩
    have here:u.pc=0x1a24:=done.pc.trans (if_pos (by omega))
    have input:=pre.input u ix (by change j<2^d.val;omega) here done.ix done.frame
    obtain ⟨t,kk,cc,trace,bk2,bc2,endv⟩:=SignOwnerLeaf.run ans (off+(cap.val+2)*j) u sk slot r ix edge d cap dg owner two addr (old j) ok input
    rw [done.frame.regs .x18 (by decide),done.frame.regs .x19 (by decide)] at endv
    change SignOwnerLeaf.Output u t slot j d.val (f j) at endv
    have tr:=(prior.trans trace).costs rfl rfl (Nat.mul_succ _ _).symm (Nat.mul_succ _ _).symm
    refine ⟨t,_,_,tr,?_,?_,endv.pc,endv.index,?_,?_,?_⟩
    · rw [Nat.mul_succ];omega
    · rw [Nat.mul_succ];omega
    · intro k hk z
      by_cases eq:k=j
      · subst k;exact endv.words z
      · let k':Fin 16:=⟨k,by omega⟩
        have pair:=lane_safe k' z
        exact (endv.mem _ pair.1 (SignGuardData.beforeNonlane _ pair.2 slot) (different k' ix eq z)).trans (done.table k (by omega) z)
    · intro q
      rw [endv.opening,SignGuardNodes.opening]
      cases (f j).2
      · exact done.selected q
      · rfl
    · exact ⟨fun v okr=>(endv.regs v okr).trans (done.frame.regs v okr),
        fun a h hslot=>(endv.mem a h.1 hslot (away a h.2 ix)).trans (done.frame.mem a h hslot)⟩
end ShrincsGolfCandidate.Sparse2928.SignOwnerSweep
#print axioms ShrincsGolfCandidate.Sparse2928.SignOwnerSweep.sweep
