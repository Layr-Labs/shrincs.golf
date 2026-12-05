import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardNode
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignGuardParents

namespace ShrincsGolfCandidate.Sparse2928.SignGuardNodes
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignGuardClimb
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

structure Config (s:MachineState) (slot:Fin 180) (row:Fin 11) (route:Fin 16) (level:Fin 4) (cap digit:Fin 12)
    (n:Fin 17) (addr own chosen digPtr:Word):Prop where
  stack:s.getReg .x2=sp
  buf:s.getReg .x22=0xffdc98
  pad:s.getReg .x21=0xffdcd8
  one:s.getReg .x24=0x200000000
  table:s.getReg .x25=0xffab18
  edge:s.getReg .x6=W route.val
  ptr:s.getReg .x7=digPtr
  digitValid:accessValid digPtr 4=true
  digitValue:s.getWord32 digPtr=(W digit.val).truncate 32
  tag:s.getReg .x29=VerifyForestChain.base row.val 0 level.val 0
  address:s.getReg .x9=addr
  length:s.getReg .x15=W cap.val
  width:s.getReg .x16=W n.val
  saved:s.getReg .x28=lane slot 0
  owner:s.getReg .x18=own
  selected:s.getReg .x19=chosen

def plane (s:MachineState) (n j:Nat) (old new:Nat→Node129):=
    (∀ k,j≤k→k<n→SignGuardParents.atNode s k (old k)) ∧
    (∀ k,k<j→SignGuardParents.atNode s k (new k))
def opening (f:Nat→Option Node129):Nat→Option Node129
  | 0=>none
  | n+1=>(f n).orElse (fun _=>opening f n)
def words (ans:Tape) (off:Nat) (row:Fin 11) (route:Fin 16) (level:Fin 4) (cap digit:Fin 12)
    (addr own selected:Word) (old:Nat→Node129) (j:Nat):Node129×Option Node129:=
  iterate ans (off+cap.val*j) row.val j level.val (SignGuardSelect.mark own selected route.val j cap.val digit.val)
    addr 0 (old j) cap.val

def numeric (j:Fin 16) (k:Fin 3):(SignGuardPair.lane j.val k.val).toNat=0xffab18+24*j.val+8*k.val:=by revert j k;decide +kernel
private theorem different (j n:Fin 16) (ne:j.val≠n.val) (k:Fin 3): SignGuardNode.disjoint (SignGuardPair.lane j.val k.val) n.val:=by
  intro z eq;have x:=congrArg BitVec.toNat eq;rw [numeric,numeric] at x;omega
private theorem safe (j:Fin 16) (k:Fin 3):SignGuardNode.protects (SignGuardPair.lane j.val k.val):=by
  unfold SignGuardNode.protects SignGuardStart.protectedMem;revert j k;decide +kernel
private theorem away (a:Word) (h:a.toNat<0xffab18 ∨ 0xffac98≤a.toNat) (j:Fin 16):SignGuardNode.disjoint a j.val:=by
  intro k eq;rw [eq,numeric] at h;have:=j.isLt;have:=k.isLt;omega
private theorem nonSlot (a:Word) (h:a.toNat<0xffe178) (slot:Fin 180):nonlane a slot:=by
  intro k eq;rw [eq] at h
  have q:∀ (i:Fin 180) (j:Fin 3),0xffe178≤(lane i j).toNat:=by decide +kernel
  exact (Nat.not_lt_of_ge (q _ _)) h

theorem sweep (ans:Tape) (off:Nat) (s:MachineState) (slot:Fin 180) (row:Fin 11) (route:Fin 16) (level:Fin 4)
    (cap digit:Fin 12) (n:Fin 17) (addr own chosen digPtr:Word) (old:Nat→Node129) (ok:digit.val≤cap.val)
    (pc:s.pc=0x1d6c) (idx:s.getReg .x17=0)
    (cfg:Config s slot row route level cap digit n addr own chosen digPtr)
    (ready:∀ j,j<n.val→SignGuardParents.atNode s j (old j))
    (ds:SignGuardNode.protects (alignToDword digPtr)) (dn:(alignToDword digPtr).toNat<0xffe178)
    (dt:0xffac98≤(alignToDword digPtr).toNat) (j:Nat) (bound:j≤n.val) (positive:0<n.val):
    let f:=words ans off row route level cap digit addr own chosen old
    ∃ t k c,Trace Images.signImage ans off s k c (cap.val*j) (cap.val*j) t ∧
      k≤(34+28*cap.val)*j ∧ c≤(34+157*cap.val)*j ∧
      t.pc=(if j=n.val then 0x1e34 else 0x1d6c) ∧ t.getReg .x17=W j ∧
      Config t slot row route level cap digit n addr own chosen digPtr ∧
      plane t n.val j old (fun k=>(f k).1) ∧
      (∀ q:Fin 3,t.getMem (lane slot q)=match opening (fun k=>(f k).2) j with | none=>s.getMem (lane slot q) | some y=>which y q) ∧
      (∀ r,SignGuardNode.kept r=true→t.getReg r=s.getReg r) ∧
      ∀ a,SignGuardNode.protects a→nonlane a slot→(a.toNat<0xffab18 ∨ 0xffac98≤a.toNat)→t.getMem a=s.getMem a:=by
  intro f
  induction j with
  | zero=>
    refine ⟨s,0,0,?_,by simp,by simp,?_,idx,cfg,⟨fun j _ k=>ready j k,fun _ h=>by omega⟩,fun _=>rfl,fun _ _=>rfl,fun _ _ _ _=>rfl⟩
    · simpa only [Nat.mul_zero] using Trace.empty (image:=Images.signImage) off s
    · simpa [Nat.ne_of_lt positive] using pc
  | succ j ih=>
    obtain ⟨u,ku,cu,prior,uk,uc,upc,ui,a,p,opened,regs,mem⟩:=ih (by omega)
    let ix:Fin 16:=⟨j,by have:=n.isLt;omega⟩
    have here:u.pc=0x1d6c:=by simpa only [if_neg (show j≠n.val by omega)] using upc
    have words0:=p.1 j (by omega) (by omega)
    have readyNow:SignGuardNode.Input u slot row ix route level cap digit n addr (old j):=⟨here,
      a.stack,a.buf,a.pad,a.one,a.table,ui,a.edge,a.ptr▸a.digitValid,a.ptr▸a.digitValue,a.tag,a.address,a.length,a.width,a.saved,words0⟩
    obtain ⟨t,kt,ct,tr,tk,tc,done⟩:=SignGuardNode.run ans (off+cap.val*j) u slot row ix route level cap digit n addr (old j) ok readyNow
    rw [a.owner,a.selected] at done
    change SignGuardNode.Output u t slot j n.val (f j) at done
    have hereRegs (r:Reg) (hr:SignGuardNode.kept r=true):=done.regs r hr
    have wr:=done.mem _ ds (nonSlot _ dn slot) (away _ (Or.inr dt) ix)
    have dig:t.getWord32 digPtr=u.getWord32 digPtr:=congrArg (fun w=>extractWord32 w (byteOffset digPtr/4)) wr
    have cfg':Config t slot row route level cap digit n addr own chosen digPtr:=by
      constructor
      all_goals first | exact a.digitValid | exact dig.trans a.digitValue |
       exact (hereRegs _ (by decide)).trans a.stack | exact (hereRegs _ (by decide)).trans a.buf |
       exact (hereRegs _ (by decide)).trans a.pad | exact (hereRegs _ (by decide)).trans a.one |
       exact (hereRegs _ (by decide)).trans a.table | exact (hereRegs _ (by decide)).trans a.edge |
       exact (hereRegs _ (by decide)).trans a.ptr | exact (hereRegs _ (by decide)).trans a.tag |
       exact (hereRegs _ (by decide)).trans a.address | exact (hereRegs _ (by decide)).trans a.length |
       exact (hereRegs _ (by decide)).trans a.width | exact (hereRegs _ (by decide)).trans a.saved |
       exact (hereRegs _ (by decide)).trans a.owner | exact (hereRegs _ (by decide)).trans a.selected
    have all:=(prior.trans tr).costs rfl rfl (Nat.mul_succ _ _).symm (Nat.mul_succ _ _).symm
    refine ⟨t,_,_,all,?_,?_,done.pc,done.idx,cfg',⟨?_,?_⟩,?_,fun r h=>(done.regs r h).trans (regs r h),
      fun a h1 h2 h3=>(done.mem a h1 h2 (away a h3 ix)).trans (mem a h1 h2 h3)⟩
    · rw [Nat.mul_succ];omega
    · rw [Nat.mul_succ];omega
    · intro k hi lo z
      let k':Fin 16:=⟨k,by have:=n.isLt;omega⟩
      exact (done.mem _ (safe k' z) (nonSlot _ (by rw [numeric k' z];have:=k'.isLt;have:=z.isLt;omega) _) (different k' ix (by change k≠j;omega) z)).trans (p.1 k (by omega) lo z)
    · intro k hk z
      by_cases eq:k=j
      · subst k;exact done.tip z
      · let k':Fin 16:=⟨k,by have:=n.isLt;omega⟩
        exact (done.mem _ (safe k' z) (nonSlot _ (by rw [numeric k' z];have:=k'.isLt;have:=z.isLt;omega) _) (different k' ix eq z)).trans (p.2 k (by omega) z)
    · intro z
      rw [done.opening,opening];cases (f j).2
      · exact opened z
      · rfl
end ShrincsGolfCandidate.Sparse2928.SignGuardNodes
#print axioms ShrincsGolfCandidate.Sparse2928.SignGuardNodes.sweep
