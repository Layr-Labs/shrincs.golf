import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignCrownStore
namespace ShrincsGolfCandidate.Sparse2928.SignCrownParents
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignCrownPair
set_option maxHeartbeats 800000
set_option maxRecDepth 18000
def half (l:Fin 6):Nat:=32/2^l.val
theorem half_le (l:Fin 6):half l≤32:=by revert l;decide +kernel
def kept (r:Reg):Prop:=held r ∧ SignCrownStore.kept r=true
def disjoint (a:Word) (n:Nat):=∀ k:Fin 3,a≠lane n k.val
def protectedMem (a:Word):=area a ∧ (a.toNat<0xffc498 ∨ 0xffca98≤a.toNat)
def atNode (s:MachineState) (j:Nat) (v:Node129):=∀ k:Fin 3,s.getMem (lane j k.val)=which v k
def parents (ans:Tape) (off:Nat) (l:Fin 6) (addr:Word) (old:Nat→Node129) (j:Nat):Node129:=
  Frames.asWide <| loNode (ans (off+j) (Frames.pairRequest 6 0 j l.val addr (old (2*j)) (old (2*j+1))))
structure Cursor (s:MachineState) (l:Fin 6) (j:Nat) (addr:Word):Prop where
  pc:s.pc=SignCrownStore.next j (half l)
  stack:s.getReg .x2=sp
  args:s.getReg .x22=0xffdc98
  ptr:s.getReg .x8=source j
  tag:s.getReg .x9=VerifyForestPairs.raw 6 0 j l.val
  owner:s.getReg .x23=0xffdf98
  addrword:s.getMem 0xffdf98=addr
  dst:s.getReg .x31=target j
  stop:s.getReg .x30=target (half l)
  stride:s.getReg .x7=65536
  base:s.getReg .x14=0xffc4c0
private theorem reader_disjoint (j:Fin 32):disjoint 0xffdf98 j.val:=by unfold disjoint;revert j;decide +kernel

theorem step (ans:Tape) (off:Nat) (s:MachineState) (l:Fin 6) (j:Fin 32) (hj:j.val<half l) (addr:Word)
    (old:Nat→Node129) (state:Cursor s l j.val addr) (left:atNode s (2*j.val) (old (2*j.val)))
    (right:atNode s (2*j.val+1) (old (2*j.val+1))):
    ∃ t,Trace Images.signImage ans (off+j.val) s 36 165 1 1 t ∧ Cursor t l (j.val+1) addr ∧
      atNode t j.val (parents ans off l addr old j.val) ∧
      (∀ r,kept r→t.getReg r=s.getReg r) ∧ ∀ a,area a→disjoint a j.val→t.getMem a=s.getMem a:=by
  have pc: s.pc=0x1fd4:=state.pc.trans (if_neg (Nat.ne_of_lt hj))
  obtain ⟨u,f,p⟩:=SignCrownPair.run ans (off+j.val) s j 0 l addr _ _
    ⟨pc,state.stack,state.args,state.ptr,state.tag,state.owner,state.addrword,left,right⟩
  let n:Fin 33:=⟨half l,by have:=half_le l;omega⟩
  obtain ⟨t,st,g⟩:=SignCrownStore.run u j n l _
    ⟨p.pc,(p.regs _ (by unfold held;decide)).trans state.stack,
      (p.regs _ (by unfold held;decide)).trans state.base,(p.regs _ (by unfold held;decide)).trans state.stride,
      (p.regs _ (by unfold held;decide)).trans state.dst,(p.regs _ (by unfold held;decide)).trans state.stop,
      (p.regs _ (by unfold held;decide)).trans state.ptr,(p.regs _ (by unfold held;decide)).trans state.tag,p.data⟩
  have regs (r) (hr:kept r) :t.getReg r=s.getReg r:=(g.regs _ hr.2).trans (p.regs _ hr.1)
  refine ⟨t,f.trans (Trace.ofSteps st),⟨g.pc,?_,?_,g.source,g.tag,?_,?_,g.target,?_,?_,?_⟩,g.words,regs,fun a x h=>(g.mem _ h).trans (p.mem a x)⟩
  all_goals first
    | exact (g.mem _ (reader_disjoint j)).trans ((p.mem _ (by unfold area;decide)).trans state.addrword)
    | exact (regs _ (by unfold kept held SignCrownStore.kept;decide)).trans state.stack
    | exact (regs _ (by unfold kept held SignCrownStore.kept;decide)).trans state.args
    | exact (regs _ (by unfold kept held SignCrownStore.kept;decide)).trans state.owner
    | exact (regs _ (by unfold kept held SignCrownStore.kept;decide)).trans state.stop
    | exact (regs _ (by unfold kept held SignCrownStore.kept;decide)).trans state.stride
    | exact (regs _ (by unfold kept held SignCrownStore.kept;decide)).trans state.base
private theorem numeric (j:Fin 64) (k:Fin 3):(lane j.val k.val).toNat=0xffc498+24*j.val+8*k.val:=by revert j k;decide +kernel
private theorem safe (j:Fin 64) (k:Fin 3):area (lane j.val k.val):=by unfold area;revert j k;decide +kernel
private theorem distinct (j k:Fin 64) (ne:j.val≠k.val) (a:Fin 3):disjoint (lane j.val a.val) k.val:=by
  intro b eq;have v:=congrArg BitVec.toNat eq;rw [numeric,numeric] at v;omega
private theorem untouched (a:Word) (safe:protectedMem a) (j:Fin 32):disjoint a j.val:=by
  intro k eq
  let i:Fin 64:=⟨j.val,by have:=j.isLt;omega⟩
  have d:(lane j.val k.val).toNat=0xffc498+24*j.val+8*k.val:=numeric i k
  have lim:=safe.2;rw [eq,d] at lim;have:=j.isLt;have:=k.isLt;omega

def plane (s:MachineState) (count n:Nat) (old new:Nat→Node129):=
  (∀ j,2*n≤j→j<2*count→atNode s j (old j)) ∧ (∀ j,j<n→atNode s j (new j))
theorem sweep (ans:Tape) (off:Nat) (s:MachineState) (l:Fin 6) (addr:Word) (old:Nat→Node129)
    (c:Cursor s l 0 addr) (source:∀ j,j<2*half l→atNode s j (old j)) (n:Nat) (hn:n≤half l):
    ∃ t,Trace Images.signImage ans off s (36*n) (165*n) n n t ∧ Cursor t l n addr ∧
      plane t (half l) n old (parents ans off l addr old) ∧ (∀ r,kept r→t.getReg r=s.getReg r) ∧
      ∀ a,protectedMem a→t.getMem a=s.getMem a:=by
  induction n with
  | zero=>exact ⟨s,Trace.empty off s,c,⟨fun j _ h=>source j h,fun _ h=>by omega⟩,fun _ _=>rfl,fun _ _=>rfl⟩
  | succ n ih=>
    obtain ⟨u,prior,state,entries,regs,mem⟩:=ih (by omega)
    have cap:=half_le l
    let ix:Fin 32:=⟨n,by omega⟩
    let iy:Fin 64:=⟨n,by omega⟩
    obtain ⟨t,last,next,word,rs,ms⟩:=step ans off u l ix (by change n<half l;omega) addr old state
      (entries.1 (2*n) (by omega) (by omega)) (entries.1 (2*n+1) (by omega) (by omega))
    refine ⟨t,(prior.trans last).costs (by omega) (by omega) (by omega) (by omega),next,⟨?_,?_⟩,
      fun r h=>(rs r h).trans (regs r h),fun a h=>(ms a h.1 (untouched a h ix)).trans (mem a h)⟩
    · intro j low high k
      let uidx:Fin 64:=⟨j,by omega⟩
      exact (ms _ (safe uidx k) (distinct uidx iy (by change j≠n;omega) k)).trans (entries.1 j (by omega) high k)
    · intro j below k
      by_cases eq:j=n
      · subst j;exact word k
      · let uidx:Fin 64:=⟨j,by omega⟩
        exact (ms _ (safe uidx k) (distinct uidx iy eq k)).trans (entries.2 j (by omega) k)
end ShrincsGolfCandidate.Sparse2928.SignCrownParents
#print axioms ShrincsGolfCandidate.Sparse2928.SignCrownParents.sweep
