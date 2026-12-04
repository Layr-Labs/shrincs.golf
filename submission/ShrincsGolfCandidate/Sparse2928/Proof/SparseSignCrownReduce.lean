import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignCrownLevel
namespace ShrincsGolfCandidate.Sparse2928.SignCrownReduce
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign
open SignCrownParents SignCrownLevel SignCrownAuth SignHtWalk
set_option maxHeartbeats 950000
set_option maxRecDepth 20000
def count (n:Nat):Nat:=2^(6-n)
def offset:Nat→Nat
  | 0=>0
  | n+1=>offset n+32/2^n
def combine (ans:Tape) (off:Nat) (addr:Word) (j lev:Nat) (a b:Node129):Node129:=
  Frames.asWide (loNode (ans (off+j) (Frames.pairRequest 6 0 j lev addr a b)))
def row (ans:Tape) (atCall:Nat) (addr:Word) (old:Table):Nat→Table
  | 0=>old
  | n+1=>fun j=>combine ans (atCall+offset n) addr j n (row ans atCall addr old n (2*j)) (row ans atCall addr old n (2*j+1))
def disj (a:Word) (l:Fin 6):=SignHtWalk.nonlane a (field l)
def Nodes (s:MachineState) (n:Nat) (v:Table):=∀ j,j<n→atNode s j (v j)
structure Stored (s t:MachineState) (n:Nat) (v:Fin 6→Node129):Prop where
  auth(l:Fin 6):l.val<n→SignHtWalk.Stored t (field l) (v l)
  mem(a:Word):protectedMem a→(∀ l:Fin 6,l.val<n→disj a l)→t.getMem a=s.getMem a

private theorem signatureSafe (slot:Fin 180) (k:Fin 3):protectedMem (SignHtWalk.lane slot k):=by unfold protectedMem SignCrownPair.area;revert slot k;decide +kernel
private theorem safeReader (a:Word) (ha:a=0xffdf98 ∨ a=0xffdfa0):protectedMem a:=by rcases ha with rfl|rfl <;> unfold protectedMem SignCrownPair.area <;> decide
private theorem untouchedReader (a:Word) (ha:a=0xffdf98 ∨ a=0xffdfa0) (l:Fin 6):disj a l:=by
  rcases ha with rfl|rfl <;> unfold disj SignHtWalk.nonlane <;> revert l <;> decide +kernel
private theorem before (j:Fin 64) (k:Fin 3) (l:Fin 6):disj (SignCrownPair.lane j.val k.val) l:=by
  unfold disj SignHtWalk.nonlane;revert j k l;decide +kernel
private theorem unique (l h:Fin 6) (ne:l≠h) (k:Fin 3):disj (SignHtWalk.lane (field l) k) h:=by
  unfold disj SignHtWalk.nonlane;revert l h k;decide +kernel
private theorem geometry (l:Fin 6):
    2*half l=count l.val ∧ half l=count (l.val+1) ∧ count l.val≤64:=by revert l;decide +kernel

theorem run (ans:Tape) (atCall:Nat) (s:MachineState) (i:Fin 64) (addr:Word) (old:Table)
    (init:Level s i addr 0) (input:Nodes s 64 old) (lev:Nat) (bound:lev≤6):
    let values:=row ans atCall addr old
    ∃t,Trace Images.signImage ans atCall s (36*offset lev+32*lev) (165*offset lev+32*lev) (offset lev) (offset lev) t ∧
      Level t i addr lev ∧ Nodes t (count lev) (values lev) ∧ Stored s t lev (fun l=>values l.val (sibling i l)):=by
  intro values
  induction lev with
  | zero=>exact ⟨s,Trace.empty _ _,init,input,⟨fun _ h=>False.elim (by omega),fun _ _ _=>rfl⟩⟩
  | succ n ih=>
    obtain ⟨u,prev,state,available,stored⟩:=ih (by omega)
    let l:Fin 6:=⟨n,by omega⟩
    have lf:l.val=n:=rfl
    let c:=state.common
    have within:∀(i:Fin 64)(l:Fin 6),sibling i l<count l.val:=by decide +kernel
    have pc:u.pc=0x1f60:=state.pc.trans (if_neg (by omega))
    obtain ⟨v,p,a,regs,saved⟩:=SignCrownAuth.run u i l _ ⟨pc,c.reader,c.owner,state.lev,c.matrix,c.nodes,available _ (within i l)⟩
    have authRegs(r)(hr:SignCrownLevel.keep r=true):v.getReg r=u.getReg r:=regs _ (by cases r <;> first | rfl | cases (show false=true from hr))
    have vb:=frame c authRegs (fun a h=>saved.mem a (untouchedReader a h l))
    obtain ⟨w,q,cur,rs,wm⟩:=inner v i addr l a ((authRegs _ rfl).trans state.lev) ((authRegs _ rfl).trans state.tag) vb
    have wb:=frame vb rs (fun a _=>wm a)
    have g:=geometry l
    have roots:∀ j,j<2*half l→atNode w j (values n j):=by
      intro j hj k
      have lt:j<count n:=lt_of_lt_of_eq hj g.1
      exact (wm _).trans ((saved.mem _ (before ⟨j,lt_of_lt_of_le lt g.2.2⟩ k l)).trans (available j lt k))
    obtain ⟨x,hp,xc,roots',xr,xm⟩:=sweep ans (atCall+offset n) w l addr (values n) cur roots (half l) (le_refl _)
    have xregs(r)(hk:SignCrownLevel.keep r=true):x.getReg r=w.getReg r:=xr _ (by cases r <;> first | exact ⟨by unfold SignCrownPair.held;decide,rfl⟩ | cases (show false=true from hk))
    have xb:=frame wb xregs (fun a ha=>xm a (safeReader a ha))
    obtain ⟨t,endpath,next,tm⟩:=finish x i addr l (xc.pc.trans (if_pos rfl)) ((xregs _ rfl).trans ((rs _ rfl).trans ((authRegs _ rfl).trans state.lev)))
      ((xregs _ rfl).trans ((rs _ rfl).trans ((authRegs _ rfl).trans state.tag))) xb
    have all:=prev.trans ((Trace.ordinary (p.trans q) hp).trans (Trace.ofSteps endpath))
    have ho:offset (n+1)=offset n+half l:=rfl
    refine ⟨t,all.costs (by rw [ho];omega) (by rw [ho];omega) (by rw [ho];omega) (by rw [ho];omega),next,?_,⟨?_,?_⟩⟩
    · intro j hj k
      exact (tm _).trans (roots'.2 j (lt_of_lt_of_eq hj g.2.1.symm) k)
    · intro level h k
      apply (tm _).trans ((xm _ (signatureSafe _ _)).trans ((wm _).trans ?_))
      by_cases eq:level=l
      · subst level;exact saved.values k
      · have lt:level.val<n:=by have neq:level.val≠n:=fun e=>eq (Fin.ext e);omega
        exact (saved.mem _ (unique level l eq k)).trans (stored.auth level lt k)
    · intro a safe other
      exact (tm _).trans ((xm a safe).trans ((wm a).trans ((saved.mem a (other l (by omega))).trans (stored.mem a safe (fun k hk=>other k (by omega))))))
end ShrincsGolfCandidate.Sparse2928.SignCrownReduce
#print axioms ShrincsGolfCandidate.Sparse2928.SignCrownReduce.run
