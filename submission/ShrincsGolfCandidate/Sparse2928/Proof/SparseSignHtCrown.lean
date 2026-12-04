import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtAuthEntry
namespace ShrincsGolfCandidate.Sparse2928.SignHtReduce
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits SignHtLevels SignHtPairHash SignHtPairRound
set_option maxHeartbeats 950000
set_option maxRecDepth 18000

def offset (l:Fin 4):Nat→Nat
  | 0=>0
  | n+1=>offset l n+cap l n
def parentRow (ans:Tape) (atCall:Nat) (layer:Fin 4) (tree:Word) (leaf:Nat→Node):Nat→Nat→Node
  | 0=>leaf
  | h+1=>fun j=>combine ans (atCall+offset layer h+j) j h layer tree (parentRow ans atCall layer tree leaf h (2*j))
    (parentRow ans atCall layer tree leaf h (2*j+1))

theorem slot_unique (l:Fin 4) (a b:Fin 10) (ha:a.val<htH l) (hb:b.val<htH l) (ne:a≠b):
    SignHtAuth.field l a≠SignHtAuth.field l b:=by revert l a b;decide +kernel
theorem distinctLanes {a b:Fin 180} (ne:a≠b) (k:Fin 3):SignHtWalk.nonlane (SignHtWalk.lane a k) b:=by
  intro j eq;have e:=congrArg BitVec.toNat eq;rw [sigNat,sigNat] at e;have:=j.isLt;have:=k.isLt
  apply ne;apply Fin.ext;omega
theorem sigSafe (s:Fin 180) (k:Fin 3):preserved (SignHtWalk.lane s k):=by
  unfold preserved area;rw [sigNat];repeat' constructor <;> omega

structure Stored (s t:MachineState) (l:Fin 4) (n:Nat) (row:Fin 10→Node):Prop where
  auth(h:Fin 10):h.val<n→SignHtWalk.Stored t (SignHtAuth.field l h) (Frames.asWide (row h))
  mem(a:Word):preserved a→(∀ h:Fin 10,h.val<n→SignHtWalk.nonlane a (SignHtAuth.field l h))→t.getMem a=s.getMem a

theorem run (ans:Tape) (atCall:Nat) (s:MachineState) (l:Fin 4) (tg:Fin 1024) (ti:tg.val<htN l) (tree:Word)
    (leaf:Nat→Node) (init:Level s l tg tree 0) (input:Nodes s (htN l) leaf) (lev:Nat) (bound:lev≤htH l):
    let values:=parentRow ans atCall l tree leaf
    ∃ t,Trace Images.signImage ans atCall s (34*offset l lev+36*lev) (163*offset l lev+36*lev) (offset l lev) (offset l lev) t ∧
      Level t l tg tree lev ∧ Nodes t (count l lev) (values lev) ∧ Stored s t l lev (fun h=>values h.val (SignHtAuth.sibling tg h)):=by
  intro values
  induction lev with
  | zero =>
    have eq:count l 0=htN l:=by clear * - l;revert l;decide +kernel
    exact ⟨s,Trace.empty _ _,init,eq▸input,⟨fun _ h=>False.elim (by omega),fun _ _ _=>rfl⟩⟩
  | succ n ih =>
    obtain ⟨u,prev,st,initial,stored⟩:=ih (by omega)
    have short:htH l≤10:=by clear * - l;revert l;decide +kernel
    let h:Fin 10:=⟨n,by omega⟩
    have hh:h.val<htH l:=by change n<htH l;omega
    obtain ⟨v,initPath,ins,saved⟩:=enter u l tg tree h hh ti st (values n) initial
    have slots:Nodes v (count l n) (values n):=by
      intro a ha k
      have sm(la:Fin 4)(j:Fin 10):count la j.val≤1024:=by revert la j;decide +kernel
      exact (saved.mem _ (matrix_before _ (lt_of_lt_of_le ha (sm l h)) k _)).trans (initial a ha k)
    obtain ⟨w,path,done,partial',memory⟩:=sweep ans (atCall+offset l n) v l tg tree h hh (values n) ins slots (cap l n) (by rfl)
    obtain ⟨t,finish,last,mem⟩:=SignHtLevels.finish w l tg tree h done
    have all:=prev.trans ((Trace.ordinary initPath path).trans (Trace.ofSteps finish))
    refine ⟨t,all.costs (by simp only [offset];omega) (by simp only [offset];omega) (by simp only [offset];omega) (by simp only [offset];omega),
      last,fun j hj k=>(mem _).trans (partial'.2 j hj k),⟨?_,?_⟩⟩
    · intro j hj k
      apply (mem _).trans ((memory _ (sigSafe _ _)).trans ?_)
      by_cases same:j=h
      · subst j;exact saved.values k
      · have lt:j.val<n:=by have neq:j.val≠n:=fun e=>same (Fin.ext e);omega
        have diff:=slot_unique l j h (by omega) hh same
        exact (saved.mem _ (distinctLanes diff k)).trans (stored.auth j lt k)
    · intro a safe other
      exact (mem a).trans ((memory a safe).trans ((saved.mem a (other h (by change n<n+1;omega))).trans (stored.mem a safe (fun j hj=>other j (by omega)))))
end ShrincsGolfCandidate.Sparse2928.SignHtReduce
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtReduce.run
