import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignControllerStep
namespace ShrincsGolfCandidate.Sparse2928.SignController
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests PublicSign PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 850000
set_option maxRecDepth 13000

def Final (s:MachineState)(sk:SecretKey)(r:BitVec 128)(f:Nat):Option Acc→Prop
  | none=>Failed s
  | some a=>s.pc=0x2ab4 ∧ s.getReg .x2=0xffdee0 ∧ Partial s sk r f a 180 ∧ ∀j,a.counters j<SignWotsCall.cap j

noncomputable abbrev rest (sk:SecretKey)(p:Position)(xs:List (Fin 4))(a:Option Acc):M (Option Acc):=xs.foldlM (step sk p) a
theorem none_rest (sk:SecretKey)(p:Position)(xs:List (Fin 4)):rest sk p xs none=pure none:=by
  induction xs with
  | nil=>rfl
  | cons l xs ih=>simpa only [rest,List.foldlM_cons,PublicSign.step,pure_bind] using ih

def bound (xs:List (Fin 4)):Nat:=(xs.map blockPrice).sum
def Reach (h:Hash)(sk:SecretKey)(r:BitVec 128)(f:Nat)(p:Position)(xs:List (Fin 4))(a:Option Acc)
    (base:Nat)(s:MachineState):Prop:=
  ∃ t k c,Trace Images.signImage (fun _=>h) base s k c (cost true h (rest sk p xs a)) (cost false h (rest sk p xs a)) t ∧
    k≤bound xs ∧ c≤bound xs ∧ Final t sk r f (run h (rest sk p xs a))
def Layer (h:Hash)(sk:SecretKey)(r:BitVec 128)(f:Nat)(p:Position)(l:Fin 4)(xs:List (Fin 4)):Prop:=
  ∀ base s a,Header s p l→Partial s sk r f a (SignTreeEntry.cursor l)→
    (∀j:Fin 4,l.val≤j.val→a.counters j=0)→(∀j:Fin 4,a.counters j<SignWotsCall.cap j)→
    Reach h sk r f p (l::xs) (some a) base s

theorem stage (h:Hash)(sk:SecretKey)(r:BitVec 128)(f:Nat)(p:Position)(l:Fin 4)(xs:List (Fin 4))
    (more:∀ b t v,Post t sk r f p l (some v)→Reach h sk r f p xs (some v) b t):
    Layer h sk r f p l xs:=by
  intro base s a hdr pa zero lim
  obtain ⟨t,k,c,tr,kb,cb,out⟩:=stepRun h base s sk r f p a l hdr pa zero lim
  change ∃ u k c,Trace _ _ _ _ k c _ _ u ∧ _ ∧ _ ∧ Final u _ _ _ _ 
  have eq:rest sk p (l::xs) (some a)=upperSign sk p l a >>= rest sk p xs:=rfl
  rw [eq,bindCost,bindCost]
  have runBind (v:M (Option Acc)) (fn:Option Acc→M (Option Acc)):run h (v >>= fn)=run h (fn (run h v)):=by simp only [run,evalWithAnswerFn_bind]
  rw [runBind];simp only [bound,List.map_cons,List.sum_cons]
  change ∃u k c,Trace _ _ _ _ k c _ _ u ∧ k≤blockPrice l+bound xs ∧ c≤blockPrice l+bound xs ∧ Final u sk r f (run h (rest sk p xs (run h (upperSign sk p l a))))
  cases got:run h (upperSign sk p l a) with
  | none=>
    rw [none_rest]
    have bad:Failed t:=by rw [got] at out;exact out
    exact ⟨t,k,c,tr.costs rfl rfl (Nat.add_zero _).symm (Nat.add_zero _).symm,by omega,by omega,bad⟩
  | some v=>
    obtain ⟨u,j,d,trail,jb,db,done⟩:=more _ t v (got▸out)
    exact ⟨u,_,_,tr.trans trail,by omega,by omega,done⟩

theorem prepend (h:Hash)(sk:SecretKey)(r:BitVec 128)(f:Nat)(p:Position)(l j:Fin 4)(xs:List (Fin 4))
    (chain:j.val=l.val+1)(later:Layer h sk r f p j xs):Layer h sk r f p l (j::xs):=by
  apply stage;intro b t v out
  obtain ⟨a,pr,zero,lim⟩:=out
  have eq:nextLayer l=j:=Fin.ext (by change (l.val+1)%4=j.val;rw [←chain,Nat.mod_eq_of_lt j.isLt])
  have ad:SignTreeEntry.cursor l+htL l+htH l=SignTreeEntry.cursor j:=by clear * - l j chain;revert l j;decide +kernel
  rw [after,if_neg (by have:=j.isLt;omega),eq] at a
  exact later b t v a (ad▸pr) (fun i hi=>zero i (by omega)) lim

theorem last (h:Hash)(sk:SecretKey)(r:BitVec 128)(f:Nat)(p:Position): Layer h sk r f p 3 []:=by
  apply stage;intro b t v out
  obtain ⟨⟨pc,sp⟩,pr,_,lim⟩:=out
  exact ⟨t,0,0,Trace.ofSteps (Steps.refl ..),by decide,by decide,pc,sp,pr,lim⟩

theorem four (h:Hash)(sk:SecretKey)(r:BitVec 128)(f:Nat)(p:Position): Layer h sk r f p 0 [1,2,3]:=
  prepend h sk r f p 0 1 [2,3] rfl (prepend h sk r f p 1 2 [3] rfl (prepend h sk r f p 2 3 [] rfl (last h sk r f p)))

end ShrincsGolfCandidate.Sparse2928.SignController
#print axioms ShrincsGolfCandidate.Sparse2928.SignController.four
