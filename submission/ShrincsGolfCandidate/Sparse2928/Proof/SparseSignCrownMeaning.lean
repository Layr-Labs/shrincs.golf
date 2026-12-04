import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignCrownReduce
import ShrincsGolfCandidate.Sparse2928.Proof.SparseMerkleReplay
namespace ShrincsGolfCandidate.Sparse2928.SignCrownMeaning
open ShrincsGolf OracleComp V3 V3.Requests PublicSign PublicVerify SignCrownReduce
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
def auth (h:Hash) (off:Nat) (addr:Word) (old:Table) (target:Nat) (start:Nat):Nat→List Node129
  | 0=>[]
  | n+1=>row (fun _=>h) off addr old start ((target/2^start)^^^1)::auth h off addr old target (start+1) n
termination_by n=>n
private theorem evenParent (h:Hash) (off:Nat) (addr:Word) (n j:Nat) (a b:Node129):
    PublicSign.run h (PublicVerify.parent 6 0 (2*j) n addr a b)=combine (fun _=>h) off addr j n a b:=by
  simp only [PublicSign.run,PublicVerify.parent,PublicVerify.ordered,Nat.mul_mod_right,if_true,Nat.mul_div_cancel_left _ (by decide:0<2),
    evalWithAnswerFn_bind,eval_queryH,evalWithAnswerFn_pure];rfl

private theorem project (h:Hash) (off:Nat) (addr:Word) (old:Table) (target:Fin 64)
    (n level:Nat) (depth:level+n=6) (tab:Table)
    (eqv:∀i,i<2^n→tab i=row (fun _=>h) off addr old level i):
    PublicSign.run h (merkle 6 0 addr level n (target.val/2^level) tab)=
    (row (fun _=>h) off addr old 6 0, auth h off addr old target.val level n):=by
  induction n generalizing level tab with
  | zero=>
    have endLevel:level=6:=by omega
    change (tab 0,[])=_;rw [eqv 0 (by decide),endLevel];simp [auth]
  | succ n ih=>
    let next(j:Fin (2^n)):=PublicSign.run h (PublicVerify.parent 6 0 (2*j.val) level addr (tab (2*j.val)) (tab (2*j.val+1)))
    have step:∀j:Fin (2^n),next j=row (fun _=>h) off addr old (level+1) j.val:=by
      intro j;have lt:=j.isLt;dsimp [next];rw [eqv _ (by rw [pow_succ];omega),eqv _ (by rw [pow_succ];omega)];exact evenParent h (off+offset level) addr level j.val _ _
    have more:=ih (level+1) (by omega) (extend zero next) (fun i hi=>(dif_pos hi).trans (step ⟨i,hi⟩))
    have pos:target.val/2^level/2=target.val/2^(level+1):=by rw [Nat.div_div_eq_div_mul,pow_succ]
    have bound:(target.val/2^level)^^^1<2^(n+1):=by
      apply Nat.xor_lt_two_pow
      · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr;rw [←Nat.pow_add,show n+1+level=6 by omega];exact target.isLt
      · exact Nat.one_lt_pow (by omega) (by decide)
    simp only [PublicSign.run,merkle,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather]
    change ((PublicSign.run h (merkle 6 0 addr (level+1) n (target.val/2^level/2) (extend zero next))).1,
      tab ((target.val/2^level)^^^1)::(PublicSign.run h (merkle 6 0 addr (level+1) n (target.val/2^level/2) (extend zero next))).2)=_
    rw [pos,more,eqv _ bound];simp only [auth]

theorem result (h:Hash) (off:Nat) (addr:Word) (old:Table) (target:Fin 64):
    PublicSign.run h (merkle 6 0 addr 0 6 target.val old)=
    (row (fun _=>h) off addr old 6 0, auth h off addr old target.val 0 6):=by
  simpa only [pow_zero,Nat.div_one] using project h off addr old target 6 0 rfl old (fun _ _=>rfl)

theorem value (h:Hash) (off:Nat) (addr:Word) (old:Table) (target:Fin 64) (i:Fin 6):
    (auth h off addr old target.val 0 6).getD i.val zero =
    row (fun _=>h) off addr old i.val (SignCrownAuth.sibling target i):=by fin_cases i <;> simp [auth,SignCrownAuth.sibling,List.getD]
theorem size (h:Hash) (off:Nat) (addr:Word) (old:Table) (target:Fin 64):(auth h off addr old target.val 0 6).length=6:=by simp [auth]
end ShrincsGolfCandidate.Sparse2928.SignCrownMeaning
#print axioms ShrincsGolfCandidate.Sparse2928.SignCrownMeaning.result
