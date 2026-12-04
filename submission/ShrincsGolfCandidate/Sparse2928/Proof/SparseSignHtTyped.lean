import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtCrown
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtMeaning
namespace ShrincsGolfCandidate.Sparse2928.SignHtMeaning
open ShrincsGolf OracleComp V3 V3.Requests PublicSign PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
def leaves (h:Hash) (sk:SecretKey) (l:Fin 4) (tree:Word) (i:Nat):Node:=
  loNode (h (Frames.leafRequest l.val i tree (chainRoot h sk l tree i)))
def row (h:Hash) (sk:SecretKey) (l:Fin 4) (tree:Word):Nat→Nat→Node:=
  SignHtReduce.parentRow (fun _=>h) 0 l tree (leaves h sk l tree)
def auth (h:Hash) (sk:SecretKey) (l:Fin 4) (tree:Word) (target:Nat) (start:Nat) : Nat→List Node129
 | 0=>[]
 | n+1=>Frames.asWide (row h sk l tree start ((target/2^start)^^^1)) :: auth h sk l tree target (start+1) n
termination_by n=>n

private theorem evenParent (h:Hash) (l:Fin 4) (tree:Word) (d k:Nat) (a b:Node):
    run h (PublicVerify.parent 2 l.val (2*k) d tree (Frames.asWide a) (Frames.asWide b))=
      Frames.asWide (SignHtPairRound.combine (fun _=>h) 0 k d l tree a b):=by
  simp only [run,PublicVerify.parent,PublicVerify.ordered,Nat.mul_mod_right,if_true,Nat.mul_div_cancel_left _ (by decide : 0<2),
    evalWithAnswerFn_bind,eval_queryH,evalWithAnswerFn_pure];rfl

private theorem sem (h:Hash) (sk:SecretKey) (l:Fin 4) (tree:Word) (target:Nat) (size:target<2^htH l)
    (remaining start:Nat) (height:start+remaining=htH l) (tab:Table)
    (atSite:∀ i,i<2^remaining→tab i=Frames.asWide (row h sk l tree start i)):
    run h (merkle 2 l.val tree start remaining (target/2^start) tab)=
      (Frames.asWide (row h sk l tree (htH l) 0), auth h sk l tree target start remaining):=by
  induction remaining generalizing start tab with
  | zero =>
    have depth:start=htH l:=by omega
    change (tab 0,[])=_;rw [atSite 0 (by decide),depth];simp [auth]
  | succ n ih =>
    let next(j:Fin (2^n)):=run h (PublicVerify.parent 2 l.val (2*j.val) start tree (tab (2*j.val)) (tab (2*j.val+1)))
    have fk :∀ j:Fin (2^n),next j=Frames.asWide (row h sk l tree (start+1) j.val):=by
      intro j;have lt:=j.isLt;dsimp [next];rw [atSite _ (by rw [pow_succ];omega),atSite _ (by rw [pow_succ];omega)];exact evenParent ..
    have more:=ih (start+1) (by omega) (extend zero next) (fun i hi=>(dif_pos hi).trans (fk ⟨i,hi⟩))
    have position:target/2^start/2=target/2^(start+1):=by rw [Nat.div_div_eq_div_mul,pow_succ]
    have sid : (target/2^start)^^^1<2^(n+1):=by
      apply Nat.xor_lt_two_pow
      · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        rw [←Nat.pow_add,show n+1+start=htH l by omega];exact size
      · exact Nat.one_lt_pow (by omega) (by decide)
    simp only [run,merkle,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather]
    change ((run h (merkle 2 l.val tree (start+1) n (target/2^start/2) (extend zero next))).1,
      tab ((target/2^start)^^^1)::(run h (merkle 2 l.val tree (start+1) n (target/2^start/2) (extend zero next))).2)=_
    rw [position,more,atSite _ sid];simp only [auth]

theorem result (h:Hash) (sk:SecretKey) (l:Fin 4) (tree:Word) (target:Nat) (ds:Fin (htL l)→Nat) (size:target<2^htH l):
    run h (htTree sk l target tree ds)=(Frames.asWide (row h sk l tree (htH l) 0),
      List.ofFn (chainOpen h sk l tree target ds)++auth h sk l tree target 0 (htH l)):=by
  rw [eval_htTree h sk l tree target ds size]
  have same:=sem h sk l tree target size (htH l) 0 (by omega) (leafTable h sk l tree) (fun i hi=>dif_pos hi)
  simp only [pow_zero,Nat.div_one] at same
  rw [same]
end ShrincsGolfCandidate.Sparse2928.SignHtMeaning
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtMeaning.result
