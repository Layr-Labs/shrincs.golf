import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperGenuine
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperCanonical

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SecCodec V3.SparseBlindGame PublicSign PublicVerify
open V3.SecFinish (queryTrace queryTrace_bind_final)
open _root_.Sparse2928.Digits
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

def Guarded (h : Hash) (g : V3.BlindCore.Table Site) (history : List Issued) (calls : List Query) : Prop :=
  ∀ a : Gate,a.admissible → a.query∈calls → OutputHit g a.query a.frame.site (h a.query) →
    ∀ p∈a.frame.inputs, Visible history p.1 ∧ p.2.Matches (g p.1)

theorem guarded_request (g : V3.BlindCore.Table Site) (hi : HighTable Site) (residual : Hash)
    (history : List Issued) (a : Gate) (ok : a.admissible) (s : State Site) (bad : Bool)
    (valid : Coherent registered g residual s) (sync : Synchronized s.seen history)
    (out : (BitVec 256 × State Site) × (V3.BlindCore.Record Site × Bool))
    (step : out∈support ((simulateQ (V3.BlindCore.fixedMonitor g residual)
      (request registered hi a.query s)).run (s.seen,bad))) (clear : out.2.2=false)
    (hit : OutputHit g a.query a.frame.site (reference registered g hi residual a.query)) :
    ∀ p∈a.frame.inputs, Visible history p.1 ∧ p.2.Matches (g p.1) := by
  intro p member
  obtain ⟨v,was,yes⟩:=(registered_no_collision g hi residual a ok s bad valid out step clear hit).2 p member
  have ground:=valid.seen _ _ was
  refine ⟨?_,ground ▸ yes⟩
  by_contra no
  have empty:=(sync _).mpr no
  rw [was] at empty
  contradiction

def Known (g : V3.BlindCore.Table Site) (hist : List Issued) (s : Site) (x : Node129) : Prop :=
  Visible hist s ∧ (fullLabel x).Matches (g s)
def KnownLow (g : V3.BlindCore.Table Site) (hist : List Issued) (s : Site) (x : Node129) : Prop :=
  Visible hist s ∧ (siblingLabel x).Matches (g s)

theorem wide_hit (g : V3.BlindCore.Table Site) (q : Query) (s : Site) (y : BitVec 256) (width : wideOutput q=true)
    (matchLabel : (fullLabel (loNode129 y)).Matches (g s)) : OutputHit g q s y := by
  change (V3.BlindCore.resolveTarget g (.inl (s,wideOutput q))).Hit y
  rw [width]
  change y.extractLsb' 0 129=g s
  change g s=flatten (loNode129 y) at matchLabel
  exact ((flatten_encode _).trans (encodeNode129_loNode129 y)).symm.trans matchLabel.symm

theorem narrow_hit (g : V3.BlindCore.Table Site) (q : Query) (s : Site) (y : BitVec 256) (width : wideOutput q=false)
    (matchLabel : (siblingLabel (Frames.asWide (loNode y))).Matches (g s)) : OutputHit g q s y := by
  change (V3.BlindCore.resolveTarget g (.inl (s,wideOutput q))).Hit y
  rw [width]
  change y.extractLsb' 0 128=(g s).extractLsb' 0 128
  change (g s).extractLsb' 0 128=encodeNode (loNode y) at matchLabel
  exact (encodeNode_loNode y).symm.trans matchLabel.symm

def chainPos (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32) (k : Nat) :=
  chainAt l t i j ⟨k%128,Nat.mod_lt _ (by decide)⟩

theorem chainPos_small (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32) (k : Nat) (hk : k<128) :
    chainPos l t i j k=chainAt l t i j ⟨k,hk⟩ := by
  apply congrArg (chainAt l t i j);exact Fin.ext (Nat.mod_eq_of_lt hk)

theorem chainPos_succ (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin 32) (k : Nat) (hk : k+1<128) :
    chainPos l t i j (k+1)=.link l t i j ⟨k,by omega⟩ := by
  rw [chainPos_small _ _ _ _ _ hk]
  have ne : (⟨k+1,hk⟩ : Fin 128)≠0 := fun e=>by have:=congrArg Fin.val e;change k+1=0 at this;omega
  simp only [chainAt,if_neg ne,Nat.add_one_sub_one]

theorem chainPos_tip (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin (htL l)) :
    chainPos l t i (lane l j) (htW l-1)=endSite l t i j := by
  have w:= (range_width l).2.1
  have h:= (stepBound l).1
  rw [show htW l-1=(htW l-2)+1 by omega,chainPos_succ _ _ _ _ _ (by omega)]
  rfl

theorem walk_back (h : Hash) (g : V3.BlindCore.Table Site) (hist : List Issued) (calls : List Query)
    (guarded : Guarded h g hist calls) (l : Fin 4) (t : Word) (i : Fin 4096) (j : Fin (htL l))
    (si : i.val<2^htH l) (n k : Nat) (x : Node129) (bound : k+n≤htW l-1)
    (here : ∀ q∈queryTrace h (walk 0 l i j.val t k x n),q∈calls)
    (endKnown : Known g hist (chainPos l t i (lane l j) (k+n)) (Frames.walk h 0 l i j.val t k x n)) :
    Known g hist (chainPos l t i (lane l j) k) x := by
  induction n generalizing k x with
  | zero=>exact endKnown
  | succ n ih=>
    let req:=Frames.stepRequest 0 l i j.val k t x
    let next:=loNode129 (h req)
    have w:=(stepBound l).1
    have hk:k+1<128:=by omega
    let v : Fin 128:=⟨k,by omega⟩
    let a:=Gate.step l t i (lane l j) v x
    have yes:a.admissible:=⟨si,j.isLt,by change k<htW l-1;omega⟩
    have todo (q) (mq : q∈queryTrace h (walk 0 l i j.val t (k+1) next n)) : q∈calls := by
      apply here
      rw [walk,queryTrace_bind_final,trace_query,eval_queryH,List.singleton_append]
      exact List.mem_cons_of_mem _ mq
    have goal : Known g hist (chainPos l t i (lane l j) ((k+1)+n))
        (Frames.walk h 0 l i j.val t (k+1) next n) := by
      rw [show (k+1)+n=k+(n+1) by omega];exact endKnown
    have known:=ih (k+1) next (by omega) todo goal
    rw [chainPos_succ l t i (lane l j) k hk] at known
    have hq:a.query∈calls:=by
      apply here
      rw [walk,queryTrace_bind_final,trace_query,List.singleton_append]
      exact List.mem_cons_self ..
    have hit:=wide_hit g a.query a.frame.site (h a.query) (step_width l t i (lane l j) v x) known.2
    rw [chainPos_small _ _ _ _ _ (by omega)]
    exact guarded a yes hq hit _ (List.mem_cons_self ..)

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.walk_back
