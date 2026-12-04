import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperFourRows

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 800000
set_option maxRecDepth 8500

def signedPrefix (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (n : Nat) (hn : n≤4) :=
  run h ((visited n hn).foldlM (step sk t.1) (some
    ⟨(run h (forestSign sk t)).1,(run h (forestSign sk t)).2,fun _=>0⟩))

theorem sign_last (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (n : Nat) (hn : n<4)
    (a : Acc) (e : signedPrefix h sk t (n+1) hn=some a) :
    ∃ old,signedPrefix h sk t n (by omega)=some old ∧ run h (upperSign sk t.1 ⟨n,hn⟩ old)=some a := by
  simp only [signedPrefix,visited_succ,List.foldlM_append,run,evalWithAnswerFn_bind,List.foldlM_cons,List.foldlM_nil,
    evalWithAnswerFn_pure] at e
  change run h (step sk t.1 (signedPrefix h sk t n _) ⟨n,hn⟩)=some a at e
  cases prev:signedPrefix h sk t n (by omega) with
  | none=>rw [prev] at e;cases e
  | some old=>rw [prev] at e;exact ⟨old,rfl,e⟩

def signQuery (p : Position) (l : Fin 4) (a : Acc) := fun c=>_root_.Sparse2928.wordQ l (rowLeaf p l) c (rowTree p l) (flatten a.current)
def assembled (h : Hash) (sk : SecretKey) (pos : Position) (l : Fin 4) (a : Acc) (c : Nat) (d : Fin (htL l)→Nat) : Acc :=
  let y:=run h (htTree sk l (rowLeaf pos l) (rowTree pos l) d)
  ⟨y.1,a.nodes++y.2,Function.update a.counters l c⟩

theorem sign_parts (h : Hash) (sk : SecretKey) (pos : Position) (l : Fin 4) (old a : Acc)
    (e : run h (upperSign sk pos l old)=some a) :
    ∃ c d,run h (search (signQuery pos l old) (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)=some (c,d) ∧
      a=assembled h sk pos l old c d := by
  simp only [run,upperSign,evalWithAnswerFn_bind] at e
  cases found:run h (search (signQuery pos l old) (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0) with
  | none=>
    change evalWithAnswerFn h (search (fun c=>_root_.Sparse2928.wordQ l (pos.val/2^(_root_.Sparse2928.layerShift l)%2^htH l) c
      (BitVec.ofNat 64 (pos.val/2^(_root_.Sparse2928.layerShift l)/2^htH l)) (flatten old.current))
      (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)=_ at found
    rw [found] at e;contradiction
  | some v=>
    obtain ⟨c,d⟩:=v
    change evalWithAnswerFn h (search (fun c=>_root_.Sparse2928.wordQ l (pos.val/2^(_root_.Sparse2928.layerShift l)%2^htH l) c
      (BitVec.ofNat 64 (pos.val/2^(_root_.Sparse2928.layerShift l)/2^htH l)) (flatten old.current))
      (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)=_ at found
    rw [found] at e
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,Option.some.injEq] at e
    exact ⟨c,d,rfl,e.symm⟩

def Carries (p : Wire.Decoded) (a : Acc) (n : Nat) : Prop :=
  (∀ j : Fin 180,j.val<a.nodes.length→p.nodes j=a.nodes.getD j.val zero) ∧
  ∀ l : Fin 4,l.val<n→counter p l=a.counters l

theorem carries_old (h : Hash) (sk : SecretKey) (pos : Position) (p : Wire.Decoded) (l : Fin 4) (a : Acc)
    (c : Nat) (d : Fin (htL l)→Nat) (all : Carries p (assembled h sk pos l a c d) (l.val+1)) :
    Carries p a l.val := by
  let ys:=(run h (htTree sk l (rowLeaf pos l) (rowTree pos l) d)).2
  constructor
  · intro j hj
    have total:j.val<(a.nodes++ys).length:=by rw [List.length_append];omega
    exact (all.1 j total).trans (List.getD_append _ _ _ _ hj)
  · intro k small
    exact (all.2 k (by omega)).trans (Function.update_of_ne (by intro eq;subst k;omega) _ _)

theorem from_row_bytes (h : Hash) (sk : SecretKey) (p : Wire.Decoded) (l : Fin 4) (t : Word) (i : Nat)
    (si : i<2^htH l) (d : Fin (htL l)→Nat)
    (vals : ∀ j : Fin (htL l+htH l),p.nodes ⟨htStart l+j.val,by have:=htEnd l;omega⟩=
      (run h (htTree sk l i t d)).2.getD j.val zero) :
    fromWire p l=genuine h sk l t i d := by
  have tree:=eval_htTree h sk l t i d si
  have v:(fromWire p l).values=chainOpen h sk l t i d:=by
    funext k
    have eq:=vals ⟨k.val,by omega⟩
    rw [tree,List.getD_append _ _ _ _ (by simpa only [List.length_ofFn] using k.isLt)] at eq
    simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,k.isLt,dif_pos,Option.getD_some] at eq
    exact eq
  have a:(fromWire p l).path=(genuine h sk l t i d).path:=by
    funext k
    have eq:=vals ⟨htL l+k.val,by omega⟩
    rw [tree,List.getD_append_right _ _ _ _ (by simp)] at eq
    simpa only [List.length_ofFn,Nat.add_sub_cancel_left,Nat.add_assoc,fromWire,genuine,honestPath] using eq
  cases ef:fromWire p l with
  | mk left right=>
    rw [ef] at v a
    exact congrArg₂ (Opening.mk (l:=l)) v a

theorem honest_canonical (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (n : Nat) (hn : n≤4)
    (a : Acc) (ok : signedPrefix h sk t n hn=some a) (p : Wire.Decoded) (wire : Carries p a n) :
    CanonicalRows h sk p t (run h (forest t p)) n := by
  induction n generalizing a with
  | zero=>intro l low;omega
  | succ n ih=>
    let l : Fin 4:=⟨n,hn⟩
    obtain ⟨old,prior,current⟩:=sign_last h sk t n hn a ok
    obtain ⟨c,d,hit,assembledRow⟩:=sign_parts h sk t.1 l old a current
    subst a
    have oldBytes:=carries_old h sk t.1 p l old c d wire
    have prev:=ih (by omega) old prior oldBytes
    have earlier:=folded_sign h sk t n (by omega) old prior
    have posRoot : flatten old.current=signedRoot h sk l (rowTree t.1 l) (rowLeaf t.1 l) := by
      unfold signedRoot
      rw [show rowIndex l (rowTree t.1 l) (rowLeaf t.1 l)=_ from actual_index l t.1]
      exact before_root h sk t l old prior
    have qs : signQuery t.1 l old=canonicalWire h sk l (rowTree t.1 l) (rowLeaf t.1 l) := by
      unfold signQuery canonicalWire;rw [posRoot]
    have stored:counter p l=c:=(wire.2 l (by change n<n+1;omega)).trans (Function.update_self _ _ _)
    have first : signedQuery h sk l (rowTree t.1 l) (rowLeaf t.1 l)=some (activeWord p l (rowIx t.1 l) old.current) := by
      have fc:=search_ctr h (signQuery t.1 l old) (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0
      rw [hit] at fc
      dsimp only [signedQuery];rw [←qs,←fc]
      change some (_root_.Sparse2928.wordQ l _ c _ _)=some (_root_.Sparse2928.wordQ l _ (counter p l) _ _)
      rw [stored]
      rfl
    have valid:= (found h _ _ _ 0 c d hit).2.2
    have rd:readDigits l (wordAnswer h p l (rowIx t.1 l) old.current)=some d:=by
      unfold wordAnswer;rw [stored];exact valid
    have si:rowLeaf t.1 l<2^htH l:=Nat.mod_lt _ (by positivity)
    have size:old.nodes.length=htStart l:=earlier.size.trans (offsets l).1
    let y:=run h (htTree sk l (rowLeaf t.1 l) (rowTree t.1 l) d)
    have len:y.2.length=htL l+htH l:=ht_proof_length h sk l _ _ d si
    have portion (j : Fin (htL l+htH l)) : p.nodes ⟨htStart l+j.val,by have:=htEnd l;omega⟩=y.2.getD j.val zero := by
      let z : Fin 180:=⟨htStart l+j.val,by have:=htEnd l;omega⟩
      have eq:=wire.1 z (by change htStart l+j.val<(old.nodes++y.2).length;rw [List.length_append,size,len];omega)
      change _=(old.nodes++y.2).getD (htStart l+j.val) zero at eq
      rwa [List.getD_append_right _ _ _ _ (by omega),size,Nat.add_sub_cancel_left] at eq
    intro j bound
    by_cases eq:j.val=n
    · obtain rfl : j=l:=Fin.ext eq
      exact ⟨old.current,earlier.replay p oldBytes.1 oldBytes.2,first,d,rd,from_row_bytes h sk p l _ _ si d portion⟩
    · exact prev j (by omega)

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.honest_canonical
