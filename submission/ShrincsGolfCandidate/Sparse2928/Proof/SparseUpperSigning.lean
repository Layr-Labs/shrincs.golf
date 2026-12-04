import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperHistory

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp V3.Requests PublicSign PublicVerify
open _root_.Sparse2928.Digits
set_option maxHeartbeats 700000

def rowIndex (l : Fin 4) (t : Word) (i : Nat) : Fin (_root_.Sparse2928.layerPositions l) :=
  ⟨(i+2^htH l*t.toNat)%_root_.Sparse2928.layerPositions l,Nat.mod_lt _ (by unfold _root_.Sparse2928.layerPositions;positivity)⟩

theorem actual_index (l : Fin 4) (p : Position) :
    let x:=(_root_.Sparse2928.layerIndex l p).val
    rowIndex l (BitVec.ofNat 64 (x/2^htH l)) (x%2^htH l)=_root_.Sparse2928.layerIndex l p := by
  dsimp only
  let x:=(_root_.Sparse2928.layerIndex l p).val
  have small := (_root_.Sparse2928.layerIndex l p).isLt
  change x<_root_.Sparse2928.layerPositions l at small
  have cap := (show ∀ s: Fin 4, _root_.Sparse2928.layerPositions s≤2^64 by decide) l
  have fit : x/2^htH l<2^64 := lt_of_le_of_lt (Nat.div_le_self _ _) (small.trans_le cap)
  apply Fin.ext
  change (x%2^htH l+2^htH l*(BitVec.ofNat 64 (x/2^htH l)).toNat)%_root_.Sparse2928.layerPositions l=x
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,Nat.mod_add_div,Nat.mod_eq_of_lt small]

noncomputable def signedRoot (h : Hash) (sk : SecretKey) (l : Fin 4) (t : Word) (i : Nat) :=
  roots (_root_.Sparse2928.residual h) sk l (rowIndex l t i)

noncomputable def signedTable (h : Hash) (sk : SecretKey) : WordTable := firstAt h (signedRoot h sk)

/-- Whenever an actual successful upper signing step is reached, its exact
counter hashes to the unique word stored at that physical address. -/
theorem actual_issue (h : Hash) (sk : SecretKey) (route : SampleTape.Fields) (l : Fin 4) (a out : Acc)
    (reached : run h ((visited l.val (by omega)).foldlM (step sk route.1) (some
      ⟨(run h (forestSign sk route)).1,(run h (forestSign sk route)).2,fun _=>0⟩))=some a)
    (success : run h (upperSign sk route.1 l a)=some out) :
    let ix:=(_root_.Sparse2928.layerIndex l route.1).val
    let i:=ix%2^htH l
    let t:=BitVec.ofNat 64 (ix/2^htH l)
    let raw:=h (_root_.Sparse2928.wordQ l i (out.counters l) t (flatten a.current))
    signedTable h sk l t i=some raw ∧ wotsAccept l (raw.extractLsb' 0 64) (raw.extractLsb' 64 64)=true := by
  let ix:=(_root_.Sparse2928.layerIndex l route.1).val
  let i:=ix%2^htH l
  let t:=BitVec.ofNat 64 (ix/2^htH l)
  let q := fun c=>_root_.Sparse2928.wordQ l i c t (flatten a.current)
  let tries:=search q (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0
  have canonical : flatten a.current=signedRoot h sk l t i := by
    rw [signedRoot,actual_index];exact before_root h sk route l a reached
  have runStep (c : Nat) (ds : Fin (htL l)→Nat) (e : run h tries=some (c,ds)) :
      out.counters l=c := by
    simp only [run,upperSign,evalWithAnswerFn_bind] at success
    dsimp only [run,tries,q,i,t,ix,_root_.Sparse2928.layerIndex] at e
    rw [e] at success
    simp only [evalWithAnswerFn_bind,evalWithAnswerFn_pure,Option.some.injEq] at success
    rw [←success]
    exact Function.update_self l c a.counters
  cases e:run h tries with
  | none =>
    simp only [run,upperSign,evalWithAnswerFn_bind] at success
    dsimp only [run,tries,q,i,t,ix,_root_.Sparse2928.layerIndex] at e
    rw [e] at success
    contradiction
  | some value =>
    obtain ⟨c,ds⟩:=value
    have valid:=found_issued h (signedRoot h sk) l t i c ds (flatten a.current) canonical e
    change signedTable h sk l t i=some (h (q (out.counters l))) ∧ _
    rw [runStep c ds e]
    exact ⟨valid.1,valid.2.1⟩

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.actual_issue
