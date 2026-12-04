import ShrincsGolfCandidate.Sparse2928.Proof.SparseBlindLayers
namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open _root_.Sparse2928.Digits
set_option maxHeartbeats 450000
set_option maxRecDepth 6500

noncomputable def startBook (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (hist : List Issued) :
    Option Acc × List Issued :=
  (some ⟨(run h (forestSign sk t)).1,(run h (forestSign sk t)).2,fun _=>0⟩,hist)

noncomputable def historyPrefix (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (hist : List Issued)
    (n : Nat) (hn : n≤4) : Option Acc × List Issued :=
  (visited n hn).foldl (historyStep h sk t.1) (startBook h sk t hist)

theorem history_prefix_acc (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (hist : List Issued)
    (l : Fin 4) : (historyPrefix h sk t hist l.val (by omega)).1=signedPrefix h sk t l.val (by omega) :=
  history_acc h sk t.1 (visited l.val _) _

theorem history_issued (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (l : Fin 4) (a : Acc)
    (reached : signedPrefix h sk t l.val (by omega)=some a) (hist : List Issued)
    (prior : Recorded (signedTable h sk) hist) :
    Recorded (signedTable h sk) (historyStep h sk t.1 (some a,hist) l).2 := by
  let tree:=rowTree t.1 l
  let leaf:=rowLeaf t.1 l
  let q:=signQuery t.1 l a
  let choice:=run h (search q (readDigits l) (_root_.Sparse2928.trialCount (some l)) 0)
  change Recorded (signedTable h sk) (nextRows hist t.1 l choice)
  cases result:choice with
  | none=>exact prior
  | some pair=>
    obtain ⟨c,d⟩:=pair
    have canon : flatten a.current=signedRoot h sk l tree leaf := by
      unfold signedRoot
      rw [show rowIndex l tree leaf=_ from actual_index l t.1]
      exact before_root h sk t l a reached
    have found:=found_issued h (signedRoot h sk) l tree leaf c d (flatten a.current) canon result
    let raw : BitVec 256:=h (q c)
    have hit : readDigits l raw=some d:=(PublicSign.found h q (readDigits l) _ 0 c d result).2.2
    change Recorded (signedTable h sk) (rowIssue l tree leaf d::hist)
    rw [rowIssue_reads l tree leaf d raw hit]
    exact recorded_add _ hist prior l tree leaf raw found.1 found.2.1

theorem history_recorded (h : Hash) (sk : SecretKey) (t : SampleTape.Fields) (hist : List Issued)
    (prior : Recorded (signedTable h sk) hist) (n : Nat) (hn : n≤4) :
    Recorded (signedTable h sk) (historyPrefix h sk t hist n hn).2 := by
  induction n with
  | zero=>exact prior
  | succ n ih=>
    let l : Fin 4:=⟨n,by omega⟩
    let prev:=historyPrefix h sk t hist n (by omega)
    have was : Recorded (signedTable h sk) prev.2:=ih (by omega)
    have head : prev.1=signedPrefix h sk t l.val (by omega):=history_prefix_acc h sk t hist l
    change Recorded _ ((visited (n+1) _).foldl (historyStep h sk t.1) (startBook h sk t hist)).2
    rw [visited_succ,List.foldl_append]
    change Recorded _ (historyStep h sk t.1 prev l).2
    cases old:prev with
    | mk acc hs=>
      rw [old] at head was
      cases acc with
      | none=>exact was
      | some a=>exact history_issued h sk t l a head.symm hs was

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.history_recorded
