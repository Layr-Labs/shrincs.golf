import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperAnchors
import ShrincsGolfCandidate.Sparse2928.Proof.SparseUpperRowBytes

namespace ShrincsGolfCandidate.Sparse2928.UpperSecurity
open ShrincsGolf OracleComp OracleSpec V3.Requests V3.SparseBlindGame V3.SecCodec PublicVerify PublicSign
open V3.SecFinish (queryTrace queryTrace_bind_final)
open _root_.Sparse2928.Digits
set_option maxHeartbeats 900000
set_option maxRecDepth 8400

def verifyPrefix (p : Wire.Decoded) (t : SampleTape.Fields) (x : Node129) (n : Nat) (hn : n≤4) :=
  (visited n hn).foldlM (vstep p t) (some x)

theorem prefix_succ (p : Wire.Decoded) (t : SampleTape.Fields) (x : Node129) (n : Nat) (hn : n+1≤4) :
    verifyPrefix p t x (n+1) hn=verifyPrefix p t x n (by omega) >>= fun s=>vstep p t s ⟨n,by omega⟩ := by
  simp only [verifyPrefix,visited_succ,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,bind_pure]

theorem prefix_last (h : Hash) (p : Wire.Decoded) (t : SampleTape.Fields) (x y : Node129) (n : Nat) (hn : n<4)
    (succ : run h (verifyPrefix p t x (n+1) hn)=some y) :
    let l : Fin 4:=⟨n,hn⟩
    ∃ prev,run h (verifyPrefix p t x n (by omega))=some prev ∧ run h (upper p l (rowIx t.1 l) prev)=some y ∧
      queryTrace h (verifyPrefix p t x (n+1) hn)=queryTrace h (verifyPrefix p t x n (by omega)) ++
        queryTrace h (upper p l (rowIx t.1 l) prev) := by
  rw [prefix_succ] at succ ⊢
  simp only [run,evalWithAnswerFn_bind] at succ
  cases eq:run h (verifyPrefix p t x n (by omega)) with
  | none=>
    change evalWithAnswerFn h (verifyPrefix p t x n _)=none at eq
    rw [eq] at succ;cases succ
  | some prev=>
    change evalWithAnswerFn h (verifyPrefix p t x n _)=some prev at eq
    rw [eq] at succ
    exact ⟨prev,rfl,succ,by rw [queryTrace_bind_final,eq];rfl⟩

def WordThreat (h : Hash) (sk : SecretKey) (q : Query) : Prop :=
  ∃ (l : Fin 4) (t : Word) (i c : Nat) (x : BitVec 129),i<4096 ∧ c<2^24 ∧
    _root_.Sparse2928.wordQ l i c t x=q ∧ DigestCollision h sk l t i q

def CanonicalRows (h : Hash) (sk : SecretKey) (p : Wire.Decoded) (t : SampleTape.Fields) (x : Node129) (n : Nat) : Prop :=
  ∀ l : Fin 4,l.val<n → ∃ prev,run h (verifyPrefix p t x l.val (by omega))=some prev ∧
    signedQuery h sk l (rowTree t.1 l) (rowLeaf t.1 l)=some (activeWord p l (rowIx t.1 l) prev) ∧
    ∃ d,readDigits l (wordAnswer h p l (rowIx t.1 l) prev)=some d ∧
      fromWire p l=genuine h sk l (rowTree t.1 l) (rowLeaf t.1 l) d

theorem active_called (h : Hash) (p : Wire.Decoded) (l : Fin 4) (i : Nat) (x : Node129) :
    activeWord p l i x∈queryTrace h (upper p l i x) := by
  rw [upper,queryTrace_bind_final,trace_query,List.singleton_append]
  exact List.mem_cons_self ..

theorem authentic_layers (w : V3.SecPlanting.Words Site) (base : Hash) (sk : SecretKey)
    (hist : List Issued) (calls : List Query)
    (p : Wire.Decoded) (t : SampleTape.Fields) (x : Node129)
    (n : Nat) (hn : n<4) (out : Node129)
    (guarded : Guarded (plantRef (Frames.seed sk) w base) (lowTable w) hist calls)
    (recorded : Recorded (signedTable (plantRef (Frames.seed sk) w base) sk) hist)
    (clean : ∀ q∈calls,¬WordThreat (plantRef (Frames.seed sk) w base) sk q)
    (reaches : run (plantRef (Frames.seed sk) w base) (verifyPrefix p t x (n+1) hn)=some out)
    (every : ∀ q∈queryTrace (plantRef (Frames.seed sk) w base) (verifyPrefix p t x (n+1) hn),q∈calls)
    (root : MatchesLow (lowTable w) (nodePos ⟨n,hn⟩ (rowTree t.1 ⟨n,hn⟩) 0 (htH ⟨n,hn⟩)) out) :
    let h:=plantRef (Frames.seed sk) w base
    x=(run h (forestSign sk t)).1 ∧ CanonicalRows h sk p t x (n+1) := by
  let h:=plantRef (Frames.seed sk) w base
  induction n using Nat.strong_induction_on generalizing out with
  | h n ih =>
    let l : Fin 4:=⟨n,hn⟩
    obtain ⟨prev,before,finish,trace⟩:=prefix_last h p t x out n hn reaches
    have has (q) (m:q∈queryTrace h (upper p l (rowIx t.1 l) prev)) : q∈calls := by
      apply every;rw [trace];exact List.mem_append_right _ m
    have row:=row_reconstruct h (lowTable w) hist calls guarded sk recorded p l (rowIx t.1 l) prev out finish has root
    let q:=activeWord p l (rowIx t.1 l) prev
    have canonical : flatten prev=signedRoot h sk l (rowTree t.1 l) (rowLeaf t.1 l) ∧
        signedQuery h sk l (rowTree t.1 l) (rowLeaf t.1 l)=some q := by
      rcases row with valid|collision
      · exact valid
      · have invalid:=clean q (has q (active_called h p l _ prev))
        exact False.elim (invalid ⟨l,rowTree t.1 l,rowLeaf t.1 l,counter p l,flatten prev,
          (Nat.mod_lt _ (by positivity)).trans_le (stepBound l).2.2,counter_small p l,rfl,collision⟩)
    have old : x=(run h (forestSign sk t)).1 ∧ CanonicalRows h sk p t x n := by
      cases n with
      | zero=>
        have eq:x=prev:=Option.some.inj before
        exact ⟨eq.trans (root_word_injective (canonical.1.trans (bottom_root h sk t))),fun j impossible=>by omega⟩
      | succ k=>
        let previous : Fin 4:=⟨k,by omega⟩
        have anchor:=preceding_root w base sk t.1 previous (by omega)
        have exactRoot : prev=atNode w previous (rowTree t.1 previous) 0 (htH previous) :=
          root_word_injective (canonical.1.trans anchor)
        have oldRoot : MatchesLow (lowTable w) (nodePos previous (rowTree t.1 previous) 0 (htH previous)) prev :=
          exactRoot ▸ root_match w previous (rowTree t.1 previous)
        exact ih k (by omega) (by omega) prev before (fun q m=>every q (trace ▸ List.mem_append_left _ m)) oldRoot
    refine ⟨old.1,fun j hj=>?_⟩
    by_cases e : j.val=n
    · obtain rfl : j=l:=Fin.ext e
      exact ⟨prev,before,canonical.2,row_bytes w base sk hist calls p l (rowIx t.1 l) prev out h rfl guarded finish has root⟩
    · exact old.2 j (by omega)

end ShrincsGolfCandidate.Sparse2928.UpperSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.UpperSecurity.authentic_layers
