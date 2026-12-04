import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointProjectionCost

namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec JointSecurity V3 V3.Requests V3.BlindCore V3.SparseBlindGame
open _root_.Sparse2928.Digits
set_option maxHeartbeats 340000
set_option maxRecDepth 6500

def rawAddress {D : Type} : (Blind D).Domain → Option Query
  | .inl (.inl (.inr q))=>some q
  | .inr (q,_)=>some q
  | _=>none

def Outside {D : Type} (q : (Blind D).Domain) : Prop :=
  ∀ a,rawAddress q=some a → _root_.Sparse2928.tag a≠3

def Clean {D α : Type} (p : OracleComp (Blind D) α) : Prop :=
  OracleComp.construct (fun _=>True) (fun q _ next=>Outside q ∧ ∀ y,next y) p

theorem clean_bind {D α β : Type} (p : OracleComp (Blind D) α) (f : α → OracleComp (Blind D) β)
    (hp : Clean p) (hf : ∀x,Clean (f x)) : Clean (p >>= f) := by
  induction p using OracleComp.inductionOn with
  | pure x=>rw [pure_bind];exact hf _
  | query_bind q k ih=>
    rw [bind_assoc]
    obtain ⟨outside,nxt⟩:=hp
    exact ⟨outside,fun y=>ih y (nxt y)⟩

theorem disclose_clean {D : Type} [DecidableEq D] (ds : List D) (record : Record D) :
    Clean (discloseAll ds record) := by
  induction ds generalizing record with
  | nil=>trivial
  | cons d ds ih=>
    rw [discloseAll]
    apply clean_bind
    · exact ⟨(fun _ e=>by cases e),fun _=>True.intro⟩
    · exact fun _=>ih _

theorem word_clean {D : Type} (q : Nat→Query) (tag : ∀i,_root_.Sparse2928.tag (q i)=4)
    (l : Fin 4) (fuel start : Nat) : Clean (@UpperSecurity.rawWordSearch D q l fuel start) := by
  induction fuel generalizing start with
  | zero=>trivial
  | succ n ih=>
    rw [UpperSecurity.rawWordSearch,PublicSign.search,simulateQ_bind]
    apply clean_bind
    · change Outside (D:=D) (.inl (.inl (.inr (q start)))) ∧ _
      refine ⟨?_,fun _=>True.intro⟩
      intro a hit
      have eq : q start=a:=Option.some.inj hit
      rw [←eq,tag];decide
    · intro y
      cases e:PublicSign.readDigits l y with
      | none=>exact ih (start+1)
      | some v=>trivial

theorem upper_row_clean (hist : List UpperSecurity.Issued) (pos : Position) (l : Fin 4)
    (a : PublicSign.Acc) (record : Record UpperSecurity.Site) :
    Clean (UpperSecurity.openRow hist pos l a record) := by
  unfold UpperSecurity.openRow
  apply clean_bind _ _ (word_clean _ (fun c=>(_root_.Sparse2928.word_domain ..).1) _ _ _)
  intro out
  cases out with
  | none=>trivial
  | some res=>
    obtain ⟨c,d⟩:=res
    exact clean_bind _ _ (disclose_clean _ _) (fun _=>True.intro)

private theorem next_clean (pos : Position) (l : Fin 4) (b : UpperSecurity.Book) :
    Clean (UpperSecurity.openNext pos b l) := by
  obtain ⟨x,h,r⟩:=b
  cases x with
  | none=>trivial
  | some a=>exact upper_row_clean h pos l a r

private theorem folds_clean (pos : Position) (ls : List (Fin 4)) (b : UpperSecurity.Book) :
    Clean (ls.foldlM (UpperSecurity.openNext pos) b) := by
  induction ls generalizing b with
  | nil=>trivial
  | cons l ls ih=>rw [List.foldlM_cons];exact clean_bind _ _ (next_clean pos l b) ih

private theorem right_clean {L D α : Type} (p : OracleComp (Blind D) α) (ok : Clean p) :
    Clean (simulateQ (rightQueries (L:=L)) p) := by
  induction p using OracleComp.inductionOn with
  | pure x=>trivial
  | query_bind q k ih=>
    rw [simulateQ_bind,simulateQ_spec_query]
    apply clean_bind
    · rcases q with ((w|(d|t))|⟨q,t⟩)
      · cases w <;> exact ⟨ok.1,fun _=>True.intro⟩
      · exact ⟨(fun _ e=>by cases e),fun _=>True.intro⟩
      · exact ⟨(fun _ e=>by cases e),fun _=>True.intro⟩
      · exact ⟨ok.1,fun _=>True.intro⟩
    · exact fun y=>ih y (ok.2 y)

theorem reply_clean (h : Histories) (seen : Record Site) (r : SparseAdvance.Row) :
    Clean (reply h seen r) := by
  unfold reply
  cases selected:rowResult r with
  | none=>trivial
  | some val=>
    obtain ⟨c,t⟩:=val
    rw [openSigned]
    apply clean_bind
    · unfold openForest
      exact clean_bind _ _ (disclose_clean _ _) (fun _=>True.intro)
    · rintro ⟨forest,record⟩
      apply clean_bind
      · exact right_clean _ (folds_clean _ _ _)
      · intro out;trivial

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.reply_clean
