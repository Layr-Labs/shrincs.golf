import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointReplyDomains

namespace ShrincsGolfCandidate.Sparse2928.JointCost
open ShrincsGolf OracleComp OracleSpec JointSecurity V3 V3.Requests V3.BlindCore V3.SparseBlindGame
open _root_.Sparse2928.Digits
set_option maxHeartbeats 340000
set_option maxRecDepth 6500

/-- All possible answers lead only to raw word challenges or unconditional disclosures. -/
def SignOnlyQuery {D:Type} : (Blind D).Domain→Prop
  | .inl (.inl (.inr q)) => _root_.Sparse2928.tag q=4
  | .inl (.inr (.inl _)) => True
  | _ => False

def SignOnly {D α : Type} (p : OracleComp (Blind D) α) : Prop :=
  OracleComp.construct (fun _=>True) (fun q _ next=>SignOnlyQuery q ∧ ∀ y,next y) p

theorem signOnly_bind {D α β : Type} (p : OracleComp (Blind D) α) (f : α → OracleComp (Blind D) β)
    (hp : SignOnly p) (hf : ∀x,SignOnly (f x)) : SignOnly (p >>= f) := by
  induction p using OracleComp.inductionOn with
  | pure x=>rw [pure_bind];exact hf _
  | query_bind q k ih=>
    rw [bind_assoc]
    obtain ⟨outside,nxt⟩:=hp
    exact ⟨outside,fun y=>ih y (nxt y)⟩

theorem disclose_signOnly {D : Type} [DecidableEq D] (ds : List D) (record : Record D) :
    SignOnly (discloseAll ds record) := by
  induction ds generalizing record with
  | nil=>trivial
  | cons d ds ih=>
    rw [discloseAll]
    apply signOnly_bind
    · exact ⟨True.intro,fun _=>True.intro⟩
    · exact fun _=>ih _

theorem word_signOnly {D : Type} (q : Nat→Query) (tag : ∀i,_root_.Sparse2928.tag (q i)=4)
    (l : Fin 4) (fuel start : Nat) : SignOnly (@UpperSecurity.rawWordSearch D q l fuel start) := by
  induction fuel generalizing start with
  | zero=>trivial
  | succ n ih=>
    rw [UpperSecurity.rawWordSearch,PublicSign.search,simulateQ_bind]
    apply signOnly_bind
    · change SignOnlyQuery (D:=D) (.inl (.inl (.inr (q start)))) ∧ _
      exact ⟨tag start,fun _=>True.intro⟩
    · intro y
      cases e:PublicSign.readDigits l y with
      | none=>exact ih (start+1)
      | some v=>trivial

theorem upper_row_signOnly (hist : List UpperSecurity.Issued) (pos : Position) (l : Fin 4)
    (a : PublicSign.Acc) (record : Record UpperSecurity.Site) :
    SignOnly (UpperSecurity.openRow hist pos l a record) := by
  unfold UpperSecurity.openRow
  apply signOnly_bind _ _ (word_signOnly _ (fun c=>(_root_.Sparse2928.word_domain ..).1) _ _ _)
  intro out
  cases out with
  | none=>trivial
  | some res=>
    obtain ⟨c,d⟩:=res
    exact signOnly_bind _ _ (disclose_signOnly _ _) (fun _=>True.intro)

private theorem next_signOnly (pos : Position) (l : Fin 4) (b : UpperSecurity.Book) :
    SignOnly (UpperSecurity.openNext pos b l) := by
  obtain ⟨x,h,r⟩:=b
  cases x with
  | none=>trivial
  | some a=>exact upper_row_signOnly h pos l a r

private theorem folds_signOnly (pos : Position) (ls : List (Fin 4)) (b : UpperSecurity.Book) :
    SignOnly (ls.foldlM (UpperSecurity.openNext pos) b) := by
  induction ls generalizing b with
  | nil=>trivial
  | cons l ls ih=>rw [List.foldlM_cons];exact signOnly_bind _ _ (next_signOnly pos l b) ih

private theorem right_signOnly {L D α : Type} (p : OracleComp (Blind D) α) (ok : SignOnly p) :
    SignOnly (simulateQ (rightQueries (L:=L)) p) := by
  induction p using OracleComp.inductionOn with
  | pure x=>trivial
  | query_bind q k ih=>
    rw [simulateQ_bind,simulateQ_spec_query]
    apply signOnly_bind
    · rcases q with ((w|(d|t))|⟨q,t⟩)
      · cases w <;> exact ⟨ok.1,fun _=>True.intro⟩
      · exact ⟨ok.1,fun _=>True.intro⟩
      · exact False.elim ok.1
      · exact False.elim ok.1
    · exact fun y=>ih y (ok.2 y)

theorem reply_signOnly (h : Histories) (seen : Record Site) (r : SparseAdvance.Row) :
    SignOnly (reply h seen r) := by
  unfold reply
  cases selected:rowResult r with
  | none=>trivial
  | some val=>
    obtain ⟨c,t⟩:=val
    rw [openSigned]
    apply signOnly_bind
    · unfold openForest
      exact signOnly_bind _ _ (disclose_signOnly _ _) (fun _=>True.intro)
    · rintro ⟨forest,record⟩
      apply signOnly_bind
      · exact right_signOnly _ (folds_signOnly _ _ _)
      · intro out;trivial

theorem start_signOnly : SignOnly startDisclosure:=disclose_signOnly _ _

end ShrincsGolfCandidate.Sparse2928.JointCost
#print axioms ShrincsGolfCandidate.Sparse2928.JointCost.reply_signOnly
