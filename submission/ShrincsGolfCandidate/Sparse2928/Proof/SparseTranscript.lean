import ShrincsGolfCandidate.Sparse2928.Proof.SparseCoordinates
import ShrincsGolfCandidate.Sparse2928.Proof.SparseDisclosures
namespace ShrincsGolfCandidate.Sparse2928.SampleTape
open DigestGate

/-- The uniformly sampled fields after expanding every integer rank into its
fixed-weight, lexicographically indexed guard vector. -/
abbrev Fields := Position × (Fin 4 × Nibble) × MiddleBranches × TerminalBranch ×
  (Fin 10 → Exponents middleShape) × Exponents terminalShape

noncomputable def expand : DigestGate.Coordinates ≃ Fields :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (Equiv.piCongrRight fun _=>RankedWords.middle) RankedWords.terminal))))

noncomputable def decode (x : BitVec 256) := (DigestGate.read x).map expand

noncomputable def fiber (x : Fields) : {v : BitVec 256 // decode v=some x} ≃ Fin DigestGate.copies := by
  apply Equiv.trans _ (DigestGate.coordinateFiber (expand.symm x))
  apply Equiv.subtypeEquivRight
  intro y
  unfold decode
  cases h : DigestGate.read y with
  | none => simp
  | some z => simp [Equiv.eq_symm_apply]

theorem real_words_uniform (x : Fields) :
    Nat.card {v : BitVec 256 // decode v=some x}=9562215499481 := by
  rw [Nat.card_congr (fiber x),Nat.card_fin]
  rfl

def recent (initial : Fin 4 × Nibble) (branches : MiddleBranches) : Rounds → Nibble :=
  Fin.cases initial.2 branches

def owner (initial : Fin 4 × Nibble) (branches : MiddleBranches) : Rounds → Owner :=
  Fin.cases (Owner.initial initial.1 initial.2) fun i=>⟨recent initial branches i.castSucc,branches i⟩

theorem owner_recent (initial : Fin 4 × Nibble) (branches : MiddleBranches) (s : Rounds) :
    (owner initial branches s).recent=recent initial branches s := by
  cases s using Fin.cases <;> rfl

theorem owner_shift (initial : Fin 4 × Nibble) (branches : MiddleBranches) (i : Fin 10) :
    owner initial branches i.succ=(owner initial branches i.castSucc).shift (branches i) := by
  change Owner.mk _ _ = Owner.mk _ _
  rw [owner_recent]

def middleRow (k : Fields) (s : Fin 10) : OpenRow middleShape :=
  ⟨k.1,owner k.2.1 k.2.2.1 s.castSucc,k.2.2.1 s,k.2.2.2.2.1 s⟩

def terminalRow (k : Fields) : OpenRow terminalShape :=
  ⟨k.1,owner k.2.1 k.2.2.1 (Fin.last 10),k.2.2.2.1,k.2.2.2.2.2⟩

def registeredRoute {I : Type*} (prior : I→Fields) (t : Fields) : Prop :=
  (∀ s : Fin 10,∀ j,∃ i,registered s.castSucc (middleRow (prior i) s)
    (requestedAddr s.castSucc (middleRow t s) j) (middleShape.caps j-(middleRow t s).word.val j)) ∧
  (∀ j,∃i,registered (Fin.last 10) (terminalRow (prior i))
    (requestedAddr (Fin.last 10) (terminalRow t) j) (terminalShape.caps j-(terminalRow t).word.val j))

theorem reduced_route {I : Type*} (prior : I→Fields) (t : Fields) : registeredRoute prior t ↔
    (∀ s : Fin 10,∀ j,∃i,(prior i).1=t.1 ∧ (middleRow (prior i) s).owner=(middleRow t s).owner ∧
      priorMeets (middleRow t s) (middleRow (prior i) s) j) ∧
    (∀ j,∃i,(prior i).1=t.1 ∧ (terminalRow (prior i)).owner=(terminalRow t).owner ∧
      priorMeets (terminalRow t) (terminalRow (prior i)) j) := by
  simp only [registeredRoute,registered_iff]
  rfl

end ShrincsGolfCandidate.Sparse2928.SampleTape
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.real_words_uniform
#print axioms ShrincsGolfCandidate.Sparse2928.SampleTape.reduced_route
