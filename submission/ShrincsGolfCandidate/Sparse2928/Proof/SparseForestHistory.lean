import ShrincsGolfCandidate.Sparse2928.Proof.SparseLowerScope

namespace ShrincsGolfCandidate.Sparse2928.LowerSecurity
open ShrincsGolf V3.Requests
variable {I J : Type}

/-- The next history contains every earlier successful lower digest. This also
permits repeated digests, prefix tapes and list-backed histories. -/
def HistoryIncludes (old : I → SampleTape.Fields) (next : J → SampleTape.Fields) :=
  ∀i,∃j,next j=old i

theorem chain_mono (old : I → SampleTape.Fields) (next : J → SampleTape.Fields) (inc : HistoryIncludes old next)
    (r : RowRef) (t : Word) (i j k : Nat) : ChainVisible old r t i j k → ChainVisible next r t i j k := by
  rintro ⟨a,ea⟩;obtain ⟨b,eb⟩:=inc a
  exact ⟨b,eb.symm ▸ ea⟩

theorem outer_mono (old : I → SampleTape.Fields) (next : J → SampleTape.Fields) (inc : HistoryIncludes old next)
    (p : Position) (h i : Nat) : OuterVisible old p h i → OuterVisible next p h i := by
  rintro (top|⟨a,ea⟩)
  · exact Or.inl top
  · obtain ⟨b,eb⟩:=inc a;exact Or.inr ⟨b,eb.symm ▸ ea⟩

theorem row_root_mono (old : I → SampleTape.Fields) (next : J → SampleTape.Fields) (inc : HistoryIncludes old next)
    (s : Rounds) (t : Word) : rowRootVisible old s t → rowRootVisible next s t := by
  unfold rowRootVisible
  split
  next=>rintro ⟨p,o,e,m⟩;exact ⟨p,o,e,outer_mono old next inc _ _ _ m⟩
  next=>rintro ⟨a,ea⟩;obtain ⟨b,eb⟩:=inc a;exact ⟨b,eb.symm ▸ ea⟩

theorem visible_mono (old : I → SampleTape.Fields) (next : J → SampleTape.Fields) (inc : HistoryIncludes old next) (s : Site) :
    Visible old s → Visible next s := by
  cases s with
  | seed | step | mix=>exact chain_mono old next inc _ _ _ _ _
  | localTree r t i j=>
    simp only [Visible];split
    next=>rintro ⟨e,v⟩;exact ⟨e,row_root_mono old next inc _ _ v⟩
    next=>exact chain_mono old next inc _ _ _ _ _
  | outer t i j=>rintro ⟨p,e,m⟩;exact ⟨p,e,outer_mono old next inc _ _ _ m⟩

end ShrincsGolfCandidate.Sparse2928.LowerSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.LowerSecurity.visible_mono
