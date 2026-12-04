import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointInteraction
namespace ShrincsGolfCandidate.Sparse2928.JointFootprint
open ShrincsGolf OracleComp OracleSpec V3 V3.SecTransfer V3.SecPlanting JointSecurity
set_option maxRecDepth 6500
set_option maxHeartbeats 270000
set_option exponentiation.threshold 525
abbrev GameSpec := Play
abbrev V3Adversary := Adversary Images.sizes
noncomputable def interactionFootprint {α : Type} (p : OracleComp GameSpec α) :
    Finset Query := by
  classical
  exact OracleComp.construct (fun _ => ∅) (fun q _ tail =>
    match q with
    | .inl (.inl _) => Finset.univ.biUnion tail
    | .inl (.inr r) => insert r (Finset.univ.biUnion tail)
    | .inr _ => Finset.univ.biUnion tail) p

set_option backward.isDefEq.respectTransparency true in
def QueryCover {α : Type} (E : Finset Query) (p : OracleComp GameSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ tail =>
    (match q with | .inl (.inr r) => r ∈ E | _ => True) ∧ ∀ x, tail x) p

theorem queryCover_of_footprint {α : Type} (p : OracleComp GameSpec α)
    (E : Finset Query) (covers : interactionFootprint p ⊆ E) : QueryCover E p := by
  classical
  induction p using OracleComp.inductionOn with
  | pure x => trivial
  | query_bind q k ih =>
    simp only [QueryCover, construct_query_bind]
    simp only [interactionFootprint, construct_query_bind] at covers
    rcases q with (⟨coin | r⟩ | msg)
    · exact ⟨trivial, fun x => ih x fun _ mem =>
        covers (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, mem⟩)⟩
    · refine ⟨?_, ?_⟩
      · apply @covers r
        rw [Finset.mem_insert]
        exact Or.inl rfl
      · intro x
        apply ih x
        intro q mem
        apply @covers q
        rw [Finset.mem_insert, Finset.mem_biUnion]
        exact Or.inr ⟨x, Finset.mem_univ x, mem⟩
    · exact ⟨trivial, fun x => ih x fun _ mem =>
        covers (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, mem⟩)⟩

noncomputable def gameFootprint (a : V3Adversary) : Finset Query := by
  classical
  exact Finset.univ.biUnion fun pk => interactionFootprint (proposal a pk)

set_option backward.isDefEq.respectTransparency true in
theorem game_covers (a : V3Adversary) (E : Finset Query) (pk : PublicKey)
    (covers : gameFootprint a ⊆ E) : QueryCover E (proposal a pk) := by
  classical
  apply queryCover_of_footprint
  intro q hq
  apply @covers q
  rw [gameFootprint, Finset.mem_biUnion]
  exact ⟨pk, Finset.mem_univ pk, hq⟩


noncomputable def extra (a : V3Adversary) := structuredQueries ∪ gameFootprint a

theorem public_covered (a : V3Adversary) (pk : PublicKey) : QueryCover (fullSet a (extra a)) (proposal a pk) :=
  game_covers a _ pk (Finset.subset_union_right.trans
    (Finset.subset_union_right.trans Finset.subset_union_right))

theorem signing_covered (a : V3Adversary) : structuredQueries ⊆ fullSet a (extra a) :=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right)
end ShrincsGolfCandidate.Sparse2928.JointFootprint
#print axioms ShrincsGolfCandidate.Sparse2928.JointFootprint.public_covered
