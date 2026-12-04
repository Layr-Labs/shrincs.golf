import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointExperiment
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests
open V3.SecTransfer V3.SecPlanting V3.SparseSignedCache
set_option maxHeartbeats 320000
set_option maxRecDepth 5000
attribute [local instance] Classical.propDecidable

noncomputable def splitHash (sk : SecretKey) (ordinary digest : Hash) : Hash :=
  fun q=>if DigestRegion sk q then digest q else ordinary q

theorem reference_local {D : Type} [DecidableEq D] (f : Query→Option (V3.SecBlindGame.Frame D))
    (lo : V3.BlindCore.Table D) (hi : V3.SecBlindGame.HighTable D) (a b : Hash) (q : Query)
    (eq : @Eq (BitVec 256) (a q) (b q)) :
    @Eq (BitVec 256) (V3.SecBlindGame.reference f lo hi a q) (V3.SecBlindGame.reference f lo hi b q) := by
  simp only [V3.SecBlindGame.reference,eq]

theorem hybrid_local (k : Node) (l : LowerWords) (u : UpperWords) (a b : Hash) (q : Query)
    (eq : @Eq (BitVec 256) (a q) (b q)) :
    @Eq (BitVec 256) (hybrid k l u a q) (hybrid k l u b q) :=
  reference_local _ _ _ _ _ _ (reference_local _ _ _ _ _ _ eq)

theorem region_ordinary (sk : SecretKey) (q : Query) (d : DigestRegion sk q) :
    _root_.Sparse2928.tag q≠0 ∧ _root_.Sparse2928.tag q≠1 := by
  rcases d with e|⟨m,rfl⟩
  · omega
  · have := private_tag sk m;omega

theorem hybrid_split (sk : SecretKey) (l : LowerWords) (u : UpperWords) (a b : Hash) :
    hybrid (Frames.seed sk) l u (splitHash sk a b)=splitHash sk (hybrid (Frames.seed sk) l u a) b := by
  funext q
  by_cases inside:DigestRegion sk q
  · obtain ⟨h0,h1⟩:=region_ordinary sk q inside
    rw [hybrid_off _ _ _ _ _ h0 h1];simp [splitHash,inside]
  · have raw : @Eq (BitVec 256) (splitHash sk a b q) (a q):=if_neg inside
    exact (hybrid_local _ _ _ _ _ _ raw).trans (if_neg inside).symm

noncomputable def mix (sk : SecretKey) (E : Finset Query) (a b : Words E) : Words E :=
  fun q=>if decide (DigestRegion sk q.val) then b q else a q

theorem split_extend (sk : SecretKey) (E : Finset Query) (a b : Words E) :
    extend E ∅ (mix sk E a b)=splitHash sk (extend E ∅ a) (extend E ∅ b) := by
  classical
  funext q
  by_cases inside:DigestRegion sk q <;> by_cases mem:q∈E <;>
    simp [extend,splitHash,mix,inside,mem]

noncomputable def separatedRun (a : Adversary Images.sizes) (extra : Finset Query) : ProbComp (Bool×Nat) := do
  let sk←$ᵗ SecretKey
  let u←$ᵗ UpperWords
  let l←$ᵗ LowerWords
  let normal←$ᵗ Words (fullSet a extra)
  let digest←$ᵗ Words (fullSet a extra)
  let h:=splitHash sk (hybrid (Frames.seed sk) l u (extend (fullSet a extra) ∅ normal))
    (extend (fullSet a extra) ∅ digest)
  (specGameWithKey h (entries h) a sk).run 0

theorem separated_law (a : Adversary Images.sizes) (extra : Finset Query) :
    𝒮[withPlanting a extra]=𝒮[separatedRun a extra] := by
  unfold withPlanting separatedRun
  apply evalSPMF_bind_congr';intro sk
  apply evalSPMF_bind_congr';intro u
  apply evalSPMF_bind_congr';intro l
  let E:=fullSet a extra
  let f (z : Words E):=
    let h:=hybrid (Frames.seed sk) l u (extend E ∅ z)
    (specGameWithKey h (entries h) a sk).run 0
  have law:=V3.SecPlantedTransfer.mix_uniform (fun i : E=>decide (DigestRegion sk i.val)) f
  refine law.symm.trans ?_
  apply evalSPMF_bind_congr';intro n
  apply evalSPMF_bind_congr';intro d
  change 𝒮[f (mix sk E n d)]=_
  unfold f
  rw [split_extend,hybrid_split]

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.separated_law
