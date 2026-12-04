import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointTerminal
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSaltGame
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenComplete
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests PublicSign PublicVerify
open V3.SecTransfer V3.SecPlanting
open scoped ENNReal
set_option maxHeartbeats 290000
set_option maxRecDepth 11000
set_option exponentiation.threshold 520
attribute [local irreducible] Submission.run PublicSign.sign PublicVerify.verify PublicKeygen.keygen footprint count

structure NativeSigningVerification : Prop where
  keyResult (h : Hash) (sk : SecretKey) :
    (run h (Images.publicSubmission.run .keygen sk)).output=some (run h (PublicKeygen.keygen sk))
  keyCalls (h : Hash) (sk : SecretKey) :
    364031≤calls h (Images.publicSubmission.run .keygen sk)
  signResult (h : Hash) (sk : SecretKey) (m : Message) :
    (run h (Images.publicSubmission.run .sign (sk,m))).output=(run h (sign sk m)).map Wire.compact
  signCalls (h : Hash) (sk : SecretKey) (m : Message) :
    calls h (sign sk m)≤calls h (Images.publicSubmission.run .sign (sk,m))
  verifyResult (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Public) :
    (run h (Images.publicSubmission.run .verify (m,pk,s))).output=run h (verify m pk (Wire.widen s))
  verifyCalls (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Public) :
    calls h (verify m pk (Wire.widen s))≤calls h (Images.publicSubmission.run .verify (m,pk,s))

theorem native_entries (ref : NativeSigningVerification) (h : Hash) :
    EntryRefines h Images.publicSubmission (publicEntries h) := by
  intro p i
  cases p with
  | keygen=>exact ⟨ref.keyResult h i,ref.keyCalls h i⟩
  | sign=>
    obtain ⟨sk,m⟩:=i; dsimp only [publicEntries];exact ⟨ref.signResult h sk m,ref.signCalls h sk m⟩
  | verify=>
    obtain ⟨m,pk,sg⟩:=i;dsimp only [publicEntries];exact ⟨ref.verifyResult h m pk sg,ref.verifyCalls h m pk sg⟩

noncomputable def fullSet (a : Adversary Images.sizes) (extra : Finset Query) :=
  footprint (count (Images.submission.game a) 0) ∪ (UpperSecurity.plantFootprint ∪ extra)

noncomputable def withPlanting (a : Adversary Images.sizes) (extra : Finset Query) : ProbComp (Bool×Nat) := do
  let sk←$ᵗ SecretKey
  let u←$ᵗ UpperWords
  let l←$ᵗ LowerWords
  let residual←$ᵗ Words (fullSet a extra)
  let h:=hybrid (Frames.seed sk) l u (extend (fullSet a extra) ∅ residual)
  (specGameWithKey h (entries h) a sk).run 0

open private tableDraw from ShrincsGolfCandidate.V3.SecTransfer in
theorem ideal_planted (a : Adversary Images.sizes) (extra : Finset Query) :
    𝒮[idealExperiment Images.submission entries a (UpperSecurity.plantFootprint ∪ extra)]=𝒮[withPlanting a extra] := by
  let E:=fullSet a extra
  let evaluate (sk : SecretKey) (h : Hash):=(specGameWithKey h (entries h) a sk).run 0
  have sub : UpperSecurity.plantFootprint⊆E:=by
    change UpperSecurity.plantFootprint⊆_ ∪ (UpperSecurity.plantFootprint ∪ extra)
    exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  unfold idealExperiment withPlanting
  simp only [tableDraw]
  trans 𝒮[(($ᵗ Words E) >>= fun z=>($ᵗ SecretKey) >>= fun sk=>evaluate sk (extend E ∅ z))]
  · apply evalSPMF_bind_congr'
    intro z
    exact congrArg evalSPMF (specGame_run_key (extend E ∅ z) (entries _) a 0)
  rw [evalSPMF_bind_bind_swap]
  exact evalSPMF_bind_congr' _ fun sk=>uniform (Frames.seed sk) E sub (evaluate sk)

/-- The oracle coordinates the transmitted-format game can touch. -/
noncomputable def publicFootprint (a : Adversary Images.publicSizes) : Finset Query :=
  footprint (count (Images.publicSubmission.game a) 0)

open private tableDraw from ShrincsGolfCandidate.V3.SecTransfer in
/-- The transmitted-format ideal experiment is the planted internal-format experiment of the lifted
    adversary, over one and the same finite table domain. -/
theorem public_planted (a : Adversary Images.publicSizes) (extra : Finset Query) :
    𝒮[idealExperiment Images.publicSubmission publicEntries a
        (footprint (count (Images.submission.game (liftAdversary a)) 0) ∪ (UpperSecurity.plantFootprint ∪ extra))]=
      𝒮[withPlanting (liftAdversary a) (publicFootprint a ∪ extra)] := by
  let b:=liftAdversary a
  let E:=fullSet b (publicFootprint a ∪ extra)
  let evaluate (sk : SecretKey) (h : Hash):=(specGameWithKey h (entries h) b sk).run 0
  have sub : UpperSecurity.plantFootprint⊆E:=by
    change UpperSecurity.plantFootprint⊆_ ∪ (UpperSecurity.plantFootprint ∪ _)
    exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  have same : footprint (count (Images.publicSubmission.game a) 0) ∪
      (footprint (count (Images.submission.game b) 0) ∪ (UpperSecurity.plantFootprint ∪ extra))=E := by
    change publicFootprint a ∪ (footprint (count (Images.submission.game b) 0) ∪ (UpperSecurity.plantFootprint ∪ extra))=
      footprint (count (Images.submission.game b) 0) ∪ (UpperSecurity.plantFootprint ∪ (publicFootprint a ∪ extra))
    rw [Finset.union_left_comm (publicFootprint a),Finset.union_left_comm (publicFootprint a)]
  have key : ∀ D : Finset Query,D=E→
      𝒮[($ᵗ Words D) >>= fun z=>(specGame (extend D ∅ z) (publicEntries (extend D ∅ z)) a).run 0]=
        𝒮[withPlanting b (publicFootprint a ∪ extra)] := by
    intro D eq
    subst eq
    unfold withPlanting
    trans 𝒮[(($ᵗ Words E) >>= fun z=>($ᵗ SecretKey) >>= fun sk=>evaluate sk (extend E ∅ z))]
    · apply evalSPMF_bind_congr'
      intro z
      exact congrArg evalSPMF ((fixed (extend E ∅ z) a 0).trans (specGame_run_key (extend E ∅ z) (entries _) b 0))
    rw [evalSPMF_bind_bind_swap]
    exact evalSPMF_bind_congr' _ fun sk=>uniform (Frames.seed sk) E sub (evaluate sk)
  unfold idealExperiment
  simp only [tableDraw]
  exact key _ same

theorem physical_planted (ref : NativeSigningVerification) (a : Adversary Images.publicSizes) (extra : Finset Query) (Q : Nat) :
    Pr[fun z=>z.1=true ∧ z.2≤Q | Images.publicSubmission.securityExperiment a]≤
      Pr[fun z=>z.1=true ∧ z.2≤Q | withPlanting (liftAdversary a) (publicFootprint a ∪ extra)] := by
  refine (idealExperiment_dom Images.publicSubmission publicEntries (native_entries ref) a
    (footprint (count (Images.submission.game (liftAdversary a)) 0) ∪ (UpperSecurity.plantFootprint ∪ extra)) Q).trans_eq ?_
  rw [←probEvent_evalSPMF,public_planted,probEvent_evalSPMF]

theorem below_keygen (ref : NativeSigningVerification) (a : Adversary Images.publicSizes) (Q : Nat) (small : Q<364031) :
    Pr[fun z=>z.1=true ∧ z.2≤Q | Images.publicSubmission.securityExperiment a]=0 := by
  apply le_antisymm _ zero_le
  refine (idealExperiment_dom Images.publicSubmission publicEntries (native_entries ref) a ∅ Q).trans ?_
  unfold idealExperiment
  rw [probEvent_bind_eq_expectedValue]
  refine (expectedValue_mono _ (fun _=>le_of_eq (probEvent_eq_zero_iff.mpr ?_))).trans_eq (by simp [expectedValue])
  intro r hr win
  exact (not_le_of_gt small) ((specGame_keygen_cost _ _ a 364031 (fun _=>le_rfl) r hr).trans win.2)

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.physical_planted
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.below_keygen
