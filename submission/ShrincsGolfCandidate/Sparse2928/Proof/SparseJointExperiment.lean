import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointTerminal
import ShrincsGolfCandidate.Sparse2928.Proof.SparseKeygenComplete
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist V3.Requests PublicSign PublicVerify
open V3.SecTransfer V3.SecPlanting
open scoped ENNReal
set_option maxHeartbeats 290000
set_option maxRecDepth 11000
set_option exponentiation.threshold 520
attribute [local irreducible] Submission.run PublicSign.sign PublicVerify.verify PublicKeygen.keygen footprint count

noncomputable def entries (h : Hash) : Entries Images.sizes
  | .keygen,sk => (some (run h (PublicKeygen.keygen sk)),364031)
  | .sign,(sk,m) => (run h (sign sk m),calls h (sign sk m))
  | .verify,(m,pk,s) => (run h (verify m pk s),calls h (verify m pk s))

structure NativeSigningVerification : Prop where
  signResult (h : Hash) (sk : SecretKey) (m : Message) :
    (run h (Images.submission.run .sign (sk,m))).output=run h (sign sk m)
  signCalls (h : Hash) (sk : SecretKey) (m : Message) :
    calls h (sign sk m)≤calls h (Images.submission.run .sign (sk,m))
  verifyResult (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Signature) :
    (run h (Images.submission.run .verify (m,pk,s))).output=run h (verify m pk s)
  verifyCalls (h : Hash) (m : Message) (pk : PublicKey) (s : Wire.Signature) :
    calls h (verify m pk s)≤calls h (Images.submission.run .verify (m,pk,s))

theorem native_entries (ref : NativeSigningVerification) (h : Hash) :
    EntryRefines h Images.submission (entries h) := by
  intro p i
  cases p with
  | keygen=>
    have e:=KeygenComplete.summary h i
    exact ⟨e.1,ge_of_eq e.2.2.1⟩
  | sign=>
    obtain ⟨sk,m⟩:=i; dsimp only [entries];exact ⟨ref.signResult h sk m,ref.signCalls h sk m⟩
  | verify=>
    obtain ⟨m,pk,sg⟩:=i;dsimp only [entries];exact ⟨ref.verifyResult h m pk sg,ref.verifyCalls h m pk sg⟩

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

theorem physical_planted (ref : NativeSigningVerification) (a : Adversary Images.sizes) (extra : Finset Query) (Q : Nat) :
    Pr[fun z=>z.1=true ∧ z.2≤Q | Images.submission.securityExperiment a]≤
      Pr[fun z=>z.1=true ∧ z.2≤Q | withPlanting a extra] := by
  refine (idealExperiment_dom Images.submission entries (native_entries ref) a (UpperSecurity.plantFootprint ∪ extra) Q).trans_eq ?_
  rw [←probEvent_evalSPMF,ideal_planted,probEvent_evalSPMF]

theorem below_keygen (ref : NativeSigningVerification) (a : Adversary Images.sizes) (Q : Nat) (small : Q<364031) :
    Pr[fun z=>z.1=true ∧ z.2≤Q | Images.submission.securityExperiment a]=0 := by
  apply le_antisymm _ zero_le
  refine (idealExperiment_dom Images.submission entries (native_entries ref) a ∅ Q).trans ?_
  unfold idealExperiment
  rw [probEvent_bind_eq_expectedValue]
  refine (expectedValue_mono _ (fun _=>le_of_eq (probEvent_eq_zero_iff.mpr ?_))).trans_eq (by simp [expectedValue])
  intro r hr win
  exact (not_le_of_gt small) ((specGame_keygen_cost _ _ a 364031 (fun _=>le_rfl) r hr).trans win.2)

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.physical_planted
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.below_keygen
