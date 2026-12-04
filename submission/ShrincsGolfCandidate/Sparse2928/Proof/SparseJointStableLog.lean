import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointDigestStep
import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointWordStable
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.BlindCore V3.SparseBlindGame PublicSign PublicVerify
open V3.SecPlanting (Words)
open V3.SecTransfer (extend)
set_option maxHeartbeats 300000
set_option maxRecDepth 9000
set_option exponentiation.threshold 525
attribute [local irreducible] PublicSign.sign JointSecurity.hybrid

/-- Replaying an already issued per-message row preserves the exact public
signature, even if every other digest cell in the finite completion changes. -/
theorem row_signature_stable (sk : SecretKey) (lw : LowerWords) (uw : UpperWords) (normal : Hash)
    (E : Finset Query) (m : Message) (r : SparseAdvance.Row)
    (s₁ s₂ : SparseAdvance.State) (coh₁ : SparseAdvance.Coherent s₁) (coh₂ : SparseAdvance.Coherent s₂)
    (m₁ m₂ : QueryCache HashSpec) (inv₁ : JointOpening.DigestMemo sk m₁ s₁)
    (inv₂ : JointOpening.DigestMemo sk m₂ s₂) (w₁ w₂ : Words E)
    (a : s₁.signed m=some r) (b : s₂.signed m=some r) :
    let base:=hybrid (Frames.seed sk) lw uw normal
    run (splitHash sk base (extend E m₁ w₁)) (sign sk m)=
      run (splitHash sk base (extend E m₂ w₂)) (sign sk m) := by
  intro base
  let g:=jointLow lw uw
  let seen:=stored g (asPast []) []
  have ok:=start_coherent g normal
  have sound : Sound g seen:=ok.1.seen
  have sync : Synchronized (asPast []) [] seen:=ok.2
  have old:=eager_reply sk lw uw normal E m₁ w₁ s₁ coh₁ inv₁ m r a ([],[]) seen sound sync false
  have new:=eager_reply sk lw uw normal E m₂ w₂ s₂ coh₂ inv₂ m r b ([],[]) seen sound sync false
  have pureEq:=old.symm.trans new
  have inj {α : Type} (a b : α) (eq : (pure a : ProbComp α)=pure b) : a=b := by
    have mem : a∈support (pure a : ProbComp α):=by simp only [mem_support_pure_iff]
    rw [eq] at mem
    simpa only [mem_support_pure_iff] using mem
  have pair:=inj _ _ pureEq
  exact congrArg (fun z : Signed × (Record Site × Bool)=>z.1.1) pair

theorem publickey_stable (sk : SecretKey) (lw : LowerWords) (uw : UpperWords) (normal : Hash)
    (digest : Hash) :
    run (splitHash sk (hybrid (Frames.seed sk) lw uw normal) digest) (PublicKeygen.keygen sk)=
      issuedPublicKey (stored (jointLow lw uw) (asPast []) []) := by
  rw [←hybrid_split]
  exact (key_from_record lw uw _ sk ([],[])).symm

theorem table_stable (sk : SecretKey) (lw : LowerWords) (uw : UpperWords) (normal : Hash)
    (d₁ d₂ : Hash) :
    let base:=hybrid (Frames.seed sk) lw uw normal
    UpperSecurity.signedTable (splitHash sk base d₁) sk=UpperSecurity.signedTable (splitHash sk base d₂) sk := by
  intro base
  let a:=splitHash sk base d₁
  let b:=splitHash sk base d₂
  have same : JointWord.AgreeWords a b := by
    intro q tag
    have no : ¬V3.SparseSignedCache.DigestRegion sk q := by
      rintro (hit|⟨m,rfl⟩)
      · omega
      · have :=V3.SparseSignedCache.private_tag sk m;omega
    simp only [a,b,splitHash,if_neg no]
  funext l t i
  rw [UpperSecurity.signedTable_eq,UpperSecurity.signedTable_eq]
  have roots : UpperSecurity.signedRoot a sk l t i=UpperSecurity.signedRoot b sk l t i := by
    change UpperSecurity.signedRoot (splitHash sk (hybrid (Frames.seed sk) lw uw normal) d₁) sk l t i=_
    dsimp only [b,base]
    rw [←hybrid_split,←hybrid_split]
    apply JointWord.physical_roots
  have queries:=JointWord.signed_query_congr a b sk l t i roots same
  change (UpperSecurity.signedQuery a sk l t i).map a=(UpperSecurity.signedQuery b sk l t i).map b
  rw [queries]
  cases got : UpperSecurity.signedQuery b sk l t i with
  | none=>rfl
  | some q=>
    unfold UpperSecurity.signedQuery at got
    obtain ⟨c,_,rfl⟩:=Option.map_eq_some_iff.mp got
    exact congrArg some (same _ (_root_.Sparse2928.word_domain ..).1)

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.row_signature_stable
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.table_stable
