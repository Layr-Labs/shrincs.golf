import ShrincsGolfCandidate.ShrincsSecurityTapeMonitor
import ShrincsGolfCandidate.ShrincsSecurityProgramTrace

/-! Mark the candidate's trusted circuit disclosures separately from the
adversary's public requests and every actual final verifier query. -/
namespace ShrincsGolfCandidate.ShrincsSecurityExposure
open ShrincsGolf OracleComp OracleSpec ShrincsPrivateCoupling ShrincsSecurityDigestGame
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

inductive Disclosure
  | keygen
  | root
  | signature (r d : BitVec 256)

def HonestSpec : OracleSpec Disclosure
  | .keygen => PublicKey
  | .root => ShrincsSha2.Node
  | .signature _ _ => ShrincsCompact.Signature

abbrev Exposed := Marked + HonestSpec
abbrev ExposedProgram := OracleComp Exposed

def honest : QueryImpl HonestSpec Program
  | .keygen => raw ShrincsPrivateSigning.keygen
  | .root => raw ShrincsPrivateSigning.root
  | .signature r d => raw (ShrincsSecuritySignerDigest.afterDigest r d)

def expand : QueryImpl Exposed Program := QueryImpl.ofLift Marked Program + honest

def promote {α : Type} (p : Program α) : ExposedProgram α :=
  simulateQ (fun q => (query (spec := Exposed) (.inl q) : ExposedProgram (Marked.Range q))) p

theorem expand_promote {α : Type} (p : Program α) : simulateQ expand (promote p) = p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [promote]
  | query_bind q k ih =>
    simp only [promote,simulateQ_bind]
    change (liftM (Marked.query q) >>= _) = _
    apply bind_congr; exact ih

def sign (m : Message) : ExposedProgram ShrincsCompact.Signature := do
  let root ← query (spec:=Exposed) (.inr .root)
  let row ← query (spec:=Exposed) (.inl (.inr (root,m)))
  query (spec:=Exposed) (.inr (.signature row.1 row.2))

theorem expand_sign (m : Message) : simulateQ expand (sign m) = ShrincsSecurityDigestGame.sign m := by
  simp only [sign,ShrincsSecurityDigestGame.sign,simulateQ_bind,simulateQ_HasQuery_query]
  rfl

def forward : QueryImpl World ExposedProgram := fun q => promote (ShrincsSecurityDigestGame.forward q)
def signing : QueryImpl (SigningSpec ShrincsPrivateGame.sizes) (WriterT (SigningLog ShrincsPrivateGame.sizes) ExposedProgram) :=
  QueryImpl.withLogging fun m => some <$> sign m

def handlers : QueryImpl (World + SigningSpec ShrincsPrivateGame.sizes) (WriterT (SigningLog ShrincsPrivateGame.sizes) ExposedProgram) :=
  forward.liftTarget (WriterT (SigningLog ShrincsPrivateGame.sizes) ExposedProgram) + signing

private theorem handler_eq (q : (World + SigningSpec ShrincsPrivateGame.sizes).Domain) :
    simulateQ expand ((handlers q).run) = (ShrincsSecurityDigestGame.handlers q).run := by
  cases q with
  | inl q => simp [handlers,ShrincsSecurityDigestGame.handlers,QueryImpl.liftTarget,WriterT.run_liftM,forward,expand_promote]
  | inr m =>
    simp only [handlers,ShrincsSecurityDigestGame.handlers,signing,ShrincsSecurityDigestGame.signingOracle,
      QueryImpl.add_apply_inr,QueryImpl.run_withLogging_apply,simulateQ_bind,simulateQ_map,simulateQ_pure]
    rw [expand_sign m]

private theorem interact {α : Type} (a : OracleComp (World + SigningSpec ShrincsPrivateGame.sizes) α) :
    simulateQ expand ((simulateQ handlers a).run) = (simulateQ ShrincsSecurityDigestGame.handlers a).run := by
  induction a using OracleComp.inductionOn with
  | pure v => rfl
  | query_bind q k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,WriterT.run_bind]
    rw [handler_eq]
    apply bind_congr; intro x; rw [simulateQ_map,ih]

def rest (a : Adversary ShrincsPrivateGame.sizes) (pk : PublicKey) : ExposedProgram Bool := do
  let (final, log) ← (simulateQ handlers (a pk)).run
  let some ⟨m,sig⟩ := final | return false
  let accepted ← promote (raw (ShrincsPrivateSigning.verify m pk sig))
  return decide log.WithinLifetime && (accepted && decide (¬ log.Contains m sig))

def game (a : Adversary ShrincsPrivateGame.sizes) : ExposedProgram Bool := do
  let pk ← query (spec:=Exposed) (.inr .keygen)
  rest a pk

theorem expand_game (a : Adversary ShrincsPrivateGame.sizes) : simulateQ expand (game a) = ShrincsSecurityDigestGame.game a := by
  simp only [game,rest,ShrincsSecurityDigestGame.game,simulateQ_bind,simulateQ_HasQuery_query]
  change ((raw ShrincsPrivateSigning.keygen) >>= _) = _
  apply bind_congr; intro pk
  rw [interact]
  apply bind_congr
  rintro ⟨final,log⟩
  cases final with
  | none => rfl
  | some f => cases f; simp only [simulateQ_bind,expand_promote,simulateQ_pure]

/-- Pure table interpretation for honest disclosures. The wire root and wire
signature types match those consumed by the signing log and final verifier. -/
def disclosed (root : ShrincsSha2.Node) (signature : BitVec 256 → BitVec 256 → ShrincsCompact.Signature) :
    (q : Disclosure) → HonestSpec.Range q
  | .keygen => ShrincsBytes.pack root
  | .root => root
  | .signature r d => signature r d

end ShrincsGolfCandidate.ShrincsSecurityExposure
#print axioms ShrincsGolfCandidate.ShrincsSecurityExposure.expand_game
