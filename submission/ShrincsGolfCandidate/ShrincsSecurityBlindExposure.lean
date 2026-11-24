import ShrincsGolfCandidate.ShrincsSecurityFixedShadow
import ShrincsGolfCandidate.ShrincsSecurityBlindFresh
import ShrincsGolfCandidate.ShrincsSecurityHonestLabels
import ShrincsGolfCandidate.ShrincsSecurityReadProgram

/-! The complete cheap-cut candidate as a selective-disclosure program. Both
adversary queries and final verifier calls share the same memoized public hash. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindExposure
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityHashSites (Source)
open ShrincsSecurityBlindRates (Blind)
open ShrincsSecurityBlindFresh (Tracks)
open ShrincsSecurityReifiedTape (Shadow setRow)
open ShrincsSecurityLifetimeTape (Row draw)
open ShrincsSecurityExposure (Disclosure Exposed ExposedProgram HonestSpec)
open ShrincsSecurityDigestGame (Marked)
open ShrincsSecurityLabelAccess (ask)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000
set_option linter.constructorNameAsVariable false

abbrev Program := ShrincsSecurityBlindHandler.Program
abbrev RawState := ShrincsSecurityBlindHandler.State

/-- The public transcript is retained even for an early cutoff. The origin of
each Hmsg coordinate is distinguished by the sampled rows and first public reads. -/
structure State where
  shadow : Shadow
  engine : RawState
  keyHit : Bool
  probes : List Query
  signed : List ((ShrincsSha2.Node × Message) × Row)
  freshDigests : List (Query × BitVec 256)

def initial (tape : List Row) : State := ⟨⟨∅,tape,false⟩,ShrincsSecurityBlindHandler.initial,false,[],[],[]⟩

def coin (n : unifSpec.Domain) : Program (unifSpec.Range n) := query (spec:=Blind Source) (.inl (.inl (.inl n)))
def coins {α : Type} (p : ProbComp α) : Program α := simulateQ coin p

abbrev labels := ShrincsSecurityWireDisclosure.code

def disclose (d : Disclosure) (st : State) : Program (HonestSpec.Range d × State) := do
  let x ← ShrincsSecurityReadProgram.run (labels d) st.engine
  pure (x.1,{st with engine:=x.2})

/-- The shadow takes priority over residual Hmsg draws. Signing-row reads
aren't public probes and never add a fresh external digest to the record. -/
noncomputable def raw (hi : Half) (log : Bool) (q : Query) (st : State) : Program (BitVec 256 × State) :=
  let keep := ShrincsSecurityShadowRead.watch (.inl q)
  let seen := if keep then st.shadow.table (.inl q) else none
  let probes := if log then q::st.probes else st.probes
  match seen with
  | some v => pure (v,{st with probes:=probes})
  | none => do
    let (v,e) ← ShrincsSecurityBlindHandler.request hi q st.engine
    let tab := if keep then st.shadow.table.cacheQuery (.inl q) v else st.shadow.table
    let fresh := if log && keep then (q,v)::st.freshDigests else st.freshDigests
    pure (v,{st with shadow:={st.shadow with table:=tab},engine:=e,probes:=probes,freshDigests:=fresh})

noncomputable def row (hi : Half) (key : ShrincsSha2.Node × Message) (st : State) : Program (Row × State) :=
  match st.shadow.table (.inr (.inr key.2)) with
  | some r => do
    let (d,s) ← raw hi false (ShrincsSecurityDigestPrior.request key.1 key.2 r) st
    pure ((r,d),{s with signed:=(key,(r,d))::s.signed})
  | none =>
    let accept (v : Row) (rest : List Row) := (v,{st with shadow:=setRow st.shadow key v rest,signed:=(key,v)::st.signed})
    match st.shadow.tape with
    | r::rs => pure (accept r rs)
    | [] => (fun r => accept r []) <$> coins draw

noncomputable def marked (hi : Half) (key : SecretKey) : QueryImpl Marked (StateT State Program)
  | .inl (.inl n) => fun st => do let v ← coin n; pure (v,st)
  | .inl (.inr (.inl q)) => fun st => raw hi true q {st with keyHit:=st.keyHit || ShrincsPrivateEncoding.guessesKey key (.inl q)}
  | .inl (.inr (.inr _)) => fun st => pure ((0 : BitVec 256),st)
  | .inr pair => row hi pair

noncomputable def handle (hi : Half) (key : SecretKey) : QueryImpl Exposed (StateT State Program)
  | .inl q => marked hi key q
  | .inr d => disclose d

def charge : Exposed.Domain → Nat | .inl q => ShrincsSecurityDigestBudget.charge q | .inr d => ShrincsSecurityExposureRelax.chargeDisclosure d

noncomputable def run {α : Type} (hi : Half) (key : SecretKey) (p : ExposedProgram α) (b : Nat) (st : State) : Program (Option α × State) :=
  (simulateQ (handle hi key) (ShrincsQueryCutoff.cut charge p b)).run st

private theorem cb {α β : Type} {p : Program α} {k : α → Program β} {c : ShrincsSecurityBlindFresh.Cache} {Q : α → ShrincsSecurityBlindFresh.Cache → Prop}
    (post : β → ShrincsSecurityBlindFresh.Cache → Prop) (h : Tracks p Q c) (h' : ∀ x c',Q x c' → Tracks (k x) post c') : Tracks (p >>= k) post c :=
  ShrincsSecurityBlindFresh.bind (ShrincsSecurityBlindFresh.mono h h')

private theorem track_coins {α : Type} (p : ProbComp α) (c : ShrincsSecurityBlindFresh.Cache) : Tracks (coins p) (fun _ c' => c'=c) c := by
  induction p using OracleComp.inductionOn with
  | pure v => simp only [coins,simulateQ_pure]; rfl
  | query_bind n k ih =>
    simp only [coins,simulateQ_query_bind]; apply ShrincsSecurityBlindFresh.bind
    change ∀ v, Tracks (coins (k v)) (fun _ c' => c'=c) c
    exact ih

private theorem track_disclose (d : Disclosure) (s : State) : Tracks (disclose d s) (fun z c => z.2.engine.cache=c) s.engine.cache :=
  cb _ (ShrincsSecurityReadProgram.tracks (labels d) s.engine) (fun _ _ h => h)

private theorem track_raw (hi : Half) (logged : Bool) (q : Query) (s : State) : Tracks (raw hi logged q s) (fun z c => z.2.engine.cache=c) s.engine.cache := by
  cases ho : (if ShrincsSecurityShadowRead.watch (.inl q) then s.shadow.table (.inl q) else none) with
  | some v => simp only [raw,ho]; rfl
  | none => simp only [raw,ho]; exact cb _ (ShrincsSecurityBlindFresh.request hi q s.engine) (fun ⟨_,_⟩ _ hc => hc)

attribute [local irreducible] raw ShrincsSecurityDigestPrior.request setRow coins

private theorem track_row (hi : Half) (pq : ShrincsSha2.Node × Message) (s : State) : Tracks (row hi pq s) (fun z c => z.2.engine.cache=c) s.engine.cache := by
  cases hm : s.shadow.table (.inr (.inr pq.2)) with
  | some r => simp only [row,hm]; exact cb (fun z : Row × State => fun c => z.2.engine.cache=c) (track_raw hi false (ShrincsSecurityDigestPrior.request pq.1 pq.2 r) s) (fun ⟨_,_⟩ _ hc => hc)
  | none => cases ht : s.shadow.tape with
    | cons r rs => simp only [row,hm,ht]; rfl
    | nil => simp only [row,hm,ht,map_eq_pure_bind]; exact cb _ (track_coins draw s.engine.cache) (fun _ _ hc => hc.symm)

private theorem track_handle (hi : Half) (key : SecretKey) (q : Exposed.Domain) (s : State) :
    Tracks ((handle hi key q).run s) (fun z c => z.2.engine.cache=c) s.engine.cache := by
  cases q with
  | inr d => exact track_disclose _ _
  | inl w => cases w with
    | inr k => exact track_row ..
    | inl i => cases i with
      | inl coin => exact fun _ => rfl
      | inr request => cases request with
        | inl r => exact track_raw hi true r _
        | inr _ => rfl

theorem tracks {α : Type} (hi : Half) (key : SecretKey) (p : ExposedProgram α) (s : State) :
    Tracks ((simulateQ (handle hi key) p).run s) (fun z c => z.2.engine.cache=c) s.engine.cache := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure v => simp only [simulateQ_pure,StateT.run_pure]; rfl
  | query_bind q k ih =>
    rw [simulateQ_query_bind,StateT.run_bind]; apply cb _ (track_handle hi key q s)
    intro x c hc; rw [←hc]; exact ih _ _

theorem fresh {α : Type} (hi : Half) (key : SecretKey) (p : ExposedProgram α) (b : Nat) (t : List Row) :
    Tracks (run hi key p b (initial t)) (fun _ _ => True) ∅ :=
  ShrincsSecurityBlindFresh.mono (tracks hi key (ShrincsQueryCutoff.cut charge p b) (initial t)) (fun _ _ _ => trivial)

end ShrincsGolfCandidate.ShrincsSecurityBlindExposure
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindExposure.fresh
