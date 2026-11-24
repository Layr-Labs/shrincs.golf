import ShrincsGolfCandidate.ShrincsSecurityExposureRows
import ShrincsGolfCandidate.ShrincsSecurityGoodVerifier
/-! Reconstruct the exact fixed-hash verifier path from the queries the exposure game issued after the adversary returned. -/
namespace ShrincsGolfCandidate.ShrincsSecurityExposureVerifier
open ShrincsGolf OracleSpec OracleComp ShrincsSecurityStatePaths ShrincsSecurityExposure
open ShrincsSecurityDigestSignature (Node pk)
open ShrincsSecurityGoodVerifier (Good Bits)
open ShrincsSecuritySigningRows (Row positions)
open ShrincsSecurityHashSites (Site low address inputs)
open ShrincsSecurityLabelPolicy (Allowed)
open ShrincsSecurityLabelFields (Read)
open ShrincsSecurityBlindDisclosure (Within)
open ShrincsSecurityBlindHandler (State visible)
open ShrincsSecurityBlindPayload (Sound inspect)
open ShrincsSecurityVerifierFrames (frame)
open ShrincsSecurityCircuitWots (label pub)
open ShrincsSecurityQueryPath (path VerifiedQuery)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000

def liftRaw (q : Query) : ExposedProgram (BitVec 256) := query (spec:=Exposed) (.inl (.inl (.inr (.inl q))))

private theorem embed {α : Type} (p : OracleComp HashSpec α) : promote (ShrincsSecurityDigestGame.raw (ShrincsPrivateSigning.embed p)) = simulateQ liftRaw p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [promote,ShrincsSecurityDigestGame.raw,ShrincsSecurityDigestGame.world,ShrincsPrivateSigning.embed]
  | query_bind q k ih =>
    simp only [promote,ShrincsSecurityDigestGame.raw,ShrincsSecurityDigestGame.world,ShrincsPrivateSigning.embed,simulateQ_bind,simulateQ_HasQuery_query,liftM_bind] at ih ⊢
    apply bind_congr; exact ih

theorem verify_path {σ : Type} (step : Step Exposed σ) (m : Message) (p : PublicKey) (bits : Bits) (s t : σ) (val : Bool) :
    Path step (promote (ShrincsSecurityDigestGame.raw (ShrincsPrivateSigning.verify m p bits))) s val t ↔
    Path (fun q a v b => step (.inl (.inl (.inr (.inl q)))) a v b) (ShrincsRawOracle.verify pub m p bits) s val t := by
  rw [ShrincsPrivateSigning.verify,embed,simulate]
  apply Iff.of_eq; apply congrArg (fun r => Path r (ShrincsRawOracle.verify pub m p bits) s val t)
  funext q a v b; exact propext (query_iff step _ _ _ _)

/-- A single successful verifier step returns the fixed hash answer and the observable witness property. -/
theorem fixed_path {σ α : Type} (step : Step HashSpec σ) (hash : Hash) (I : σ → Prop) (P : Query → Prop)
    (advance : ∀ q a v b, I a → step q a v b → v=hash q ∧ I b ∧ P q) (p : OracleComp HashSpec α) (s t : σ) (x : α)
    (hs : I s) (hp : Path step p s x t) : x=evalWithAnswerFn hash p ∧ I t ∧ ∀ q ∈ path hash p, P q := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure v => obtain ⟨rfl,rfl⟩ := hp; exact ⟨rfl,hs,fun q h => False.elim (List.not_mem_nil h)⟩
  | query_bind q k ih =>
    obtain ⟨v,u,one,rest⟩ := hp; obtain ⟨rfl,hu,hq⟩ := advance q s v u hs one
    obtain ⟨hx,ht,hp⟩ := ih _ u hu rest
    refine ⟨hx,ht,fun r hr => ?_⟩; rcases List.mem_cons.mp hr with rfl | h; exact hq; exact hp _ h

def Observes (hash : Hash) (sk : SecretKey) (rs : List Row) (q : Query) :=
  ∀ v xs, q=frame hash (address v) xs → low (hash q)=label hash (ShrincsCompact.secretSeed sk) v →
    ∃ st : State, Within (Allowed (positions rs) (Read hash sk)) st ∧ Sound (Read hash sk) (visible st) ∧ inspect (visible st) (inputs v) xs=.known

theorem checked {σ : Type} (step : Step Exposed σ) (I : σ → Prop) (hash : Hash) (sk : SecretKey) (rs : List Row) (m : Message) (bits : Bits) (s t : σ) (val : Bool)
    (advance : ∀ q a v b, I a → step (.inl (.inl (.inr (.inl q)))) a v b → v=hash q ∧ I b ∧ Observes hash sk rs q)
    (hs : I s) (hp : Path step (promote (ShrincsSecurityDigestGame.raw (ShrincsPrivateSigning.verify m (pk hash sk) bits))) s val t) :
    val=evalWithAnswerFn hash (ShrincsRawOracle.verify pub m (pk hash sk) bits) ∧ I t ∧ Good hash sk rs m bits := by
  have h := fixed_path _ hash I _ advance _ _ _ val hs ((verify_path step _ _ _ _ _ _).mp hp)
  exact ⟨h.1,h.2.1,fun v xs mem e => h.2.2 _ mem v xs rfl e⟩
end ShrincsGolfCandidate.ShrincsSecurityExposureVerifier
#print axioms ShrincsGolfCandidate.ShrincsSecurityExposureVerifier.checked
