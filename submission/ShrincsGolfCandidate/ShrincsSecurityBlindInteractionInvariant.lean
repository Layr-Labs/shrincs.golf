import ShrincsGolfCandidate.ShrincsSecurityBlindSigningInvariant
/-! Successful interactions respect the lifetime tape on every signing prefix. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindInteractionInvariant
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityExposure ShrincsSecurityBlindTerminalLaws
open ShrincsSecurityBlindSigningInvariant (Inv)
open ShrincsSecurityStatePaths (Path bind_iff mapped)
open ShrincsSecurityExposureRows (Input Log)
open ShrincsSecurityFinalTable (rows root signature)
open ShrincsSecurityBlindExposure (State)
open ShrincsSecurityRowCache (Tape)
open ShrincsSecurityHonestSplit (Answer)
open ShrincsSecurityCircuitLabels (Half)
set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 550000
variable {g hi : Half} {f : Answer} {key : SecretKey} {tape : Tape}

private theorem one (q : Input.Domain) (s t : State) (z : Input.Range q × Log)
    (inv : Inv g tape s) (bound : (rows t).length≤tape.length) (hit : Path (Core g hi f key) ((handlers q).run) s z t) : Inv g tape t := by
  cases q with
  | inl q =>
    change Path _ ((fun val => (val,([] : Log))) <$> forward q) s z t at hit
    obtain ⟨y,hy,_⟩ := (mapped _ _ _ _ _ _).mp hit; exact ShrincsSecurityBlindSigningInvariant.forward q inv hy
  | inr m =>
    change Path _ ((signing m).run) s z t at hit
    rw [signing,QueryImpl.run_withLogging_apply,bind_iff] at hit; obtain ⟨_,u,hs,hend⟩ := hit
    obtain ⟨rfl,rfl⟩ := hend; obtain ⟨_,hy,_⟩ := (mapped _ _ _ _ _ _).mp hs
    exact ShrincsSecurityBlindSigningInvariant.signed m inv bound hy

theorem interaction {α : Type} (a : OracleComp Input α) (s t : State) (z : α × Log)
    (inv : Inv g tape s) (bound : (rows t).length≤tape.length) (hit : Path (Core g hi f key) ((simulateQ handlers a).run) s z t) : Inv g tape t := by
  induction a using OracleComp.inductionOn generalizing s z with
  | pure val => obtain ⟨rfl,rfl⟩ := hit; exact inv
  | query_bind q k ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,WriterT.run_bind] at hit
    rw [bind_iff] at hit; obtain ⟨v,mid,here,rest⟩ := hit
    obtain ⟨w,tail,rfl⟩ := (mapped _ _ _ _ _ _).mp rest
    obtain ⟨last,hrows,_⟩ := ShrincsSecurityExposureRows.interaction _ rows (root g) (signature g) (row_laws g hi f key) (k v.1) mid t w tail
    have hb : (rows mid).length≤tape.length := by rw [hrows,List.length_append] at bound; omega
    exact ih v.1 mid w (one q s mid v inv hb here) tail
end ShrincsGolfCandidate.ShrincsSecurityBlindInteractionInvariant
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindInteractionInvariant.interaction
