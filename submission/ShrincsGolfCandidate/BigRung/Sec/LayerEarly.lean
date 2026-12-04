import ShrincsGolfCandidate.BigRung.Sec.LayerEarlyPublic
import ShrincsGolfCandidate.BigRung.SecBase.OracleExt

namespace ShrincsGolfCandidate.BigRung.Sec.LayerEarly

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open PrivateCoupling (SplitWorld Cache ordinary)
open PrivateEncoding (Input PrivateInput)
open TapeSearch TapeDigest TapeSplit LayerDigest LayerStatements
open SecBase.OracleEmbedding (shared)
open SecBase.OracleExt (fixed shared_ext)

set_option backward.isDefEq.respectTransparency false

variable {A : Type}

private def track (upd : SplitWorld.Domain → A → A) :
    QueryImpl SplitWorld (StateT A (OracleComp SplitWorld)) := fun q => StateT.mk fun a =>
  (fun y => (y, upd q a)) <$> (liftM (SplitWorld.query q) : OracleComp SplitWorld _)

private theorem ordinary_shared (sk : SecretKey) : ordinary false sk = shared Input := by
  funext q
  cases q <;> rfl

private theorem track_run (sk : SecretKey) (upd : SplitWorld.Domain → A → A) {α : Type}
    (p : OracleComp SplitWorld α) (cache : Cache) (a : A) :
    (simulateQ (shared Input) ((simulateQ (track upd) p).run a)).run cache =
      (fun z : α × Cache × A => ((z.1, z.2.2), z.2.1)) <$>
        (simulateQ (recorded sk upd) p).run (cache, a) := by
  induction p using OracleComp.inductionOn generalizing cache a with
  | pure x => simp
  | query_bind q cont ih =>
    rw [run_simulateQ_query_bind, run_simulateQ_query_bind, simulateQ_bind, StateT.run_bind, map_bind]
    simp only [track, StateT.run_mk, simulateQ_map, simulateQ_spec_query, StateT.run_map,
      recorded_run, ordinary_shared, bind_map_left]
    exact bind_congr fun z => ih z.1 z.2 (upd q a)

private theorem track_output (sk : SecretKey) (upd : SplitWorld.Domain → A → A) {α : Type}
    (p : OracleComp SplitWorld α) (cache : Cache) (a : A) :
    (simulateQ (shared Input) ((simulateQ (track upd) p).run a)).run' cache =
      (fun z : α × Cache × A => (z.1, z.2.2)) <$> (simulateQ (recorded sk upd) p).run (cache, a) := by
  rw [StateT.run'_eq, track_run sk, Functor.map_map]

private abbrev fixedTrack (hash : Input → BitVec 256) (upd : SplitWorld.Domain → A → A) :=
  (fixed hash).mapStateTBase (track upd)

private theorem fixed_public (hash : Input → BitVec 256) (upd : SplitWorld.Domain → A → A)
    (hupd : ∀ i, layerInput i = true → ∀ a, upd (.inr i) a = a) (q : Query)
    (hq : Spec.classOf q = some .odig) :
    fixedTrack hash upd (.inr (.inl q)) = pure (hash (.inl q)) := by
  funext a
  have hr := hupd (.inl q) (by simp [layerInput, hq]) a
  change (fixedTrack hash upd (.inr (.inl q))).run a = (pure (hash (.inl q)) : StateT A ProbComp _).run a
  simp only [fixedTrack, QueryImpl.mapStateTBase, track, StateT.run_mk, simulateQ_map,
    simulateQ_spec_query, fixed, hr, map_pure, StateT.run_pure]

private theorem fixed_search (hash : Input → BitVec 256) (upd : SplitWorld.Domain → A → A)
    (hupd : ∀ i, layerInput i = true → ∀ a, upd (.inr i) a = a)
    (accept : BitVec 256 → Prop) [DecidablePred accept] (pts : ℕ → Query)
    (hpts : ∀ c, Spec.classOf (pts c) = some .odig) (n : ℕ) :
    ∃ t, simulateQ (fixedTrack hash upd) (splitSearch accept pts n) = pure t := by
  induction n generalizing pts with
  | zero => exact ⟨_, simulateQ_pure ..⟩
  | succ n ih =>
    rw [splitSearch, simulateQ_bind, simulateQ_spec_query, fixed_public hash upd hupd _ (hpts 0), pure_bind]
    by_cases hy : accept (hash (.inl (pts 0)))
    · rw [if_pos hy, simulateQ_pure]
      exact ⟨_, rfl⟩
    · obtain ⟨t, ht⟩ := ih (fun c => pts (c + 1)) (fun c => hpts (c + 1))
      rw [if_neg hy, simulateQ_map, ht, map_pure]
      exact ⟨_, rfl⟩

private theorem fixed_compile (hash : Input → BitVec 256) (upd : SplitWorld.Domain → A → A)
    (hupd : ∀ i, layerInput i = true → ∀ a, upd (.inr i) a = a) (nD nL : ℕ) :
    fixedTrack hash upd ∘ₛ compile3 nD (realizeLayer nL) =
      fixedTrack hash upd ∘ₛ compile3 nD (realizeLayerEarly nL) := by
  funext op
  rcases op with (base | lop) | dop
  · rfl
  · cases lop with
    | request key => rfl
    | probe q val =>
      cases ht : target q val with
      | none => simp only [QueryImpl.apply_compose, compile3, realizeLayer, realizeLayerEarly, ht]
      | some key =>
        obtain ⟨t, hs⟩ := fixed_search hash upd hupd (LAccept key) (lpts key)
          (fun c => Spec.classOf_odig ..) nL
        simp only [QueryImpl.apply_compose, compile3, realizeLayer, realizeLayerEarly, ht,
          simulateQ_bind, hs, pure_bind]
  · rfl

theorem earlySearchInvisible : LayerStatements.EarlySearchInvisible := by
  intro A sk upd hupd nD nL α p a
  let _ : Countable PrivateInput := (PrivateEncoding.request_injective sk).countable
  rw [← track_output, ← track_output]
  apply shared_ext
  intro hash
  simp only [QueryImpl.simulateQ_mapStateTBase_run]
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose, fixed_compile hash upd hupd nD nL]

end ShrincsGolfCandidate.BigRung.Sec.LayerEarly

#print axioms ShrincsGolfCandidate.BigRung.Sec.LayerEarly.earlySearchInvisible
