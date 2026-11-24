import ShrincsGolfCandidate.ShrincsSecurityBlindExposure
import ShrincsGolfCandidate.ShrincsSecurityKeyTrace
namespace ShrincsGolfCandidate.ShrincsSecurityBlindKeyProjection
open ShrincsGolf OracleComp OracleSpec
open ShrincsSecurityBlindExposure (State Program raw row disclose marked handle initial run)
open ShrincsSecurityExposure (Exposed ExposedProgram Disclosure)
open ShrincsSecurityLifetimeTape (Row)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsPrivateEncoding (guessesKey)
open ShrincsSecurityKeyTrace (hit)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 13000
set_option maxHeartbeats 350000
set_option linter.constructorNameAsVariable false

noncomputable def stamp (key : SecretKey) (s : State) : State := {s with keyHit:=hit key s.probes}
noncomputable def project {α : Type} (key : SecretKey) (xs : α × State) : α × State := (xs.1,stamp key xs.2)

private theorem raw_map (hi : Half) (key : SecretKey) (log : Bool) (q : Query) (s : State) (old : Bool) :
    project key <$> raw hi log q {s with keyHit:=old} = raw hi log q {s with keyHit:=hit key (if log then q::s.probes else s.probes)} := by
  cases hm : (if ShrincsSecurityShadowRead.watch (.inl q) then s.shadow.table (.inl q) else none) with
  | some v => simp only [raw,hm,map_pure]; rfl
  | none => simp only [raw,hm,map_bind,map_pure]; rfl

private theorem disclose_map (key : SecretKey) (d : Disclosure) (s : State) :
    project key <$> disclose d s = disclose d (stamp key s) := by simp only [disclose,map_bind,map_pure]; rfl

private theorem row_map (hi : Half) (key : SecretKey) (pq : ShrincsSha2.Node × Message) (s : State) :
    project key <$> row hi pq s = row hi pq (stamp key s) := by
  have hread (q : Query) : project key <$> raw hi false q s = raw hi false q (stamp key s) := raw_map hi key false q s s.keyHit
  cases hm : s.shadow.table (.inr (.inr pq.2)) with
  | some r =>
    simp only [row,stamp,hm,map_bind,map_pure]
    have he := hread (ShrincsSecurityDigestPrior.request pq.1 pq.2 r)
    unfold stamp at he
    rw [←he,bind_map_left]
    rfl
  | none => cases ht : s.shadow.tape with
    | cons r rs => simp only [row,stamp,hm,ht,map_pure]; rfl
    | nil => simp only [row,stamp,hm,ht,Functor.map_map]; rfl

private theorem step (hi : Half) (key other : SecretKey) (q : Exposed.Domain) (s : State) :
    project key <$> (handle hi other q).run s = (handle hi key q).run (stamp key s) := by
  cases q with
  | inr d => exact disclose_map key d s
  | inl z => cases z with
    | inr pq => exact row_map hi key pq s
    | inl z => cases z with
      | inl n => simp only [handle,marked,StateT.run,map_bind,map_pure]; rfl
      | inr z => cases z with
        | inr priv => rfl
        | inl pub =>
          have hm := raw_map hi key true pub s (s.keyHit || guessesKey other (.inl pub))
          simp only [↓reduceIte,hit,List.any_cons] at hm
          rw [Bool.or_comm (guessesKey key (.inl pub))] at hm
          exact hm

attribute [local irreducible] handle

theorem simulation {α : Type} (hi : Half) (key other : SecretKey) (p : ExposedProgram α) (s : State) :
    project key <$> (simulateQ (handle hi other) p).run s = (simulateQ (handle hi key) p).run (stamp key s) := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure v => simp only [simulateQ_pure,StateT.run_pure,map_pure]; rfl
  | query_bind q f ih =>
    rw [run_simulateQ_query_bind,run_simulateQ_query_bind,map_bind,←step hi key other q s,bind_map_left]
    apply bind_congr; intro x; exact ih x.1 x.2

theorem initial_map {α : Type} (hi : Half) (key other : SecretKey) (p : ExposedProgram α) (b : Nat) (t : List Row) :
    project key <$> run hi other p b (initial t) = run hi key p b (initial t) :=
  simulation hi key other _ _
end ShrincsGolfCandidate.ShrincsSecurityBlindKeyProjection
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindKeyProjection.initial_map
