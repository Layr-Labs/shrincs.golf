import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
import ShrincsGolfCandidate.BigRung.Sec.AssemblyBridgeSources

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge

open ShrincsGolf OracleComp OracleSpec
open Sites BlindRates AssemblyGame PrivateCoupling AssemblyCompose
open BlindDisclosure (Disc slots)
open LayerDigest (LState LayerSpec layer)
open TapeDigest (DState digest)

set_option backward.isDefEq.respectTransparency false

abbrev Adv := BlindSites.AdvSpec sites Disc

def siteSplit (sk : SecretKey) (val : Table sites.Site) : QueryImpl Adv (StateT (Cache × Bool) ProbComp)
  | .inl (.inl n) => monitored false sk (.inl n)
  | .inl (.inr q) => monitored false sk (.inr (.inl q))
  | .inr (.inl d) => pure (fun u => if u ∈ slots d then some (low .w129 (val u)) else none)
  | .inr (.inr v) => pure (if sites.width v = .w128 then low .w128 (val v) else (0 : BitVec 128))

noncomputable def inner3 {α : Type} (p : LProg3 α) (ls : LState) (ds : DState) :
    OracleComp Adv ((α × DState) × LState) :=
  (simulateQ (inside AssemblySites.coinLift (layer nL))
    ((simulateQ (inside coinLiftAL (digest nD)) p).run ds)).run ls

private theorem compose_j3 (sk : SecretKey) (val : Table sites.Site) :
    QueryImpl.compose (splitHandler sk) (J3 val) =
      ((siteSplit sk val).parallelStateT (layer nL)).parallelStateT (digest nD) := by
  funext t
  rcases t with (((n | q) | (d | v)) | lop) | dop <;>
    simp only [QueryImpl.compose, J3, worldR, coinR, publicR, simulateQ_spec_query, simulateQ_pure]
  · rfl
  · rfl
  · funext ⟨⟨st, ls⟩, ds⟩
    rfl
  · funext ⟨⟨st, ls⟩, ds⟩
    rfl
  · rfl
  · rfl

private theorem coin_embedding {ι σ : Type} {A : OracleSpec ι} (h : QueryImpl A (StateT σ ProbComp))
    (embed : QueryImpl unifSpec (OracleComp A))
    (single : ∀ n s, (simulateQ h (embed n)).run s =
      (query (spec := unifSpec) n : ProbComp _) >>= fun answer => pure (answer, s))
    {α : Type} (c : ProbComp α) (s : σ) :
    (simulateQ h (simulateQ embed c)).run s = (fun result => (result, s)) <$> c := by
  induction c using OracleComp.inductionOn with
  | pure result => simp
  | query_bind n cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind, single, bind_assoc, map_bind]
    exact bind_congr fun answer => by rw [pure_bind]; exact ih answer

private theorem site_coins (sk : SecretKey) (val : Table sites.Site) {α : Type} (c : ProbComp α)
    (st : Cache × Bool) :
    (simulateQ (siteSplit sk val) (simulateQ AssemblySites.coinLift c)).run st = (fun r => (r, st)) <$> c := by
  apply coin_embedding
  rintro n ⟨cache, bad⟩
  rw [AssemblySites.coinLift, simulateQ_spec_query]
  change (monitored false sk (.inl n)).run (cache, bad) = _
  rw [monitored_run, ordinary_coin]
  simp only [flag, Bool.or_false, map_bind, map_pure]

private theorem siteLayer_coins (sk : SecretKey) (val : Table sites.Site) {α : Type} (c : ProbComp α)
    (st : (Cache × Bool) × LState) :
    (simulateQ ((siteSplit sk val).parallelStateT (layer nL)) (simulateQ coinLiftAL c)).run st =
      (fun r => (r, st)) <$> c := by
  apply coin_embedding
  rintro n ⟨⟨cache, bad⟩, ls⟩
  rw [coinLiftAL, simulateQ_spec_query]
  change (Prod.map id (·, ls)) <$> (monitored false sk (.inl n)).run (cache, bad) = _
  rw [monitored_run, ordinary_coin]
  simp only [flag, Bool.or_false, map_bind, map_pure]
  rfl

theorem components_inline (sk : SecretKey) (val : Table sites.Site) {α : Type} (p : LProg3 α)
    (st : Cache × Bool) (ls : LState) (ds : DState) :
    (simulateQ (siteSplit sk val) (inner3 p ls ds)).run st =
      (fun z : α × SplitState => (((z.1, z.2.2), z.2.1.2), z.2.1.1)) <$>
        (simulateQ (splitHandler sk) (simulateQ (J3 val) p)).run ((st, ls), ds) := by
  unfold inner3
  rw [run_parallel_lift (siteSplit sk val) AssemblySites.coinLift (fun c s => site_coins sk val c s),
    run_parallel_lift ((siteSplit sk val).parallelStateT (layer nL)) coinLiftAL
      (fun c s => siteLayer_coins sk val c s), Functor.map_map, ← QueryImpl.simulateQ_compose, compose_j3]

end ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge.components_inline
