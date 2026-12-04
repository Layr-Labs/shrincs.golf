import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
import ShrincsGolfCandidate.BigRung.Sec.AssemblyBridgeAddresses

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Sites BlindRates AssemblyGame PrivateEncoding PrivateCoupling
open LayerDigest (LState layer)
open TapeDigest (DState digest)

set_option backward.isDefEq.respectTransparency false

abbrev SplitState := ((Cache × Bool) × LState) × DState
abbrev Visible := ((QueryCache HashSpec × Bool) × LState) × DState

noncomputable abbrev splitHandler (sk : SecretKey) : QueryImpl R3 (StateT SplitState ProbComp) :=
  ((monitored false sk).parallelStateT (layer nL)).parallelStateT (digest nD)

def publicCache (cache : Cache) : QueryCache HashSpec := fun q => cache (.inl q)

def visible (s : SplitState) : Visible := (((publicCache s.1.1.1, s.1.1.2), s.1.2), s.2)

private theorem publicCache_private (cache : Cache) (x : PrivateInput) (answer : BitVec 256) :
    publicCache (cache.cacheQuery (.inr x) answer) = publicCache cache := by
  funext q
  exact QueryCache.cacheQuery_of_ne cache answer (by simp : Sum.inl q ≠ .inr x)

theorem monitored_run (sk : SecretKey) (q : SplitWorld.Domain) (cache : Cache) (bad : Bool) :
    (monitored false sk q).run (cache, bad) =
      (fun z => (z.1, z.2, bad || flag sk q)) <$> (ordinary false sk q).run cache := rfl

private theorem coins_run (sk : SecretKey) {α : Type} (coins : ProbComp α) (s : SplitState) :
    (simulateQ (splitHandler sk) (liftM coins : OracleComp R3 α)).run s =
      (fun result => (result, s)) <$> coins := by
  induction coins using OracleComp.inductionOn with
  | pure result => simp
  | query_bind n cont ih =>
    rw [liftM_bind, simulateQ_bind, StateT.run_bind, map_bind]
    change (simulateQ (splitHandler sk) (coinR n)).run s >>= _ = _
    rw [coinR, simulateQ_spec_query]
    rcases s with ⟨⟨⟨cache, bad⟩, ls⟩, ds⟩
    simp only [splitHandler, QueryImpl.parallelStateT, StateT.run_mk, monitored_run, ordinary_coin,
      flag, Bool.or_false, Functor.map_map, map_bind, map_pure, bind_assoc, pure_bind]
    exact bind_congr ih

private theorem private_run (sk : SecretKey) (x : PrivateInput) (cache : Cache) (bad : Bool)
    (ls : LState) (ds : DState) (fresh : cache (.inr x) = none) :
    (simulateQ (splitHandler sk) (privateR x)).run (((cache, bad), ls), ds) =
      ($ᵗ BitVec 256) >>= fun answer => pure (answer, (((cache.cacheQuery (.inr x) answer, bad), ls), ds)) := by
  rw [privateR, simulateQ_spec_query]
  simp only [splitHandler, QueryImpl.parallelStateT, StateT.run_mk, monitored_run, ordinary_private,
    flag, guessesKey_inr, Bool.or_false, randomOracle.run_eq, fresh, map_bind, map_pure]
  rfl

private def sourceStep (acc : Table sites.Site) (v : Site) : OracleComp R3 (Table sites.Site) :=
  match privOf v with
  | some x => (fun answer => Function.update acc v answer) <$> privateR x
  | none => pure acc

private theorem sources_form : sourcesR =
    (liftM ($ᵗ Table sites.Site : ProbComp _) : OracleComp R3 _) >>= fun acc =>
      (Finset.univ : Finset Site).toList.foldlM sourceStep acc := by
  unfold sourcesR
  apply bind_congr
  intro acc
  apply congrArg (fun step => (Finset.univ : Finset Site).toList.foldlM step acc)
  funext table v
  cases hx : privOf v <;> simp [sourceStep, hx]

private def refresh : List Site → Table Site → ProbComp (Table Site)
  | [], acc => pure acc
  | v :: tail, acc => match privOf v with
    | none => refresh tail acc
    | some _ => ($ᵗ BitVec 256) >>= fun answer => refresh tail (Function.update acc v answer)

private theorem fold_run (sk : SecretKey) (todo : List Site) (hn : todo.Nodup) (acc : Table Site)
    (cache : Cache) (bad : Bool) (ls : LState) (ds : DState)
    (fresh : ∀ v ∈ todo, ∀ x, privOf v = some x → cache (.inr x) = none) :
    Prod.map id visible <$> (simulateQ (splitHandler sk) (todo.foldlM sourceStep acc)).run
      (((cache, bad), ls), ds) = (fun result => (result, (((publicCache cache, bad), ls), ds))) <$>
        refresh todo acc := by
  induction todo generalizing acc cache with
  | nil => simp [refresh, visible]
  | cons v tail ih =>
    obtain ⟨notmem, nodup⟩ := List.nodup_cons.mp hn
    have ft := fun w (hw : w ∈ tail) => fresh w (List.mem_cons_of_mem _ hw)
    cases hx : privOf v with
    | none =>
      simpa only [List.foldlM_cons, sourceStep, hx, pure_bind, refresh] using ih nodup acc cache ft
    | some x =>
      simp only [List.foldlM_cons, sourceStep, hx, bind_map_left, simulateQ_bind, StateT.run_bind,
        map_bind, private_run sk x cache bad ls ds (fresh v (by simp) x hx), bind_assoc, pure_bind, refresh]
      refine bind_congr fun answer => ?_
      rw [ih nodup _ (cache.cacheQuery (.inr x) answer) (by
        intro w hw y hy
        have hne : y ≠ x := fun he => notmem (privOf_injective hx (hy.trans (congrArg some he)) ▸ hw)
        rw [QueryCache.cacheQuery_of_ne _ _ (by simpa using hne)]
        exact ft w hw y hy), publicCache_private]

private theorem refresh_uniform {α : Type} (todo : List Site) (k : Table Site → ProbComp α) :
    𝒮[($ᵗ Table sites.Site) >>= fun acc => refresh todo acc >>= k] = 𝒮[($ᵗ Table sites.Site) >>= k] := by
  induction todo with
  | nil => simp [refresh]
  | cons v tail ih =>
    cases hx : privOf v with
    | none => simpa only [refresh, hx] using ih
    | some x =>
      simp only [refresh, hx, bind_assoc]
      refine Eq.trans ?_ ((resample (D := sites.Site) v (fun acc => refresh tail acc >>= k)).trans ih)
      apply evalSPMF_ext
      intro result
      rw [probOutput_bind_bind_swap]

theorem sources_uniform (sk : SecretKey) (bad : Bool) (ls : LState) (ds : DState) {α : Type}
    (k : Table Site → Visible → ProbComp α) :
    𝒮[(simulateQ (splitHandler sk) sourcesR).run (((∅, bad), ls), ds) >>= fun z => k z.1 (visible z.2)] =
      𝒮[($ᵗ Table sites.Site) >>= fun start => k start (((∅, bad), ls), ds)] := by
  rw [sources_form, simulateQ_bind, StateT.run_bind, coins_run, bind_map_left, bind_assoc]
  refine Eq.trans ?_ (refresh_uniform (Finset.univ : Finset Site).toList (fun start => k start (((∅, bad), ls), ds)))
  apply congrArg evalSPMF
  apply bind_congr
  intro acc
  have h := fold_run sk (Finset.univ : Finset Site).toList (Finset.nodup_toList _) acc ∅ bad ls ds
    (fun _ _ _ _ => rfl)
  have hemp : publicCache ∅ = ∅ := rfl
  simpa only [bind_map_left, Prod.map, id_eq, Function.comp_apply, hemp] using
    congrArg (fun law => law >>= fun z => k z.1 z.2) h

end ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyBridge.sources_uniform
