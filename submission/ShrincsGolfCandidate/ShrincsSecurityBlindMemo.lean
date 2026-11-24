import ShrincsGolfCandidate.ShrincsSecurityBlindFresh
import ShrincsGolfCandidate.ShrincsSecurityShadowRead
import ShrincsGolfCandidate.ShrincsSecurityOracleExt
/-! Reify the selective monitor over the very same split residual oracle. Freshness of its forwarded public queries recovers its exact independent-answer distribution. -/
namespace ShrincsGolfCandidate.ShrincsSecurityBlindMemo
open ShrincsGolf OracleComp OracleSpec ShrincsSecurityBlindRates ShrincsSecurityBlindHandler
open ShrincsSecurityBlindFresh (Cache Tracks)
open ShrincsSecurityCircuitLabels (Half)
open ShrincsSecurityHashSites (Source)
open ShrincsSecurityShadowRead (Raw exec exec_bind exec_pure exec_coin exec_query)
open ShrincsPrivateCoupling (SplitWorld SplitSpec)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000

def liftRaw (r : Query) : Raw (BitVec 256) := query (spec := SplitWorld) (.inr (.inl r))

def impl (g : Half) : QueryImpl (Blind Source) (StateT Ghost Raw)
  | .inl (.inl (.inl n)) => fun s => do let y ← query (spec := SplitWorld) (.inl n); return (y,s)
  | .inl (.inl (.inr r)) => fun s => do let y ← liftRaw r; return (y,s)
  | .inl (.inr (.inl u)) => fun (seen,b) => pure (g u,Function.update seen u (some (g u)),b)
  | .inl (.inr (.inr (u,x))) => fun (seen,b) => pure ((),seen,b || ((seen u).isNone && decide (g u = x)))
  | .inr (r,u) => fun (seen,b) => do
    let y ← liftRaw r
    return (y,seen,b || decide (y.extractLsb' 0 128 = g u))

private theorem fixed_one (f : ShrincsPrivateEncoding.Input → BitVec 256) (g : Half) (q : (Blind Source).Domain) (s : Ghost) :
    simulateQ (ShrincsSecurityOracleExt.fixed f) ((impl g q).run s) =
    (ShrincsSecurityBlindHandler.fixed g (fun u => f (.inl u)) q).run s := by
  obtain ⟨seen,b⟩ := s
  cases q with
  | inr pair =>
    obtain ⟨r,u⟩ := pair
    simp [impl,StateT.run,liftRaw,ShrincsSecurityOracleExt.fixed,ShrincsSecurityBlindHandler.fixed]
  | inl w =>
    cases w with
    | inl a =>
      cases a <;> simp only [impl,StateT.run,liftRaw,simulateQ_bind,simulateQ_HasQuery_query,simulateQ_pure,
        ShrincsSecurityOracleExt.fixed,ShrincsSecurityBlindHandler.fixed,map_eq_bind_pure_comp,Function.comp_def,pure_bind] <;> rfl
    | inr a =>
      cases a with
      | inl d => simp [impl,StateT.run,ShrincsSecurityBlindHandler.fixed]
      | inr p => cases p; simp [impl,StateT.run,ShrincsSecurityBlindHandler.fixed]

theorem fixed {α : Type} (f : ShrincsPrivateEncoding.Input → BitVec 256) (g : Half) (p : Program α) (s : Ghost) :
    simulateQ (ShrincsSecurityOracleExt.fixed f) ((simulateQ (impl g) p).run s) =
    (simulateQ (ShrincsSecurityBlindHandler.fixed g (fun q => f (.inl q))) p).run s := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q next ih =>
    rw [run_simulateQ_query_bind,run_simulateQ_query_bind,simulateQ_bind,fixed_one]
    apply bind_congr; exact fun z => ih z.1 z.2

def Matches (base : ShrincsPrivateCoupling.Cache) (c : Cache) : Prop := ∀ q, base (.inl q) = c q

private theorem update {base : ShrincsPrivateCoupling.Cache} {c : Cache} (h : Matches base c) (r : Query) (y : BitVec 256) :
    Matches (base.cacheQuery (.inl r) y) (c.cacheQuery r y) := by
  intro q; by_cases he : q = r
  · subst q; simp
  · rw [QueryCache.cacheQuery_of_ne _ _ (fun e => he (Sum.inl.inj e)),QueryCache.cacheQuery_of_ne _ _ he]; exact h q

private theorem fresh {α : Type} (base : ShrincsPrivateCoupling.Cache) (q : Query) (h : base (.inl q) = none)
    (k : BitVec 256 → ShrincsPrivateCoupling.Cache → ProbComp α) :
    exec (liftRaw q) base k = (($ᵗ BitVec 256) >>= fun y => k y (base.cacheQuery (.inl q) y)) := by
  rw [liftRaw,exec_query,randomOracle.run_eq,h]; simp only [bind_assoc,pure_bind]

theorem shared {α : Type} (g : Half) (p : Program α) (s : Ghost) (base : ShrincsPrivateCoupling.Cache) (c : Cache)
    (h : Tracks p (fun _ _ => True) c) (hc : Matches base c) :
    exec ((simulateQ (impl g) p).run s) base (fun z _ => pure z) = (simulateQ (monitor g) p).run s := by
  induction p using OracleComp.inductionOn generalizing s c base with
  | pure a => simp
  | query_bind q next ih =>
    change ShrincsSecurityBlindFresh.step q (fun y c => Tracks (next y) (fun _ _ => True) c) c at h
    rw [run_simulateQ_query_bind,run_simulateQ_query_bind,exec_bind]
    obtain ⟨seen,b⟩ := s
    cases q with
    | inr pair =>
      obtain ⟨r,u⟩ := pair
      simp only [impl,StateT.run,exec_bind,exec_pure,monitor,bind_map_left]
      rw [fresh base r ((hc r).trans h.1)]
      apply bind_congr; intro y; exact ih y _ _ _ (h.2 y) (update hc r y)
    | inl w =>
      cases w with
      | inl a =>
        cases a with
        | inl n =>
          simp only [impl,StateT.run,exec_bind,exec_pure,exec_coin,monitor,ShrincsSecurityHiddenInputs.records,
            ShrincsSecurityHiddenInputs.observe,bind_map_left]
          apply bind_congr; intro y; exact ih y _ _ _ (h y) hc
        | inr r =>
          simp only [impl,StateT.run,exec_bind,exec_pure,monitor,ShrincsSecurityHiddenInputs.records,
            ShrincsSecurityHiddenInputs.observe,bind_map_left]
          rw [fresh base r ((hc r).trans h.1)]
          apply bind_congr; intro y; exact ih y _ _ _ (h.2 y) (update hc r y)
      | inr a =>
        cases a with
        | inl d =>
          simp only [impl,StateT.run,exec_pure,monitor,ShrincsSecurityHiddenInputs.records,pure_bind]
          exact ih _ _ _ _ (h _) hc
        | inr pair =>
          obtain ⟨u,x⟩ := pair
          simp only [impl,StateT.run,exec_pure,monitor,ShrincsSecurityHiddenInputs.records,pure_bind]
          exact ih _ _ _ _ (h _) hc

theorem empty {α : Type} (g : Half) (p : Program α) (s : Ghost) (h : Tracks p (fun _ _ => True) ∅) :
    (simulateQ ShrincsSecurityShadowRead.Shared ((simulateQ (impl g) p).run s)).run' ∅ =
    (simulateQ (monitor g) p).run s := by
  simpa only [ShrincsSecurityShadowRead.exec,StateT.run'_eq,map_eq_bind_pure_comp,Function.comp_def] using
    shared g p s ∅ ∅ h (fun _ => rfl)

end ShrincsGolfCandidate.ShrincsSecurityBlindMemo
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindMemo.empty
#print axioms ShrincsGolfCandidate.ShrincsSecurityBlindMemo.fixed
