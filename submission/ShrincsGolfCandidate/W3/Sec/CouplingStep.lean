import ShrincsGolfCandidate.W3.Sec.Preplant

/-!
# Wave 3 Single-Step Adaptive Coupling (`ghostTapeStep` ↔ `blindMonitorStep`)

This module proves the single-step `Lifts` coupling between:
- the ghost-augmented pre-planted tape world `ghostTapeStep sk`, and
- the selective-disclosure blind monitor `blindMonitorStep env g`,

preserving the full coupling invariant `CoupleRel` (cache overlay, `R`-advance ledger,
zero residual site/digestC collisions, zero unflagged public `H_msg` coverage hits,
tape consumption suffix, and the selective-disclosure secrecy invariant for unrevealed
CPORS leaves and below-digit WOTS+C chain nodes).
-/

namespace ShrincsGolfCandidate.W3.Sec.CouplingStep

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.W3.Spec
open ShrincsGolfCandidate.W3.Sec.Occupancy
open ShrincsGolfCandidate.W3.Sec.FtsCoverage
open ShrincsGolfCandidate.W3.Sec.WotsC
open ShrincsGolfCandidate.W3.Sec.Advance
open ShrincsGolfCandidate.W3.Sec.BlindCore
open ShrincsGolfCandidate.W3.Sec.Circuit
open ShrincsGolfCandidate.W3.Sec.BlindScheme
open ShrincsGolfCandidate.W3.Sec.BlindReduction
open ShrincsGolfCandidate.W3.Sec.SpecModel
open ShrincsGolfCandidate.W3.Sec.Preplant

local instance : DecidableEq w3Config.Source := inferInstanceAs (DecidableEq W3Source)

/-! ### 1. Blind Monitor Step & Ghost-Augmented Real Step -/

abbrev BlindStateC (C : BlindConfig) := BlindConfig.State C × (Record C.Source × Bool)
abbrev BlindState := BlindStateC w3Config

noncomputable def blindMonitorStepC {C : BlindConfig} [DecidableEq C.Source]
    (env : BlindConfig.AuxEnv C) (g : Table C.Source) :
    QueryImpl (MarkedSpec C.Sig) (StateT (BlindStateC C) ProbComp) :=
  fun q (st, gs) => do
    let ((a, st'), gs') ← (simulateQ (blindMonitor g) ((C.blindStep env q).run st)).run gs
    pure (a, (st', gs'))

noncomputable def blindMonitorStep (env : BlindConfig.AuxEnv w3Config) (g : Table w3Config.Source) :
    QueryImpl W3Marked (StateT BlindState ProbComp) :=
  blindMonitorStepC (C := w3Config) env g

theorem blindMonitorStep_eq_C (env : BlindConfig.AuxEnv w3Config) (g : Table w3Config.Source) :
    blindMonitorStep env g = blindMonitorStepC (C := w3Config) env g := rfl

theorem simulateQ_blindMonitorStep_eq {C : BlindConfig} [DecidableEq C.Source] {α : Type}
    (env : BlindConfig.AuxEnv C) (g : Table C.Source) (p : OracleComp (MarkedSpec C.Sig) α) :
    ∀ (st : BlindConfig.State C) (gs : Record C.Source × Bool),
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (blindMonitorStepC env g) p).run (st, gs) =
        (simulateQ (blindMonitor g) (C.compileBlind env p st)).run gs := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      intro st gs
      simp only [BlindConfig.compileBlind, simulateQ_pure, StateT.run_pure, map_pure]
  | query_bind q k ih =>
      intro st gs
      rw [run_simulateQ_query_bind, BlindConfig.compileBlind, run_simulateQ_query_bind,
        simulateQ_bind, StateT.run_bind, map_bind]
      dsimp only [blindMonitorStep, blindMonitorStepC, StateT.run]
      simp only [bind_assoc, pure_bind]
      refine bind_congr fun res => ?_
      exact ih res.1.1 res.1.2 res.2

/-- Ghost history recorded purely on the real side (never read by `ghostTapeStep`). -/
structure GhostTrace where
  signedBodies : List DigestRow
  honestHmsg : Query → Bool
  pubQueried : Query → Bool
  tapePops : Nat

def GhostTrace.init : GhostTrace where
  signedBodies := []
  honestHmsg := fun _ => false
  pubQueried := fun _ => false
  tapePops := 0

abbrev RealState := QueryCache HashSpec × DigestTape × GhostTrace

def ghostTapeStep (sk : SecretKey) : QueryImpl W3Marked (StateT RealState ProbComp)
  | .honestSignPow m r ctr => fun (c, rem, gh) =>
      let q := w3QHmsg ctr m r
      match c q with
      | some y => pure (y, (c, rem, gh))
      | none => do
          let powBits ← ($ᵗ BitVec 16 : ProbComp (BitVec 16))
          let idxRaw ← ($ᵗ CporsIdx : ProbComp CporsIdx)
          let restBits ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
          let gh0 := { gh with honestHmsg := Function.update gh.honestHmsg q true }
          if powOk powBits && w3IdxAccept idxRaw then
            let gh1 := { gh0 with tapePops := gh0.tapePops + 1 }
            match rem with
            | row :: rem' =>
                let y := w3SplitHmsg.symm (row.1, powBits, row.2.1, row.2.2, restBits)
                pure (y, (c.cacheQuery q y, rem', gh1))
            | [] => do
                let pos ← ($ᵗ Pos : ProbComp Pos)
                let h ← ($ᵗ CporsH : ProbComp CporsH)
                let y := w3SplitHmsg.symm (pos, powBits, idxRaw, h, restBits)
                pure (y, (c.cacheQuery q y, [], gh1))
          else do
            let pos ← ($ᵗ Pos : ProbComp Pos)
            let h ← ($ᵗ CporsH : ProbComp CporsH)
            let y := w3SplitHmsg.symm (pos, powBits, idxRaw, h, restBits)
            pure (y, (c.cacheQuery q y, rem, gh0))
  | .honestSignBody pos idxs hs r powCtr => fun (c, rem, gh) => do
      let (sigOpt, c') ← (simulateQ worldOracle (w3Expand sk (.honestSignBody pos idxs hs r powCtr))).run c
      let gh' := if sigOpt.isSome then { gh with signedBodies := (pos, idxs, hs) :: gh.signedBodies } else gh
      pure (sigOpt, (c', rem, gh'))
  | .coin n => fun (c, rem, gh) => do
      let (a, c') ← (simulateQ worldOracle (w3Expand sk (.coin n))).run c
      pure (a, (c', rem, gh))
  | .honestKeygen => fun (c, rem, gh) => do
      let (a, c') ← (simulateQ worldOracle (w3Expand sk .honestKeygen)).run c
      pure (a, (c', rem, gh))
  | .honestSignR m => fun (c, rem, gh) => do
      let (a, c') ← (simulateQ worldOracle (w3Expand sk (.honestSignR m))).run c
      pure (a, (c', rem, gh))
  | .pub raw => fun (c, rem, gh) => do
      let (a, c') ← (simulateQ worldOracle (w3Expand sk (.pub raw))).run c
      pure (a, (c', rem, { gh with pubQueried := Function.update gh.pubQueried raw true }))

theorem ghostTapeStep_map_fst {α : Type} (sk : SecretKey) (p : OracleComp W3Marked α) :
    ∀ (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace),
      Prod.fst <$> (simulateQ (ghostTapeStep sk) p).run (c, rem, gh) =
        Prod.fst <$> (simulateQ (tapeWorldStep sk) p).run (c, rem) := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      intro c rem gh; simp
  | query_bind q k ih =>
      intro c rem gh
      rw [run_simulateQ_query_bind, run_simulateQ_query_bind, map_bind, map_bind]
      cases q with
      | coin _ | honestKeygen | honestSignR _ =>
          dsimp only [ghostTapeStep, tapeWorldStep, StateT.run]
          simp only [bind_assoc, pure_bind]
          exact bind_congr fun res => ih res.1 res.2 rem gh
      | pub raw =>
          dsimp only [ghostTapeStep, tapeWorldStep, StateT.run]
          simp only [bind_assoc, pure_bind]
          exact bind_congr fun res => ih res.1 res.2 rem _
      | honestSignBody pos idxs hs r powCtr =>
          dsimp only [ghostTapeStep, tapeWorldStep, StateT.run]
          simp only [bind_assoc, pure_bind]
          exact bind_congr fun res => ih res.1 res.2 rem _
      | honestSignPow m r ctr =>
          dsimp only [ghostTapeStep, tapeWorldStep, StateT.run]
          cases c (w3QHmsg ctr m r) with
          | some y =>
              simp only [pure_bind]
              exact ih y c rem gh
          | none =>
              simp only [bind_assoc]
              refine bind_congr fun powBits => bind_congr fun idxRaw => bind_congr fun restBits => ?_
              split_ifs
              · cases rem with
                | nil =>
                    simp only [bind_assoc, pure_bind]
                    exact bind_congr fun pos => bind_congr fun h => ih _ _ [] _
                | cons row rem' =>
                    simp only [pure_bind]
                    exact ih _ _ rem' _
              · simp only [bind_assoc, pure_bind]
                exact bind_congr fun pos => bind_congr fun h => ih _ _ rem _

/-! ### 2. Absorbing Bad Predicate & `blindMonitor` Monotonicity Helpers -/

def IsBadC {C : BlindConfig} (sk : SecretKey) (bs : BlindStateC C) : Prop :=
  sk ∈ bs.1.skGuesses ∨ bs.1.advanceHit = true ∨ bs.1.covHit = true ∨ bs.2.2 = true

abbrev IsBad (sk : SecretKey) (bs : BlindState) : Prop := IsBadC sk bs

theorem blindMonitor_flag_sticky {D α : Type} [DecidableEq D] (g : Table D)
    (p : OracleComp (BlindSpec D) α) :
    ∀ (rec : Record D) (b : Bool), b = true →
      ∀ z ∈ support ((simulateQ (blindMonitor g) p).run (rec, b)), z.2.2 = true := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      intro rec b hb z hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hb
  | query_bind q k ih =>
      intro rec b hb z hz
      rw [run_simulateQ_query_bind, mem_support_bind_iff] at hz
      obtain ⟨step, hstep, hrest⟩ := hz
      have hsb : step.2.2 = true := by
        cases q with
        | inl op =>
            cases op with
            | inl w =>
                simp only [blindMonitor, StateT.run, support_map, Set.mem_image] at hstep
                obtain ⟨_, _, rfl⟩ := hstep; exact hb
            | inr op2 =>
                cases op2 with
                | inl d =>
                    simp only [blindMonitor, StateT.run, support_pure, Set.mem_singleton_iff] at hstep
                    subst hstep; exact hb
                | inr dx =>
                    simp only [blindMonitor, StateT.run, support_pure, Set.mem_singleton_iff] at hstep
                    subst hstep; simp [hb]
        | inr op =>
            cases op with
            | inl bd =>
                simp only [blindMonitor, StateT.run, support_map, Set.mem_image] at hstep
                obtain ⟨_, _, rfl⟩ := hstep; simp [hb]
            | inr bt =>
                simp only [blindMonitor, StateT.run, support_map, Set.mem_image] at hstep
                obtain ⟨_, _, rfl⟩ := hstep; simp [hb]
      exact ih step.1 step.2.1 step.2.2 hsb z hrest

theorem blindMonitor_liftCoins {C : BlindConfig} [DecidableEq C.Source] {α : Type}
    (g : Table C.Source) (p : ProbComp α) (gs : Record C.Source × Bool) :
    (simulateQ (blindMonitor g) (C.liftCoins p)).run gs =
      (fun a => (a, gs)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a =>
      simp only [BlindConfig.liftCoins, OracleComp.construct_pure, simulateQ_pure,
        StateT.run_pure, map_pure]
  | query_bind n k ih =>
      simp only [BlindConfig.liftCoins, OracleComp.construct_query_bind]
      rw [run_simulateQ_query_bind]
      dsimp only [blindMonitor, observeWorld, StateT.run]
      rw [bind_map_left, map_bind]
      refine bind_congr fun y => ih y

theorem blindMonitor_discloseSource {C : BlindConfig} [DecidableEq C.Source]
    (g : Table C.Source) (u : C.Source)
    (st : BlindConfig.State C) (gs : Record C.Source × Bool) :
    (simulateQ (blindMonitor g) (C.discloseSource u st)).run gs =
      pure ((g u, { st with seen := Function.update st.seen u (some (g u)) }),
        (Function.update gs.1 u (some (g u)), gs.2)) := by
  unfold BlindConfig.discloseSource
  rw [run_simulateQ_query_bind]
  simp only [blindMonitor, StateT.run, pure_bind, simulateQ_pure]
  simp only [pure, StateT.pure]
  congr 2; congr 1; congr 1
  funext x; by_cases h : x = u <;> simp [Function.update, h]

theorem blindMonitor_discloseList {C : BlindConfig} [DecidableEq C.Source]
    (g : Table C.Source) (us : List C.Source)
    (st : BlindConfig.State C) (gs : Record C.Source × Bool) :
    (simulateQ (blindMonitor g) (C.discloseList us st)).run gs =
      pure ({ st with seen := C.recordList g us st.seen },
        (C.recordList g us gs.1, gs.2)) := by
  induction us generalizing st gs with
  | nil =>
      simp only [BlindConfig.discloseList, BlindConfig.recordList, simulateQ_pure, StateT.run_pure]
  | cons u us ih =>
      simp only [BlindConfig.discloseList, BlindConfig.recordList, simulateQ_bind, StateT.run_bind,
        blindMonitor_discloseSource, pure_bind]
      rw [ih { st with seen := Function.update st.seen u (some (g u)) }
        (Function.update gs.1 u (some (g u)), gs.2)]
      dsimp only
      congr 1; congr 1
      · congr 1; congr 1; funext x; by_cases h : x = u
        · subst h; simp [Function.update]
        · simp [Function.update, h]
      · congr 1; congr 1; funext x; by_cases h : x = u
        · subst h; simp [Function.update]
        · simp [Function.update, h]

theorem blindMonitor_emitGuess {C : BlindConfig} [DecidableEq C.Source]
    (g : Table C.Source) (u : C.Source) (x : BitVec 128) (gs : Record C.Source × Bool) :
    (simulateQ (blindMonitor g) (C.emitGuess u x)).run gs =
      pure ((), (gs.1, gs.2 || ((gs.1 u).isNone && decide (g u = x)))) := by
  unfold BlindConfig.emitGuess
  rw [simulateQ_query]
  change (id <$> (blindMonitor g (.inl (.inr (.inr (u, x)))))).run gs = _
  rw [id_map]; rfl

theorem blindMonitor_freshRaw {C : BlindConfig} [DecidableEq C.Source]
    (g : Table C.Source) (q : Query) (gs : Record C.Source × Bool) :
    (simulateQ (blindMonitor g) (C.freshRaw q)).run gs =
      (fun y : BitVec 256 => (y, gs)) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
  unfold BlindConfig.freshRaw
  rw [simulateQ_query]
  change (id <$> (blindMonitor g (.inl (.inl (.inr q))))).run gs = _
  rw [id_map]; rfl

def serveHit {C : BlindConfig} (g : Table C.Source)
    (testOpt : Option ((BalancedProj × C.Source) ⊕ (BalancedProj × BitVec 128)))
    (y : BitVec 256) : Bool :=
  match testOpt with
  | none => false
  | some (.inl (bp, d)) => decide (bp.proj y = g d)
  | some (.inr (bp, tgt)) => decide (bp.proj y = tgt)

theorem blindMonitor_serveResidual {C : BlindConfig} [DecidableEq C.Source]
    (g : Table C.Source) (q : Query)
    (testOpt : Option ((BalancedProj × C.Source) ⊕ (BalancedProj × BitVec 128)))
    (st : BlindConfig.State C) (gs : Record C.Source × Bool) :
    (simulateQ (blindMonitor g) (C.serveResidual q testOpt st)).run gs =
      match st.cache q with
      | some y => pure ((y, st), gs)
      | none =>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
            pure ((y, { st with cache := st.cache.cacheQuery q y }), (gs.1, gs.2 || serveHit g testOpt y)) := by
  unfold BlindConfig.serveResidual
  cases hc : st.cache q with
  | some y => simp only [simulateQ_pure, StateT.run_pure]
  | none =>
      cases testOpt with
      | none =>
          rw [run_simulateQ_query_bind]
          dsimp only [blindMonitor, observeWorld, StateT.run, serveHit]
          simp only [bind_map_left, simulateQ_pure, Bool.or_false]
          rfl
      | some test =>
          cases test with
          | inl bd =>
              rcases bd with ⟨bp, d⟩
              rw [run_simulateQ_query_bind]
              dsimp only [blindMonitor, StateT.run, serveHit]
              simp only [bind_map_left, simulateQ_pure]
              rfl
          | inr bt =>
              rcases bt with ⟨bp, tgt⟩
              rw [run_simulateQ_query_bind]
              dsimp only [blindMonitor, StateT.run, serveHit]
              simp only [bind_map_left, simulateQ_pure]
              rfl

private theorem blindAnswer_serveResidual_flags {C : BlindConfig} [DecidableEq C.Source]
    (g : Table C.Source) (raw : Query)
    (testOpt : Option ((BalancedProj × C.Source) ⊕ (BalancedProj × BitVec 128)))
    (st0 : BlindConfig.State C) (u : BitVec 256 × BlindConfig.State C)
    (hu : u ∈ support (simulateQ (blindAnswer g) (C.serveResidual raw testOpt st0))) :
    u.2.skGuesses = st0.skGuesses ∧ u.2.advanceHit = st0.advanceHit ∧ u.2.covHit = st0.covHit := by
  rw [BlindConfig.blindAnswer_serveResidual] at hu
  cases hc : st0.cache raw with
  | some y =>
      rw [hc] at hu; simp only [support_pure, Set.mem_singleton_iff] at hu; subst hu; exact ⟨rfl, rfl, rfl⟩
  | none =>
      rw [hc] at hu; simp only [support_map, Set.mem_image] at hu
      obtain ⟨_, _, rfl⟩ := hu; exact ⟨rfl, rfl, rfl⟩

private theorem visibleStep_monotone {C : BlindConfig} [DecidableEq C.Source]
    (env : BlindConfig.AuxEnv C) (g : Table C.Source)
    (q : (MarkedSpec C.Sig).Domain) (st : BlindConfig.State C)
    (w : (MarkedSpec C.Sig).Range q × BlindConfig.State C)
    (hvis : w ∈ support ((C.visibleStep env g q).run st)) :
    (∀ x, x ∈ st.skGuesses → x ∈ w.2.skGuesses) ∧
    (st.advanceHit = true → w.2.advanceHit = true) ∧
    (st.covHit = true → w.2.covHit = true) := by
  cases q with
  | coin n =>
      dsimp only [BlindConfig.visibleStep, BlindConfig.blindStep, StateT.run] at hvis
      simp only [simulateQ_bind, simulateQ_query, blindAnswer, observeWorld, simulateQ_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hvis
      obtain ⟨_, _, rfl⟩ := hvis
      exact ⟨fun _ h => h, id, id⟩
  | honestKeygen =>
      dsimp only [BlindConfig.visibleStep, BlindConfig.blindStep, StateT.run] at hvis
      rw [BlindConfig.blindAnswer_discloseSource] at hvis
      simp only [support_pure, Set.mem_singleton_iff] at hvis; subst hvis
      exact ⟨fun _ h => h, id, id⟩
  | honestSignR m =>
      dsimp only [BlindConfig.visibleStep, BlindConfig.blindStep, StateT.run] at hvis
      cases h : st.signedR m with
      | none =>
          rw [h] at hvis
          simp only [simulateQ_bind, BlindConfig.blindAnswer_liftCoins, simulateQ_pure,
            mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hvis
          obtain ⟨_, _, _, _, rfl⟩ := hvis
          exact ⟨fun _ h => h, fun ha => by simp [ha], id⟩
      | some y =>
          rw [h] at hvis; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
          subst hvis; exact ⟨fun _ h => h, id, id⟩
  | honestSignPow m r ctr =>
      dsimp only [BlindConfig.visibleStep, BlindConfig.blindStep, StateT.run] at hvis
      cases h : st.cache (C.qHmsg ctr m r) with
      | some y =>
          rw [h] at hvis; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
          subst hvis; exact ⟨fun _ h => h, id, id⟩
      | none =>
          rw [h] at hvis
          simp only [simulateQ_bind, BlindConfig.blindAnswer_liftCoins, mem_support_bind_iff] at hvis
          obtain ⟨_, _, _, _, _, _, hvis⟩ := hvis
          split_ifs at hvis
          · cases ht : st.tapeRem with
            | nil =>
                rw [ht] at hvis
                simp only [simulateQ_bind, BlindConfig.blindAnswer_liftCoins, simulateQ_pure,
                  mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hvis
                obtain ⟨_, _, _, _, rfl⟩ := hvis; exact ⟨fun _ h => h, id, id⟩
            | cons row rem =>
                rw [ht] at hvis; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
                subst hvis; exact ⟨fun _ h => h, id, id⟩
          · simp only [simulateQ_bind, BlindConfig.blindAnswer_liftCoins, simulateQ_pure,
              mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hvis
            obtain ⟨_, _, _, _, rfl⟩ := hvis; exact ⟨fun _ h => h, id, id⟩
  | honestSignBody pos idxs hs r powCtr =>
      dsimp only [BlindConfig.visibleStep, BlindConfig.blindStep, StateT.run] at hvis
      cases h : C.signBodyPlan env.wotsPrefix pos idxs hs r powCtr with
      | none =>
          rw [h] at hvis; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
          subst hvis; exact ⟨fun _ h => h, id, id⟩
      | some p =>
          rw [h] at hvis; dsimp only at hvis
          simp only [simulateQ_bind, BlindConfig.blindAnswer_discloseList, pure_bind,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
          subst hvis; exact ⟨fun _ h => h, id, id⟩
  | pub raw =>
      dsimp only [BlindConfig.visibleStep, BlindConfig.blindStep, StateT.run] at hvis
      cases h1 : C.parseSkKeyed raw with
      | some skCand =>
          rw [h1] at hvis; dsimp only at hvis
          obtain ⟨hs, ha, hc⟩ := blindAnswer_serveResidual_flags g raw none _ w hvis
          exact ⟨fun _ hx => by rw [hs]; exact List.mem_cons_of_mem skCand hx,
            fun h => by rw [ha]; exact h, fun h => by rw [hc]; exact h⟩
      | none =>
          rw [h1] at hvis; dsimp only at hvis
          cases h2 : C.parseHmsg raw with
          | some x =>
              rw [h2] at hvis; dsimp only at hvis
              cases hc : st.cache raw with
              | some y =>
                  rw [hc] at hvis; simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
                  subst hvis; exact ⟨fun _ h => h, id, id⟩
              | none =>
                  rw [hc] at hvis
                  simp only [simulateQ_bind, BlindConfig.blindAnswer_freshRaw, simulateQ_pure,
                    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hvis
                  obtain ⟨_, _, rfl⟩ := hvis
                  exact ⟨fun _ h => h, id, fun h => by simp [h]⟩
          | none =>
              rw [h2] at hvis; dsimp only at hvis
              cases h3 : C.parseDigestC raw with
              | some x =>
                  rw [h3] at hvis; dsimp only at hvis
                  cases hs : st.seen (C.childRoot x.1) with
                  | none =>
                      rw [hs] at hvis
                      simp only [simulateQ_bind, BlindConfig.blindAnswer_emitGuess, pure_bind] at hvis
                      obtain ⟨hsk, ha, hc⟩ := blindAnswer_serveResidual_flags g raw _ _ w hvis
                      exact ⟨fun _ h => by rwa [hsk], fun h => by rwa [ha], fun h => by rwa [hc]⟩
                  | some rHon =>
                      rw [hs] at hvis; dsimp only at hvis
                      split_ifs at hvis
                      · cases hp : (env.wotsPrefix x.1)[x.2.2.toNat]? with
                        | some y =>
                            rw [hp] at hvis
                            simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
                            subst hvis; exact ⟨fun _ h => h, id, id⟩
                        | none =>
                            rw [hp] at hvis
                            obtain ⟨hsk, ha, hc⟩ := blindAnswer_serveResidual_flags g raw _ _ w hvis
                            exact ⟨fun _ h => by rwa [hsk], fun h => by rwa [ha], fun h => by rwa [hc]⟩
                      · obtain ⟨hsk, ha, hc⟩ := blindAnswer_serveResidual_flags g raw _ _ w hvis
                        exact ⟨fun _ h => by rwa [hsk], fun h => by rwa [ha], fun h => by rwa [hc]⟩
              | none =>
                  rw [h3] at hvis; dsimp only at hvis
                  cases h4 : C.parseSite raw with
                  | some x =>
                      rw [h4] at hvis; dsimp only at hvis
                      cases hi : inspectParents st.seen (C.parents x.1) x.2 with
                      | known =>
                          rw [hi] at hvis
                          simp only [simulateQ_bind, BlindConfig.blindAnswer_discloseSource,
                            pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hvis
                          subst hvis; exact ⟨fun _ h => h, id, id⟩
                      | different =>
                          rw [hi] at hvis
                          obtain ⟨hsk, ha, hc⟩ := blindAnswer_serveResidual_flags g raw _ _ w hvis
                          exact ⟨fun _ h => by rwa [hsk], fun h => by rwa [ha], fun h => by rwa [hc]⟩
                      | guess u val =>
                          rw [hi] at hvis
                          simp only [simulateQ_bind, BlindConfig.blindAnswer_emitGuess, pure_bind] at hvis
                          obtain ⟨hsk, ha, hc⟩ := blindAnswer_serveResidual_flags g raw _ _ w hvis
                          exact ⟨fun _ h => by rwa [hsk], fun h => by rwa [ha], fun h => by rwa [hc]⟩
                  | none =>
                      rw [h4] at hvis
                      obtain ⟨hsk, ha, hc⟩ := blindAnswer_serveResidual_flags g raw _ _ w hvis
                      exact ⟨fun _ h => by rwa [hsk], fun h => by rwa [ha], fun h => by rwa [hc]⟩

theorem isBad_sticky {C : BlindConfig} [DecidableEq C.Source]
    (sk : SecretKey) (env : BlindConfig.AuxEnv C) (g : Table C.Source) :
    ∀ (q : (MarkedSpec C.Sig).Domain) (bs : BlindStateC C), IsBadC sk bs →
      ∀ z ∈ support ((blindMonitorStepC env g q).run bs), IsBadC sk z.2 := by
  intro q ⟨st, gs⟩ hbad z hz
  dsimp only [blindMonitorStep, blindMonitorStepC, StateT.run] at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨res, hres, hzeq⟩ := hz
  simp only [support_pure, Set.mem_singleton_iff] at hzeq
  subst hzeq
  have hvis : res.1 ∈ support ((C.visibleStep env g q).run st) := by
    have hm : res.1 ∈ support (Prod.fst <$> (simulateQ (blindMonitor g)
        ((C.blindStep env q).run st)).run gs) := by
      rw [support_map]; exact Set.mem_image_of_mem _ hres
    rw [blindMonitor_fst] at hm; exact hm
  obtain ⟨hsk_m, hadv_m, hcov_m⟩ := visibleStep_monotone env g q st res.1 hvis
  rcases hbad with hsk | hadv | hcov | hbh
  · exact Or.inl (hsk_m sk hsk)
  · exact Or.inr (Or.inl (hadv_m hadv))
  · exact Or.inr (Or.inr (Or.inl (hcov_m hcov)))
  · exact Or.inr (Or.inr (Or.inr (blindMonitor_flag_sticky g ((C.blindStep env q).run st) gs.1 gs.2 hbh res hres)))

/-! ### 3. Full Coupling Invariant `CoupleRel` -/

structure CoupleRel (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (tape : DigestTape) (rs : RealState) (bs : BlindState) : Prop where
  notBad : ¬ IsBad sk bs
  extendsPlanted : ExtendsPlanted sk g hi wp rs.1
  rec_eq : bs.2.1 = bs.1.seen
  seen_agree : ∀ u (y : BitVec 128), bs.1.seen u = some y → y = g u
  rem_eq : rs.2.1 = bs.1.tapeRem
  tape_suffix :
    (rs.2.2.tapePops ≤ tape.length → ∃ pref, pref.length = rs.2.2.tapePops ∧ pref ++ bs.1.tapeRem = tape) ∧
    (tape.length ≤ rs.2.2.tapePops → bs.1.tapeRem = [])
  signedR_some : ∀ m (y : BitVec 256), bs.1.signedR m = some y → rs.1 (qR sk m) = some y
  signedR_none : ∀ m, bs.1.signedR m = none → rs.1 (qR sk m) = none
  cache_overlay : ∀ q, (∀ m, q ≠ qR sk m) → plantedCache sk g hi wp q = none → rs.1 q = bs.1.cache q
  cache_disj_planted : ∀ q, bs.1.cache q ≠ none → plantedCache sk g hi wp q = none
  rLedger_sound : ∀ m ctr r, bs.1.signedR m = none → rs.2.2.honestHmsg (w3QHmsg ctr m r) = false →
    bs.1.cache (w3QHmsg ctr m r) ≠ none → r ∈ targetsFor bs.1.rLedger m
  no_site_coll : ∀ v xs (y : BitVec 256), xs.length = (w3Parents v).length →
    bs.1.cache (w3QSite v xs) = some y → trunc128 y ≠ g (.inr v)
  no_digestC_coll : ∀ wid msgRoot ctr (y : BitVec 256),
    bs.1.cache (w3QDigestC wid msgRoot ctr) = some y →
    (digestCProjOfSplit w3SplitDigestC).proj y ≠ wotsTargetOfPrefix (wp wid)
  no_pub_cov : ∀ ctr m r (y : BitVec 256),
    bs.1.cache (w3QHmsg ctr m r) = some y → rs.2.2.honestHmsg (w3QHmsg ctr m r) = false →
    ¬ (powGood y = true ∧ distinctIdx (hmsgCporsIdx y) ∧
       covered tape (hmsgPos y) (hmsgCporsIdx y) (hmsgCporsH y))
  sec_cpors0 : ∀ pos pr b, bs.1.seen (.inl (.cpors pos pr, b)) ≠ none →
    ∃ row ∈ rs.2.2.signedBodies, ∃ j : Fin 9,
      row.1 = pos ∧ (row.2.1 j).toNat = 2 * pr.val + (if b then 1 else 0) ∧ row.2.2 j = false
  sec_cpors1 : ∀ pos lf, bs.1.seen (.inr (.cpChain pos lf ⟨0, by decide⟩)) ≠ none →
    ∃ row ∈ rs.2.2.signedBodies, ∃ j : Fin 9,
      row.1 = pos ∧ (row.2.1 j).toNat = lf.val
  sec_wots : ∀ wid pr b, bs.1.seen (.inl (.wots wid pr, b)) ≠ none →
    ∃ row ∈ rs.2.2.signedBodies, ∃ c dig,
      layerWotsId row.1 wid.1 = wid ∧ wotsAcceptOfPrefix (wp wid) = some (c, dig) ∧
      (wotsDigit dig ⟨2 * pr.val + (if b then 1 else 0), by cases b <;> have := pr.isLt <;> simp at * <;> omega⟩).toNat = 0
  sec_chain : ∀ wid ch stp, bs.1.seen (.inr (.chain wid ch stp)) ≠ none →
    ∃ row ∈ rs.2.2.signedBodies, ∃ c dig,
      layerWotsId row.1 wid.1 = wid ∧ wotsAcceptOfPrefix (wp wid) = some (c, dig) ∧
      (wotsDigit dig ch).toNat ≤ stp.val + 1
  signedBodies_valid : ∀ row ∈ rs.2.2.signedBodies, ∀ L : Fin 5,
    (wotsAcceptOfPrefix (wp (layerWotsId row.1 L))).isSome
  pub_site_seen : ∀ v, rs.2.2.pubQueried (w3QSite v ((w3Parents v).map g)) = true →
    ∀ u ∈ w3Parents v, bs.1.seen u ≠ none

theorem coupleRel_init (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape) :
    CoupleRel sk g hi wp tape (plantedCache sk g hi wp, tape, GhostTrace.init)
      (w3Config.initState tape, (fun _ => none, false)) where
  notBad := by simp [IsBad, IsBadC, BlindConfig.initState]
  extendsPlanted := extendsPlanted_plantedCache sk g hi wp (fun w => (hwp w).length_le)
  rec_eq := rfl
  seen_agree _ _ h := by simp [BlindConfig.initState] at h
  rem_eq := rfl
  tape_suffix := ⟨fun _ => ⟨[], rfl, rfl⟩, fun h => by
    have : tape.length = 0 := by dsimp only [GhostTrace.init] at h; omega
    exact List.eq_nil_of_length_eq_zero this⟩
  signedR_some _ _ h := by simp [BlindConfig.initState] at h
  signedR_none m _ := by
    cases h : plantedCache sk g hi wp (qR sk m) with
    | none => exact h
    | some y =>
        rcases plantedCache_some_cases h with ⟨sp, hq, _⟩ | ⟨v, hq, _⟩ | ⟨wid, k, _, hq⟩
        · have ht := congrArg queryTag hq
          cases sp with
          | wots wid _ => rcases wid with ⟨_, _, _⟩; simp [w3QSecret, TAG_R, TAG_PRF2_WOTS] at ht
          | cpors _ _ => simp [w3QSecret, TAG_R, TAG_PRF2_CP] at ht
        · have hd := congrArg w3DomainOf hq; simp at hd
        · have hd := congrArg w3DomainOf hq; simp at hd
  cache_overlay q _ hnone := by simp [BlindConfig.initState, hnone]
  cache_disj_planted _ h := by simp [BlindConfig.initState] at h
  rLedger_sound _ _ _ _ _ h := by simp [BlindConfig.initState] at h
  no_site_coll _ _ _ _ h := by simp [BlindConfig.initState] at h
  no_digestC_coll _ _ _ _ h := by simp [BlindConfig.initState] at h
  no_pub_cov _ _ _ _ h := by simp [BlindConfig.initState] at h
  sec_cpors0 _ _ _ h := by simp [BlindConfig.initState] at h
  sec_cpors1 _ _ h := by simp [BlindConfig.initState] at h
  sec_wots _ _ _ h := by simp [BlindConfig.initState] at h
  sec_chain _ _ _ h := by simp [BlindConfig.initState] at h
  signedBodies_valid _ h := by simp [GhostTrace.init] at h
  pub_site_seen _ h := by simp [GhostTrace.init] at h

/-! ### 4. Helper Lemmas for `one_step_lifts` -/

/-- Pure-to-pure `Lifts` when both sides return the same value and preserve `rel`. -/
theorem lifts_pure_pure {S T α : Type} {rel : S → T → Prop} {bad : T → Prop}
    {v : α} {s : S} {t : T} (h : rel s t) :
    Lifts rel bad (pure (v, s)) (pure (v, t)) := by
  apply lifts_pure_good
  intro y hy _
  simp only [support_pure, Set.mem_singleton_iff] at hy
  subst hy; exact ⟨rfl, h⟩

/-- If `my` ALWAYS raises `bad`, then `Lifts rel bad mx my` holds for ANY `mx`! -/
theorem lifts_of_ideal_bad {S T α : Type} {rel : S → T → Prop} {bad : T → Prop}
    (mx : ProbComp (α × S)) (my : ProbComp (α × T))
    (hbad : ∀ z ∈ support my, bad z.2) :
    Lifts rel bad mx my := by
  intro f g hf hg _
  have h1 : expectedValue mx f ≤ 1 := by
    calc expectedValue mx f ≤ expectedValue mx (fun _ => 1) := expectedValue_mono mx hf
      _ = 1 := expectedValue_const probFailure_eq_zero 1
  have h2 : expectedValue my g = 1 := by
    rw [← expectedValue_const (mx := my) probFailure_eq_zero 1]
    apply le_antisymm <;> apply expectedValue_mono_of_support <;> intro z hz <;> rw [hg z (hbad z hz)]
  rw [h2]; exact h1

/-- Pointwise bind congruence for `Lifts` on a shared `ProbComp` draw. -/
theorem lifts_bind_same {S T α γ : Type} {rel : S → T → Prop} {bad : T → Prop}
    (m : ProbComp γ) (fx : γ → ProbComp (α × S)) (fy : γ → ProbComp (α × T))
    (h : ∀ x, Lifts rel bad (fx x) (fy x)) :
    Lifts rel bad (m >>= fx) (m >>= fy) := by
  intro f g hf hg hcomp
  rw [expectedValue_bind, expectedValue_bind]
  exact expectedValue_mono m fun x => h x f g hf hg hcomp

/-- Transport `Lifts` across `evalSPMF` equality on `mx` or `my`. -/
theorem lifts_of_evalSPMF {S T α : Type} {rel : S → T → Prop} {bad : T → Prop}
    {mx₁ mx₂ : ProbComp (α × S)} {my₁ my₂ : ProbComp (α × T)}
    (hx : 𝒮[mx₁] = 𝒮[mx₂]) (hy : 𝒮[my₁] = 𝒮[my₂])
    (h : Lifts rel bad mx₂ my₂) :
    Lifts rel bad mx₁ my₁ := by
  intro f g hf hg hcomp
  rw [expectedValue_congr (evalSPMF_ext_iff.mp hx) f,
    expectedValue_congr (evalSPMF_ext_iff.mp hy) g]
  exact h f g hf hg hcomp

/-- Factor `$ᵗ BitVec 256` into `(r : BitVec 132, hi124 : BitVec 124)` matching `blindStep .honestSignR`. -/
private def splitREquiv : BitVec 256 ≃ BitVec 132 × BitVec 124 where
  toFun y := (y.extractLsb' 0 132, y.extractLsb' 132 124)
  invFun p := BitVec.cast (by norm_num) (p.2 ++ p.1)
  left_inv y := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h1 : i < 132
    · simp [h1]
    · have hsub : i - 132 < 124 := by omega
      have hadd : 132 + (i - 132) = i := by omega
      simp [h1, hsub, hadd]
  right_inv p := by
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      simp [hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append]
      have h1 : ¬ (132 + i < 132) := by omega
      have h2 : 132 + i - 132 = i := by omega
      simp [hi, h1, h2]

private theorem splitR_sample_eq :
    𝒮[do let r ← ($ᵗ BitVec 132 : ProbComp (BitVec 132))
         let hi124 ← ($ᵗ BitVec 124 : ProbComp (BitVec 124))
         pure (BitVec.cast (by norm_num) (hi124 ++ r) : BitVec 256)] =
    𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := by
  have hprod :
      𝒮[do let r ← ($ᵗ BitVec 132 : ProbComp (BitVec 132))
           let hi124 ← ($ᵗ BitVec 124 : ProbComp (BitVec 124))
           pure (r, hi124)] =
      𝒮[($ᵗ (BitVec 132 × BitVec 124) : ProbComp _)] := by
    rw [evalSPMF_ext_iff]; intro ⟨r, hi124⟩
    simp only [probOutput_bind_eq_tsum, probOutput_pure, probOutput_uniformSample,
      Fintype.card_prod, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _))]
    rw [tsum_eq_single r (fun x hx => by simp [hx.symm])]
    rw [tsum_eq_single hi124 (fun y hy => by simp [hy.symm])]
    simp
  have hmap : 𝒮[splitREquiv.symm <$> ($ᵗ (BitVec 132 × BitVec 124) : ProbComp _)] =
      𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] :=
    evalSPMF_map_bijective_uniform_cross (α := BitVec 132 × BitVec 124)
      splitREquiv.symm splitREquiv.symm.bijective
  calc
    𝒮[do let r ← ($ᵗ BitVec 132 : ProbComp (BitVec 132))
         let hi124 ← ($ᵗ BitVec 124 : ProbComp (BitVec 124))
         pure (BitVec.cast (by norm_num) (hi124 ++ r) : BitVec 256)]
        = 𝒮[splitREquiv.symm <$> (do
            let r ← ($ᵗ BitVec 132 : ProbComp (BitVec 132))
            let hi124 ← ($ᵗ BitVec 124 : ProbComp (BitVec 124))
            pure (r, hi124))] := by
          simp [map_bind, splitREquiv]
    _ = 𝒮[splitREquiv.symm <$> ($ᵗ (BitVec 132 × BitVec 124) : ProbComp _)] := by
          rw [evalSPMF_map, hprod, ← evalSPMF_map]
    _ = 𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256))] := hmap

private theorem recordList_apply_of_mem (g : Table w3Config.Source) (us : List w3Config.Source)
    (rec : Record w3Config.Source) {u : w3Config.Source} (hu : u ∈ us) :
    w3Config.recordList g us rec u = some (g u) := by
  induction us generalizing rec with
  | nil => simp at hu
  | cons a tl ih =>
      simp only [BlindConfig.recordList]
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hmem
      · by_cases htl : u ∈ tl
        · exact ih _ htl
        · have hkeep : ∀ (l : List w3Config.Source) (r : Record w3Config.Source),
              u ∉ l → w3Config.recordList g l r u = r u := by
            intro l
            induction l with
            | nil => intro _ _; rfl
            | cons b bs ihb =>
                intro r hnot
                simp only [BlindConfig.recordList]
                rw [ihb _ (fun hm => hnot (List.mem_cons_of_mem b hm))]
                exact Function.update_of_ne (fun heq => hnot (by rw [heq]; exact List.mem_cons_self ..)) _ _
          rw [hkeep tl _ htl, Function.update_self]
      · exact ih _ hmem

private theorem recordList_apply_of_not_mem (g : Table w3Config.Source) (us : List w3Config.Source)
    (rec : Record w3Config.Source) {u : w3Config.Source} (hu : u ∉ us) :
    w3Config.recordList g us rec u = rec u := by
  induction us generalizing rec with
  | nil => rfl
  | cons a tl ih =>
      simp only [BlindConfig.recordList]
      rw [ih _ (fun h => hu (List.mem_cons_of_mem a h))]
      exact Function.update_of_ne (fun heq => hu (by rw [heq]; exact List.mem_cons_self ..)) _ _

private theorem recordList_agree (g : Table w3Config.Source) (us : List w3Config.Source)
    (rec : Record w3Config.Source) (hrec : ∀ u y, rec u = some y → y = g u) :
    ∀ u y, w3Config.recordList g us rec u = some y → y = g u := by
  intro u y hy
  by_cases hu : u ∈ us
  · rw [recordList_apply_of_mem g us rec hu, Option.some.injEq] at hy
    exact hy.symm
  · rw [recordList_apply_of_not_mem g us rec hu] at hy
    exact hrec u y hy

private theorem buildSig_eq_of_recordList (g : Table w3Config.Source) (wp : W3WotsId → List (BitVec 256))
    (pos : BitVec 43) (idxs : CporsIdx) (hs : CporsH) (r : BitVec 132) (powCtr : BitVec 28)
    (us : List W3Source) (buildSig : (W3Source → BitVec 128) → Bytes SIG_BYTES)
    (hplan : w3SignBodyPlan wp pos idxs hs r powCtr = some (us, buildSig))
    (rec : Record w3Config.Source) :
    buildSig (fun u => (w3Config.recordList g us rec u).getD 0#128) = buildSig g := by
  have heval : ∀ u ∈ us, (w3Config.recordList g us rec u).getD 0#128 = g u := by
    intro u hu
    have hmem : (u : w3Config.Source) ∈ (us : List w3Config.Source) := hu
    rw [recordList_apply_of_mem g us rec hmem]; rfl
  unfold w3SignBodyPlan at hplan
  cases h0 : wotsAcceptOfPrefix (wp (layerWotsId pos 0)) with
  | none => simp [h0] at hplan
  | some p0 =>
    rcases p0 with ⟨c0, d0⟩
    cases h1 : wotsAcceptOfPrefix (wp (layerWotsId pos 1)) with
    | none => simp [h0, h1] at hplan
    | some p1 =>
      rcases p1 with ⟨c1, d1⟩
      cases h2 : wotsAcceptOfPrefix (wp (layerWotsId pos 2)) with
      | none => simp [h0, h1, h2] at hplan
      | some p2 =>
        rcases p2 with ⟨c2, d2⟩
        cases h3 : wotsAcceptOfPrefix (wp (layerWotsId pos 3)) with
        | none => simp [h0, h1, h2, h3] at hplan
        | some p3 =>
          rcases p3 with ⟨c3, d3⟩
          cases h4 : wotsAcceptOfPrefix (wp (layerWotsId pos 4)) with
          | none => simp [h0, h1, h2, h3, h4] at hplan
          | some p4 =>
            rcases p4 with ⟨c4, d4⟩
            have h0' : wotsAcceptOfPrefix (wp (layerWotsId pos ⟨0, by omega⟩)) = some (c0, d0) := h0
            have h1' : wotsAcceptOfPrefix (wp (layerWotsId pos ⟨1, by omega⟩)) = some (c1, d1) := h1
            have h2' : wotsAcceptOfPrefix (wp (layerWotsId pos ⟨2, by omega⟩)) = some (c2, d2) := h2
            have h3' : wotsAcceptOfPrefix (wp (layerWotsId pos ⟨3, by omega⟩)) = some (c3, d3) := h3
            have h4' : wotsAcceptOfPrefix (wp (layerWotsId pos ⟨4, by omega⟩)) = some (c4, d4) := h4
            rw [h0', h1', h2', h3', h4'] at hplan
            change some (_, _) = some (us, buildSig) at hplan
            injection hplan with hpair
            have hus := congrArg Prod.fst hpair
            have hbuild := congrArg Prod.snd hpair
            dsimp only at hus hbuild
            subst hbuild
            dsimp only
            apply congrArg encodeSig
            congr 1
            · have hch : ∀ j : Fin 9,
                  cpChainSource pos ((cpSortedOfFields idxs hs).getD j.val 0 / CP_C)
                    ((cpSortedOfFields idxs hs).getD j.val 0 % CP_C) ∈ us := fun j => by
                rw [← hus]
                simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
                left; left; left; left; left; left
                exact ⟨j, rfl⟩
              have hoct : ∀ u ∈ cpOctSources pos (cpSortedOfFields idxs hs), u ∈ us := fun u hu => by
                rw [← hus]
                simp only [List.mem_append]
                left; left; left; left; left; right
                exact hu
              have hmap_oct : (cpOctSources pos (cpSortedOfFields idxs hs)).map
                  (fun u => (w3Config.recordList g us rec u).getD 0#128) =
                  (cpOctSources pos (cpSortedOfFields idxs hs)).map g :=
                List.map_congr_left fun u hu => heval u (hoct u hu)
              congr 1
              · funext j; exact heval _ (hch j)
              · funext i; exact congrArg (fun l => l.getD i.val 0#128) hmap_oct
            · have hw0 : ∀ j, wotsSigSource (layerWotsId pos 0) d0 j ∈ us := fun j => by
                rw [← hus]; simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
                left; left; left; left; right; left; exact ⟨j, rfl⟩
              have ha0 : ∀ j, xmssAuthSource 0 (layerWotsId pos 0).2.1 (layerWotsId pos 0).2.2 j ∈ us := fun j => by
                rw [← hus]; simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
                left; left; left; left; right; right; exact ⟨j, rfl⟩
              have hw1 : ∀ j, wotsSigSource (layerWotsId pos 1) d1 j ∈ us := fun j => by
                rw [← hus]; simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
                left; left; left; right; left; exact ⟨j, rfl⟩
              have ha1 : ∀ j, xmssAuthSource 1 (layerWotsId pos 1).2.1 (layerWotsId pos 1).2.2 j ∈ us := fun j => by
                rw [← hus]; simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
                left; left; left; right; right; exact ⟨j, rfl⟩
              have hw2 : ∀ j, wotsSigSource (layerWotsId pos 2) d2 j ∈ us := fun j => by
                rw [← hus]; simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
                left; left; right; left; exact ⟨j, rfl⟩
              have ha2 : ∀ j, xmssAuthSource 2 (layerWotsId pos 2).2.1 (layerWotsId pos 2).2.2 j ∈ us := fun j => by
                rw [← hus]; simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
                left; left; right; right; exact ⟨j, rfl⟩
              have hw3 : ∀ j, wotsSigSource (layerWotsId pos 3) d3 j ∈ us := fun j => by
                rw [← hus]; simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
                left; right; left; exact ⟨j, rfl⟩
              have ha3 : ∀ j, xmssAuthSource 3 (layerWotsId pos 3).2.1 (layerWotsId pos 3).2.2 j ∈ us := fun j => by
                rw [← hus]; simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
                left; right; right; exact ⟨j, rfl⟩
              have hw4 : ∀ j, wotsSigSource (layerWotsId pos 4) d4 j ∈ us := fun j => by
                rw [← hus]; simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
                right; left; exact ⟨j, rfl⟩
              have ha4 : ∀ j, xmssAuthSource 4 (layerWotsId pos 4).2.1 (layerWotsId pos 4).2.2 j ∈ us := fun j => by
                rw [← hus]; simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and]
                right; right; exact ⟨j, rfl⟩
              refine congr (congr (congr (congr (congrArg HtSig.mk ?_) ?_) ?_) ?_) ?_
              · exact congr (congrArg (LayerSig.mk c0) (funext fun j => heval _ (hw0 j))) (funext fun j => heval _ (ha0 j))
              · exact congr (congrArg (LayerSig.mk c1) (funext fun j => heval _ (hw1 j))) (funext fun j => heval _ (ha1 j))
              · exact congr (congrArg (LayerSig.mk c2) (funext fun j => heval _ (hw2 j))) (funext fun j => heval _ (ha2 j))
              · exact congr (congrArg (LayerSig.mk c3) (funext fun j => heval _ (hw3 j))) (funext fun j => heval _ (ha3 j))
              · exact congr (congrArg (LayerSig.mk c4) (funext fun j => heval _ (hw4 j))) (funext fun j => heval _ (ha4 j))

private theorem inspectParents_eq_map_of_known (g : Table W3Source) (rec : Record W3Source)
    (hagree : ∀ u y, rec u = some y → y = g u) (ps : List W3Source) (xs : List (Bytes 16))
    (hknown : inspectParents rec ps xs = .known) :
    xs = ps.map g ∧ ∀ u ∈ ps, rec u ≠ none := by
  induction ps generalizing xs with
  | nil =>
      cases xs with
      | nil => simp
      | cons _ _ => simp [inspectParents] at hknown
  | cons p ps ih =>
      cases xs with
      | nil => simp [inspectParents] at hknown
      | cons x xs =>
          simp only [inspectParents] at hknown
          cases hp : rec p with
          | none =>
              rw [hp] at hknown
              cases hrec : inspectParents rec ps xs <;> simp [hrec] at hknown
          | some v =>
              rw [hp] at hknown; dsimp only at hknown
              split_ifs at hknown with hxv
              · have hx : x = g p := (beq_iff_eq.mp hxv).trans (hagree p v hp)
                obtain ⟨hxs, hall⟩ := ih xs hknown
                refine ⟨by simp [hx, hxs], fun u hu => ?_⟩
                simp only [List.mem_cons] at hu
                rcases hu with rfl | hm
                · simp [hp]
                · exact hall u hm

private theorem inspectParents_ne_of_different (g : Table W3Source) (rec : Record W3Source)
    (hagree : ∀ u y, rec u = some y → y = g u) (ps : List W3Source) (xs : List (Bytes 16))
    (hdiff : inspectParents rec ps xs = .different) :
    xs ≠ ps.map g := by
  induction ps generalizing xs with
  | nil =>
      cases xs with
      | nil => simp [inspectParents] at hdiff
      | cons _ _ => simp
  | cons p ps ih =>
      cases xs with
      | nil => simp
      | cons x xs =>
          simp only [inspectParents] at hdiff
          cases hp : rec p with
          | none =>
              rw [hp] at hdiff
              cases hrec : inspectParents rec ps xs with
              | different =>
                  intro heq; simp only [List.map_cons, List.cons.injEq] at heq
                  exact ih xs hrec heq.2
              | known => rw [hrec] at hdiff; simp at hdiff
              | guess _ _ => rw [hrec] at hdiff; simp at hdiff
          | some v =>
              rw [hp] at hdiff; dsimp only at hdiff
              split_ifs at hdiff with hxv
              · intro heq; simp only [List.map_cons, List.cons.injEq] at heq
                exact ih xs hdiff heq.2
              · intro heq; simp only [List.map_cons, List.cons.injEq] at heq
                have hv : v = g p := hagree p v hp
                have : (x == v) = true := beq_iff_eq.mpr (heq.1.trans hv.symm)
                exact hxv this

private theorem inspectParents_guess_props (g : Table W3Source) (rec : Record W3Source)
    (_hagree : ∀ u y, rec u = some y → y = g u) (ps : List W3Source) (xs : List (Bytes 16))
    {u : W3Source} {x : Bytes 16} (hguess : inspectParents rec ps xs = .guess u x) :
    rec u = none ∧ (x ≠ g u → xs ≠ ps.map g) := by
  induction ps generalizing xs with
  | nil => cases xs <;> simp [inspectParents] at hguess
  | cons p ps ih =>
      cases xs with
      | nil => simp [inspectParents] at hguess
      | cons y ys =>
          simp only [inspectParents] at hguess
          cases hp : rec p with
          | none =>
              rw [hp] at hguess
              cases hrec : inspectParents rec ps ys with
              | different => rw [hrec] at hguess; simp at hguess
              | known =>
                  rw [hrec] at hguess; cases hguess
                  refine ⟨hp, fun hne heq => ?_⟩
                  simp only [List.map_cons, List.cons.injEq] at heq
                  exact hne heq.1
              | guess _ _ =>
                  rw [hrec] at hguess; cases hguess
                  refine ⟨hp, fun hne heq => ?_⟩
                  simp only [List.map_cons, List.cons.injEq] at heq
                  exact hne heq.1
          | some v =>
              rw [hp] at hguess; dsimp only at hguess
              split_ifs at hguess with hyv
              · obtain ⟨hnone, hne⟩ := ih ys hguess
                refine ⟨hnone, fun hx heq => ?_⟩
                simp only [List.map_cons, List.cons.injEq] at heq
                exact hne hx heq.2

private theorem plantedCache_none_of_site_ne {sk g hi wp v xs}
    (hlen : xs.length = (w3Parents v).length) (hne : xs ≠ (w3Parents v).map g) :
    plantedCache sk g hi wp (w3QSite v xs) = none := by
  cases h : plantedCache sk g hi wp (w3QSite v xs) with
  | none => rfl
  | some y =>
      exfalso
      rcases plantedCache_some_cases h with ⟨sp, hq, _⟩ | ⟨v', hq, _⟩ | ⟨wid, k, _, hq⟩
      · exact (SpecModel.w3QSecret_ne_w3QSite sk sp v xs).symm hq
      · obtain ⟨rfl, hxs⟩ := w3QSite_inj hlen (by simp) hq
        exact hne hxs
      · exact SpecModel.w3QSite_ne_w3QDigestC v xs wid _ _ hq

private theorem plantedCache_none_of_digestC_ne {sk g hi wp wid msgRoot ctr}
    (hwp : ∀ w, ValidWotsPrefix (wp w))
    (hne : msgRoot ≠ g (w3ChildRoot wid) ∨ (wp wid)[ctr.toNat]? = none) :
    plantedCache sk g hi wp (w3QDigestC wid msgRoot ctr) = none := by
  cases h : plantedCache sk g hi wp (w3QDigestC wid msgRoot ctr) with
  | none => rfl
  | some y =>
      exfalso
      rcases plantedCache_some_cases h with ⟨sp, hq, _⟩ | ⟨v, hq, _⟩ | ⟨wid', k, hk, hq⟩
      · exact (SpecModel.w3QSecret_ne_w3QDigestC sk sp wid msgRoot ctr).symm hq
      · exact (SpecModel.w3QSite_ne_w3QDigestC v _ wid msgRoot ctr).symm hq
      · obtain ⟨rfl, hm, hctr⟩ := w3QDigestC_inj.mp hq
        rcases hne with hmne | hnone
        · exact hmne hm
        · have hklt : k < (wp wid).length := by
            by_contra hge
            rw [List.getElem?_eq_none (by omega)] at hk; simp at hk
          have hk24 : k < 2 ^ 24 := by
            have hle := (hwp wid).length_le
            unfold T_WOTS at hle; omega
          have htoNat : ctr.toNat = k := by
            rw [hctr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk24]
          rw [htoNat, hk] at hnone; simp at hnone

private theorem plantedCache_none_of_hmsg (sk g hi wp ctr m r) :
    plantedCache sk g hi wp (w3QHmsg ctr m r) = none := by
  cases h : plantedCache sk g hi wp (w3QHmsg ctr m r) with
  | none => rfl
  | some y =>
      exfalso
      rcases plantedCache_some_cases h with ⟨sp, hq, _⟩ | ⟨v, hq, _⟩ | ⟨wid, k, _, hq⟩
      · have hd := congrArg w3DomainOf hq; simp at hd
      · have hd := congrArg w3DomainOf hq; simp at hd
      · have hd := congrArg w3DomainOf hq; simp at hd

private theorem w3DomainOf_of_parseSkKeyed {q : Query} {skCand : SecretKey}
    (hp : w3ParseSkKeyed q = some skCand) : w3DomainOf q = .skKeyed := by
  classical
  unfold w3ParseSkKeyed at hp
  split_ifs at hp with h1 h2
  · obtain ⟨m, hm⟩ := Classical.choose_spec h1
    rw [hm]; exact w3DomainOf_qR _ _
  · obtain ⟨sp, hsp⟩ := Classical.choose_spec h2
    rw [hsp]; exact w3DomainOf_w3QSecret _ _

private theorem plantedCache_none_of_skKeyed_ne {sk g hi wp q skCand}
    (hp : w3ParseSkKeyed q = some skCand) (hne : skCand ≠ sk) :
    plantedCache sk g hi wp q = none ∧ ∀ m, q ≠ qR sk m := by
  refine ⟨?_, ?_⟩
  · cases h : plantedCache sk g hi wp q with
    | none => rfl
    | some y =>
        exfalso
        rcases plantedCache_some_cases h with ⟨sp, rfl, _⟩ | ⟨v, rfl, _⟩ | ⟨wid, k, _, rfl⟩
        · simp only [w3ParseSkKeyed_w3QSecret, Option.some.injEq] at hp; exact hne hp.symm
        · have hd := w3DomainOf_of_parseSkKeyed hp; rw [w3DomainOf_w3QSite] at hd; cases hd
        · have hd := w3DomainOf_of_parseSkKeyed hp; rw [w3DomainOf_w3QDigestC] at hd; cases hd
  · intro m heq; subst heq
    simp only [w3ParseSkKeyed_qR, Option.some.injEq] at hp; exact hne hp.symm

private theorem plantedCache_none_of_unparsed {sk g hi wp q}
    (h1 : w3ParseSkKeyed q = none) (h3 : w3ParseDigestC q = none) (h4 : w3ParseSite q = none) :
    plantedCache sk g hi wp q = none ∧ ∀ m, q ≠ qR sk m := by
  refine ⟨?_, ?_⟩
  · cases h : plantedCache sk g hi wp q with
    | none => rfl
    | some y =>
        exfalso
        rcases plantedCache_some_cases h with ⟨sp, rfl, _⟩ | ⟨v, rfl, _⟩ | ⟨wid, k, _, rfl⟩
        · rw [w3ParseSkKeyed_w3QSecret] at h1; cases h1
        · rw [w3ParseSite_w3QSite (v := v) (by simp)] at h4; cases h4
        · rw [w3ParseDigestC_w3QDigestC] at h3; cases h3
  · intro m heq; subst heq; rw [w3ParseSkKeyed_qR] at h1; cases h1

private theorem qR_ne_of_not_skKeyed {sk q} (h : w3ParseSkKeyed q = none) (m : Message) :
    q ≠ qR sk m := fun heq => by subst heq; rw [w3ParseSkKeyed_qR] at h; cases h

/-! ### 5. Main Single-Step Coupling Theorem (`one_step_lifts`) -/

/-- Auxiliary lemma for serving a residual (non-planted, non-`qR`) query in lockstep when both
real and blind sides agree on `c q = st.cache q`. -/
private theorem run_worldOracle_query (q : Query) (c : QueryCache HashSpec) :
    (simulateQ worldOracle (liftM (HashSpec.query q) : OracleComp World (BitVec 256))).run c =
      (HashSpec.randomOracle q).run c := by
  change (simulateQ worldOracle (liftM (OracleSpec.query (spec := World) (.inr q)))).run c = _
  rw [simulateQ_query]
  change (id <$> worldOracle (.inr q)).run c = _
  rw [id_map]; rfl

private theorem lifts_serveResidual {sk : SecretKey} {g : Table w3Config.Source}
    {hi : W3PublicSite → BitVec 128} {wp : W3WotsId → List (BitVec 256)} {tape : DigestTape}
    (_hwp : ∀ w, ValidWotsPrefix (wp w))
    {c : QueryCache HashSpec} {rem : DigestTape} {gh : GhostTrace}
    {st st0 : BlindConfig.State w3Config} {gs : Record w3Config.Source × Bool}
    (hrel : CoupleRel sk g hi wp tape (c, rem, gh) (st, gs))
    (q : Query) (testOpt : Option ((BalancedProj × w3Config.Source) ⊕ (BalancedProj × BitVec 128)))
    (hnotR : ∀ m, q ≠ qR sk m) (hnotPl : plantedCache sk g hi wp q = none)
    (hst0_seen : st0.seen = st.seen) (hst0_cache : st0.cache = st.cache)
    (hst0_signedR : st0.signedR = st.signedR) (hst0_tapeRem : st0.tapeRem = st.tapeRem)
    (hst0_adv : st0.advanceHit = st.advanceHit) (hst0_cov : st0.covHit = st.covHit)
    (hst0_sk : sk ∉ st0.skGuesses)
    (hst0_rLedger : ∀ m ctr r, st0.signedR m = none → gh.honestHmsg (w3QHmsg ctr m r) = false →
      st0.cache (w3QHmsg ctr m r) ≠ none → r ∈ targetsFor st0.rLedger m)
    (hnotHmsg : ∀ ctr m r, q ≠ w3QHmsg ctr m r)
    (hsite_ok : ∀ v xs (_y : BitVec 256), xs.length = (w3Parents v).length → q = w3QSite v xs →
      (match testOpt with
       | none => False
       | some (.inl (bp, d)) => bp = low128Proj ∧ d = .inr v
       | some (.inr _) => False))
    (hdig_ok : ∀ wid msgRoot ctr, q = w3QDigestC wid msgRoot ctr →
      (match testOpt with
       | none => False
       | some (.inl _) => False
       | some (.inr (bp, tgt)) => bp = digestCProjOfSplit w3SplitDigestC ∧ tgt = wotsTargetOfPrefix (wp wid))) :
    Lifts (CoupleRel sk g hi wp tape) (IsBad sk)
      ((ghostTapeStep sk (.pub q)).run (c, rem, gh))
      ((simulateQ (blindMonitor g) (w3Config.serveResidual q testOpt st0)).run gs >>=
        fun res => pure (res.1.1, (res.1.2, res.2))) := by
  have hceq : c q = st0.cache q := by
    rw [hst0_cache]; exact hrel.cache_overlay q hnotR hnotPl
  let gh' : GhostTrace := { gh with pubQueried := Function.update gh.pubQueried q true }
  have hnotSiteHon : ∀ v, q ≠ w3QSite v ((w3Parents v).map g) := by
    intro v heq; subst heq
    have hps : plantedCache sk g hi wp (w3QSite v ((w3Parents v).map g)) =
        some (BlindConfig.combine128 (g (.inr v)) (hi v)) := plantedCache_site sk g hi wp v
    rw [hps] at hnotPl; cases hnotPl
  have hpub_pres : ∀ v, gh'.pubQueried (w3QSite v ((w3Parents v).map g)) = true →
      ∀ u ∈ w3Parents v, st0.seen u ≠ none := by
    intro v hv u hu
    dsimp only [gh'] at hv
    rw [Function.update_of_ne (hnotSiteHon v).symm] at hv
    rw [hst0_seen]; exact hrel.pub_site_seen v hv u hu
  have hreal : (ghostTapeStep sk (.pub q)).run (c, rem, gh) =
      (HashSpec.randomOracle q).run c >>= fun r => pure (r.1, (r.2, rem, gh')) := by
    dsimp only [ghostTapeStep, StateT.run, w3Expand]
    change ((simulateQ worldOracle (liftM (HashSpec.query q) : OracleComp World (BitVec 256))).run c) >>= _ = _
    rw [run_worldOracle_query]; rfl
  rw [hreal, randomOracle.run_eq, blindMonitor_serveResidual]
  cases hc : st0.cache q with
  | some y =>
      rw [hceq, hc]
      simp only [pure_bind]
      apply lifts_pure_pure
      refine ⟨?_, hrel.extendsPlanted, by rw [hst0_seen]; exact hrel.rec_eq,
        by rw [hst0_seen]; exact hrel.seen_agree, by rw [hst0_tapeRem]; exact hrel.rem_eq,
        by rw [hst0_tapeRem]; exact hrel.tape_suffix,
        by rw [hst0_signedR]; exact hrel.signedR_some,
        by rw [hst0_signedR]; exact hrel.signedR_none,
        by rw [hst0_cache]; exact hrel.cache_overlay,
        by rw [hst0_cache]; exact hrel.cache_disj_planted,
        hst0_rLedger,
        by rw [hst0_cache]; exact hrel.no_site_coll,
        by rw [hst0_cache]; exact hrel.no_digestC_coll,
        by rw [hst0_cache]; exact hrel.no_pub_cov,
        by rw [hst0_seen]; exact hrel.sec_cpors0,
        by rw [hst0_seen]; exact hrel.sec_cpors1,
        by rw [hst0_seen]; exact hrel.sec_wots,
        by rw [hst0_seen]; exact hrel.sec_chain,
        hrel.signedBodies_valid,
        hpub_pres⟩
      rintro (h1 | h2 | h3 | h4)
      · exact hst0_sk h1
      · exact hrel.notBad (Or.inr (Or.inl (hst0_adv ▸ h2)))
      · exact hrel.notBad (Or.inr (Or.inr (Or.inl (hst0_cov ▸ h3))))
      · exact hrel.notBad (Or.inr (Or.inr (Or.inr h4)))
  | none =>
      rw [hceq, hc]
      simp only [bind_assoc, pure_bind]
      have hreal_map : (do let y ← ($ᵗ BitVec 256 : ProbComp (BitVec 256)); pure (y, (c.cacheQuery q y, rem, gh'))) =
          (fun y : BitVec 256 => (y, (c.cacheQuery q y, rem, gh'))) <$> ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
        rw [map_eq_bind_pure_comp]; rfl
      have hbl_map : (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
          pure (y, ({ st0 with cache := st0.cache.cacheQuery q y }, (gs.1, gs.2 || serveHit g testOpt y)))) =
          (fun y : BitVec 256 =>
            (y, ({ st0 with cache := st0.cache.cacheQuery q y }, (gs.1, gs.2 || serveHit g testOpt y)))) <$>
          ($ᵗ BitVec 256 : ProbComp (BitVec 256)) := by
        rw [map_eq_bind_pure_comp]; rfl
      rw [hreal_map, hbl_map]
      apply lifts_mapped
      intro y hnb
      dsimp only at hnb ⊢
      refine ⟨rfl, ?_⟩
      have hgs2 : gs.2 = false := by
        cases h : gs.2
        · rfl
        · exact False.elim (hrel.notBad (Or.inr (Or.inr (Or.inr h))))
      have hhit_false : serveHit g testOpt y = false := by
        cases hh : serveHit g testOpt y
        · rfl
        · exfalso; exact hnb (Or.inr (Or.inr (Or.inr (by simp [hh]))))
      refine ⟨hnb, hrel.extendsPlanted.cacheQuery (by dsimp only; rw [hceq, hc]) y,
        by dsimp only; rw [hst0_seen]; exact hrel.rec_eq,
        by dsimp only; rw [hst0_seen]; exact hrel.seen_agree,
        by dsimp only; rw [hst0_tapeRem]; exact hrel.rem_eq,
        by dsimp only; rw [hst0_tapeRem]; exact hrel.tape_suffix,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by dsimp only; rw [hst0_seen]; exact hrel.sec_cpors0,
        by dsimp only; rw [hst0_seen]; exact hrel.sec_cpors1,
        by dsimp only; rw [hst0_seen]; exact hrel.sec_wots,
        by dsimp only; rw [hst0_seen]; exact hrel.sec_chain,
        hrel.signedBodies_valid,
        hpub_pres⟩
      · intro m z hz; dsimp only at hz ⊢
        rw [QueryCache.cacheQuery_of_ne c y (hnotR m).symm]
        rw [hst0_signedR] at hz; exact hrel.signedR_some m z hz
      · intro m hm; dsimp only at hm ⊢
        rw [QueryCache.cacheQuery_of_ne c y (hnotR m).symm]
        rw [hst0_signedR] at hm; exact hrel.signedR_none m hm
      · intro q' hqR hqPl; dsimp only
        by_cases heq : q' = q
        · subst heq; simp [QueryCache.cacheQuery_self]
        · rw [QueryCache.cacheQuery_of_ne c y heq, QueryCache.cacheQuery_of_ne st0.cache y heq,
            hst0_cache]
          exact hrel.cache_overlay q' hqR hqPl
      · intro q' hne; dsimp only at hne
        by_cases heq : q' = q
        · subst heq; exact hnotPl
        · rw [QueryCache.cacheQuery_of_ne st0.cache y heq, hst0_cache] at hne
          exact hrel.cache_disj_planted q' hne
      · intro m ctr r hsr hhm hne; dsimp only at hsr hhm hne ⊢
        rw [QueryCache.cacheQuery_of_ne st0.cache y (hnotHmsg ctr m r).symm] at hne
        exact hst0_rLedger m ctr r hsr hhm hne
      · intro v xs z hlen hz; dsimp only at hz
        by_cases heq : w3QSite v xs = q
        · rw [heq, QueryCache.cacheQuery_self, Option.some.injEq] at hz
          subst hz
          have hok := hsite_ok v xs y hlen heq.symm
          cases testOpt with
          | none => exact False.elim hok
          | some t =>
              cases t with
              | inl bd =>
                  rcases bd with ⟨bp, d⟩
                  rcases hok with ⟨rfl, rfl⟩
                  simp only [serveHit, decide_eq_false_iff_not] at hhit_false
                  exact hhit_false
              | inr _ => exact False.elim hok
        · rw [QueryCache.cacheQuery_of_ne st0.cache y heq, hst0_cache] at hz
          exact hrel.no_site_coll v xs z hlen hz
      · intro wid msgRoot ctr z hz; dsimp only at hz
        by_cases heq : w3QDigestC wid msgRoot ctr = q
        · rw [heq, QueryCache.cacheQuery_self, Option.some.injEq] at hz
          subst hz
          have hok := hdig_ok wid msgRoot ctr heq.symm
          cases testOpt with
          | none => exact False.elim hok
          | some t =>
              cases t with
              | inl _ => exact False.elim hok
              | inr bt =>
                  rcases bt with ⟨bp, tgt⟩
                  rcases hok with ⟨rfl, rfl⟩
                  simp only [serveHit, decide_eq_false_iff_not] at hhit_false
                  exact hhit_false
        · rw [QueryCache.cacheQuery_of_ne st0.cache y heq, hst0_cache] at hz
          exact hrel.no_digestC_coll wid msgRoot ctr z hz
      · intro ctr m r z hz hhm; dsimp only at hz hhm
        rw [QueryCache.cacheQuery_of_ne st0.cache y (hnotHmsg ctr m r).symm, hst0_cache] at hz
        exact hrel.no_pub_cov ctr m r z hz hhm

/-- **Main Single-Step Coupling Theorem**: every `W3Marked` query lifts `CoupleRel` from
`ghostTapeStep sk` to `blindMonitorStep (w3MkEnv tape (hi, wp)) g` modulo `IsBad sk`. -/
private theorem blindMonitorStep_run (env : BlindConfig.AuxEnv w3Config) (g : Table w3Config.Source)
    (q : W3Marked.Domain) (bs : BlindState) :
    (blindMonitorStep env g q).run bs =
      (simulateQ (blindMonitor g) (w3Config.blindStep env q bs.1)).run bs.2 >>=
        fun res => pure (res.1.1, (res.1.2, res.2)) := rfl

private theorem ghostTapeStep_honestSignPow_run (sk : SecretKey) (m : Message) (r : BitVec 132)
    (ctr : BitVec 28) (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace) :
    (ghostTapeStep sk (.honestSignPow m r ctr)).run (c, rem, gh) =
      (let q := w3QHmsg ctr m r
       match c q with
       | some y => pure (y, (c, rem, gh))
       | none => do
           let powBits ← ($ᵗ BitVec 16 : ProbComp (BitVec 16))
           let idxRaw ← ($ᵗ CporsIdx : ProbComp CporsIdx)
           let restBits ← ($ᵗ BitVec 35 : ProbComp (BitVec 35))
           let gh0 := { gh with honestHmsg := Function.update gh.honestHmsg q true }
           if powOk powBits && w3IdxAccept idxRaw then
             let gh1 := { gh0 with tapePops := gh0.tapePops + 1 }
             match rem with
             | row :: rem' =>
                 let y := w3SplitHmsg.symm (row.1, powBits, row.2.1, row.2.2, restBits)
                 pure (y, (c.cacheQuery q y, rem', gh1))
             | [] => do
                 let pos ← ($ᵗ Pos : ProbComp Pos)
                 let h ← ($ᵗ CporsH : ProbComp CporsH)
                 let y := w3SplitHmsg.symm (pos, powBits, idxRaw, h, restBits)
                 pure (y, (c.cacheQuery q y, [], gh1))
           else do
             let pos ← ($ᵗ Pos : ProbComp Pos)
             let h ← ($ᵗ CporsH : ProbComp CporsH)
             let y := w3SplitHmsg.symm (pos, powBits, idxRaw, h, restBits)
             pure (y, (c.cacheQuery q y, rem, gh0))) := rfl

private theorem w3Config_pkSource : w3Config.pkSource = w3PkSource := by dsimp only [w3Config]
private theorem w3Config_qHmsg (c : BitVec 28) (m : Message) (r : BitVec 132) :
    w3Config.qHmsg c m r = w3QHmsg c m r := by dsimp only [w3Config]
private theorem w3Config_splitHmsg : w3Config.splitHmsg = w3SplitHmsg := by dsimp only [w3Config]
private theorem w3Config_idxAccept : w3Config.idxAccept = w3IdxAccept := by dsimp only [w3Config]
private theorem w3Config_signBodyPlan_eq : w3Config.signBodyPlan = w3SignBodyPlan := by dsimp only [w3Config]
private theorem w3Config_parseSkKeyed_eq : w3Config.parseSkKeyed = w3ParseSkKeyed := by dsimp only [w3Config]
private theorem w3Config_parseHmsg_eq : w3Config.parseHmsg = w3ParseHmsg := by dsimp only [w3Config]
private theorem w3Config_parseDigestC_eq : w3Config.parseDigestC = w3ParseDigestC := by dsimp only [w3Config]
private theorem w3Config_parseSite_eq : w3Config.parseSite = w3ParseSite := by dsimp only [w3Config]
private theorem w3Config_childRoot (wid : W3WotsId) : w3Config.childRoot wid = w3ChildRoot wid := by dsimp only [w3Config]
private theorem w3Config_parents (v : W3PublicSite) : w3Config.parents v = w3Parents v := by dsimp only [w3Config]
private theorem w3Config_domainOf (q : Query) : w3Config.domainOf q = w3DomainOf q := by dsimp only [w3Config]

private theorem blindMonitorStep_run2 {C : BlindConfig} [DecidableEq C.Source]
    (env : BlindConfig.AuxEnv C) (g : Table C.Source) (q : (MarkedSpec C.Sig).Domain)
    (st : BlindConfig.State C) (gs : Record C.Source × Bool) :
    (blindMonitorStepC env g q).run (st, gs) =
      (simulateQ (blindMonitor g) (C.blindStep env q st)).run gs >>=
        fun res => pure (res.1.1, (res.1.2, res.2)) := rfl

private theorem blindStep_coin {C : BlindConfig} (env : BlindConfig.AuxEnv C)
    (n : Nat) (st : BlindConfig.State C) :
    C.blindStep env (.coin n) st =
      (do let y ← (liftM (OracleSpec.query (spec := BlindSpec C.Source) (.inl (.inl (.inl n)))) :
            OracleComp (BlindSpec C.Source) _)
          pure (y, st)) := rfl

private theorem blindStep_keygen {C : BlindConfig} (env : BlindConfig.AuxEnv C)
    (st : BlindConfig.State C) :
    C.blindStep env .honestKeygen st = C.discloseSource C.pkSource st := rfl

private theorem blindStep_signR {C : BlindConfig} (env : BlindConfig.AuxEnv C)
    (m : Message) (st : BlindConfig.State C) :
    C.blindStep env (.honestSignR m) st =
      (match st.signedR m with
      | some y => pure (y, { st with rLedger := withdraw m st.rLedger })
      | none => do
          let r ← C.liftCoins ($ᵗ BitVec 132 : ProbComp (BitVec 132))
          let hi124 ← C.liftCoins ($ᵗ BitVec 124 : ProbComp (BitVec 124))
          let y : BitVec 256 := BitVec.cast (by norm_num) (hi124 ++ r)
          let hit := decide (r ∈ targetsFor st.rLedger m)
          pure (y,
            { st with
              signedR := Function.update st.signedR m (some y)
              rLedger := withdraw m st.rLedger
              advanceHit := st.advanceHit || hit })) := rfl

private theorem blindStep_signPow {C : BlindConfig} (env : BlindConfig.AuxEnv C)
    (m : Message) (r : BitVec 132) (ctr : BitVec 28) (st : BlindConfig.State C) :
    C.blindStep env (.honestSignPow m r ctr) st =
      (let q := C.qHmsg ctr m r
      match st.cache q with
      | some y => pure (y, st)
      | none => do
          let powBits ← C.liftCoins ($ᵗ BitVec 16 : ProbComp (BitVec 16))
          let idxRaw ← C.liftCoins ($ᵗ CporsIdx : ProbComp CporsIdx)
          let restBits ← C.liftCoins ($ᵗ BitVec 35 : ProbComp (BitVec 35))
          if powOk powBits && C.idxAccept idxRaw then
            match st.tapeRem with
            | row :: rem =>
                let y := C.splitHmsg.symm (row.1, powBits, row.2.1, row.2.2, restBits)
                pure (y, { st with cache := st.cache.cacheQuery q y, tapeRem := rem })
            | [] => do
                let pos ← C.liftCoins ($ᵗ Pos : ProbComp Pos)
                let h ← C.liftCoins ($ᵗ CporsH : ProbComp CporsH)
                let y := C.splitHmsg.symm (pos, powBits, idxRaw, h, restBits)
                pure (y, { st with cache := st.cache.cacheQuery q y })
          else do
            let pos ← C.liftCoins ($ᵗ Pos : ProbComp Pos)
            let h ← C.liftCoins ($ᵗ CporsH : ProbComp CporsH)
            let y := C.splitHmsg.symm (pos, powBits, idxRaw, h, restBits)
            pure (y, { st with cache := st.cache.cacheQuery q y })) := rfl

private theorem blindStep_signBody {C : BlindConfig} (env : BlindConfig.AuxEnv C)
    (pos : Pos) (idxs : CporsIdx) (hs : CporsH) (r : BitVec 132) (powCtr : BitVec 28)
    (st : BlindConfig.State C) :
    C.blindStep env (.honestSignBody pos idxs hs r powCtr) st =
      (match C.signBodyPlan env.wotsPrefix pos idxs hs r powCtr with
      | none => pure (none, st)
      | some (us, buildSig) => do
          let st1 ← C.discloseList us st
          pure (some (buildSig (fun u => (st1.seen u).getD 0#128)), st1)) := rfl

private theorem blindStep_pub_sk {C : BlindConfig} (env : BlindConfig.AuxEnv C) (raw : Query)
    (st : BlindConfig.State C) (skCand : SecretKey) (h1 : C.parseSkKeyed raw = some skCand) :
    C.blindStep env (.pub raw) st =
      (let st0 := { st with probes := C.domainOf raw :: st.probes }
      C.serveResidual raw none { st0 with skGuesses := skCand :: st0.skGuesses }) := by
  dsimp only [BlindConfig.blindStep]; rw [h1]

private theorem blindStep_pub_hmsg {C : BlindConfig} (env : BlindConfig.AuxEnv C) (raw : Query)
    (st : BlindConfig.State C) (h1 : C.parseSkKeyed raw = none)
    (ctr : BitVec 28) (m : Message) (rStar : BitVec 132)
    (h2 : C.parseHmsg raw = some (ctr, m, rStar)) :
    C.blindStep env (.pub raw) st =
      (let st0 := { st with probes := C.domainOf raw :: st.probes }
      let st1 := { st0 with rLedger := deposit m rStar st0.rLedger }
      match st1.cache raw with
      | some y => pure (y, st1)
      | none => do
          let y ← C.freshRaw raw
          let h := C.splitHmsg y
          letI := Classical.propDecidable (distinctIdx h.2.2.1 ∧ covered env.tape h.1 h.2.2.1 h.2.2.2.1)
          let cov := powOk h.2.1 && decide (distinctIdx h.2.2.1 ∧ covered env.tape h.1 h.2.2.1 h.2.2.2.1)
          pure (y, { st1 with
            cache := st1.cache.cacheQuery raw y
            covHit := st1.covHit || cov })) := by
  dsimp only [BlindConfig.blindStep]; rw [h1, h2]; rfl

private theorem blindStep_pub_digestC {C : BlindConfig} (env : BlindConfig.AuxEnv C) (raw : Query)
    (st : BlindConfig.State C) (h1 : C.parseSkKeyed raw = none) (h2 : C.parseHmsg raw = none)
    (wid : C.WotsId) (msgRoot : Bytes 16) (ctr : Bytes 3)
    (h3 : C.parseDigestC raw = some (wid, msgRoot, ctr)) :
    C.blindStep env (.pub raw) st =
      (let st0 := { st with probes := C.domainOf raw :: st.probes }
      match st0.seen (C.childRoot wid) with
      | none => do
          C.emitGuess (C.childRoot wid) msgRoot
          C.serveResidual raw (some (.inr (digestCProjOfSplit C.splitDigestC, env.wotsTarget wid))) st0
      | some rHon =>
          if msgRoot == rHon then
            match (env.wotsPrefix wid)[ctr.toNat]? with
            | some y => pure (y, st0)
            | none =>
                C.serveResidual raw (some (.inr (digestCProjOfSplit C.splitDigestC, env.wotsTarget wid))) st0
          else
            C.serveResidual raw (some (.inr (digestCProjOfSplit C.splitDigestC, env.wotsTarget wid))) st0) := by
  dsimp only [BlindConfig.blindStep]; rw [h1, h2, h3]; rfl

private theorem blindStep_pub_site {C : BlindConfig} (env : BlindConfig.AuxEnv C) (raw : Query)
    (st : BlindConfig.State C) (h1 : C.parseSkKeyed raw = none) (h2 : C.parseHmsg raw = none)
    (h3 : C.parseDigestC raw = none) (v : C.PublicSite) (xs : List (Bytes 16))
    (h4 : C.parseSite raw = some (v, xs)) :
    C.blindStep env (.pub raw) st =
      (let st0 := { st with probes := C.domainOf raw :: st.probes }
      match inspectParents st0.seen (C.parents v) xs with
      | .known => do
          let (lo, st1) ← C.discloseSource (.inr v) st0
          pure (BlindConfig.combine128 lo (env.hi v), st1)
      | .different =>
          C.serveResidual raw (some (.inl (low128Proj, .inr v))) st0
      | .guess u x => do
          C.emitGuess u x
          C.serveResidual raw (some (.inl (low128Proj, .inr v))) st0) := by
  dsimp only [BlindConfig.blindStep]; rw [h1, h2, h3, h4]; rfl

private theorem blindStep_pub_other {C : BlindConfig} (env : BlindConfig.AuxEnv C) (raw : Query)
    (st : BlindConfig.State C) (h1 : C.parseSkKeyed raw = none) (h2 : C.parseHmsg raw = none)
    (h3 : C.parseDigestC raw = none) (h4 : C.parseSite raw = none) :
    C.blindStep env (.pub raw) st =
      C.serveResidual raw none { st with probes := C.domainOf raw :: st.probes } := by
  dsimp only [BlindConfig.blindStep]; rw [h1, h2, h3, h4]

private theorem w3Config_splitDigestC : w3Config.splitDigestC = w3SplitDigestC := by dsimp only [w3Config]

private theorem one_step_lifts_coin (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (_hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape)
    (n : Nat) (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace)
    (st : BlindConfig.State w3Config) (gs : Record w3Config.Source × Bool)
    (hrel : CoupleRel sk g hi wp tape (c, rem, gh) (st, gs)) :
    Lifts (CoupleRel sk g hi wp tape) (IsBad sk)
      ((ghostTapeStep sk (.coin n)).run (c, rem, gh))
      ((blindMonitorStepC (C := w3Config) (w3MkEnv tape (hi, wp)) g (.coin n)).run (st, gs)) := by
  let env := w3MkEnv tape (hi, wp)
  have hL : (ghostTapeStep sk (.coin n)).run (c, rem, gh) =
      (fun y => (y, (c, rem, gh))) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) := by
    dsimp only [ghostTapeStep, w3Expand, StateT.run]
    change ((simulateQ worldOracle (liftM (OracleSpec.query (spec := World) (.inl n)))).run c) >>= _ = _
    rw [simulateQ_query]
    change ((id <$> worldOracle (.inl n)).run c) >>= _ = _
    rw [id_map]
    dsimp only [worldOracle, unifFwdImpl, StateT.run]
    simp only [Function.comp_def, map_eq_bind_pure_comp]
    rfl
  have hR : (blindMonitorStepC (C := w3Config) env g (.coin n)).run (st, gs) =
      (fun y => (y, (st, gs))) <$> (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) := by
    rw [blindMonitorStep_run2, blindStep_coin]
    rw [run_simulateQ_query_bind]
    dsimp only [blindMonitor, observeWorld, StateT.run]
    simp only [Function.comp_def, simulateQ_pure, map_eq_bind_pure_comp]
    rfl
  rw [hL, hR]
  exact lifts_mapped _ _ (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) _ _ fun _ _ => ⟨rfl, hrel⟩

private theorem one_step_lifts_keygen (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (_hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape)
     (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace)
    (st : BlindConfig.State w3Config) (gs : Record w3Config.Source × Bool)
    (hrel : CoupleRel sk g hi wp tape (c, rem, gh) (st, gs)) :
    Lifts (CoupleRel sk g hi wp tape) (IsBad sk)
      ((ghostTapeStep sk .honestKeygen).run (c, rem, gh))
      ((blindMonitorStepC (C := w3Config) (w3MkEnv tape (hi, wp)) g .honestKeygen).run (st, gs)) := by
  let env := w3MkEnv tape (hi, wp)
  have hL : (ghostTapeStep sk .honestKeygen).run (c, rem, gh) =
      pure (g w3PkSource, (c, rem, gh)) := by
    dsimp only [ghostTapeStep, w3Expand, StateT.run]
    change ((simulateQ worldOracle (liftM (keygenCore sk) : OracleComp World PublicKey)).run c) >>= _ = _
    have hkg := eval_keygenCore_planted (c := c) hrel.extendsPlanted
    rw [hkg, pure_bind]
  have hR : (blindMonitorStepC (C := w3Config) env g .honestKeygen).run (st, gs) =
      pure (g w3PkSource,
        ({ st with seen := Function.update st.seen w3PkSource (some (g w3PkSource)) },
         (Function.update gs.1 w3PkSource (some (g w3PkSource)), gs.2))) := by
    rw [blindMonitorStep_run2, blindStep_keygen]
    rw [blindMonitor_discloseSource, pure_bind, w3Config_pkSource]
  rw [hL, hR]
  apply lifts_pure_pure
  refine ⟨hrel.notBad, hrel.extendsPlanted, by dsimp only; rw [hrel.rec_eq], ?_,
    hrel.rem_eq, hrel.tape_suffix, hrel.signedR_some, hrel.signedR_none, hrel.cache_overlay,
    hrel.cache_disj_planted, hrel.rLedger_sound, hrel.no_site_coll, hrel.no_digestC_coll,
    hrel.no_pub_cov, ?_, ?_, ?_, ?_, hrel.signedBodies_valid, ?_⟩
  · intro u y hy
    dsimp only [Function.update] at hy
    split_ifs at hy with hu
    · subst hu; cases hy; rfl
    · exact hrel.seen_agree u y hy
  · intro pos pr b hne
    dsimp only [Function.update] at hne
    split_ifs at hne with hu
    · unfold w3PkSource at hu; cases hu
    · exact hrel.sec_cpors0 pos pr b hne
  · intro pos lf hne
    dsimp only [Function.update] at hne
    split_ifs at hne with hu
    · unfold w3PkSource at hu; injection hu with h'; cases h'
    · exact hrel.sec_cpors1 pos lf hne
  · intro wid pr b hne
    dsimp only [Function.update] at hne
    split_ifs at hne with hu
    · unfold w3PkSource at hu; cases hu
    · exact hrel.sec_wots wid pr b hne
  · intro wid ch stp hne
    dsimp only [Function.update] at hne
    split_ifs at hne with hu
    · unfold w3PkSource at hu; injection hu with h'; cases h'
    · exact hrel.sec_chain wid ch stp hne
  · intro v hv u hu
    dsimp only [Function.update]
    split_ifs with heq
    · subst heq; exact Option.some_ne_none _
    · exact hrel.pub_site_seen v hv u hu

private theorem one_step_lifts_signR (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (_hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape)
    (m : Message) (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace)
    (st : BlindConfig.State w3Config) (gs : Record w3Config.Source × Bool)
    (hrel : CoupleRel sk g hi wp tape (c, rem, gh) (st, gs)) :
    Lifts (CoupleRel sk g hi wp tape) (IsBad sk)
      ((ghostTapeStep sk (.honestSignR m)).run (c, rem, gh))
      ((blindMonitorStepC (C := w3Config) (w3MkEnv tape (hi, wp)) g (.honestSignR m)).run (st, gs)) := by
  let env := w3MkEnv tape (hi, wp)
  have hreal_q : (ghostTapeStep sk (.honestSignR m)).run (c, rem, gh) =
      (HashSpec.randomOracle (qR sk m)).run c >>= fun r => pure (r.1, (r.2, rem, gh)) := by
    dsimp only [ghostTapeStep, w3Expand, StateT.run]
    change ((simulateQ worldOracle (liftM (HashSpec.query (qR sk m)) : OracleComp World (BitVec 256))).run c) >>= _ = _
    rw [run_worldOracle_query]; rfl
  rw [hreal_q, randomOracle.run_eq]
  rw [blindMonitorStep_run2, blindStep_signR]
  cases hsr : st.signedR m with
  | some y =>
      have hcy : c (qR sk m) = some y := hrel.signedR_some m y hsr
      rw [hcy]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      refine lifts_pure_pure ⟨hrel.notBad, hrel.extendsPlanted, hrel.rec_eq, hrel.seen_agree,
        hrel.rem_eq, hrel.tape_suffix, hrel.signedR_some, hrel.signedR_none, hrel.cache_overlay,
        hrel.cache_disj_planted, ?_, hrel.no_site_coll, hrel.no_digestC_coll, hrel.no_pub_cov,
        hrel.sec_cpors0, hrel.sec_cpors1, hrel.sec_wots, hrel.sec_chain, hrel.signedBodies_valid, hrel.pub_site_seen⟩
      intro m' ctr' r' hsr' hhm' hne'
      have hm : m' ≠ m := by intro heq; subst heq; rw [hsr] at hsr'; cases hsr'
      have hwithdraw : targetsFor (withdraw m st.rLedger) m' = targetsFor st.rLedger m' := by
        simp only [targetsFor, withdraw, List.filter_filter]
        congr 2; funext e
        by_cases hme : e.1 = m'
        · subst hme; simp [hm]
        · simp [hme]
      rw [hwithdraw]
      exact hrel.rLedger_sound m' ctr' r' hsr' hhm' hne'
  | none =>
      have hcn : c (qR sk m) = none := hrel.signedR_none m hsr
      have hlc1 : (simulateQ (blindMonitor g) (w3Config.liftCoins ($ᵗ BitVec 132))).run gs =
          (fun a => (a, gs)) <$> ($ᵗ BitVec 132 : ProbComp (BitVec 132)) :=
        blindMonitor_liftCoins g ($ᵗ BitVec 132) gs
      have hlc2 : (simulateQ (blindMonitor g) (w3Config.liftCoins ($ᵗ BitVec 124))).run gs =
          (fun a => (a, gs)) <$> ($ᵗ BitVec 124 : ProbComp (BitVec 124)) :=
        blindMonitor_liftCoins g ($ᵗ BitVec 124) gs
      rw [hcn]
      simp only [simulateQ_bind, StateT.run_bind, hlc1, hlc2,
        bind_map_left, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
      -- Factor real `$ᵗ BitVec 256` into `(r, hi124)` matching the blind side!
      have hL_eq :
          𝒮[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun y =>
              pure (y, (c.cacheQuery (qR sk m) y, rem, gh))] =
          𝒮[(do let r ← ($ᵗ BitVec 132 : ProbComp (BitVec 132))
                let hi124 ← ($ᵗ BitVec 124 : ProbComp (BitVec 124))
                let y : BitVec 256 := BitVec.cast (by norm_num) (hi124 ++ r)
                pure (y, (c.cacheQuery (qR sk m) y, rem, gh)))] := by
        rw [evalSPMF_bind, ← splitR_sample_eq, ← evalSPMF_bind]
        simp
      refine lifts_of_evalSPMF hL_eq rfl ?_
      -- Couple `(r, hi124)` identically!
      let samplePair : ProbComp (BitVec 132 × BitVec 124) := do
        let r ← ($ᵗ BitVec 132 : ProbComp (BitVec 132))
        let hi124 ← ($ᵗ BitVec 124 : ProbComp (BitVec 124))
        pure (r, hi124)
      have hL2 : (do let r ← ($ᵗ BitVec 132 : ProbComp (BitVec 132))
                     let hi124 ← ($ᵗ BitVec 124 : ProbComp (BitVec 124))
                     let y : BitVec 256 := BitVec.cast (by norm_num) (hi124 ++ r)
                     pure (y, (c.cacheQuery (qR sk m) y, rem, gh))) =
          (fun p : BitVec 132 × BitVec 124 =>
            let y : BitVec 256 := BitVec.cast (by norm_num) (p.2 ++ p.1)
            (y, (c.cacheQuery (qR sk m) y, rem, gh))) <$> samplePair := by
        simp [samplePair, map_bind]
      have hR2 : (do let r ← ($ᵗ BitVec 132 : ProbComp (BitVec 132))
                     let hi124 ← ($ᵗ BitVec 124 : ProbComp (BitVec 124))
                     let y : BitVec 256 := BitVec.cast (by norm_num) (hi124 ++ r)
                     let hit := decide (r ∈ targetsFor st.rLedger m)
                     pure (y, ({ st with
                       signedR := Function.update st.signedR m (some y)
                       rLedger := withdraw m st.rLedger
                       advanceHit := st.advanceHit || hit }, gs))) =
          (fun p : BitVec 132 × BitVec 124 =>
            let y : BitVec 256 := BitVec.cast (by norm_num) (p.2 ++ p.1)
            let hit := decide (p.1 ∈ targetsFor st.rLedger m)
            (y, ({ st with
              signedR := Function.update st.signedR m (some y)
              rLedger := withdraw m st.rLedger
              advanceHit := st.advanceHit || hit }, gs))) <$> samplePair := by
        simp [samplePair, map_bind]
      rw [hL2, hR2]
      apply lifts_mapped
      rintro ⟨r, hi124⟩ hnb
      dsimp only at hnb ⊢
      refine ⟨rfl, ?_⟩
      let y : BitVec 256 := BitVec.cast (by norm_num) (hi124 ++ r)
      refine ⟨hnb, hrel.extendsPlanted.cacheQuery hcn y, hrel.rec_eq, hrel.seen_agree,
        hrel.rem_eq, hrel.tape_suffix, ?_, ?_, ?_, hrel.cache_disj_planted, ?_,
        hrel.no_site_coll, hrel.no_digestC_coll, hrel.no_pub_cov,
        hrel.sec_cpors0, hrel.sec_cpors1, hrel.sec_wots, hrel.sec_chain, hrel.signedBodies_valid, hrel.pub_site_seen⟩
      · intro m' z hz; dsimp only at hz ⊢
        by_cases hm : m' = m
        · subst hm
          simp only [Function.update_self, Option.some.injEq] at hz
          subst hz; exact QueryCache.cacheQuery_self c (qR sk m') y
        · rw [Function.update_of_ne hm] at hz
          have hne : qR sk m' ≠ qR sk m := fun heq => hm (qR_inj.mp heq).2
          rw [QueryCache.cacheQuery_of_ne c y hne]
          exact hrel.signedR_some m' z hz
      · intro m' hm'; dsimp only at hm' ⊢
        by_cases hm : m' = m
        · subst hm; simp at hm'
        · rw [Function.update_of_ne hm] at hm'
          have hne : qR sk m' ≠ qR sk m := fun heq => hm (qR_inj.mp heq).2
          rw [QueryCache.cacheQuery_of_ne c y hne]
          exact hrel.signedR_none m' hm'
      · intro q' hqR hqPl; dsimp only
        rw [QueryCache.cacheQuery_of_ne c y (hqR m)]
        exact hrel.cache_overlay q' hqR hqPl
      · intro m' ctr' r' hsr' hhm' hne'; dsimp only at hsr' hhm' hne' ⊢
        by_cases hm : m' = m
        · subst hm; simp at hsr'
        · rw [Function.update_of_ne hm] at hsr'
          have hmem := hrel.rLedger_sound m' ctr' r' hsr' hhm' hne'
          have hwithdraw : targetsFor (withdraw m st.rLedger) m' = targetsFor st.rLedger m' := by
            simp only [targetsFor, withdraw, List.filter_filter]
            congr 2; funext e
            by_cases hme : e.1 = m'
            · subst hme; simp [hm]
            · simp [hme]
          rwa [hwithdraw]

private theorem one_step_lifts_signPow (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (_hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape)
    (m : Message) (r : BitVec 132) (ctr : BitVec 28) (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace)
    (st : BlindConfig.State w3Config) (gs : Record w3Config.Source × Bool)
    (hrel : CoupleRel sk g hi wp tape (c, rem, gh) (st, gs)) :
    Lifts (CoupleRel sk g hi wp tape) (IsBad sk)
      ((ghostTapeStep sk (.honestSignPow m r ctr)).run (c, rem, gh))
      ((blindMonitorStepC (C := w3Config) (w3MkEnv tape (hi, wp)) g (.honestSignPow m r ctr)).run (st, gs)) := by
  let env := w3MkEnv tape (hi, wp)
  let qh := w3QHmsg ctr m r
  have hnotR : ∀ m', qh ≠ qR sk m' := fun m' heq => by
    have hd := congrArg w3DomainOf heq; simp [qh] at hd
  have hnotPl : plantedCache sk g hi wp qh = none := plantedCache_none_of_hmsg sk g hi wp ctr m r
  have hceq : c qh = st.cache qh := hrel.cache_overlay qh hnotR hnotPl
  rw [ghostTapeStep_honestSignPow_run, blindMonitorStep_run2, blindStep_signPow, w3Config_qHmsg]; dsimp only
  cases hc : st.cache qh with
  | some y =>
      have hc' : c qh = some y := hceq.trans hc
      rw [hc']
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      exact lifts_pure_pure hrel
  | none =>
      have hc' : c qh = none := hceq.trans hc
      rw [hc', w3Config_splitHmsg, w3Config_idxAccept]
      simp only [simulateQ_bind, StateT.run_bind, blindMonitor_liftCoins, bind_map_left,
        bind_assoc]
      -- Couple `(powBits, idxRaw, restBits)` identically!
      refine lifts_bind_same ($ᵗ BitVec 16) _ _ fun powBits =>
        lifts_bind_same ($ᵗ CporsIdx) _ _ fun idxRaw =>
        lifts_bind_same ($ᵗ BitVec 35) _ _ fun restBits => ?_
      have hpreserve : ∀ (y : BitVec 256) (rem' : DigestTape) (gh' : GhostTrace),
          gh'.signedBodies = gh.signedBodies →
          gh'.honestHmsg = Function.update gh.honestHmsg qh true →
          gh'.pubQueried = gh.pubQueried →
          ((gh'.tapePops ≤ tape.length → ∃ pref, pref.length = gh'.tapePops ∧ pref ++ rem' = tape) ∧
           (tape.length ≤ gh'.tapePops → rem' = [])) →
          CoupleRel sk g hi wp tape (c.cacheQuery qh y, rem', gh')
            ({ st with cache := st.cache.cacheQuery qh y, tapeRem := rem' }, gs) := by
        intro y rem' gh' hsb hhm hpq htape
        refine ⟨hrel.notBad, hrel.extendsPlanted.cacheQuery hc' y, hrel.rec_eq, hrel.seen_agree,
          rfl, htape, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          by rw [hsb]; exact hrel.sec_cpors0,
          by rw [hsb]; exact hrel.sec_cpors1,
          by rw [hsb]; exact hrel.sec_wots,
          by rw [hsb]; exact hrel.sec_chain,
          by rw [hsb]; exact hrel.signedBodies_valid,
          by intro v hv; rw [hpq] at hv; exact hrel.pub_site_seen v hv⟩
        · intro m' z hz; dsimp only at hz ⊢; rw [QueryCache.cacheQuery_of_ne c y (hnotR m').symm]; exact hrel.signedR_some m' z hz
        · intro m' hm'; dsimp only at hm' ⊢; rw [QueryCache.cacheQuery_of_ne c y (hnotR m').symm]; exact hrel.signedR_none m' hm'
        · intro q' hqR hqPl; dsimp only
          by_cases heq : q' = qh
          · subst heq; simp [QueryCache.cacheQuery_self]
          · rw [QueryCache.cacheQuery_of_ne c y heq, QueryCache.cacheQuery_of_ne st.cache y heq]
            exact hrel.cache_overlay q' hqR hqPl
        · intro q' hne; dsimp only at hne
          by_cases heq : q' = qh
          · subst heq; exact hnotPl
          · rw [QueryCache.cacheQuery_of_ne st.cache y heq] at hne
            exact hrel.cache_disj_planted q' hne
        · intro m' ctr' r' hsr' hhm' hne'; dsimp only at hsr' hhm' hne' ⊢
          by_cases heq : w3QHmsg ctr' m' r' = qh
          · rw [hhm, heq, Function.update_self] at hhm'; simp at hhm'
          · rw [hhm, Function.update_of_ne heq] at hhm'
            rw [QueryCache.cacheQuery_of_ne st.cache y heq] at hne'
            exact hrel.rLedger_sound m' ctr' r' hsr' hhm' hne'
        · intro v xs z hlen hz; dsimp only at hz
          have hne : w3QSite v xs ≠ qh := fun heq => by have hd := congrArg w3DomainOf heq; simp [qh] at hd
          rw [QueryCache.cacheQuery_of_ne st.cache y hne] at hz
          exact hrel.no_site_coll v xs z hlen hz
        · intro wid msgRoot ctr' z hz; dsimp only at hz
          have hne : w3QDigestC wid msgRoot ctr' ≠ qh := fun heq => by
            have hd := congrArg w3DomainOf heq; simp [qh] at hd
          rw [QueryCache.cacheQuery_of_ne st.cache y hne] at hz
          exact hrel.no_digestC_coll wid msgRoot ctr' z hz
        · intro ctr' m' r' z hz hhm'; dsimp only at hz hhm'
          by_cases heq : w3QHmsg ctr' m' r' = qh
          · rw [hhm, heq, Function.update_self] at hhm'; simp at hhm'
          · rw [hhm, Function.update_of_ne heq] at hhm'
            rw [QueryCache.cacheQuery_of_ne st.cache y heq] at hz
            exact hrel.no_pub_cov ctr' m' r' z hz hhm'
      by_cases hpow : (powOk powBits && w3IdxAccept idxRaw) = true
      · simp only [hpow, ↓reduceIte]
        have hrem_eq : rem = st.tapeRem := hrel.rem_eq
        rw [hrem_eq]
        cases hrem : st.tapeRem with
        | cons row rem' =>
            simp only [simulateQ_pure, StateT.run_pure, pure_bind]
            apply lifts_pure_pure
            have hts := hrel.tape_suffix
            dsimp only at hts
            refine hpreserve _ rem' _ rfl rfl rfl ⟨?_, ?_⟩
            · intro hle; dsimp only at hle
              obtain ⟨pref, hplen, hpapp⟩ := hts.1 (by omega)
              refine ⟨pref ++ [row], by simp [hplen], ?_⟩
              simpa [hrem, List.append_assoc] using hpapp
            · intro hge; dsimp only at hge
              have hlt : gh.tapePops < tape.length := by
                by_contra hnot
                have hnil := hts.2 (by omega)
                rw [hrem] at hnil; simp at hnil
              obtain ⟨pref, hplen, hpapp⟩ := hts.1 (by omega)
              have hlen_t : tape.length = pref.length + (row :: rem').length := by
                rw [← hpapp, List.length_append, hrem]
              simp only [List.length_cons] at hlen_t
              have : rem'.length = 0 := by omega
              exact List.eq_nil_of_length_eq_zero this
        | nil =>
            have hts := hrel.tape_suffix
            dsimp only at hts
            simp only [simulateQ_bind, StateT.run_bind, blindMonitor_liftCoins, bind_map_left,
              simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
            refine lifts_bind_same ($ᵗ Pos) _ _ fun pos =>
              lifts_bind_same ($ᵗ CporsH) _ _ fun h => ?_
            apply lifts_pure_pure
            refine hpreserve _ [] _ rfl rfl rfl ⟨?_, fun _ => rfl⟩
            intro hle; dsimp only at hle
            have hge : tape.length ≤ gh.tapePops := by
              by_contra hlt
              obtain ⟨pref, hplen, hpapp⟩ := hts.1 (by omega)
              rw [hrem, List.append_nil] at hpapp
              have : pref.length = tape.length := congrArg List.length hpapp
              omega
            omega
      · simp only [hpow, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
          blindMonitor_liftCoins, bind_map_left, simulateQ_pure,
          StateT.run_pure, bind_assoc, pure_bind]
        refine lifts_bind_same ($ᵗ Pos) _ _ fun pos =>
          lifts_bind_same ($ᵗ CporsH) _ _ fun h => ?_
        apply lifts_pure_pure
        have hrem_eq : rem = st.tapeRem := hrel.rem_eq
        rw [hrem_eq]
        exact hpreserve _ st.tapeRem _ rfl rfl rfl hrel.tape_suffix

private theorem mem_octAuthSourcesStep_is_node (pos : BitVec 43) (l : Nat) :
    ∀ (nodes : List Nat) (u : W3Source), u ∈ (octAuthSourcesStep pos l nodes).2 →
      ∃ n, u = cpNodeSource pos l n
  | [], _, hu => by simp [octAuthSourcesStep] at hu
  | [x], u, hu => by
      simp only [octAuthSourcesStep, List.mem_singleton] at hu
      exact ⟨sibIdx x, hu⟩
  | x :: y :: rest, u, hu => by
      rw [octAuthSourcesStep] at hu
      split_ifs at hu
      · exact mem_octAuthSourcesStep_is_node pos l rest u hu
      · simp only [List.mem_cons] at hu
        rcases hu with rfl | hrest
        · exact ⟨sibIdx x, rfl⟩
        · exact mem_octAuthSourcesStep_is_node pos l (y :: rest) u hrest
termination_by nodes => nodes.length

private theorem mem_octAuthSourcesAux_is_node (pos : BitVec 43) :
    ∀ (rem l : Nat) (nodes : List Nat) (u : W3Source), u ∈ octAuthSourcesAux pos rem l nodes →
      ∃ l' n, u = cpNodeSource pos l' n
  | 0, _, _, _, hu => by simp [octAuthSourcesAux] at hu
  | rem + 1, l, nodes, u, hu => by
      simp only [octAuthSourcesAux, List.mem_append] at hu
      rcases hu with h1 | h2
      · obtain ⟨n, rfl⟩ := mem_octAuthSourcesStep_is_node pos l nodes u h1
        exact ⟨l, n, rfl⟩
      · exact mem_octAuthSourcesAux_is_node pos rem (l + 1) _ u h2

private theorem cpNodeSource_disjoint (pos : BitVec 43) (l n : Nat) :
    (∀ pos' pr b, cpNodeSource pos l n ≠ .inl (.cpors pos' pr, b)) ∧
    (∀ pos' lf, cpNodeSource pos l n ≠ .inr (.cpChain pos' lf ⟨0, by decide⟩)) ∧
    (∀ wid pr b, cpNodeSource pos l n ≠ .inl (.wots wid pr, b)) ∧
    (∀ wid ch stp, cpNodeSource pos l n ≠ .inr (.chain wid ch stp)) := by
  unfold cpNodeSource
  split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro <;> simp

private theorem one_step_lifts_signBody (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape)
    (pos : BitVec 43) (idxs : CporsIdx) (hs : CporsH) (r : BitVec 132) (powCtr : BitVec 28)
    (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace)
    (st : BlindConfig.State w3Config) (gs : Record w3Config.Source × Bool)
    (hrel : CoupleRel sk g hi wp tape (c, rem, gh) (st, gs)) :
    Lifts (CoupleRel sk g hi wp tape) (IsBad sk)
      ((ghostTapeStep sk (.honestSignBody pos idxs hs r powCtr)).run (c, rem, gh))
      ((blindMonitorStepC (C := w3Config) (w3MkEnv tape (hi, wp)) g
        (.honestSignBody pos idxs hs r powCtr)).run (st, gs)) := by
  let env := w3MkEnv tape (hi, wp)
  have hL : (ghostTapeStep sk (.honestSignBody pos idxs hs r powCtr)).run (c, rem, gh) =
      let sigOpt := (w3SignBodyPlan wp pos idxs hs r powCtr).map (fun p => p.2 g)
      let gh' := if sigOpt.isSome then { gh with signedBodies := (pos, idxs, hs) :: gh.signedBodies } else gh
      pure (sigOpt, (c, rem, gh')) := by
    dsimp only [ghostTapeStep, w3Expand, StateT.run]
    change ((simulateQ worldOracle (liftM (signBodyCore sk pos idxs hs r powCtr) : OracleComp World _)).run c) >>= _ = _
    have hsb := eval_signBodyCore_planted (c := c) hrel.extendsPlanted hwp pos idxs hs r powCtr
    rw [hsb, pure_bind]
  rw [hL]
  rw [blindMonitorStep_run2, blindStep_signBody, w3Config_signBodyPlan_eq]
  dsimp only [w3MkEnv]
  cases hplan : w3SignBodyPlan wp pos idxs hs r powCtr with
  | none =>
      simp only [Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        simulateQ_pure, StateT.run_pure, pure_bind]
      exact lifts_pure_pure hrel
  | some p =>
      rcases p with ⟨us, buildSig⟩
      have hdl : (simulateQ (blindMonitor g) (w3Config.discloseList us st)).run gs =
          pure ({ st with seen := w3Config.recordList g us st.seen },
            (w3Config.recordList g us gs.1, gs.2)) :=
        blindMonitor_discloseList (C := w3Config) g us st gs
      simp only [Option.map_some, Option.isSome_some, ↓reduceIte, simulateQ_bind, StateT.run_bind,
        hdl, simulateQ_pure, StateT.run_pure, pure_bind]
      have hsig_eq : buildSig (fun u : w3Config.Source => (w3Config.recordList g us st.seen u).getD 0#128) = buildSig g :=
        buildSig_eq_of_recordList g wp pos idxs hs r powCtr us buildSig hplan st.seen
      rw [hsig_eq]
      apply lifts_pure_pure
      -- Unpack all 5 accepting layers from `hplan` to verify selective disclosure!
      have h5 : ∀ L : Fin 5, (wotsAcceptOfPrefix (wp (layerWotsId pos L))).isSome := by
        unfold w3SignBodyPlan at hplan
        cases h0 : wotsAcceptOfPrefix (wp (layerWotsId pos 0)) <;> simp [h0] at hplan
        cases h1 : wotsAcceptOfPrefix (wp (layerWotsId pos 1)) <;> simp [h1] at hplan
        cases h2 : wotsAcceptOfPrefix (wp (layerWotsId pos 2)) <;> simp [h2] at hplan
        cases h3 : wotsAcceptOfPrefix (wp (layerWotsId pos 3)) <;> simp [h3] at hplan
        cases h4 : wotsAcceptOfPrefix (wp (layerWotsId pos 4)) <;> simp [h4] at hplan
        intro L; fin_cases L <;> simp [h0, h1, h2, h3, h4]
      have hus_mem : ∀ u ∈ us,
          (∀ pos' pr b, u = .inl (.cpors pos' pr, b) →
            ∃ j : Fin 9, pos' = pos ∧ (idxs j).toNat = 2 * pr.val + (if b then 1 else 0) ∧ hs j = false) ∧
          (∀ pos' lf, u = .inr (.cpChain pos' lf ⟨0, by decide⟩) →
            ∃ j : Fin 9, pos' = pos ∧ (idxs j).toNat = lf.val) ∧
          (∀ wid pr b, u = .inl (.wots wid pr, b) →
            ∃ c dig, layerWotsId pos wid.1 = wid ∧ wotsAcceptOfPrefix (wp wid) = some (c, dig) ∧
              (wotsDigit dig ⟨2 * pr.val + (if b then 1 else 0),
                by cases b <;> have := pr.isLt <;> simp at * <;> omega⟩).toNat = 0) ∧
          (∀ wid ch stp, u = .inr (.chain wid ch stp) →
            ∃ c dig, layerWotsId pos wid.1 = wid ∧ wotsAcceptOfPrefix (wp wid) = some (c, dig) ∧
              (wotsDigit dig ch).toNat ≤ stp.val + 1) := by
        unfold w3SignBodyPlan at hplan
        cases h0 : wotsAcceptOfPrefix (wp (layerWotsId pos 0)) with
        | none => simp [h0] at hplan
        | some p0 =>
          rcases p0 with ⟨c0, d0⟩
          cases h1 : wotsAcceptOfPrefix (wp (layerWotsId pos 1)) with
          | none => simp [h0, h1] at hplan
          | some p1 =>
            rcases p1 with ⟨c1, d1⟩
            cases h2 : wotsAcceptOfPrefix (wp (layerWotsId pos 2)) with
            | none => simp [h0, h1, h2] at hplan
            | some p2 =>
              rcases p2 with ⟨c2, d2⟩
              cases h3 : wotsAcceptOfPrefix (wp (layerWotsId pos 3)) with
              | none => simp [h0, h1, h2, h3] at hplan
              | some p3 =>
                rcases p3 with ⟨c3, d3⟩
                cases h4 : wotsAcceptOfPrefix (wp (layerWotsId pos 4)) with
                | none => simp [h0, h1, h2, h3, h4] at hplan
                | some p4 =>
                  rcases p4 with ⟨c4, d4⟩
                  have h0' : wotsAcceptOfPrefix (wp (layerWotsId pos ⟨0, by omega⟩)) = some (c0, d0) := h0
                  have h1' : wotsAcceptOfPrefix (wp (layerWotsId pos ⟨1, by omega⟩)) = some (c1, d1) := h1
                  have h2' : wotsAcceptOfPrefix (wp (layerWotsId pos ⟨2, by omega⟩)) = some (c2, d2) := h2
                  have h3' : wotsAcceptOfPrefix (wp (layerWotsId pos ⟨3, by omega⟩)) = some (c3, d3) := h3
                  have h4' : wotsAcceptOfPrefix (wp (layerWotsId pos ⟨4, by omega⟩)) = some (c4, d4) := h4
                  rw [h0', h1', h2', h3', h4'] at hplan
                  change some (_, _) = some (us, buildSig) at hplan
                  injection hplan with hpair
                  have hus := congrArg Prod.fst hpair
                  dsimp only at hus
                  have hlayer : ∀ (L : Fin 5) (cL : Bytes 3) (dL : BitVec 256),
                      wotsAcceptOfPrefix (wp (layerWotsId pos L)) = some (cL, dL) →
                      ∀ u ∈ (List.finRange 20).map (wotsSigSource (layerWotsId pos L) dL) ++
                          (List.finRange (layerHeight L)).map
                            (xmssAuthSource L (layerWotsId pos L).2.1 (layerWotsId pos L).2.2),
                        (∀ pos' pr b, u = .inl (.cpors pos' pr, b) → False) ∧
                        (∀ pos' lf, u = .inr (.cpChain pos' lf ⟨0, by decide⟩) → False) ∧
                        (∀ wid pr b, u = .inl (.wots wid pr, b) →
                          ∃ c dig, layerWotsId pos wid.1 = wid ∧ wotsAcceptOfPrefix (wp wid) = some (c, dig) ∧
                            (wotsDigit dig ⟨2 * pr.val + (if b then 1 else 0),
                              by cases b <;> have := pr.isLt <;> simp at * <;> omega⟩).toNat = 0) ∧
                        (∀ wid ch stp, u = .inr (.chain wid ch stp) →
                          ∃ c dig, layerWotsId pos wid.1 = wid ∧ wotsAcceptOfPrefix (wp wid) = some (c, dig) ∧
                            (wotsDigit dig ch).toNat ≤ stp.val + 1) := by
                    intro L cL dL haccL u hu
                    simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hu
                    rcases hu with ⟨j, rfl⟩ | ⟨j, rfl⟩
                    · dsimp only [wotsSigSource]
                      by_cases hd0 : (wotsDigit dL j).toNat = 0
                      · simp only [hd0, ↓reduceDIte]
                        refine ⟨fun _ _ _ h => (by cases h), fun _ _ h => (by cases h),
                          ?_, fun _ _ _ h => (by cases h)⟩
                        intro wid pr b heq
                        simp only [Sum.inl.injEq, Prod.mk.injEq, W3SecretPair.wots.injEq] at heq
                        rcases heq with ⟨⟨rfl, hpr⟩, hb⟩
                        have hj_eq : j = ⟨2 * pr.val + (if b then 1 else 0),
                            by cases b <;> have := pr.isLt <;> simp at * <;> omega⟩ := by
                          apply Fin.ext; dsimp only
                          have hpr_v : j.val / 2 = pr.val := congrArg Fin.val hpr
                          cases b
                          · have hm : j.val % 2 ≠ 1 := by intro h1; simp [h1] at hb
                            simp only [Bool.false_eq_true, ↓reduceIte]; omega
                          · have hm : j.val % 2 = 1 := beq_iff_eq.mp hb
                            simp only [↓reduceIte]; omega
                        exact ⟨cL, dL, rfl, haccL, by rw [← hj_eq]; exact hd0⟩
                      · simp only [hd0, ↓reduceDIte]
                        refine ⟨fun _ _ _ h => (by cases h), fun _ _ h => (by cases h),
                          fun _ _ _ h => (by cases h), ?_⟩
                        intro wid ch stp heq
                        simp only [Sum.inr.injEq, W3PublicSite.chain.injEq] at heq
                        rcases heq with ⟨rfl, rfl, hstp⟩
                        have hstv : (wotsDigit dL j).toNat - 1 = stp.val := congrArg Fin.val hstp
                        exact ⟨cL, dL, rfl, haccL, by omega⟩
                    · dsimp only [xmssAuthSource]
                      by_cases h0 : j.val = 0
                      · simp only [h0, ↓reduceDIte]
                        exact ⟨fun _ _ _ h => (by cases h), fun _ _ h => (by cases h),
                          fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
                      · simp only [h0, ↓reduceDIte]
                        exact ⟨fun _ _ _ h => (by cases h), fun _ _ h => (by cases h),
                          fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
                  intro u hu
                  rw [← hus] at hu
                  simp only [List.mem_append] at hu
                  rcases hu with (((((hch | hoct) | hl0) | hl1) | hl2) | hl3) | hl4
                  · simp only [List.mem_map, List.mem_finRange, true_and] at hch
                    obtain ⟨k, rfl⟩ := hch
                    have hlen : (cpSortedOfFields idxs hs).length = 9 := by
                      unfold cpSortedOfFields; rw [List.length_insertionSort, List.length_ofFn]
                    have hmem_s : (cpSortedOfFields idxs hs).getD k.val 0 ∈ cpSortedOfFields idxs hs := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
                      exact List.getElem_mem _
                    have hmem_ofFn : (cpSortedOfFields idxs hs).getD k.val 0 ∈
                        List.ofFn (fun j : Fin 9 => (idxs j).toNat * 2 + (if hs j then 1 else 0)) :=
                      (List.perm_insertionSort (· ≤ ·) _).subset hmem_s
                    rw [List.mem_ofFn] at hmem_ofFn
                    obtain ⟨j, hj_eq⟩ := hmem_ofFn
                    have hlt_j : (idxs j).toNat < 131072 := (idxs j).isLt
                    have hdiv_j : (cpSortedOfFields idxs hs).getD k.val 0 / CP_C = (idxs j).toNat := by
                      rw [← hj_eq]; unfold CP_C; cases hs j <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
                    have hmod_j : (cpSortedOfFields idxs hs).getD k.val 0 % CP_C = if hs j then 1 else 0 := by
                      rw [← hj_eq]; unfold CP_C; cases hs j <;> (simp only [Bool.false_eq_true, ↓reduceIte]; omega)
                    rw [hdiv_j, hmod_j]
                    dsimp only [cpChainSource]
                    cases hhj : hs j with
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        refine ⟨?_, fun _ _ h => (by cases h), fun _ _ _ h => (by cases h),
                          fun _ _ _ h => (by cases h)⟩
                        intro pos' pr b heq
                        simp only [Sum.inl.injEq, Prod.mk.injEq, W3SecretPair.cpors.injEq] at heq
                        rcases heq with ⟨⟨rfl, hpr⟩, hb⟩
                        have hpr_v : ((idxs j).toNat % 131072) / 2 = pr.val := congrArg Fin.val hpr
                        rw [Nat.mod_eq_of_lt hlt_j] at hpr_v hb
                        refine ⟨j, rfl, ?_, hhj⟩
                        cases b
                        · have hm : (idxs j).toNat % 2 ≠ 1 := by intro h1; simp [h1] at hb
                          simp only [Bool.false_eq_true, ↓reduceIte]; omega
                        · have hm : (idxs j).toNat % 2 = 1 := beq_iff_eq.mp hb
                          simp only [↓reduceIte]; omega
                    | true =>
                        simp only [↓reduceIte, Nat.one_ne_zero]
                        refine ⟨fun _ _ _ h => (by cases h), ?_, fun _ _ _ h => (by cases h),
                          fun _ _ _ h => (by cases h)⟩
                        intro pos' lf heq
                        simp only [Sum.inr.injEq, W3PublicSite.cpChain.injEq] at heq
                        rcases heq with ⟨rfl, hlf, _⟩
                        have hlf_v : (idxs j).toNat % 131072 = lf.val := congrArg Fin.val hlf
                        rw [Nat.mod_eq_of_lt hlt_j] at hlf_v
                        exact ⟨j, rfl, hlf_v⟩
                  · obtain ⟨l', n', rfl⟩ := mem_octAuthSourcesAux_is_node pos CP_A 0 _ u hoct
                    have hd := cpNodeSource_disjoint pos l' n'
                    exact ⟨fun p pr b h => False.elim (hd.1 p pr b h),
                      fun p lf h => False.elim (hd.2.1 p lf h),
                      fun w pr b h => False.elim (hd.2.2.1 w pr b h),
                      fun w ch s h => False.elim (hd.2.2.2 w ch s h)⟩
                  · have h' := hlayer 0 c0 d0 h0 u (List.mem_append.mpr hl0)
                    exact ⟨fun p pr b h => False.elim (h'.1 p pr b h),
                      fun p lf h => False.elim (h'.2.1 p lf h), h'.2.2.1, h'.2.2.2⟩
                  · have h' := hlayer 1 c1 d1 h1 u (List.mem_append.mpr hl1)
                    exact ⟨fun p pr b h => False.elim (h'.1 p pr b h),
                      fun p lf h => False.elim (h'.2.1 p lf h), h'.2.2.1, h'.2.2.2⟩
                  · have h' := hlayer 2 c2 d2 h2 u (List.mem_append.mpr hl2)
                    exact ⟨fun p pr b h => False.elim (h'.1 p pr b h),
                      fun p lf h => False.elim (h'.2.1 p lf h), h'.2.2.1, h'.2.2.2⟩
                  · have h' := hlayer 3 c3 d3 h3 u (List.mem_append.mpr hl3)
                    exact ⟨fun p pr b h => False.elim (h'.1 p pr b h),
                      fun p lf h => False.elim (h'.2.1 p lf h), h'.2.2.1, h'.2.2.2⟩
                  · have h' := hlayer 4 c4 d4 h4 u (List.mem_append.mpr hl4)
                    exact ⟨fun p pr b h => False.elim (h'.1 p pr b h),
                      fun p lf h => False.elim (h'.2.1 p lf h), h'.2.2.1, h'.2.2.2⟩
      refine ⟨hrel.notBad, hrel.extendsPlanted, by dsimp only; rw [hrel.rec_eq],
        recordList_agree g us st.seen hrel.seen_agree, hrel.rem_eq, hrel.tape_suffix,
        hrel.signedR_some, hrel.signedR_none, hrel.cache_overlay, hrel.cache_disj_planted,
        hrel.rLedger_sound, hrel.no_site_coll, hrel.no_digestC_coll, hrel.no_pub_cov,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro pos' pr b hne; dsimp only at hne
        by_cases hm : (.inl (.cpors pos' pr, b) : W3Source) ∈ us
        · obtain ⟨j, rfl, hidx, hhj⟩ := (hus_mem _ hm).1 pos' pr b rfl
          exact ⟨(pos', idxs, hs), List.mem_cons_self .., j, rfl, hidx, hhj⟩
        · have hr := recordList_apply_of_not_mem g us st.seen (u := .inl (.cpors pos' pr, b)) hm
          rw [hr] at hne
          obtain ⟨row, hrow, j, h1, h2, h3⟩ := hrel.sec_cpors0 pos' pr b hne
          exact ⟨row, List.mem_cons_of_mem _ hrow, j, h1, h2, h3⟩
      · intro pos' lf hne; dsimp only at hne
        by_cases hm : (.inr (.cpChain pos' lf ⟨0, by decide⟩) : W3Source) ∈ us
        · obtain ⟨j, rfl, hidx⟩ := (hus_mem _ hm).2.1 pos' lf rfl
          exact ⟨(pos', idxs, hs), List.mem_cons_self .., j, rfl, hidx⟩
        · have hr := recordList_apply_of_not_mem g us st.seen (u := .inr (.cpChain pos' lf ⟨0, by decide⟩)) hm
          rw [hr] at hne
          obtain ⟨row, hrow, j, h1, h2⟩ := hrel.sec_cpors1 pos' lf hne
          exact ⟨row, List.mem_cons_of_mem _ hrow, j, h1, h2⟩
      · intro wid pr b hne; dsimp only at hne
        by_cases hm : (.inl (.wots wid pr, b) : W3Source) ∈ us
        · obtain ⟨c', dig', hl, hacc, hd⟩ := (hus_mem _ hm).2.2.1 wid pr b rfl
          exact ⟨(pos, idxs, hs), List.mem_cons_self .., c', dig', hl, hacc, hd⟩
        · have hr := recordList_apply_of_not_mem g us st.seen (u := .inl (.wots wid pr, b)) hm
          rw [hr] at hne
          obtain ⟨row, hrow, c', dig', hl, hacc, hd⟩ := hrel.sec_wots wid pr b hne
          exact ⟨row, List.mem_cons_of_mem _ hrow, c', dig', hl, hacc, hd⟩
      · intro wid ch stp hne; dsimp only at hne
        by_cases hm : (.inr (.chain wid ch stp) : W3Source) ∈ us
        · obtain ⟨c', dig', hl, hacc, hd⟩ := (hus_mem _ hm).2.2.2 wid ch stp rfl
          exact ⟨(pos, idxs, hs), List.mem_cons_self .., c', dig', hl, hacc, hd⟩
        · have hr := recordList_apply_of_not_mem g us st.seen (u := .inr (.chain wid ch stp)) hm
          rw [hr] at hne
          obtain ⟨row, hrow, c', dig', hl, hacc, hd⟩ := hrel.sec_chain wid ch stp hne
          exact ⟨row, List.mem_cons_of_mem _ hrow, c', dig', hl, hacc, hd⟩
      · intro row hrow
        simp only [List.mem_cons] at hrow
        rcases hrow with rfl | hmem
        · exact h5
        · exact hrel.signedBodies_valid row hmem
      · intro v hv u hu; dsimp only
        by_cases hm : u ∈ us
        · have hr := recordList_apply_of_mem g us st.seen (u := u) hm
          rw [hr]; exact Option.some_ne_none _
        · have hr := recordList_apply_of_not_mem g us st.seen (u := u) hm
          rw [hr]
          exact hrel.pub_site_seen v hv u hu

private theorem one_step_lifts_pub_sk (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape)
    (raw : Query) (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace)
    (st : BlindConfig.State w3Config) (gs : Record w3Config.Source × Bool)
    (hrel : CoupleRel sk g hi wp tape (c, rem, gh) (st, gs))
    (skCand : SecretKey) (h1 : w3ParseSkKeyed raw = some skCand) :
    Lifts (CoupleRel sk g hi wp tape) (IsBad sk)
      ((ghostTapeStep sk (.pub raw)).run (c, rem, gh))
      ((blindMonitorStepC (C := w3Config) (w3MkEnv tape (hi, wp)) g (.pub raw)).run (st, gs)) := by
  let env := w3MkEnv tape (hi, wp)
  let st0 : BlindConfig.State w3Config := { st with probes := w3DomainOf raw :: st.probes }
  rw [blindMonitorStep_run2, blindStep_pub_sk (C := w3Config) _ raw st skCand
    (by rw [w3Config_parseSkKeyed_eq]; exact h1)]
  rw [w3Config_domainOf]
  dsimp only
  by_cases hsk : skCand = sk
  · subst hsk
    apply lifts_of_ideal_bad
    intro z hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨res, hres, hzeq⟩ := hz
    simp only [support_pure, Set.mem_singleton_iff] at hzeq
    subst hzeq
    left
    rw [blindMonitor_serveResidual] at hres
    cases hc : st0.cache raw with
    | some y =>
        rw [hc] at hres; simp only [support_pure, Set.mem_singleton_iff] at hres
        subst hres; exact List.mem_cons_self ..
    | none =>
        rw [hc] at hres; simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hres
        obtain ⟨_, _, rfl⟩ := hres; exact List.mem_cons_self ..
  · obtain ⟨hnotPl, hnotR⟩ := plantedCache_none_of_skKeyed_ne h1 hsk
    refine lifts_serveResidual hwp hrel raw none hnotR hnotPl rfl rfl rfl rfl rfl rfl
      (by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hsk, fun hm => hrel.notBad (Or.inl hm)⟩)
      hrel.rLedger_sound
      (fun ctr m r heq => by subst heq; have hd : w3DomainOf (w3QHmsg ctr m r) = .skKeyed := w3DomainOf_of_parseSkKeyed h1; rw [w3DomainOf_w3QHmsg] at hd; cases hd)
      (fun v xs _ _ heq => by subst heq; have hd : w3DomainOf (w3QSite v xs) = .skKeyed := w3DomainOf_of_parseSkKeyed h1; rw [w3DomainOf_w3QSite] at hd; cases hd)
      (fun wid m ctr heq => by subst heq; have hd : w3DomainOf (w3QDigestC wid m ctr) = .skKeyed := w3DomainOf_of_parseSkKeyed h1; rw [w3DomainOf_w3QDigestC] at hd; cases hd)

private theorem one_step_lifts_pub_hmsg (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (_hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape)
    (raw : Query) (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace)
    (st : BlindConfig.State w3Config) (gs : Record w3Config.Source × Bool)
    (hrel : CoupleRel sk g hi wp tape (c, rem, gh) (st, gs))
    (h1 : w3ParseSkKeyed raw = none) (hm : BitVec 28 × Message × BitVec 132)
    (h2 : w3ParseHmsg raw = some hm) :
    Lifts (CoupleRel sk g hi wp tape) (IsBad sk)
      ((ghostTapeStep sk (.pub raw)).run (c, rem, gh))
      ((blindMonitorStepC (C := w3Config) (w3MkEnv tape (hi, wp)) g (.pub raw)).run (st, gs)) := by
  rcases hm with ⟨ctr, m, rStar⟩
  have hraw_eq : raw = w3QHmsg ctr m rStar := w3ParseHmsg_eq_some (x := (ctr, m, rStar)) h2
  subst hraw_eq
  let env := w3MkEnv tape (hi, wp)
  let st0 : BlindConfig.State w3Config := { st with probes := w3DomainOf (w3QHmsg ctr m rStar) :: st.probes }
  have h1' : w3Config.parseSkKeyed (w3QHmsg ctr m rStar) = none := by rw [w3Config_parseSkKeyed_eq]; exact h1
  have h2' : w3Config.parseHmsg (w3QHmsg ctr m rStar) = some (ctr, m, rStar) := by rw [w3Config_parseHmsg_eq]; exact h2
  have hstep := blindStep_pub_hmsg (C := w3Config) env (w3QHmsg ctr m rStar) st h1' ctr m rStar h2'
  rw [blindMonitorStep_run2, hstep, w3Config_domainOf]
  dsimp only
  have hnotR : ∀ m', w3QHmsg ctr m rStar ≠ qR sk m' := qR_ne_of_not_skKeyed h1
  have hnotPl : plantedCache sk g hi wp (w3QHmsg ctr m rStar) = none :=
    plantedCache_none_of_hmsg sk g hi wp ctr m rStar
  have hceq : c (w3QHmsg ctr m rStar) = st.cache (w3QHmsg ctr m rStar) :=
    hrel.cache_overlay _ hnotR hnotPl
  let gh' : GhostTrace := { gh with pubQueried := Function.update gh.pubQueried (w3QHmsg ctr m rStar) true }
  have hhm_pub : ∀ v, gh'.pubQueried (w3QSite v ((w3Parents v).map g)) = true →
      ∀ u ∈ w3Parents v, st.seen u ≠ none := by
    intro v hv
    have hne : w3QSite v ((w3Parents v).map g) ≠ w3QHmsg ctr m rStar := fun heq => by
      have hd := congrArg w3DomainOf heq; rw [w3DomainOf_w3QSite, w3DomainOf_w3QHmsg] at hd; cases hd
    dsimp only [gh'] at hv; rw [Function.update_of_ne hne] at hv
    exact hrel.pub_site_seen v hv
  have hreal_q : (ghostTapeStep sk (.pub (w3QHmsg ctr m rStar))).run (c, rem, gh) =
      (HashSpec.randomOracle (w3QHmsg ctr m rStar)).run c >>= fun r => pure (r.1, (r.2, rem, gh')) := by
    dsimp only [ghostTapeStep, w3Expand, StateT.run]
    change ((simulateQ worldOracle (liftM (HashSpec.query (w3QHmsg ctr m rStar)) : OracleComp World (BitVec 256))).run c) >>= _ = _
    rw [run_worldOracle_query]; rfl
  rw [hreal_q, randomOracle.run_eq, w3Config_splitHmsg]
  let st1 : BlindConfig.State w3Config := { st0 with rLedger := deposit m rStar st0.rLedger }
  have hdep : ∀ m' r', r' ∈ targetsFor st.rLedger m' → r' ∈ targetsFor st1.rLedger m' := by
    intro m' r' hr
    simp only [st1, st0, targetsFor, deposit, List.filter_cons] at hr ⊢
    split_ifs
    · exact List.mem_cons_of_mem rStar hr
    · exact hr
  cases hc : st.cache (w3QHmsg ctr m rStar) with
  | some y =>
      have hc' : c (w3QHmsg ctr m rStar) = some y := hceq.trans hc
      rw [hc']
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      apply lifts_pure_pure
      exact ⟨hrel.notBad, hrel.extendsPlanted, hrel.rec_eq, hrel.seen_agree, hrel.rem_eq,
        hrel.tape_suffix, hrel.signedR_some, hrel.signedR_none, hrel.cache_overlay,
        hrel.cache_disj_planted,
        fun m' ctr' r' hsr' hhm' hne' => hdep m' r' (hrel.rLedger_sound m' ctr' r' hsr' hhm' hne'),
        hrel.no_site_coll, hrel.no_digestC_coll, hrel.no_pub_cov,
        hrel.sec_cpors0, hrel.sec_cpors1, hrel.sec_wots, hrel.sec_chain, hrel.signedBodies_valid, hhm_pub⟩
  | none =>
      have hc' : c (w3QHmsg ctr m rStar) = none := hceq.trans hc
      rw [hc']
      simp only [simulateQ_bind, StateT.run_bind, blindMonitor_freshRaw, bind_map_left,
        simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
      refine lifts_bind_same ($ᵗ BitVec 256) _ _ fun y => ?_
      by_cases hcov : powGood y = true ∧ distinctIdx (hmsgCporsIdx y) ∧
          covered tape (hmsgPos y) (hmsgCporsIdx y) (hmsgCporsH y)
      · apply lifts_of_ideal_bad
        intro z hz
        simp only [support_pure, Set.mem_singleton_iff] at hz; subst hz
        right; right; left
        dsimp only [IsBad, IsBadC]
        rw [Bool.or_eq_true]; right
        rw [Bool.and_eq_true, @decide_eq_true_eq _ (Classical.propDecidable _)]
        exact ⟨hcov.1, hcov.2⟩
      · apply lifts_pure_pure
        have hnb : ¬ IsBad sk ({ st1 with
            cache := st1.cache.cacheQuery (w3QHmsg ctr m rStar) y,
            covHit := st1.covHit || (powOk (w3SplitHmsg y).2.1 &&
              @decide (distinctIdx (w3SplitHmsg y).2.2.1 ∧
                covered (w3MkEnv tape (hi, wp)).tape (w3SplitHmsg y).1
                  (w3SplitHmsg y).2.2.1 (w3SplitHmsg y).2.2.2.1)
                (Classical.propDecidable _)) }, gs) := by
          rintro (h1' | h2' | h3' | h4')
          · exact hrel.notBad (Or.inl h1')
          · exact hrel.notBad (Or.inr (Or.inl h2'))
          · rw [Bool.or_eq_true] at h3'
            rcases h3' with h3' | h3'
            · exact hrel.notBad (Or.inr (Or.inr (Or.inl h3')))
            · rw [Bool.and_eq_true, @decide_eq_true_eq _ (Classical.propDecidable _)] at h3'
              exact hcov ⟨h3'.1, h3'.2⟩
          · exact hrel.notBad (Or.inr (Or.inr (Or.inr h4')))
        refine ⟨hnb, hrel.extendsPlanted.cacheQuery hc' y, hrel.rec_eq, hrel.seen_agree,
          hrel.rem_eq, hrel.tape_suffix, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          hrel.sec_cpors0, hrel.sec_cpors1, hrel.sec_wots, hrel.sec_chain, hrel.signedBodies_valid, hhm_pub⟩
        · intro m' rRaw hsr'; dsimp only at hsr' ⊢
          rw [QueryCache.cacheQuery_of_ne c y (hnotR m').symm]
          exact hrel.signedR_some m' rRaw hsr'
        · intro m' hsr'; dsimp only at hsr' ⊢
          rw [QueryCache.cacheQuery_of_ne c y (hnotR m').symm]
          exact hrel.signedR_none m' hsr'
        · intro q' hqR hqPl; dsimp only
          by_cases hq : q' = w3QHmsg ctr m rStar
          · subst hq; simp [QueryCache.cacheQuery_self]
          · rw [QueryCache.cacheQuery_of_ne c y hq, QueryCache.cacheQuery_of_ne st.cache y hq]
            exact hrel.cache_overlay q' hqR hqPl
        · intro q' hne; dsimp only at hne
          by_cases hq : q' = w3QHmsg ctr m rStar
          · subst hq; exact hnotPl
          · rw [QueryCache.cacheQuery_of_ne st.cache y hq] at hne
            exact hrel.cache_disj_planted q' hne
        · intro m' ctr' r' hsr' hhm' hne'; dsimp only at hsr' hhm' hne' ⊢
          by_cases hq : w3QHmsg ctr' m' r' = w3QHmsg ctr m rStar
          · obtain ⟨_, rfl, rfl⟩ := w3QHmsg_inj.mp hq
            simp [targetsFor, deposit]
          · rw [QueryCache.cacheQuery_of_ne st.cache y hq] at hne'
            exact hdep m' r' (hrel.rLedger_sound m' ctr' r' hsr' hhm' hne')
        · intro v xs z hlen hz; dsimp only at hz
          have hne : w3QSite v xs ≠ w3QHmsg ctr m rStar := fun heq => by
            have hd := congrArg w3DomainOf heq; rw [w3DomainOf_w3QSite, w3DomainOf_w3QHmsg] at hd; cases hd
          rw [QueryCache.cacheQuery_of_ne st.cache y hne] at hz
          exact hrel.no_site_coll v xs z hlen hz
        · intro wid msgRoot ctr' z hz; dsimp only at hz
          have hne : w3QDigestC wid msgRoot ctr' ≠ w3QHmsg ctr m rStar := fun heq => by
            have hd := congrArg w3DomainOf heq; rw [w3DomainOf_w3QDigestC, w3DomainOf_w3QHmsg] at hd; cases hd
          rw [QueryCache.cacheQuery_of_ne st.cache y hne] at hz
          exact hrel.no_digestC_coll wid msgRoot ctr' z hz
        · intro ctr' m' r' z hz hhm'; dsimp only at hz hhm'
          by_cases heq : w3QHmsg ctr' m' r' = w3QHmsg ctr m rStar
          · rw [heq, QueryCache.cacheQuery_self, Option.some.injEq] at hz
            subst hz
            exact hcov
          · rw [QueryCache.cacheQuery_of_ne st.cache y heq] at hz
            exact hrel.no_pub_cov ctr' m' r' z hz hhm'

private theorem one_step_lifts_pub_digestC (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape)
    (raw : Query) (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace)
    (st : BlindConfig.State w3Config) (gs : Record w3Config.Source × Bool)
    (hrel : CoupleRel sk g hi wp tape (c, rem, gh) (st, gs))
    (h1 : w3ParseSkKeyed raw = none) (h2 : w3ParseHmsg raw = none)
    (dc : W3WotsId × Bytes 16 × Bytes 3) (h3 : w3ParseDigestC raw = some dc) :
    Lifts (CoupleRel sk g hi wp tape) (IsBad sk)
      ((ghostTapeStep sk (.pub raw)).run (c, rem, gh))
      ((blindMonitorStepC (C := w3Config) (w3MkEnv tape (hi, wp)) g (.pub raw)).run (st, gs)) := by
  rcases dc with ⟨wid, msgRoot, ctr⟩
  have hraw_eq : raw = w3QDigestC wid msgRoot ctr := w3ParseDigestC_eq_some (x := (wid, msgRoot, ctr)) h3
  subst hraw_eq
  let env := w3MkEnv tape (hi, wp)
  let st0 : BlindConfig.State w3Config := { st with probes := w3DomainOf (w3QDigestC wid msgRoot ctr) :: st.probes }
  have h1' : w3Config.parseSkKeyed (w3QDigestC wid msgRoot ctr) = none := by rw [w3Config_parseSkKeyed_eq]; exact h1
  have h2' : w3Config.parseHmsg (w3QDigestC wid msgRoot ctr) = none := by rw [w3Config_parseHmsg_eq]; exact h2
  have h3' : w3Config.parseDigestC (w3QDigestC wid msgRoot ctr) = some (wid, msgRoot, ctr) := by rw [w3Config_parseDigestC_eq]; exact h3
  have hstep := blindStep_pub_digestC (C := w3Config) env (w3QDigestC wid msgRoot ctr) st h1' h2' wid msgRoot ctr h3'
  rw [blindMonitorStep_run2, hstep, w3Config_domainOf, w3Config_splitDigestC]
  dsimp only
  have hnotR : ∀ m, w3QDigestC wid msgRoot ctr ≠ qR sk m := qR_ne_of_not_skKeyed h1
  have hnotHmsg : ∀ c' m' r', w3QDigestC wid msgRoot ctr ≠ w3QHmsg c' m' r' := fun c' m' r' heq => by
    have hd := congrArg w3DomainOf heq; rw [w3DomainOf_w3QDigestC, w3DomainOf_w3QHmsg] at hd; cases hd
  have hnotSite : ∀ v xs (y : BitVec 256), xs.length = (w3Parents v).length →
      w3QDigestC wid msgRoot ctr = w3QSite v xs → False := fun v xs _ _ heq =>
    (SpecModel.w3QSite_ne_w3QDigestC v xs wid msgRoot ctr).symm heq
  have hdig_ok : ∀ wid' m' c', w3QDigestC wid msgRoot ctr = w3QDigestC wid' m' c' →
      digestCProjOfSplit w3SplitDigestC = digestCProjOfSplit w3SplitDigestC ∧
        wotsTargetOfPrefix (wp wid) = wotsTargetOfPrefix (wp wid') := by
    intro wid' m' c' heq
    obtain ⟨rfl, _, _⟩ := w3QDigestC_inj.mp heq; exact ⟨rfl, rfl⟩
  rw [w3Config_childRoot]
  cases hseen : st.seen (w3ChildRoot wid) with
  | none =>
      dsimp only
      have heg := blindMonitor_emitGuess (C := w3Config) g (w3ChildRoot wid) msgRoot gs
      rw [simulateQ_bind, StateT.run_bind, heg, pure_bind]
      by_cases hguess : msgRoot = g (w3ChildRoot wid)
      · have hgs1 : gs.1 (w3ChildRoot wid) = none := by rw [hrel.rec_eq, hseen]
        have hflag : (gs.2 || ((gs.1 (w3ChildRoot wid)).isNone && decide (g (w3ChildRoot wid) = msgRoot))) = true := by
          simp [hgs1, hguess]
        apply lifts_of_ideal_bad
        intro z hz
        rw [mem_support_bind_iff] at hz
        obtain ⟨res, hres, hzeq⟩ := hz
        simp only [support_pure, Set.mem_singleton_iff] at hzeq; subst hzeq
        right; right; right
        exact blindMonitor_flag_sticky g _ gs.1 _ hflag res hres
      · have hgs_eq : (gs.1, gs.2 || ((gs.1 (w3ChildRoot wid)).isNone &&
            decide (g (w3ChildRoot wid) = msgRoot))) = gs := by
          have hne : g (w3ChildRoot wid) ≠ msgRoot := fun h => hguess h.symm
          simp [hne]
        rw [hgs_eq]
        have hnotPl := plantedCache_none_of_digestC_ne (sk := sk) (g := g) (hi := hi) (ctr := ctr) hwp (Or.inl hguess)
        exact lifts_serveResidual hwp hrel _ _ hnotR hnotPl rfl rfl rfl rfl rfl rfl
          (fun hm => hrel.notBad (Or.inl hm)) hrel.rLedger_sound hnotHmsg
          (fun v xs y hlen heq => False.elim (hnotSite v xs y hlen heq)) hdig_ok
  | some rHon =>
      dsimp only
      have hrHon : rHon = g (w3ChildRoot wid) := hrel.seen_agree _ rHon hseen
      by_cases hm : msgRoot = rHon
      · rw [if_pos (beq_iff_eq.mpr hm)]
        dsimp only [env, w3MkEnv]
        cases hget : (wp wid)[ctr.toNat]? with
        | some y =>
            have hctr_bv : BitVec.ofNat 24 ctr.toNat = ctr := by
              apply BitVec.eq_of_toNat_eq; simp
            have hc_pl : c (w3QDigestC wid msgRoot ctr) = some y := by
              rw [hm, hrHon, ← hctr_bv]
              exact hrel.extendsPlanted.digestC wid ctr.toNat y hget
            let gh' : GhostTrace := { gh with pubQueried := Function.update gh.pubQueried (w3QDigestC wid msgRoot ctr) true }
            have hL : (ghostTapeStep sk (.pub (w3QDigestC wid msgRoot ctr))).run (c, rem, gh) =
                pure (y, (c, rem, gh')) := by
              dsimp only [ghostTapeStep, w3Expand, StateT.run]
              change ((simulateQ worldOracle (liftM (HashSpec.query (w3QDigestC wid msgRoot ctr)) :
                OracleComp World (BitVec 256))).run c) >>= _ = _
              rw [run_worldOracle_query, randomOracle.run_eq, hc_pl, pure_bind]
            rw [hL]
            simp only [simulateQ_pure, StateT.run_pure, pure_bind]
            apply lifts_pure_pure
            refine ⟨hrel.notBad, hrel.extendsPlanted, hrel.rec_eq, hrel.seen_agree, hrel.rem_eq,
              hrel.tape_suffix, hrel.signedR_some, hrel.signedR_none, hrel.cache_overlay,
              hrel.cache_disj_planted, hrel.rLedger_sound, hrel.no_site_coll, hrel.no_digestC_coll,
              hrel.no_pub_cov, hrel.sec_cpors0, hrel.sec_cpors1, hrel.sec_wots, hrel.sec_chain, hrel.signedBodies_valid, ?_⟩
            intro v hv
            have hne : w3QSite v ((w3Parents v).map g) ≠ w3QDigestC wid msgRoot ctr :=
              SpecModel.w3QSite_ne_w3QDigestC v _ wid msgRoot ctr
            dsimp only [gh'] at hv; rw [Function.update_of_ne hne] at hv
            exact hrel.pub_site_seen v hv
        | none =>
            have hnotPl := plantedCache_none_of_digestC_ne (sk := sk) (g := g) (hi := hi) (msgRoot := msgRoot) hwp (Or.inr hget)
            exact lifts_serveResidual hwp hrel _ _ hnotR hnotPl rfl rfl rfl rfl rfl rfl
              (fun hm => hrel.notBad (Or.inl hm)) hrel.rLedger_sound hnotHmsg
              (fun v xs y hlen heq => False.elim (hnotSite v xs y hlen heq)) hdig_ok
      · rw [if_neg (by simp [hm])]
        have hmne : msgRoot ≠ g (w3ChildRoot wid) := by rw [← hrHon]; exact hm
        have hnotPl := plantedCache_none_of_digestC_ne (sk := sk) (g := g) (hi := hi) (ctr := ctr) hwp (Or.inl hmne)
        exact lifts_serveResidual hwp hrel _ _ hnotR hnotPl rfl rfl rfl rfl rfl rfl
          (fun hm => hrel.notBad (Or.inl hm)) hrel.rLedger_sound hnotHmsg
          (fun v xs y hlen heq => False.elim (hnotSite v xs y hlen heq)) hdig_ok

private theorem one_step_lifts_pub_site (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape)
    (raw : Query) (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace)
    (st : BlindConfig.State w3Config) (gs : Record w3Config.Source × Bool)
    (hrel : CoupleRel sk g hi wp tape (c, rem, gh) (st, gs))
    (h1 : w3ParseSkKeyed raw = none) (h2 : w3ParseHmsg raw = none) (h3 : w3ParseDigestC raw = none)
    (sx : W3PublicSite × List (Bytes 16)) (h4 : w3ParseSite raw = some sx) :
    Lifts (CoupleRel sk g hi wp tape) (IsBad sk)
      ((ghostTapeStep sk (.pub raw)).run (c, rem, gh))
      ((blindMonitorStepC (C := w3Config) (w3MkEnv tape (hi, wp)) g (.pub raw)).run (st, gs)) := by
  let env := w3MkEnv tape (hi, wp)
  let st0 : BlindConfig.State w3Config := { st with probes := w3DomainOf raw :: st.probes }
  rcases sx with ⟨v, xs⟩
  rw [blindMonitorStep_run2]
  have h1' : w3Config.parseSkKeyed raw = none := by rw [w3Config_parseSkKeyed_eq]; exact h1
  have h2' : w3Config.parseHmsg raw = none := by rw [w3Config_parseHmsg_eq]; exact h2
  have h3' : w3Config.parseDigestC raw = none := by rw [w3Config_parseDigestC_eq]; exact h3
  have h4' : w3Config.parseSite raw = some (v, xs) := by rw [w3Config_parseSite_eq]; exact h4
  have hstep := blindStep_pub_site (C := w3Config) env raw st h1' h2' h3' v xs h4'
  rw [hstep]
  rw [w3Config_domainOf]
  dsimp only
  have hraw_spec : xs.length = (w3Parents v).length ∧ raw = w3QSite v xs := w3ParseSite_eq_some h4
  obtain ⟨hlen, rfl⟩ := hraw_spec
  have hnotR : ∀ m, w3QSite v xs ≠ qR sk m := qR_ne_of_not_skKeyed h1
  have hnotHmsg : ∀ c' m' r', w3QSite v xs ≠ w3QHmsg c' m' r' := fun c' m' r' heq => by
    have hd := congrArg w3DomainOf heq; simp at hd
  have hnotDig : ∀ wid m c', w3QSite v xs = w3QDigestC wid m c' → False := fun wid m c' heq =>
    SpecModel.w3QSite_ne_w3QDigestC v xs wid m c' heq
  have hsite_ok : ∀ v' xs' (y : BitVec 256), xs'.length = (w3Parents v').length →
      w3QSite v xs = w3QSite v' xs' → low128Proj = low128Proj ∧ (Sum.inr v : W3Source) = Sum.inr v' := by
    intro v' xs' _ _ heq
    exact ⟨rfl, congrArg Sum.inr (w3QSite_site_eq heq)⟩
  rw [w3Config_parents]
  cases hin : inspectParents st.seen (w3Parents v) xs with
  | known =>
      dsimp only
      obtain ⟨rfl, hpar_seen⟩ := inspectParents_eq_map_of_known g st.seen hrel.seen_agree _ _ hin
      let gh' : GhostTrace := { gh with pubQueried := Function.update gh.pubQueried (w3QSite v ((w3Parents v).map (g : Table W3Source))) true }
      have hL : (ghostTapeStep sk (.pub (w3QSite v ((w3Parents v).map (g : Table W3Source))))).run (c, rem, gh) =
          pure (BlindConfig.combine128 (g (.inr v)) (hi v), (c, rem, gh')) := by
        dsimp only [ghostTapeStep, w3Expand, StateT.run]
        change ((simulateQ worldOracle (liftM (HashSpec.query (w3QSite v ((w3Parents v).map (g : Table W3Source)))) :
          OracleComp World (BitVec 256))).run c) >>= _ = _
        have hsp : c (w3QSite v ((w3Parents v).map (g : Table W3Source))) = some (BlindConfig.combine128 (g (.inr v)) (hi v)) := hrel.extendsPlanted.site v
        rw [run_worldOracle_query, randomOracle.run_eq, hsp, pure_bind]
      have hds := blindMonitor_discloseSource (C := w3Config) g (.inr v) st0 gs
      refine lifts_of_evalSPMF (congrArg evalSPMF hL) rfl ?_
      rw [simulateQ_bind, StateT.run_bind, hds]
      simp only [simulateQ_pure, StateT.run_pure, pure_bind]
      apply lifts_pure_pure
      refine ⟨hrel.notBad, hrel.extendsPlanted, by dsimp only; rw [hrel.rec_eq], ?_,
        hrel.rem_eq, hrel.tape_suffix, hrel.signedR_some, hrel.signedR_none,
        hrel.cache_overlay, hrel.cache_disj_planted, hrel.rLedger_sound,
        hrel.no_site_coll, hrel.no_digestC_coll, hrel.no_pub_cov,
        ?_, ?_, ?_, ?_, hrel.signedBodies_valid, ?_⟩
      · intro u y hy; dsimp only [Function.update] at hy
        split_ifs at hy with hu
        · subst hu; cases hy; rfl
        · exact hrel.seen_agree u y hy
      · intro pos' pr b hne; dsimp only [Function.update] at hne
        rw [dif_neg (by intro hu; cases hu)] at hne
        exact hrel.sec_cpors0 pos' pr b hne
      · intro pos' lf hne; dsimp only [Function.update] at hne
        split_ifs at hne with hveq
        · injection hveq with hv'; subst hv'
          have hpar_mem : (.inl (.cpors pos' ⟨lf.val / 2, by omega⟩, lf.val % 2 == 1) : W3Source) ∈
              w3Parents (.cpChain pos' lf ⟨0, by decide⟩) := by
            dsimp only [w3Parents]; exact List.mem_cons_self ..
          obtain ⟨row, hrow, j, hpos', hidx', _⟩ :=
            hrel.sec_cpors0 pos' ⟨lf.val / 2, by omega⟩ (lf.val % 2 == 1) (hpar_seen _ hpar_mem)
          refine ⟨row, hrow, j, hpos', ?_⟩
          by_cases hm : lf.val % 2 = 1
          · simp [hm] at hidx'; omega
          · have hm0 : (lf.val % 2 == 1) = false := beq_false_of_ne hm
            simp [hm0] at hidx'; omega
        · exact hrel.sec_cpors1 pos' lf hne
      · intro wid pr b hne; dsimp only [Function.update] at hne
        rw [dif_neg (by intro hu; cases hu)] at hne
        exact hrel.sec_wots wid pr b hne
      · intro wid ch stp hne; dsimp only [Function.update] at hne
        split_ifs at hne with hveq
        · injection hveq with hv'; subst hv'
          -- Parent of `.chain wid ch stp` was ALREADY in `st.seen`!
          by_cases h0 : stp.val = 0
          · have hpar_mem : (.inl (.wots wid ⟨ch.val / 2, by omega⟩, ch.val % 2 == 1) : W3Source) ∈
                w3Parents (.chain wid ch stp) := by
              dsimp only [w3Parents]; rw [dif_pos h0]; exact List.mem_cons_self ..
            obtain ⟨row, hrow, c', dig', hl, hacc, hd0⟩ :=
              hrel.sec_wots wid ⟨ch.val / 2, by omega⟩ (ch.val % 2 == 1) (hpar_seen _ hpar_mem)
            have hch_eq : (⟨2 * (ch.val / 2) + (if (ch.val % 2 == 1) = true then 1 else 0),
                by split_ifs <;> have := ch.isLt <;> omega⟩ : Fin 20) = ch := by
              apply Fin.ext
              by_cases hm : ch.val % 2 = 1
              · simp [hm]; omega
              · have hm0 : (ch.val % 2 == 1) = false := beq_false_of_ne hm
                simp [hm0]; omega
            rw [hch_eq] at hd0
            exact ⟨row, hrow, c', dig', hl, hacc, by omega⟩
          · have hpar_mem : (.inr (.chain wid ch ⟨stp.val - 1, by omega⟩) : W3Source) ∈
                w3Parents (.chain wid ch stp) := by
              dsimp only [w3Parents]; rw [dif_neg h0]; exact List.mem_cons_self ..
            obtain ⟨row, hrow, c', dig', hl, hacc, hdle⟩ :=
              hrel.sec_chain wid ch ⟨stp.val - 1, by omega⟩ (hpar_seen _ hpar_mem)
            dsimp only at hdle
            exact ⟨row, hrow, c', dig', hl, hacc, by omega⟩
        · exact hrel.sec_chain wid ch stp hne
      · intro v' hv' u hu; dsimp only [Function.update]
        by_cases heq : w3QSite v' ((w3Parents v').map (g : Table W3Source)) = w3QSite v ((w3Parents v).map (g : Table W3Source))
        · have hv_eq : v' = v := w3QSite_site_eq heq
          subst hv_eq
          split_ifs with huv
          · subst huv; exact Option.some_ne_none _
          · exact hpar_seen u hu
        · dsimp only [gh'] at hv'; rw [Function.update_of_ne heq] at hv'
          split_ifs with huv
          · subst huv; exact Option.some_ne_none _
          · exact hrel.pub_site_seen v' hv' u hu
  | different =>
      dsimp only
      have hne := inspectParents_ne_of_different g st.seen hrel.seen_agree _ _ hin
      have hnotPl := plantedCache_none_of_site_ne (sk := sk) (hi := hi) (wp := wp) hlen hne
      exact lifts_serveResidual hwp hrel _ _ hnotR hnotPl rfl rfl rfl rfl rfl rfl
        (fun hm => hrel.notBad (Or.inl hm)) hrel.rLedger_sound hnotHmsg
        hsite_ok (fun wid m c' heq => False.elim (hnotDig wid m c' heq))
  | guess u x =>
      dsimp only
      obtain ⟨hunone, hne_of⟩ := inspectParents_guess_props g st.seen hrel.seen_agree _ _ hin
      have heg := blindMonitor_emitGuess (C := w3Config) g u x gs
      rw [simulateQ_bind, StateT.run_bind, heg, pure_bind]
      by_cases hgx : x = g u
      · have hgs1 : gs.1 u = none := by rw [hrel.rec_eq, hunone]
        have hflag : (gs.2 || ((gs.1 u).isNone && decide (g u = x))) = true := by
          simp [hgs1, hgx]
        apply lifts_of_ideal_bad
        intro z hz
        rw [mem_support_bind_iff] at hz
        obtain ⟨res, hres, hzeq⟩ := hz
        simp only [support_pure, Set.mem_singleton_iff] at hzeq; subst hzeq
        right; right; right
        exact blindMonitor_flag_sticky g _ gs.1 _ hflag res hres
      · have hgs_eq : (gs.1, gs.2 || ((gs.1 u).isNone && decide (g u = x))) = gs := by
          have hne : g u ≠ x := fun h => hgx h.symm
          simp [hne]
        rw [hgs_eq]
        have hnotPl := plantedCache_none_of_site_ne (sk := sk) (hi := hi) (wp := wp) hlen (hne_of hgx)
        exact lifts_serveResidual hwp hrel _ _ hnotR hnotPl rfl rfl rfl rfl rfl rfl
          (fun hm => hrel.notBad (Or.inl hm)) hrel.rLedger_sound hnotHmsg
          hsite_ok (fun wid m c' heq => False.elim (hnotDig wid m c' heq))


private theorem one_step_lifts_pub_other (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape)
    (raw : Query) (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace)
    (st : BlindConfig.State w3Config) (gs : Record w3Config.Source × Bool)
    (hrel : CoupleRel sk g hi wp tape (c, rem, gh) (st, gs))
    (h1 : w3ParseSkKeyed raw = none) (h2 : w3ParseHmsg raw = none)
    (h3 : w3ParseDigestC raw = none) (h4 : w3ParseSite raw = none) :
    Lifts (CoupleRel sk g hi wp tape) (IsBad sk)
      ((ghostTapeStep sk (.pub raw)).run (c, rem, gh))
      ((blindMonitorStepC (C := w3Config) (w3MkEnv tape (hi, wp)) g (.pub raw)).run (st, gs)) := by
  let env := w3MkEnv tape (hi, wp)
  let st0 : BlindConfig.State w3Config := { st with probes := w3DomainOf raw :: st.probes }
  rw [blindMonitorStep_run2, blindStep_pub_other (C := w3Config) _ raw st
    (by rw [w3Config_parseSkKeyed_eq]; exact h1)
    (by rw [w3Config_parseHmsg_eq]; exact h2)
    (by rw [w3Config_parseDigestC_eq]; exact h3)
    (by rw [w3Config_parseSite_eq]; exact h4)]
  obtain ⟨hnotPl, hnotR⟩ := plantedCache_none_of_unparsed (sk := sk) (g := g) (hi := hi) (wp := wp) h1 h3 h4
  exact lifts_serveResidual hwp hrel raw none hnotR hnotPl rfl rfl rfl rfl rfl rfl
    (fun hm => hrel.notBad (Or.inl hm)) hrel.rLedger_sound
    (fun ctr m r heq => by subst heq; simp only [w3ParseHmsg_w3QHmsg] at h2; cases h2)
    (fun v xs _ hlen heq => by subst heq; rw [w3ParseSite_w3QSite (v := v) hlen] at h4; cases h4)
    (fun wid m ctr heq => by subst heq; simp only [w3ParseDigestC_w3QDigestC] at h3; cases h3)



private theorem one_step_lifts_pub (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape)
    (raw : Query) (c : QueryCache HashSpec) (rem : DigestTape) (gh : GhostTrace)
    (st : BlindConfig.State w3Config) (gs : Record w3Config.Source × Bool)
    (hrel : CoupleRel sk g hi wp tape (c, rem, gh) (st, gs)) :
    Lifts (CoupleRel sk g hi wp tape) (IsBad sk)
      ((ghostTapeStep sk (.pub raw)).run (c, rem, gh))
      ((blindMonitorStepC (C := w3Config) (w3MkEnv tape (hi, wp)) g (.pub raw)).run (st, gs)) := by
  cases h1 : w3ParseSkKeyed raw with
  | some skCand => exact one_step_lifts_pub_sk sk g hi wp hwp tape raw c rem gh st gs hrel skCand h1
  | none =>
      cases h2 : w3ParseHmsg raw with
      | some hm => exact one_step_lifts_pub_hmsg sk g hi wp hwp tape raw c rem gh st gs hrel h1 hm h2
      | none =>
          cases h3 : w3ParseDigestC raw with
          | some dc => exact one_step_lifts_pub_digestC sk g hi wp hwp tape raw c rem gh st gs hrel h1 h2 dc h3
          | none =>
              cases h4 : w3ParseSite raw with
              | some sx => exact one_step_lifts_pub_site sk g hi wp hwp tape raw c rem gh st gs hrel h1 h2 h3 sx h4
              | none => exact one_step_lifts_pub_other sk g hi wp hwp tape raw c rem gh st gs hrel h1 h2 h3 h4

theorem one_step_lifts (sk : SecretKey) (g : Table w3Config.Source)
    (hi : W3PublicSite → BitVec 128) (wp : W3WotsId → List (BitVec 256))
    (hwp : ∀ w, ValidWotsPrefix (wp w)) (tape : DigestTape)
    (q : W3Marked.Domain) (rs : RealState) (bs : BlindState)
    (hrel : CoupleRel sk g hi wp tape rs bs) :
    Lifts (CoupleRel sk g hi wp tape) (IsBad sk)
      ((ghostTapeStep sk q).run rs)
      ((blindMonitorStep (w3MkEnv tape (hi, wp)) g q).run bs) := by
  rcases rs with ⟨c, rem, gh⟩
  rcases bs with ⟨st, gs⟩
  cases q with
  | coin n => exact one_step_lifts_coin sk g hi wp hwp tape n c rem gh st gs hrel
  | honestKeygen => exact one_step_lifts_keygen sk g hi wp hwp tape c rem gh st gs hrel
  | honestSignR m => exact one_step_lifts_signR sk g hi wp hwp tape m c rem gh st gs hrel
  | honestSignPow m r ctr => exact one_step_lifts_signPow sk g hi wp hwp tape m r ctr c rem gh st gs hrel
  | honestSignBody pos idxs hs r powCtr => exact one_step_lifts_signBody sk g hi wp hwp tape pos idxs hs r powCtr c rem gh st gs hrel
  | pub raw => exact one_step_lifts_pub sk g hi wp hwp tape raw c rem gh st gs hrel

end ShrincsGolfCandidate.W3.Sec.CouplingStep

#print axioms ShrincsGolfCandidate.W3.Sec.CouplingStep.simulateQ_blindMonitorStep_eq
#print axioms ShrincsGolfCandidate.W3.Sec.CouplingStep.ghostTapeStep_map_fst
#print axioms ShrincsGolfCandidate.W3.Sec.CouplingStep.isBad_sticky
#print axioms ShrincsGolfCandidate.W3.Sec.CouplingStep.coupleRel_init
#print axioms ShrincsGolfCandidate.W3.Sec.CouplingStep.one_step_lifts
