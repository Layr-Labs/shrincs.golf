/-
GAME-F stream, relay 3: hop H8, the replay. An unflagged run of the blind experiment whose final state is explained
by a hash function IS a run of the functional cut game under that hash function.

* `Explains g sk w base`: the residual function `base` extends the cache of the blind handler, and the hash function
  `overlay sites g base` extends the digest table and the layer-digest table, reproduces the stored digest outcomes
  and the stored layer transcripts as the honest ones, and has the planted table `g` as its honest table.
* `HashBuild` (statement): such a `base` exists for every run without key hit.
* `NoEvents` (statement): under such a `base`, with GAME-B's `Valid` and `Terminal` of the handler's final state,
  no probe of an unflagged run is an event of the classification, and every MDIG probe is in the digest table.
* **`replay_honest`** (proved from `DigestReplay`, `LayerReplay`, `PerOpHonest` and GAME-B's
  `blind_unflagged_terminal`): the result of the run is a result of
  `simulateQ (fixed (overlay sites g base)) (simulateQ (realImpl sk) (cutG a Q))`, and the handler's final state
  is `Valid` and `Terminal`.
* **`virtualHash_of`**: `HashBuild`, `DigestReplay`, `LayerReplay`, `PerOpHonest`, `NoEvents` give
  `AssemblyTerminal.VirtualHash`.
-/
import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal
import ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazyPath

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyReplay

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.Sites
open ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure (Disc slots)
open ShrincsGolfCandidate.BigRung.Sec.TapeDigest (DigestSpec DState digest Row)
open ShrincsGolfCandidate.BigRung.Sec.LayerDigest (LayerSpec LState LKey layer lpts LAccept)
open ShrincsGolfCandidate.BigRung.Sec.Extract.SpecBridge (FS QEvent returnedOf)
open ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound (overlay)
open ShrincsGolfCandidate.BigRung.Sec.AssemblyGame
open ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
open ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminal
open ShrincsGolfCandidate.BigRung.Sec.AssemblyCompose

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-- **A residual function explains the final state of a run**: it extends the cache of the blind handler, and the
hash function `overlay sites g base` (the planted table at the honest inputs of the sites, `base` elsewhere)
extends the two digest-side tables, reproduces the stored outcomes and transcripts as honest ones under the key
`sk`, and has `g` as its honest table. -/
structure Explains (g : Table sites.Site) (sk : SecretKey) (w : CutOut × St7) (base : Hash) : Prop where
  cache : ∀ q y, w.2.1.1.2.1.cache q = some y → base q = y
  dtable : ∀ q y, w.2.2.table q = some y → overlay sites g base q = y
  dout : ∀ m o, w.2.2.out m = some o → Labels.honestOutcome (overlay sites g base) sk m = o
  ltable : ∀ q y, w.2.1.2.table q = some y → overlay sites g base q = y
  ldone : ∀ k tr, w.2.1.2.done k = some tr →
    Labels.transcriptOf (overlay sites g base) (lpts k) (fun a => decide (LAccept k a)) 0 nL = tr
  table : g = CircuitScheme.honestTable (overlay sites g base)
    (LabelsStatements.startOf (overlay sites g base) sk)

/-- **A hash function for the final state** (statement). For every run of the handler of E7 on the game program
without WIDE flag and without hit of the key `sk` on the plain hash calls, there is a residual function that
explains its final state.

Route: `base q :=` the digest table at MDIG class, the layer-digest table at ODIG class; for
`PrivateEncoding.decode sk q = some x`: the label `g v` of the chain start `v` with `privOf v = some x`
(OSEED / FSEED), a value with `T128 = R` for `x = .rand m`, `out m = some (R, _)`; else the handler's cache.
`RoutingInv` (the tables do not overlap), `CacheLogged` + `HandlerLog` + no key hit (no cached input is a key
request), `Sites.addr = none` off the site classes; `CircuitScheme.honestTable_unique` with `Spec.oseed_bridge`,
`Spec.fseed_bridge`; GAME-T's `Origin.stored` / `LOrigin` (the tables hold the stored transcripts, with their
shapes), `Labels.transcriptOf` on a table that holds a transcript. -/
def HashBuild : Prop :=
  ∀ (a : Adversary sizes) (Q : ℕ) (t : List Row) (g : Table sites.Site),
    ∀ w ∈ support ((simulateQ (H7 g) (MGL a Q)).run (st0 t)), ∀ sk : SecretKey,
      w.2.2.advance = false → PrivateRate.hit sk w.2.1.1.1 = false → ∃ base : Hash, Explains g sk w base

/-- **No probe of an unflagged run is an event** (statement). For an unflagged run whose final state is explained
by `base`, with GAME-B's `Valid` and `Terminal` of the handler's final state: when the run was not cut, no probe
is a second preimage, a hidden guess with respect to the signatures returned under the hash function, or a
layer-digest match; and every probe of MDIG class has an entry in the digest table.

Route: step 4 of the plan in `big/PROGRESS-GAMEF.md` (`LogPerm`, `RoutingInv`, `HandlerLog`; site classes:
`Terminal.no_second_preimage` / `no_hidden_guess`, MFRM, MLBL, the disclosure log and `Labels.discClosure`; ODIG:
`LayerMatch.no_qevent_layerMatch` with `TargetsInv` and `LayerDigest.origin_run`). -/
def NoEvents : Prop :=
  ∀ (a : Adversary sizes) (Q : ℕ) (t : List Row) (g : Table sites.Site),
    ∀ w ∈ support ((simulateQ (H7 g) (MGL a Q)).run (st0 t)), ∀ sk : SecretKey,
      w.2.1.1.2.2.2 = false → w.2.1.2.hit = false → w.2.2.advance = false →
      PrivateRate.hit sk w.2.1.1.1 = false →
      ∀ base : Hash, Explains g sk w base →
        BlindSitesLazy.Valid sites slots g w.2.1.1.2.1 w.2.1.1.2.2 →
        BlindSitesLazy.Terminal sites g w.2.1.1.2.1 →
        (∀ (b : Bool) (rq : List Message), w.1.1 = some (b, rq) →
          ∀ q ∈ w.1.2.filterMap probeOf,
            ¬ QEvent (FS (overlay sites g base) sk).SecondPreimage q ∧
            ¬ QEvent ((FS (overlay sites g base) sk).HiddenGuess
              (returnedOf (overlay sites g base) (histOf (overlay sites g base) sk rq))) q ∧
            ¬ QEvent (FS (overlay sites g base) sk).LayerMatch q) ∧
        (∀ q ∈ w.1.2.filterMap probeOf, classOf q = some .mdig → w.2.2.table q ≠ none)

/-! ### Generic plumbing -/

section Generic

variable {ι κ : Type} {A : OracleSpec ι} {B : OracleSpec κ} {m : Type → Type} [Monad m] [LawfulMonad m]
  {α : Type}

/-- Two simulations in a row are one simulation by the composite implementation. -/
theorem simulateQ_two (f1 : QueryImpl A (OracleComp B)) (f2 : QueryImpl B m) (g : QueryImpl A m)
    (h : ∀ t, simulateQ f2 (f1 t) = g t) (p : OracleComp A α) :
    simulateQ f2 (simulateQ f1 p) = simulateQ g p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, h, ih]

end Generic

/-- The site adversary's own log is transparent. -/
theorem logImpl_fst {α : Type} (p : OracleComp (BlindSites.AdvSpec sites Disc) α) (l : List Query) :
    Prod.fst <$> (simulateQ (BlindSitesLazy.logImpl sites Disc) p).run l = p := by
  induction p using OracleComp.inductionOn generalizing l with
  | pure x => simp
  | query_bind t k ih =>
    rw [run_simulateQ_query_bind]
    change Prod.fst <$> (((liftM ((BlindSites.AdvSpec sites Disc).query t) :
        OracleComp (BlindSites.AdvSpec sites Disc) _) >>= fun y =>
          pure (y, BlindSites.newProbes (S := sites) (Disc := Disc) t ++ l)) >>= fun z =>
        (simulateQ (BlindSitesLazy.logImpl sites Disc) (k z.1)).run z.2) = _
    rw [bind_assoc, map_bind]
    refine bind_congr fun y => ?_
    rw [pure_bind]
    exact ih y _

/-- **One query of the label-reading interface, replayed**: with the digest and layer operations answered by the
honest answers under `hash = overlay sites g base`, and the site queries by GAME-B's real implementation under
`base`, a query is answered as the honest implementation `honestL3 hash sk` answers it under `hash`, when `g` is
the honest table of `hash`. -/
theorem subst_eq_honest (g : Table sites.Site) (base : Hash) (sk : SecretKey)
    (hT : g = CircuitScheme.honestTable (overlay sites g base)
      (LabelsStatements.startOf (overlay sites g base) sk)) (t : L3.Domain) :
    simulateQ (BlindSitesSound.realImpl sites slots g base)
        (simulateQ (substL (Base := BlindSites.AdvSpec sites Disc) (fun q => overlay sites g base q)
            (fun k => Labels.transcriptOf (overlay sites g base) (lpts k) (fun a => decide (LAccept k a)) 0 nL))
          (substD (Base := BlindSites.AdvSpec sites Disc + LayerSpec) (fun q => overlay sites g base q)
            (Labels.honestOutcome (overlay sites g base) sk) t)) =
      simulateQ (SecBase.FiniteTable.fixed (overlay sites g base)) (honestL3 (overlay sites g base) sk t) := by
  rcases t with ((((n | q) | (d | v)) | op) | op)
  · simp [substD, substL, honestL3, Circuit.honestImpl, BlindSitesSound.realImpl, SecBase.FiniteTable.fixed]
  · simp [substD, substL, honestL3, Circuit.honestImpl, BlindSitesSound.realImpl, SecBase.FiniteTable.fixed]
  · simp only [substD, substL, honestL3, Circuit.honestImpl, BlindSitesSound.realImpl, simulateQ_spec_query,
      simulateQ_pure]
    rw [← hT]
  · simp only [substD, substL, honestL3, Circuit.honestImpl, BlindSitesSound.realImpl, simulateQ_spec_query,
      simulateQ_pure]
    rw [← hT]
  · cases op <;>
      simp [substD, substL, honestL3, Circuit.hashCall, SecBase.FiniteTable.fixed]
  · cases op <;>
      simp [substD, honestL3, Circuit.hashCall, SecBase.FiniteTable.fixed]

/-- **The replay.** An unflagged run of the handler of E7 on the game program whose final state is explained by
`base` is a run of the functional cut game under the hash function `overlay sites g base` and the key; the final
state of the blind handler is `Valid` and `Terminal`. -/
theorem replay_honest (hDp : DigestReplay) (hLp : LayerReplay) (hPO : PerOpHonest)
    (a : Adversary sizes) (Q : ℕ) (t : List Row) (g : Table sites.Site) (w : CutOut × St7)
    (hw : w ∈ support ((simulateQ (H7 g) (MGL a Q)).run (st0 t))) (sk : SecretKey)
    (hflag : w.2.1.1.2.2.2 = false) (hadv : w.2.2.advance = false) (base : Hash)
    (hE : Explains g sk w base) :
    w.1 ∈ support (simulateQ (SecBase.FiniteTable.fixed (overlay sites g base))
        (simulateQ (realImpl sk) (cutG a Q))) ∧
      BlindSitesLazy.Valid sites slots g w.2.1.1.2.1 w.2.1.1.2.2 ∧
      BlindSitesLazy.Terminal sites g w.2.1.1.2.1 := by
  have hd := hDp _ (BlindSites.AdvSpec sites Disc + LayerSpec) (KState × LState) nD TapeHop.digest_cutoff_le
    ((hbK g).parallelStateT (layer nL)) CutOut (MGL a Q) (([], AssemblySites.init0), LState.init) t w hw hadv
    (fun q => overlay sites g base q) (Labels.honestOutcome (overlay sites g base) sk) hE.dtable hE.dout
  have hl := hLp _ (BlindSites.AdvSpec sites Disc) KState nL (hbK g) CutOut
    (simulateQ (substD (fun q => overlay sites g base q) (Labels.honestOutcome (overlay sites g base) sk))
      (MGL a Q)) ([], AssemblySites.init0) (w.1, w.2.1) hd (fun q => overlay sites g base q)
    (fun k => Labels.transcriptOf (overlay sites g base) (lpts k) (fun a => decide (LAccept k a)) 0 nL)
    hE.ltable hE.ldone
  generalize hp2 : simulateQ (substL (Base := BlindSites.AdvSpec sites Disc) (fun q => overlay sites g base q)
      (fun k => Labels.transcriptOf (overlay sites g base) (lpts k) (fun a => decide (LAccept k a)) 0 nL))
    (simulateQ (substD (Base := BlindSites.AdvSpec sites Disc + LayerSpec) (fun q => overlay sites g base q)
      (Labels.honestOutcome (overlay sites g base) sk)) (MGL a Q)) = p2 at hl
  -- the site part is GAME-B's blind game of the site adversary with its own log
  have hs1 := run_stack (BlindSitesLazy.logImpl sites Disc) (AssemblySites.flat slots g) p2 []
    AssemblySites.init0
  have h3 : ((w.1, w.2.1.1.1), w.2.1.1.2) ∈ support ((simulateQ (AssemblySites.flat slots g)
      ((simulateQ (BlindSitesLazy.logImpl sites Disc) p2).run [])).run AssemblySites.init0) := by
    rw [hs1, support_map]
    exact ⟨(w.1, w.2.1.1), hl, rfl⟩
  have hs2 := run_stack (BlindSites.handler sites slots) (monitor g)
    ((simulateQ (BlindSitesLazy.logImpl sites Disc) p2).run []) (BlindSites.State.init sites)
    (fun _ => none, false)
  have h4 : (((w.1, w.2.1.1.1), w.2.1.1.2.1), w.2.1.1.2.2) ∈ support ((simulateQ (monitor g)
      (BlindSites.run sites slots ((simulateQ (BlindSitesLazy.logImpl sites Disc) p2).run []))).run
        (fun _ => none, false)) := by
    unfold BlindSites.run
    rw [hs2, support_map]
    exact ⟨((w.1, w.2.1.1.1), w.2.1.1.2), h3, rfl⟩
  obtain ⟨hV, hT, hreal⟩ := BlindSitesLazy.blind_unflagged_terminal sites_laws BlindDisclosure.slots_aon g
    ((simulateQ (BlindSitesLazy.logImpl sites Disc) p2).run []) _ h4 hflag
  have h5 := hreal base hE.cache
  have h6 : w.1 ∈ support (simulateQ (BlindSitesSound.realImpl sites slots g base) p2) := by
    have he : simulateQ (BlindSitesSound.realImpl sites slots g base) p2 =
        Prod.fst <$> simulateQ (BlindSitesSound.realImpl sites slots g base)
          ((simulateQ (BlindSitesLazy.logImpl sites Disc) p2).run []) := by
      rw [← simulateQ_map, logImpl_fst]
    rw [he, support_map]
    exact ⟨(w.1, w.2.1.1.1), h5, rfl⟩
  refine ⟨?_, hV, hT⟩
  have h7 : simulateQ (BlindSitesSound.realImpl sites slots g base) p2 =
      simulateQ (SecBase.FiniteTable.fixed (overlay sites g base)) (simulateQ (realImpl sk) (cutG a Q)) := by
    rw [← hp2]
    unfold MGL
    rw [simulateQ_two _ _ (fun t => simulateQ (substL (Base := BlindSites.AdvSpec sites Disc)
        (fun q => overlay sites g base q)
        (fun k => Labels.transcriptOf (overlay sites g base) (lpts k) (fun a => decide (LAccept k a)) 0 nL))
        (substD (Base := BlindSites.AdvSpec sites Disc + LayerSpec) (fun q => overlay sites g base q)
          (Labels.honestOutcome (overlay sites g base) sk) t)) (fun _ => rfl),
      simulateQ_two _ _ (fun t => simulateQ (SecBase.FiniteTable.fixed (overlay sites g base))
        (honestL3 (overlay sites g base) sk t)) (fun t => subst_eq_honest g base sk hE.table t),
      simulateQ_two labelImpl _ (fun op => simulateQ (SecBase.FiniteTable.fixed (overlay sites g base))
        (realImpl sk op)) ?_,
      simulateQ_two (realImpl sk) (SecBase.FiniteTable.fixed (overlay sites g base))
        (fun op => simulateQ (SecBase.FiniteTable.fixed (overlay sites g base)) (realImpl sk op))
        (fun _ => rfl)]
    intro op
    rw [← hPO (overlay sites g base) sk op]
    exact (simulateQ_two (honestL3 (overlay sites g base) sk)
      (SecBase.FiniteTable.fixed (overlay sites g base))
      (fun t => simulateQ (SecBase.FiniteTable.fixed (overlay sites g base))
        (honestL3 (overlay sites g base) sk t)) (fun _ => rfl) (labelImpl op)).symm
  rw [← h7]
  exact h6

/-- **`VirtualHash` from its parts**: a hash function for the final state, the replay, the events. -/
theorem virtualHash_of (hHB : HashBuild) (hDp : DigestReplay) (hLp : LayerReplay) (hPO : PerOpHonest)
    (hNE : NoEvents) : VirtualHash := by
  intro a Q t g w hw sk hflag hhit hadv hkey
  obtain ⟨base, hE⟩ := hHB a Q t g w hw sk hadv hkey
  obtain ⟨h1, hV, hT⟩ := replay_honest hDp hLp hPO a Q t g w hw sk hflag hadv base hE
  obtain ⟨h4, h5⟩ := hNE a Q t g w hw sk hflag hhit hadv hkey base hE hV hT
  exact ⟨overlay sites g base, h1, hE.dtable, hE.dout, h4, h5⟩

end ShrincsGolfCandidate.BigRung.Sec.AssemblyReplay

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyReplay.replay_honest
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyReplay.virtualHash_of
