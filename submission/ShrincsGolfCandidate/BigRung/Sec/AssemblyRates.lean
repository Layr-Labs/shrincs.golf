/-
GAME-F stream, relay 3: the blind experiment E7 of `Sec/AssemblyGame`, its rates and its reserved call.

* `lawK_inner`: the blind world with three components in product (`combinedK`) IS GAME-B's site game
  `BlindSites.law` of the site adversary `a3 p t` (both digest-side components inline, own log), reassociated.
* `site_charged`: the silent flag of the site handler at `siteCallRate` over the site adversary's own log
  (GAME-B's `scheme_charged_ledger` with `ledger_logged`);
  `layer_charged`: the flag of the layer-digest component at `odigRate` over its log (GAME-T's
  `layer_charged_odigRate`, the digest component inlined);
  **`ghost_law`**: their union at `Accounting.ghostRate`;
* **`digest_law`**: WIDE flag or a fresh MDIG answer covered by the tape, at `digestRate (tapePrice t)` over the
  digest log (GAME-T's `digest_charged`);
* **`key_law`**: the key hit at `keyRate` over the site adversary's own log (GAME-B's `key_law_same`: the key is
  drawn independently and enters only through the flag);
* **`reserved`**: fewer than `Q` probes (`AssemblyCut.cut_logged_length` through the simulation);
* `sum_le_of_logPerm`: under `AssemblyStatements.LogPerm`, the sum of any rate over a component log is at most
  its sum over the probes.
-/
import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyRates

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Spec
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.Sites
open ShrincsGolfCandidate.BigRung.Sec.BlindDisclosure (Disc slots)
open ShrincsGolfCandidate.BigRung.Sec.TapeDigest (DigestSpec DState digest Row)
open ShrincsGolfCandidate.BigRung.Sec.LayerDigest (LayerSpec LState LKey layer)
open ShrincsGolfCandidate.BigRung.Sec.AssemblyGame
open ShrincsGolfCandidate.BigRung.Sec.AssemblyCompose

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-! ### Coins through the handlers -/

/-- A handler that answers each lifted coin as a coin and leaves its state alone answers every lifted
`ProbComp` as itself. -/
theorem lift_of_coin {ι : Type} {A : OracleSpec ι} {σ : Type} (impl : QueryImpl A (StateT σ ProbComp))
    (lift : QueryImpl unifSpec (OracleComp A))
    (hcoin : ∀ (n : ℕ) (s : σ), (simulateQ impl (lift n)).run s =
      (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) >>= fun u => pure (u, s))
    {β : Type} (c : ProbComp β) (s : σ) :
    (simulateQ impl (simulateQ lift c)).run s = (fun y => (y, s)) <$> c := by
  induction c using OracleComp.inductionOn with
  | pure x => simp
  | query_bind n k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, StateT.run_bind, hcoin, bind_assoc, map_bind]
    refine bind_congr fun u => ?_
    rw [pure_bind]
    exact ih u

theorem hbK_coin (g : Table sites.Site) (n : ℕ) (s : KState) :
    (hbK g (.inl (.inl n))).run s =
      (liftM (unifSpec.query n) : ProbComp (unifSpec.Range n)) >>= fun u => pure (u, s) := by
  obtain ⟨l, s2⟩ := s
  change (fun z : (unifSpec.Range n × List Query) × FlatState => (z.1.1, (z.1.2, z.2))) <$>
      (simulateQ (AssemblySites.flat slots g)
        ((liftM ((BlindSites.AdvSpec sites Disc).query (.inl (.inl n))) :
            OracleComp (BlindSites.AdvSpec sites Disc) _) >>= fun y =>
          pure (y, BlindSites.newProbes (S := sites) (Disc := Disc) (.inl (.inl n)) ++ l))).run s2 = _
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, AssemblySites.flat_coin]
  simp [BlindSites.newProbes]

theorem hbK_lift (g : Table sites.Site) {β : Type} (c : ProbComp β) (s : KState) :
    (simulateQ (hbK g) (simulateQ (AssemblySites.coinLift (Disc := Disc)) c)).run s = (fun y => (y, s)) <$> c :=
  lift_of_coin (hbK g) AssemblySites.coinLift (fun n s => by
    rw [AssemblySites.coinLift, simulateQ_spec_query]
    exact hbK_coin g n s) c s

theorem hbKL_lift (g : Table sites.Site) {β : Type} (c : ProbComp β) (s : KState × LState) :
    (simulateQ ((hbK g).parallelStateT (layer nL)) (simulateQ coinLiftAL c)).run s = (fun y => (y, s)) <$> c :=
  lift_of_coin ((hbK g).parallelStateT (layer nL)) coinLiftAL (fun n s => by
    obtain ⟨s1, d⟩ := s
    rw [coinLiftAL, simulateQ_spec_query, LayerDigest.par_inl, hbK_coin]
    simp) c s

/-! ### The blind world is GAME-B's site game -/

/-- The digest component inlined: the blind world with the digest component in product is the world of the
site handler and the layer-digest component on the program with the digest component inline. -/
theorem run_digest_inline (g : Table sites.Site) {α : Type} (p : LProg3 α) (t : List Row) (s : KState × LState) :
    (simulateQ ((hbK g).parallelStateT (layer nL))
        ((simulateQ (inside coinLiftAL (digest nD)) p).run (TapeDigest.init t))).run s =
      (fun z : α × ((KState × LState) × DState) => ((z.1, z.2.2), z.2.1)) <$>
        (simulateQ (H7 g) p).run (s, TapeDigest.init t) :=
  run_parallel_lift ((hbK g).parallelStateT (layer nL)) coinLiftAL (fun c s => hbKL_lift g c s) (digest nD) p s
    (TapeDigest.init t)

/-- The reassociation from the blind world to the site game of the site adversary `a3`. -/
def toSiteK {α : Type} (z : α × St7) :
    ((((α × DState) × LState) × List Query) × BlindSites.State sites) × (Record sites.Site × Bool) :=
  (((((z.1, z.2.2), z.2.1.2), z.2.1.1.1), z.2.1.1.2.1), z.2.1.1.2.2)

/-- **The blind world with three components is GAME-B's site game of the site adversary `a3`.** -/
theorem lawK_inner {α : Type} (p : LProg3 α) (t : List Row) :
    BlindSites.law sites slots (a3 p t) = toSiteK <$> combinedK p t := by
  rw [AssemblySites.law_eq_flat, combinedK, map_bind]
  congr 1
  funext g
  unfold a3
  rw [run_stack (BlindSitesLazy.logImpl sites Disc) (AssemblySites.flat slots g)]
  change (fun z : _ × FlatState => ((z.1, z.2.1), z.2.2)) <$>
    ((fun z : _ × (List Query × FlatState) => ((z.1, z.2.1), z.2.2)) <$>
      (simulateQ (hbK g) ((simulateQ (inside AssemblySites.coinLift (layer nL))
        ((simulateQ (inside coinLiftAL (digest nD)) p).run (TapeDigest.init t))).run LState.init)).run
          ([], AssemblySites.init0)) = _
  rw [run_parallel_lift (hbK g) AssemblySites.coinLift (fun c s => hbK_lift g c s) (layer nL), run_digest_inline]
  simp only [Functor.map_map]
  rfl

/-! ### From the experiment to the blind world -/

variable (a : Adversary sizes) (Q : ℕ) (t : List Row)

/-- An event that does not read the key. -/
theorem law_probEvent (E : CutOut × St7 → Prop) :
    Pr[fun z : Out => E z.2 | law a Q t] = Pr[E | combinedK (MGL a Q) t] := by
  unfold law
  rw [probEvent_bind_eq_expectedValue]
  have h : ∀ sk : SecretKey, Pr[fun z : Out => E z.2 | (fun z => (sk, z)) <$> combinedK (MGL a Q) t] =
      Pr[E | combinedK (MGL a Q) t] := fun sk => by
    rw [probEvent_map]
    rfl
  simp only [h]
  exact expectedValue_const probFailure_eq_zero _

/-- A quantity that does not read the key. -/
theorem law_expectedValue (f : CutOut × St7 → ℝ≥0∞) :
    expectedValue (law a Q t) (fun z => f z.2) = expectedValue (combinedK (MGL a Q) t) f := by
  unfold law
  rw [expectedValue_bind]
  simp only [expectedValue_map]
  exact expectedValue_const probFailure_eq_zero _

/-! ### The rates -/

/-- **(B1), (B2)**: the silent flag of the site handler, at the site rates over the site adversary's own log. -/
theorem site_charged :
    Pr[siteFlag | law a Q t] ≤
      expectedValue (law a Q t) (fun z => ((klog z).map CircuitScheme.siteCallRate).sum) := by
  have hpay := BlindSitesLazy.ledger_logged (S := sites) (Disc := Disc) CircuitScheme.siteCallRate
    ((simulateQ (inside AssemblySites.coinLift (layer nL))
      ((simulateQ (inside coinLiftAL (digest nD)) (MGL a Q)).run (TapeDigest.init t))).run LState.init) []
  have h := CircuitScheme.scheme_charged_ledger (a3 (MGL a Q) t)
    (fun x => (x.2.map CircuitScheme.siteCallRate).sum) (by unfold a3; simpa using hpay)
  rw [lawK_inner, probEvent_map, expectedValue_map] at h
  have h1 := law_probEvent a Q t (fun z => z.2.1.1.2.2.2 = true)
  have h2 := law_expectedValue a Q t (fun z => ((z.2.1.1.1).map CircuitScheme.siteCallRate).sum)
  exact (h1.le.trans h).trans h2.ge

/-- **(B3)**: the flag of the layer-digest component, at `odigRate` over its log. -/
theorem layer_charged :
    Pr[fun z => (lstate z).hit = true | law a Q t] ≤
      expectedValue (law a Q t) (fun z => ((lstate z).probes.map Accounting.odigRate).sum) := by
  have h1 := law_probEvent a Q t (fun z => z.2.1.2.hit = true)
  have h2 := law_expectedValue a Q t (fun z => (z.2.1.2.probes.map Accounting.odigRate).sum)
  refine (h1.le.trans ?_).trans h2.ge
  unfold combinedK
  rw [probEvent_bind_eq_expectedValue, expectedValue_bind]
  refine expectedValue_mono _ fun g => ?_
  have h := LayerAccounting.layer_charged_odigRate nL (hbK g)
    ((simulateQ (inside coinLiftAL (digest nD)) (MGL a Q)).run (TapeDigest.init t)) ([], AssemblySites.init0)
  rw [run_digest_inline, probEvent_map, expectedValue_map] at h
  exact h

/-- The sum of `ghostRate` over the two logs covers the two fine sums. -/
theorem ghost_sum_le (l l' : List Query) :
    (l.map CircuitScheme.siteCallRate).sum + (l'.map Accounting.odigRate).sum ≤
      ((l ++ l').map Accounting.ghostRate).sum := by
  rw [List.map_append, List.sum_append]
  refine add_le_add (List.sum_le_sum fun q _ => ?_) (List.sum_le_sum fun q _ => ?_)
  · exact le_self_add
  · exact le_add_self

/-- **`ghost_law`**: the site flag or the layer-digest flag, at `ghostRate` over the plain hash calls and the
probes of the layer-digest component. -/
theorem ghost_law :
    Pr[ghost | law a Q t] ≤
      expectedValue (law a Q t) (fun z => ((klog z ++ (lstate z).probes).map Accounting.ghostRate).sum) := by
  calc Pr[ghost | law a Q t]
      ≤ Pr[siteFlag | law a Q t] + Pr[fun z => (lstate z).hit = true | law a Q t] :=
        probEvent_or_le _ _ _
    _ ≤ expectedValue (law a Q t) (fun z => ((klog z).map CircuitScheme.siteCallRate).sum) +
          expectedValue (law a Q t) (fun z => ((lstate z).probes.map Accounting.odigRate).sum) :=
        add_le_add (site_charged a Q t) (layer_charged a Q t)
    _ = expectedValue (law a Q t) (fun z => ((klog z).map CircuitScheme.siteCallRate).sum +
          ((lstate z).probes.map Accounting.odigRate).sum) := (expectedValue_add _ _ _).symm
    _ ≤ _ := expectedValue_mono _ fun z => ghost_sum_le _ _

/-- **`digest_law`**: the WIDE flag or a fresh MDIG answer covered by the tape, at `digestRate (tapePrice t)`
over the digest log. -/
theorem digest_law :
    Pr[fun z => advance z ∨ Assembly.FreshCovered fresh t z | law a Q t] ≤
      expectedValue (law a Q t)
        (fun z => ((dstate z).probes.map (DigestRates.digestRate (TapeMean.tapePrice t))).sum) := by
  have h1 := law_probEvent a Q t
    (fun z => z.2.2.advance = true ∨ DigestRates.FreshCovered (t.map Subtype.val) z.2.2)
  have h2 := law_expectedValue a Q t
    (fun z => (z.2.2.probes.map (DigestRates.digestRate (TapeMean.tapePrice t))).sum)
  refine (probEvent_mono'' fun z hz => ?_).trans ((h1.le.trans ?_).trans h2.ge)
  · rcases hz with hz | ⟨d, hd, hc⟩
    · exact Or.inl hz
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      exact Or.inr ⟨e, he, hc⟩
  · unfold combinedK
    rw [probEvent_bind_eq_expectedValue, expectedValue_bind]
    exact expectedValue_mono _ fun g =>
      DigestRates.digest_charged nD ((hbK g).parallelStateT (layer nL)) (MGL a Q)
        (([], AssemblySites.init0), LState.init) t (t.map Subtype.val)

/-- **`key_law`**: the key is drawn independently of the run and enters only through the flag; a hit on the site
adversary's own log is charged at `keyRate` over that log. -/
theorem key_law :
    Pr[keyHit | law a Q t] ≤
      expectedValue (law a Q t) (fun z => ((klog z).map PrivateEncoding.keyRate).sum) :=
  PrivateRate.key_law_same (combinedK (MGL a Q) t) (fun sk z => (sk, z)) klog keyHit
    (fun _ _ _ => rfl) (fun _ _ h => h)

/-! ### The reserved call -/

/-- A result of a simulated program is a result of the program (for some answers). -/
theorem support_simulateQ_subset {ι κ : Type} {spec : OracleSpec ι} {spec' : OracleSpec κ}
    (impl : QueryImpl spec (OracleComp spec')) {α : Type} (oa : OracleComp spec α) :
    support (simulateQ impl oa) ⊆ support oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind q k ih =>
    intro x hx
    simp only [simulateQ_bind, simulateQ_spec_query, support_bind, Set.mem_iUnion, exists_prop] at hx ⊢
    obtain ⟨u, -, hx⟩ := hx
    exact ⟨u, mem_support_query q u, ih u hx⟩

/-- **`reserved`**: a run of the experiment has fewer than `Q` probes. -/
theorem reserved (hQ : 1 ≤ Q) : ∀ z ∈ support (law a Q t), (probes z).length < Q := by
  intro z hz
  unfold law at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨sk, -, hz⟩ := hz
  rw [support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  unfold combinedK at hw
  rw [mem_support_bind_iff] at hw
  obtain ⟨g, -, hw⟩ := hw
  have h1 : w.1 ∈ support (MGL a Q) :=
    support_simulateQ_run'_subset (H7 g) (MGL a Q) (st0 t)
      (by rw [StateT.run'_eq, support_map]; exact Set.mem_image_of_mem _ hw)
  have h2 : ∀ x ∈ support (MGL a Q), x.2.length < Q := by
    intro x hx
    have hx' := support_simulateQ_subset labelImpl (cutG a Q) hx
    unfold cutG at hx'
    rw [mem_support_bind_iff] at hx'
    obtain ⟨pk, -, hx'⟩ := hx'
    exact AssemblyCut.cut_logged_length charge (mrest a pk) Q hQ x hx'
  exact lt_of_le_of_lt (List.length_filterMap_le _ _) (h2 w.1 h1)

/-! ### The component logs against the probes -/

/-- **Under `LogPerm`, each component log is charged at most what the probes are charged**, for every rate: the
plain hash calls, the plain hash calls with the probes of the layer-digest component, the probes of the digest
component. -/
theorem logs_le (hLP : AssemblyStatements.LogPerm) (f : Query → ℝ≥0∞) :
    ∀ z ∈ support (law a Q t),
      ((klog z).map f).sum ≤ ((probes z).map f).sum ∧
      ((klog z ++ (lstate z).probes).map f).sum ≤ ((probes z).map f).sum ∧
      ((dstate z).probes.map f).sum ≤ ((probes z).map f).sum := by
  intro z hz
  unfold law at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨sk, -, hz⟩ := hz
  rw [support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  unfold combinedK at hw
  rw [mem_support_bind_iff] at hw
  obtain ⟨g, -, hw⟩ := hw
  have hperm := hLP a Q t g w hw
  have hsum : ((w.1.2.filterMap probeOf).map f).sum =
      ((w.2.1.1.1).map f).sum + ((w.2.1.2.probes.map f).sum + (w.2.2.probes.map f).sum) := by
    rw [(hperm.map f).sum_eq, List.map_append, List.sum_append, List.map_append, List.sum_append]
  change ((w.2.1.1.1).map f).sum ≤ ((w.1.2.filterMap probeOf).map f).sum ∧
    ((w.2.1.1.1 ++ w.2.1.2.probes).map f).sum ≤ ((w.1.2.filterMap probeOf).map f).sum ∧
    (w.2.2.probes.map f).sum ≤ ((w.1.2.filterMap probeOf).map f).sum
  rw [hsum, List.map_append, List.sum_append]
  refine ⟨le_self_add, ?_, ?_⟩
  · rw [← add_assoc]
    exact le_self_add
  · exact le_add_self.trans le_add_self

end ShrincsGolfCandidate.BigRung.Sec.AssemblyRates

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyRates.lawK_inner
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyRates.ghost_law
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyRates.digest_law
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyRates.key_law
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyRates.reserved
#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyRates.logs_le
