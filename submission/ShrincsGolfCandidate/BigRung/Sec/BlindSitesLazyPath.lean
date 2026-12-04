/-
GAME stream (blind side), hop H6 of `big/HOPS.md` read path by path (the input of the terminal step
H8), abstract over the scheme: every unflagged outcome of the blind game in the fresh-sampling
semantics is an outcome of the real game under ONE hash function.

`BlindSitesLazy.run_coupled` compares laws. The terminal step needs a statement about single runs:
the classification of winning transcripts is a statement for one hash function, while the blind
game of `BlindFacts.charged` draws its residual answers fresh. This file reads the coupling at the
level of supports.

* `Coupled.exists_rel`: an unflagged outcome of the blind side of a coupling has a related outcome
  on the real side.
* `blind_unflagged_mem_lazy`: an unflagged outcome of the blind game ends in a state that satisfies
  `Valid`, and its result with the handler's final cache is an outcome of the real game against the
  lazy random oracle.
* `lazy_mem_fixed`: along the real game against the lazy oracle the cache only grows, and an outcome
  with final cache `C` is an outcome of the real game `BlindSitesSound.realImpl` under every hash
  function that extends `C` (the oracle is then `overlay S g base`: the planted table at the
  planted inputs, `base` elsewhere).
* `blind_unflagged_mem_fixed`: an unflagged outcome of the blind game (fresh-sampling semantics,
  from the empty state) ends in a state that satisfies `Valid`, and for every hash function `base`
  that extends the handler's final cache its result is an outcome of the real game under the hash
  function `overlay S g base`.

* `blind_unflagged_terminal`: the same together with `Terminal` of the final state
  (`BlindSitesLazy.run_terminal`), and its two readings for the one hash function
  `overlay S g base`: `Terminal.no_second_preimage` (no logged call addressed to a site, other than
  the honest input of the site, has an answer with the kept bits of the label of the site) and
  `Terminal.no_hidden_guess` (a logged call that is the honest input of a site was made while every
  parent of the site was readable, hence the slot parents are in the closure of the final disclosed
  set). These are the events (B1) and (B2) of `big/SECURITY.md` 4 on the hash calls of an unflagged
  run, for the site classes, with respect to the final history.

What this file does NOT contain: the link with the predicates `SecondPreimage` and `HiddenGuess` of
the extraction stream (they are stated for honest values from `(hash, sk)`; the bridge is
`CircuitScheme.honestTable` and the closed forms of `Sec/BlindDisclosure`); the layer-digest match
(B3) and the classes ODIG and MDIG.
-/
import ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy

namespace ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy

open ShrincsGolf OracleComp OracleSpec ENNReal OracleComp.EvalDist
open ShrincsGolfCandidate.BigRung.Sec.BlindRates ShrincsGolfCandidate.BigRung.Sec.BlindSystem
  ShrincsGolfCandidate.BigRung.Sec.BlindSites
open ShrincsGolfCandidate.BigRung.Sec.BlindSitesSound (AON overlay realImpl)

set_option backward.isDefEq.respectTransparency false

/-! ### A coupling, outcome by outcome -/

/-- An unflagged outcome of the blind side of a coupling has a related outcome on the real side. -/
theorem Coupled.exists_rel {X Y : Type} {flag : X → Prop} {rel : X → Y → Prop} {B : ProbComp X}
    {R : ProbComp Y} (h : Coupled flag rel B R) {x : X} (hx : x ∈ support B) (hf : ¬ flag x) :
    ∃ y ∈ support R, rel x y := by
  have hle := h.probEvent_le (fun x' => x' = x) (fun y => rel x y)
    (fun x' hx' he => hf (he ▸ hx')) (fun x' y hxy he => he ▸ hxy)
  have hpos : 0 < Pr[fun x' => x' = x | B] := probEvent_pos_iff.mpr ⟨x, hx, rfl⟩
  exact probEvent_pos_iff.mp (lt_of_lt_of_le hpos hle)

variable {S : SiteSystem} {Disc : Type} {slots : Disc → Finset S.Site} {g : Table S.Site}

/-- **An unflagged blind outcome is an outcome of the real game against the lazy oracle.** Under
the laws of the system and all-or-nothing, from a valid state: every outcome of the blind game
(fresh-sampling semantics) whose flag is not raised ends in a valid state, and its result together
with the handler's final cache is an outcome of the real game against the lazy random oracle started
on the handler's cache. -/
theorem blind_unflagged_mem_lazy (hS : S.Laws) (hA : AON S slots) (g : Table S.Site) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) (s : State S) (st : Record S.Site × Bool)
    (h : Valid S slots g s st) :
    ∀ z ∈ support ((simulateQ (monitor g) ((simulateQ (handler S slots) a).run s)).run st),
      z.2.2 = false →
        Valid S slots g z.1.2 z.2 ∧
          (z.1.1, z.1.2.cache) ∈ support ((simulateQ (realLazy S slots g) a).run s.cache) := by
  intro z hz hf
  obtain ⟨y, hy, hv, rfl⟩ := (run_coupled hS hA g a s st h).exists_rel hz
    (fun hfl : z.2.2 = true => by rw [hf] at hfl; cases hfl)
  exact ⟨hv, hy⟩

/-! ### The real game against the lazy oracle and under a fixed hash function -/

/-- One step of the real game against the lazy oracle: the cache only grows, and the answer is the
answer of the real game under every hash function that extends the new cache. -/
theorem realLazy_step_spec (S : SiteSystem) (slots : Disc → Finset S.Site) (g : Table S.Site)
    (t : (AdvSpec S Disc).Domain) (c : QueryCache HashSpec) :
    ∀ z ∈ support ((realLazy S slots g t).run c),
      (∀ q y, c q = some y → z.2 q = some y) ∧
        ∀ base : Hash, (∀ q y, z.2 q = some y → base q = y) →
          z.1 ∈ support (realImpl S slots g base t) := by
  intro z hz
  rcases t with (n | q) | (d | v)
  · rw [realLazy_coin, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun _ _ h => h, fun _ _ => hy⟩
  · cases hpl : planted S g q with
    | some y =>
      rw [realLazy_planted hpl] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨fun _ _ h => h, fun base _ => ?_⟩
      show y ∈ support (pure (overlay S g base q) : ProbComp _)
      rw [overlay_eq_planted, hpl]
      simp
    | none =>
      cases hc : c q with
      | some y =>
        rw [realLazy_hit hpl hc] at hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        refine ⟨fun _ _ h => h, fun base hbase => ?_⟩
        show y ∈ support (pure (overlay S g base q) : ProbComp _)
        rw [overlay_eq_planted, hpl, Option.getD_none, hbase q y hc]
        simp
      | none =>
        rw [realLazy_miss hpl hc, mem_support_bind_iff] at hz
        obtain ⟨y, _, hz⟩ := hz
        simp only [support_pure, Set.mem_singleton_iff] at hz
        subst hz
        refine ⟨fun q' y' h' => ?_, fun base hbase => ?_⟩
        · have hne : q' ≠ q := fun he => by rw [he, hc] at h'; cases h'
          simpa [QueryCache.cacheQuery_of_ne _ _ hne] using h'
        · show y ∈ support (pure (overlay S g base q) : ProbComp _)
          rw [overlay_eq_planted, hpl, Option.getD_none, hbase q y (by simp)]
          simp
  · rw [realLazy_disclose] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun _ _ h => h, fun _ _ => by
      show _ ∈ support (pure _ : ProbComp _)
      simp⟩
  · rw [realLazy_node] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun _ _ h => h, fun _ _ => by
      show _ ∈ support (pure _ : ProbComp _)
      simp⟩

/-- **A run against the lazy oracle is a run under every hash function that extends its final
cache.** Along the real game against the lazy random oracle the cache only grows, and the result of
an outcome with final cache `C` is a result of the real game `BlindSitesSound.realImpl S slots g
base` (hash calls answered by the one function `overlay S g base`) for every `base` that extends
`C`. -/
theorem lazy_mem_fixed (S : SiteSystem) (slots : Disc → Finset S.Site) (g : Table S.Site)
    {α : Type} (a : OracleComp (AdvSpec S Disc) α) (c : QueryCache HashSpec) :
    ∀ z ∈ support ((simulateQ (realLazy S slots g) a).run c),
      (∀ q y, c q = some y → z.2 q = some y) ∧
        ∀ base : Hash, (∀ q y, z.2 q = some y → base q = y) →
          z.1 ∈ support (simulateQ (realImpl S slots g base) a) := by
  induction a using OracleComp.inductionOn generalizing c with
  | pure x =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨fun _ _ h => h, fun _ _ => by simp⟩
  | query_bind t k ih =>
    intro z hz
    rw [real_query_bind, mem_support_bind_iff] at hz
    obtain ⟨v, hv, hz⟩ := hz
    obtain ⟨hmono1, hstep⟩ := realLazy_step_spec S slots g t c v hv
    obtain ⟨hmono2, hrest⟩ := ih v.1 v.2 z hz
    refine ⟨fun q y h => hmono2 q y (hmono1 q y h), fun base hbase => ?_⟩
    rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff]
    exact ⟨v.1, hstep base (fun q y h => hbase q y (hmono2 q y h)), hrest base hbase⟩

/-! ### An unflagged blind run is a real run under one hash function -/

/-- **Every unflagged outcome of the blind game is an outcome of the real game under one hash
function.** Under the laws of the system and all-or-nothing, for a planted table `g`: an outcome of
the blind game in the fresh-sampling semantics (from the empty state) whose flag is not raised ends
in a state that satisfies `Valid`, and for every hash function `base` that extends the handler's
final cache, the adversary's result is a result of the real game in which every hash call is
answered by the one function `overlay S g base` and disclosures and node-label reads by the table
(`BlindSitesSound.realImpl`). -/
theorem blind_unflagged_mem_fixed (hS : S.Laws) (hA : AON S slots) (g : Table S.Site) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) :
    ∀ z ∈ support ((simulateQ (monitor g) (run S slots a)).run (fun _ => none, false)),
      z.2.2 = false →
        Valid S slots g z.1.2 z.2 ∧
          ∀ base : Hash, (∀ q y, z.1.2.cache q = some y → base q = y) →
            z.1.1 ∈ support (simulateQ (realImpl S slots g base) a) := by
  intro z hz hf
  obtain ⟨hv, hmem⟩ := blind_unflagged_mem_lazy hS hA g a (State.init S) (fun _ => none, false)
    (valid_init S slots g) z hz hf
  exact ⟨hv, fun base hbase => (lazy_mem_fixed S slots g a _ _ hmem).2 base hbase⟩

/-! ### What the hash calls of an unflagged run are, for one hash function -/

/-- **No second preimage among the logged calls.** In a state that satisfies `Terminal`, for every
hash function `base` that extends the cache: a logged call addressed to a site `v` that is not the
honest input of `v` has an answer under `overlay S g base` whose kept bits are not those of the
label of `v`. -/
theorem Terminal.no_second_preimage {s : State S} (hT : Terminal S g s) {base : Hash}
    (hbase : ∀ q y, s.cache q = some y → base q = y) {q : Query} (hq : q ∈ s.probes)
    {v : S.Site} (ha : S.addr q = some v) (hne : q ≠ S.wire v g) :
    low (S.width v) (overlay S g base q) ≠ low (S.width v) (g v) := by
  rw [BlindSitesSound.overlay_miss ha hne]
  cases hc : s.cache q with
  | none => exact absurd hc (hT.logged q hq (planted_miss ha hne))
  | some y =>
    rw [hbase q y hc]
    exact hT.tested q y v hc ha

/-- **No guess of a hidden label among the logged calls.** In a state that satisfies `Terminal`, a
logged call that is the honest input of a site `v` was made while every parent of `v` was readable:
every slot parent of `v` is in the closure of the disclosed set. -/
theorem Terminal.no_hidden_guess {s : State S} (hT : Terminal S g s) {q : Query}
    (hq : q ∈ s.probes) {v : S.Site} (ha : S.addr q = some v) (hw : q = S.wire v g) :
    ∀ u ∈ S.parents v, S.width u = .w129 → Pub S s.base u :=
  fun u hu hwu => (hT.clean q hq v ha hw u hu).pub hwu

/-- **An unflagged blind run, read for one hash function.** Under the laws of the system and
all-or-nothing, for a planted table `g`: an outcome of the blind game in the fresh-sampling
semantics (from the empty state) whose flag is not raised ends in a state that satisfies `Valid` and
`Terminal`, and for every hash function `base` that extends the handler's final cache the
adversary's result is a result of the real game under the one hash function `overlay S g base`. -/
theorem blind_unflagged_terminal (hS : S.Laws) (hA : AON S slots) (g : Table S.Site) {α : Type}
    (a : OracleComp (AdvSpec S Disc) α) :
    ∀ z ∈ support ((simulateQ (monitor g) (run S slots a)).run (fun _ => none, false)),
      z.2.2 = false →
        Valid S slots g z.1.2 z.2 ∧ Terminal S g z.1.2 ∧
          ∀ base : Hash, (∀ q y, z.1.2.cache q = some y → base q = y) →
            z.1.1 ∈ support (simulateQ (realImpl S slots g base) a) := by
  intro z hz hf
  obtain ⟨y, hy, ⟨hv, rfl⟩, hT⟩ := (run_terminal hS hA g a (State.init S) (fun _ => none, false)
    (valid_init S slots g) (terminal_init S g)).exists_rel hz
    (fun hfl : z.2.2 = true => by rw [hf] at hfl; cases hfl)
  exact ⟨hv, hT, fun base hbase => (lazy_mem_fixed S slots g a _ _ hy).2 base hbase⟩

end ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy

#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.Terminal.no_second_preimage
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.Terminal.no_hidden_guess
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.blind_unflagged_terminal
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.Coupled.exists_rel
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.blind_unflagged_mem_lazy
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.lazy_mem_fixed
#print axioms ShrincsGolfCandidate.BigRung.Sec.BlindSitesLazy.blind_unflagged_mem_fixed
