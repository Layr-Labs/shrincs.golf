/-
GAME-T stream, the digest side of hop H8 of `big/HOPS.md` (conditions C3 and C9 of `notes/VERIFY-HOPS.md`):
what every reachable state of the programmed digest component looks like.

`Origin n t₀ s`: the state `s` is as a run from `init t₀` leaves it.

* `stored`: every stored outcome has the shape of a search of cutoff `n` (its rejected answers are not
  admissible, its accepted answer is) and the table holds it at the inputs tried: nothing overwrites a
  programmed transcript.
* `origin`: every table entry at an input of MDIG class is a fresh answer logged in `fresh`, or one of the
  programmed points of a stored outcome. `Origin.classify` reads this at an MDIG input `mdigQuery c R m`: the
  entry is (1) a logged fresh answer, (2) a rejected try of the stored outcome of `m` (NOT admissible), or
  (3) the accepted digest of the stored outcome of `m`, at its accepted counter. These are the kinds of digest
  point of hop H8; whether the request of kind (3) returned a signature or failed later (an orphan row) is not
  visible here: the terminal step separates them.
* `firsts`, `nodup`, `used`: the first requests, each message once; `used` lists, in order, the accepted
  digests of the first requests whose search succeeded (`Origin.accepted_mem_used`, `Origin.used_length_le`,
  `Origin.used_admissible`).
* `tape`: the used digests followed by the rows left are the initial tape followed by the digests that the
  component drew itself after the tape was exhausted, and none was drawn while a row was left. Hence
  `Origin.used_prefix`: as long as at most `t₀.length` searches succeeded, the used digests are a prefix of the
  tape, in order.
* `fresh`: every logged fresh answer answers a logged probe of MDIG class.

`origin_run`: every final state of the game on the tape `t₀` (any handler of the rest, any program) satisfies
`Origin n t₀`. `requestStep_out`, `digest_out_mono`, `out_mono_run`: a request returns the stored outcome of its
message and stored outcomes never change (replay).

`covered_mono`: coverage is monotone under inclusion of histories of admissible digests (the form of
`Sec.Cover.price_mono` for lists that need not be sublists: a history may repeat a digest).
**`freshCovered_tape`**: if a logged fresh answer is covered by a history made of used digests, and at most
`t₀.length` searches succeeded, it is covered by the whole tape `t₀`: the event that `Sec/DigestRates` charges.

What is NOT here: which requests returned a signature (the rest of the signer), the verifier's classification
(EXT), and the statement of hop H8 itself (final assembly).
-/
import ShrincsGolfCandidate.BigRung.Sec.DigestRates

namespace ShrincsGolfCandidate.BigRung.Sec.TapeOrigin

open ShrincsGolf OracleComp OracleSpec ENNReal
open ShrincsGolfCandidate.BigRung
open ShrincsGolfCandidate.BigRung.Sec.TapeSearch
open ShrincsGolfCandidate.BigRung.Sec.TapeFirst
open ShrincsGolfCandidate.BigRung.Sec.TapeDigest

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

/-! ### The invariant -/

/-- The state `s` of the programmed digest component is as a run from `init t₀` with cutoff `n` leaves it. -/
structure Origin (n : ℕ) (t₀ : List Row) (s : DState) : Prop where
  /-- A stored transcript has the shape of a search of cutoff `n`, and the table holds it at the inputs
  tried. -/
  stored : ∀ m R t, s.out m = some (R, t) → Shape Spec.Admissible n t ∧
    ∀ i (hi : i < (answers t).length), s.table (pts m R i) = some (answers t)[i]
  /-- A table entry at an input of MDIG class is a logged fresh answer or a programmed point of a stored
  outcome. -/
  origin : ∀ q y, s.table q = some y → Spec.classOf q = some .mdig →
    (q, y) ∈ s.fresh ∨ ∃ m R t, s.out m = some (R, t) ∧
      ∃ i, ∃ hi : i < (answers t).length, q = pts m R i ∧ y = (answers t)[i]
  /-- The messages requested are those with a stored outcome. -/
  firsts : ∀ m, m ∈ s.firsts ↔ s.out m ≠ none
  /-- Each message is first requested once. -/
  nodup : s.firsts.Nodup
  /-- `used` lists the accepted digests of the first requests whose search succeeded, in order. -/
  used : s.used = s.firsts.filterMap fun m => (s.out m).bind fun o => o.2.2
  /-- The used digests followed by the rows left are the initial tape followed by the digests drawn after
  the tape was exhausted; none was drawn while a row was left. -/
  tape : ∃ extra : List (BitVec 256),
    s.used.reverse ++ s.tape.map Subtype.val = t₀.map Subtype.val ++ extra ∧ (s.tape ≠ [] → extra = [])
  /-- A logged fresh answer answers a logged probe of MDIG class. -/
  fresh : ∀ e ∈ s.fresh, e.1 ∈ s.probes ∧ Spec.classOf e.1 = some .mdig

/-- The initial state. -/
theorem origin_init (n : ℕ) (t₀ : List Row) : Origin n t₀ (init t₀) where
  stored := fun _ _ _ h => by cases h
  origin := fun _ _ h => by cases h
  firsts := fun m => ⟨fun h => (by cases h), fun h => absurd rfl h⟩
  nodup := List.nodup_nil
  used := rfl
  tape := ⟨[], by simp [init], fun _ => rfl⟩
  fresh := fun _ h => by cases h

/-! ### A probe -/

/-- A probe keeps the invariant. -/
theorem origin_probe {n : ℕ} {t₀ : List Row} {q : Query} {s : DState} (h : Origin n t₀ s) :
    ∀ z ∈ support (probeStep q s), Origin n t₀ z.2 := by
  intro z hz
  rcases probeStep_support hz with ⟨-, hz2⟩ | ⟨hq, hz2⟩
  · rw [hz2]
    exact ⟨h.stored, h.origin, h.firsts, h.nodup, h.used, h.tape,
      fun e he => ⟨List.mem_cons_of_mem _ (h.fresh e he).1, (h.fresh e he).2⟩⟩
  · rw [hz2]
    refine ⟨fun m R t hm => ⟨(h.stored m R t hm).1, fun i hi => ?_⟩, fun q' y' hq' hc => ?_, h.firsts,
      h.nodup, h.used, h.tape, fun e he => ?_⟩
    · have hi' := (h.stored m R t hm).2 i hi
      change s.table.cacheQuery q z.1 (pts m R i) = _
      rw [QueryCache.cacheQuery_of_ne]
      · exact hi'
      · intro heq
        rw [heq, hq] at hi'
        cases hi'
    · change s.table.cacheQuery q z.1 q' = some y' at hq'
      change (q', y') ∈ (if Spec.classOf q = some .mdig then (q, z.1) :: s.fresh else s.fresh) ∨ _
      by_cases heq : q' = q
      · subst heq
        rw [QueryCache.cacheQuery_self, Option.some_inj] at hq'
        rw [if_pos hc, hq']
        exact Or.inl List.mem_cons_self
      · rw [QueryCache.cacheQuery_of_ne _ _ heq] at hq'
        rcases h.origin q' y' hq' hc with hf | hp
        · left
          split
          · exact List.mem_cons_of_mem _ hf
          · exact hf
        · exact Or.inr hp
    · change e ∈ (if Spec.classOf q = some .mdig then (q, z.1) :: s.fresh else s.fresh) at he
      change e.1 ∈ q :: s.probes ∧ _
      by_cases hc : Spec.classOf q = some .mdig
      · rw [if_pos hc] at he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨List.mem_cons_self, hc⟩
        · exact ⟨List.mem_cons_of_mem _ (h.fresh e he).1, (h.fresh e he).2⟩
      · rw [if_neg hc] at he
        exact ⟨List.mem_cons_of_mem _ (h.fresh e he).1, (h.fresh e he).2⟩

/-! ### A request -/

/-- The tape after `useRow`: the used digests followed by the rows left are still the initial tape followed by
the digests drawn after exhaustion. -/
theorem useRow_tape (t : Transcript) (tape : List Row) (used base extra : List (BitVec 256))
    (h : used.reverse ++ tape.map Subtype.val = base ++ extra) (hne : tape ≠ [] → extra = []) :
    ∃ extra' : List (BitVec 256),
      ((useRow t tape).1.2.toList ++ used).reverse ++ (useRow t tape).2.map Subtype.val = base ++ extra' ∧
        ((useRow t tape).2 ≠ [] → extra' = []) := by
  obtain ⟨ys, o⟩ := t
  cases o with
  | none =>
    rw [useRow_none]
    exact ⟨extra, by simpa using h, hne⟩
  | some a =>
    cases tape with
    | nil =>
      rw [useRow_nil]
      refine ⟨extra ++ [a], ?_, fun hc => absurd rfl hc⟩
      have h' : used.reverse = base ++ extra := by simpa using h
      simp [h']
    | cons row rest =>
      rw [useRow_some_cons]
      refine ⟨extra, ?_, fun _ => hne (List.cons_ne_nil _ _)⟩
      simpa using h

/-- A request keeps the invariant (`n ≤ 2^56`: the tries of one search are different inputs). -/
theorem origin_request {n : ℕ} (hn : n ≤ 2 ^ 56) {t₀ : List Row} {m : Message} {s : DState}
    (h : Origin n t₀ s) : ∀ z ∈ support (requestStep n m s), Origin n t₀ z.2 := by
  intro z hz
  rcases requestStep_support hz with ⟨-, hz2⟩ | ⟨hm, t', ht', -, hz2⟩
  · rw [hz2]
    exact h
  · have hshape : Shape Spec.Admissible n (useRow t' s.tape).1 :=
      useRow_shape (freshSearch_shape Spec.Admissible n t' ht') s.tape
    have hinj : Set.InjOn (pts m z.1.1) (Set.Iio (answers (useRow t' s.tape).1).length) :=
      pts_injOn m _ (hshape.answers_length_le.trans hn)
    have hmnot : m ∉ s.firsts := fun hmem => (h.firsts m).mp hmem hm
    rw [hz2]
    refine ⟨fun m' R' t hm' => ?_, fun q y hq hc => ?_, fun m' => ?_, List.nodup_cons.mpr ⟨hmnot, h.nodup⟩,
      ?_, ?_, h.fresh⟩
    · -- stored
      change Function.update s.out m (some (z.1.1, (useRow t' s.tape).1)) m' = some (R', t) at hm'
      change _ ∧ ∀ i (hi : i < (answers t).length),
        install (pts m z.1.1) (useRow t' s.tape).1 s.table (pts m' R' i) = some (answers t)[i]
      by_cases hmm : m' = m
      · subst hmm
        rw [Function.update_self, Option.some_inj] at hm'
        obtain ⟨hR, ht⟩ := Prod.mk.inj hm'
        subst hR
        subst ht
        exact ⟨hshape, fun i hi => writeAt_apply _ _ _ hinj i hi⟩
      · rw [Function.update_of_ne hmm] at hm'
        refine ⟨(h.stored m' R' t hm').1, fun i hi => ?_⟩
        rw [install_of_relevant_ne hmm (pts_relevant m' R' i)]
        exact (h.stored m' R' t hm').2 i hi
    · -- origin
      change install (pts m z.1.1) (useRow t' s.tape).1 s.table q = some y at hq
      change (q, y) ∈ s.fresh ∨ ∃ m' R' t, Function.update s.out m
        (some (z.1.1, (useRow t' s.tape).1)) m' = some (R', t) ∧ _
      by_cases hpt : ∃ i, i < (answers (useRow t' s.tape).1).length ∧ pts m z.1.1 i = q
      · obtain ⟨i, hi, rfl⟩ := hpt
        have hw : install (pts m z.1.1) (useRow t' s.tape).1 s.table (pts m z.1.1 i) =
            some (answers (useRow t' s.tape).1)[i] := writeAt_apply _ _ _ hinj i hi
        rw [hw, Option.some_inj] at hq
        exact Or.inr ⟨m, z.1.1, (useRow t' s.tape).1, Function.update_self .., i, hi, rfl, hq.symm⟩
      · rw [install_of_ne _ _ _ _ fun i hi heq => hpt ⟨i, hi, heq⟩] at hq
        rcases h.origin q y hq hc with hf | ⟨m', R', t, hm', hrest⟩
        · exact Or.inl hf
        · have hmm : m' ≠ m := by
            rintro rfl
            rw [hm] at hm'
            cases hm'
          exact Or.inr ⟨m', R', t, by rw [Function.update_of_ne hmm]; exact hm', hrest⟩
    · -- firsts
      change m' ∈ m :: s.firsts ↔ Function.update s.out m (some (z.1.1, (useRow t' s.tape).1)) m' ≠ none
      by_cases hmm : m' = m
      · subst hmm
        rw [Function.update_self]
        exact ⟨fun _ hc => (by cases hc), fun _ => List.mem_cons_self⟩
      · rw [Function.update_of_ne hmm, List.mem_cons]
        exact ⟨fun hc => (h.firsts m').mp (hc.resolve_left hmm), fun hc => Or.inr ((h.firsts m').mpr hc)⟩
    · -- used
      change (useRow t' s.tape).1.2.toList ++ s.used = (m :: s.firsts).filterMap fun m' =>
        (Function.update s.out m (some (z.1.1, (useRow t' s.tape).1)) m').bind fun o => o.2.2
      have hrest : (s.firsts.filterMap fun m' =>
          (Function.update s.out m (some (z.1.1, (useRow t' s.tape).1)) m').bind fun o => o.2.2) =
          s.firsts.filterMap fun m' => (s.out m').bind fun o => o.2.2 :=
        List.filterMap_congr fun m' hm' => by
          have hne : m' ≠ m := fun hc => hmnot (by rw [← hc]; exact hm')
          rw [Function.update_of_ne hne]
      have hhead : ((Function.update s.out m (some (z.1.1, (useRow t' s.tape).1)) m).bind
          fun o => o.2.2) = (useRow t' s.tape).1.2 := by
        rw [Function.update_self]
        rfl
      cases hcase : (useRow t' s.tape).1.2 with
      | none =>
        rw [List.filterMap_cons_none (by rw [hhead, hcase]), hrest, ← h.used]
        rfl
      | some a =>
        rw [List.filterMap_cons_some (by rw [hhead, hcase]), hrest, ← h.used]
        rfl
    · -- tape
      obtain ⟨extra, hex, hne⟩ := h.tape
      exact useRow_tape t' s.tape s.used _ extra hex hne

/-! ### Replay -/

/-- A request returns the outcome that is stored for its message afterwards. -/
theorem requestStep_out {n : ℕ} {m : Message} {s : DState} :
    ∀ z ∈ support (requestStep n m s), z.2.out m = some z.1 := by
  intro z hz
  rcases requestStep_support hz with ⟨hs, hz2⟩ | ⟨-, t', -, ht, hz2⟩
  · rw [hz2]
    exact hs
  · rw [hz2]
    change Function.update s.out m (some (z.1.1, (useRow t' s.tape).1)) m = some z.1
    rw [Function.update_self, ← ht]

/-- No operation changes a stored outcome. -/
theorem digest_out_mono (n : ℕ) (op : Op) (s : DState) :
    ∀ z ∈ support ((digest n op).run s), ∀ m o, s.out m = some o → z.2.out m = some o := by
  intro z hz m o hmo
  cases op with
  | probe q =>
    rcases probeStep_support hz with ⟨-, hz2⟩ | ⟨-, hz2⟩ <;>
    · rw [hz2]
      exact hmo
  | request m' =>
    rcases requestStep_support hz with ⟨-, hz2⟩ | ⟨hm', t', -, -, hz2⟩
    · rw [hz2]
      exact hmo
    · rw [hz2]
      change Function.update s.out m' _ m = some o
      have hne : m ≠ m' := by
        rintro rfl
        rw [hm'] at hmo
        cases hmo
      rw [Function.update_of_ne hne]
      exact hmo

/-! ### Reading the invariant -/

/-- The accepted digest of a stored outcome is a used digest. -/
theorem Origin.accepted_mem_used {n : ℕ} {t₀ : List Row} {s : DState} (h : Origin n t₀ s) {m : Message}
    {R : BitVec 128} {t : Transcript} {d : BitVec 256} (hm : s.out m = some (R, t)) (hd : t.2 = some d) :
    d ∈ s.used := by
  rw [h.used, List.mem_filterMap]
  refine ⟨m, (h.firsts m).mpr (by rw [hm]; exact Option.some_ne_none _), ?_⟩
  rw [hm]
  exact hd

/-- A used digest is the accepted digest of a stored outcome. -/
theorem Origin.used_stored {n : ℕ} {t₀ : List Row} {s : DState} (h : Origin n t₀ s) {d : BitVec 256}
    (hd : d ∈ s.used) : ∃ m R t, s.out m = some (R, t) ∧ t.2 = some d := by
  rw [h.used, List.mem_filterMap] at hd
  obtain ⟨m, -, hmd⟩ := hd
  cases hm : s.out m with
  | none =>
    rw [hm] at hmd
    cases hmd
  | some o =>
    rw [hm] at hmd
    exact ⟨m, o.1, o.2, hm, hmd⟩

/-- Every used digest is admissible. -/
theorem Origin.used_admissible {n : ℕ} {t₀ : List Row} {s : DState} (h : Origin n t₀ s) :
    ∀ d ∈ s.used, Spec.Admissible d := by
  intro d hd
  obtain ⟨m, R, t, hm, ht⟩ := h.used_stored hd
  exact (h.stored m R t hm).1.accepted d ht

/-- At most one digest is used per first request. -/
theorem Origin.used_length_le {n : ℕ} {t₀ : List Row} {s : DState} (h : Origin n t₀ s) :
    s.used.length ≤ s.firsts.length := by
  rw [h.used]
  exact List.length_filterMap_le _ _

/-- **The used digests are a prefix of the tape**, as long as at most `t₀.length` searches succeeded. -/
theorem Origin.used_prefix {n : ℕ} {t₀ : List Row} {s : DState} (h : Origin n t₀ s)
    (hlen : s.used.length ≤ t₀.length) : s.used.reverse <+: t₀.map Subtype.val := by
  obtain ⟨extra, hex, hne⟩ := h.tape
  have hextra : extra = [] := by
    by_cases ht : s.tape = []
    · have hl := congrArg List.length hex
      simp only [List.length_append, List.length_reverse, List.length_map, ht, List.length_nil,
        Nat.add_zero] at hl
      exact List.length_eq_zero_iff.mp (by omega)
    · exact hne ht
  rw [hextra, List.append_nil] at hex
  exact ⟨_, hex⟩

/-- A used digest is a row of the tape, as long as at most `t₀.length` searches succeeded. -/
theorem Origin.used_mem_tape {n : ℕ} {t₀ : List Row} {s : DState} (h : Origin n t₀ s)
    (hlen : s.used.length ≤ t₀.length) : ∀ d ∈ s.used, d ∈ t₀.map Subtype.val := fun _ hd =>
  (h.used_prefix hlen).subset (List.mem_reverse.mpr hd)

/-- **The kinds of digest point.** A table entry `y` at the MDIG input `mdigQuery c R m` is a logged fresh
answer; or `m` has a stored outcome with the randomizer `R` and `y` is one of its rejected answers, which is
not admissible; or `y` is its accepted digest and `c` its accepted counter. -/
theorem Origin.classify {n : ℕ} (hn : n ≤ 2 ^ 56) {t₀ : List Row} {s : DState} (h : Origin n t₀ s)
    {c : BitVec 56} {R : BitVec 128} {m : Message} {y : BitVec 256}
    (hy : s.table (Spec.mdigQuery c R m) = some y) :
    (Spec.mdigQuery c R m, y) ∈ s.fresh ∨
      ∃ t, s.out m = some (R, t) ∧
        ((c.toNat < t.1.length ∧ ¬ Spec.Admissible y) ∨ (c.toNat = t.1.length ∧ t.2 = some y)) := by
  rcases h.origin _ y hy (Spec.classOf_mdig c R m) with hf | ⟨m', R', t, hm', i, hi, hq, hyi⟩
  · exact Or.inl hf
  · obtain ⟨hc, hR, hmm⟩ := Spec.mdigQuery_injective hq
    subst hR
    subst hmm
    obtain ⟨hshape, -⟩ := h.stored m R t hm'
    have hi56 : i < 2 ^ 56 := lt_of_lt_of_le hi (hshape.answers_length_le.trans hn)
    have hci : c.toNat = i := by rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi56]
    refine Or.inr ⟨t, hm', ?_⟩
    obtain ⟨ys, o⟩ := t
    by_cases hlt : i < ys.length
    · refine Or.inl ⟨hci ▸ hlt, ?_⟩
      have hyv : y = ys[i] := by
        rw [hyi]
        exact List.getElem_append_left hlt
      rw [hyv]
      exact hshape.rejected _ (List.getElem_mem hlt)
    · cases o with
      | none =>
        simp [answers] at hi
        omega
      | some a =>
        have hieq : i = ys.length := by
          simp [answers] at hi
          omega
        subst hieq
        refine Or.inr ⟨hci, ?_⟩
        have hyv : y = a := by
          rw [hyi]
          simp [answers]
        rw [hyv]

/-! ### Coverage against the whole tape -/

/-- **Coverage is monotone under inclusion of histories of admissible digests** (lists that need not be
sublists of each other: a history may repeat a digest or list them in another order). -/
theorem covered_mono {hist hist' : List (BitVec 256)} {d : BitVec 256} (hsub : ∀ e ∈ hist, e ∈ hist')
    (hadm : ∀ e ∈ hist', Spec.Admissible e) (h : Cover.Covered hist d) : Cover.Covered hist' d := by
  have hadm0 : ∀ e ∈ hist, Spec.Admissible e := fun e he => hadm e (hsub e he)
  obtain ⟨hd, hD⟩ := (Cover.covered_iff hadm0).mp h
  refine (Cover.covered_iff hadm).mpr ⟨hd, fun t => (hD t).mono fun w hw => ?_⟩
  obtain ⟨e, he, hew⟩ := List.mem_map.mp hw
  exact List.mem_map.mpr
    ⟨e, List.mem_filter.mpr ⟨hsub e (List.mem_filter.mp he).1, (List.mem_filter.mp he).2⟩, hew⟩

/-- **From the returned history to the whole tape.** In a state as a run on the tape `t₀` leaves it, with at
most `t₀.length` succeeded searches: if some logged fresh answer is covered by a history made of used digests
(the accepted digests of returned signatures are such), it is covered by the whole tape. -/
theorem freshCovered_tape {n : ℕ} {t₀ : List Row} {s : DState} (h : Origin n t₀ s)
    (hlen : s.used.length ≤ t₀.length) {hist : List (BitVec 256)} (hhist : ∀ e ∈ hist, e ∈ s.used)
    (hf : DigestRates.FreshCovered hist s) : DigestRates.FreshCovered (t₀.map Subtype.val) s := by
  obtain ⟨e, he, hcov⟩ := hf
  refine ⟨e, he, covered_mono (fun x hx => h.used_mem_tape hlen x (hhist x hx)) (fun x hx => ?_) hcov⟩
  obtain ⟨row, -, rfl⟩ := List.mem_map.mp hx
  exact row.2

/-! ### The whole run -/

section Run

variable {ι : Type} {Base : OracleSpec ι} {S : Type}

/-- A property of the state that every step keeps holds at the end of every run. -/
theorem run_invariant {κ : Type} {spec : OracleSpec κ} {σ : Type}
    (impl : QueryImpl spec (StateT σ ProbComp)) (I : σ → Prop)
    (step : ∀ q st, I st → ∀ x ∈ support ((impl q).run st), I x.2) {α : Type} (p : OracleComp spec α)
    (st : σ) (h : I st) : ∀ z ∈ support ((simulateQ impl p).run st), I z.2 := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure a =>
    intro z hz
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact h
  | query_bind q k ih =>
    intro z hz
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at hz
    obtain ⟨x, hx, hz⟩ := hz
    exact ih x.1 x.2 (step q st h x hx) z hz

/-- A property of the digest state that every digest operation keeps is kept by every step of the game. -/
theorem digest_step (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) (I : DState → Prop)
    (hI : ∀ op d, I d → ∀ z ∈ support ((digest n op).run d), I z.2) (q : ι ⊕ Op) (st : S × DState)
    (h : I st.2) : ∀ x ∈ support (((hb.parallelStateT (digest n)) q).run st), I x.2.2 := by
  obtain ⟨s, d⟩ := st
  intro x hx
  rcases q with b | op
  · rw [parallel_inl, support_map] at hx
    obtain ⟨w, -, rfl⟩ := hx
    exact h
  · rw [parallel_inr, support_map] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    exact hI op d h w hw

/-- Every digest operation keeps the invariant. -/
theorem origin_op {n : ℕ} (hn : n ≤ 2 ^ 56) {t₀ : List Row} (op : Op) (d : DState) (h : Origin n t₀ d) :
    ∀ z ∈ support ((digest n op).run d), Origin n t₀ z.2 := by
  cases op with
  | probe q => exact origin_probe h
  | request m => exact origin_request hn h

/-- **Every final state of the game on the tape `t₀` satisfies the invariant**, for every handler `hb` of the
rest of the game and every program. -/
theorem origin_run {n : ℕ} (hn : n ≤ 2 ^ 56) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + DigestSpec) α) (s : S) (t₀ : List Row) :
    ∀ z ∈ support ((simulateQ (hb.parallelStateT (digest n)) p).run (s, init t₀)), Origin n t₀ z.2.2 :=
  run_invariant (hb.parallelStateT (digest n)) (fun st : S × DState => Origin n t₀ st.2)
    (digest_step n hb (Origin n t₀) (origin_op hn)) p (s, init t₀) (origin_init n t₀)

/-- The same from any state that satisfies the invariant. -/
theorem origin_run_of {n : ℕ} (hn : n ≤ 2 ^ 56) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + DigestSpec) α) (s : S) {t₀ : List Row} {d : DState} (h : Origin n t₀ d) :
    ∀ z ∈ support ((simulateQ (hb.parallelStateT (digest n)) p).run (s, d)), Origin n t₀ z.2.2 :=
  run_invariant (hb.parallelStateT (digest n)) (fun st : S × DState => Origin n t₀ st.2)
    (digest_step n hb (Origin n t₀) (origin_op hn)) p (s, d) h

/-- **Stored outcomes never change during a run**: what a request returned is what every later request of the
same message returns, and what the final state stores. -/
theorem out_mono_run (n : ℕ) (hb : QueryImpl Base (StateT S ProbComp)) {α : Type}
    (p : OracleComp (Base + DigestSpec) α) (s : S) (d : DState) (m : Message) (o : Outcome)
    (hmo : d.out m = some o) :
    ∀ z ∈ support ((simulateQ (hb.parallelStateT (digest n)) p).run (s, d)), z.2.2.out m = some o :=
  run_invariant (hb.parallelStateT (digest n)) (fun st : S × DState => st.2.out m = some o)
    (digest_step n hb (fun d' => d'.out m = some o)
      (fun op d' hd' z hz => digest_out_mono n op d' z hz m o hd')) p (s, d) hmo

end Run

end ShrincsGolfCandidate.BigRung.Sec.TapeOrigin

#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeOrigin.origin_init
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeOrigin.origin_probe
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeOrigin.origin_request
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeOrigin.requestStep_out
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeOrigin.digest_out_mono
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeOrigin.Origin.accepted_mem_used
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeOrigin.Origin.used_admissible
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeOrigin.Origin.used_prefix
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeOrigin.Origin.classify
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeOrigin.covered_mono
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeOrigin.freshCovered_tape
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeOrigin.origin_run
#print axioms ShrincsGolfCandidate.BigRung.Sec.TapeOrigin.out_mono_run
