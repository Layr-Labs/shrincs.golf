import ShrincsGolf
import ShrincsGolfCandidate.V1.Security

namespace ShrincsGolfCandidate.V1.SecFinish

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Security Requests
open SecBlindGame (Address)
open SecPlantedTransfer (FrameReads GrindReads RecordExtends)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 110000
set_option linter.constructorNameAsVariable false

abbrev MonitorState := BlindCore.Record Address × Bool

noncomputable def monitoredRun {α : Type} (low : BlindCore.Table Address)
    (residual : Hash) (p : BlindProgram α) (seen : BlindCore.Record Address) (bad : Bool) :
    ProbComp (α × MonitorState) :=
  (simulateQ (BlindCore.fixedMonitor low residual) p).run (seen, bad)

private theorem monitored_coins {α : Type} (low : BlindCore.Table Address) (residual : Hash)
    (p : ProbComp α) (seen : BlindCore.Record Address) (bad : Bool) :
    monitoredRun low residual (coins p) seen bad = (fun x => (x, seen, bad)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    simp only [monitoredRun, coins, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    change ((fun x => (x, seen, bad)) <$> query (spec := unifSpec) q) >>= _ = _
    rw [bind_map_left, map_bind]
    exact bind_congr fun x => ih x

/-- The fixed residual monitor leaves the tag-3 lookup's private randomness intact. -/
theorem digest_step (low : BlindCore.Table Address) (residual : Hash) (params : BlindParameters)
    (s : BlindState) (q : Query) (bad : Bool) (remaining : s.remaining ≠ 0) (tag : tagOf q = 3) :
    monitoredRun low residual (blindHash params q s) s.circuit.seen bad =
      (fun z : BitVec 256 × SecAdvance.State =>
        let next := {s with
          remaining := s.remaining - 1
          trace := q :: s.trace
          digests := z.2
          covered := by
            classical
            exact s.covered || decide (s.digests.cache q = none ∧
              SecCoverage.Covered params.history (SecCoverage.fields z.1))}
        ((some z.1, next), s.circuit.seen, bad)) <$>
        SecAdvance.raw q s.digests := by
  simp only [monitoredRun, blindHash, remaining, tag, if_false, if_true, simulateQ_bind,
    StateT.run_bind]
  change monitoredRun low residual (coins (SecAdvance.raw q s.digests)) s.circuit.seen bad >>= _ = _
  rw [monitored_coins, bind_map_left, map_eq_pure_bind]
  simp only [simulateQ_pure, StateT.run_pure]

private theorem replicate_tape_support (n : Nat) (r : SecAdvance.Row) :
    List.replicate n r ∈ support (SecAdvance.sample n) := by
  induction n with
  | zero => simp [SecAdvance.sample]
  | succ n ih =>
    simp only [SecAdvance.sample, List.replicate_succ, mem_support_bind_iff, mem_support_pure_iff]
    exact ⟨r, by cases r; simp [SecAdvance.draw], _, ih, rfl⟩

/-- Even on a tape in the lifetime sampler's support, a fresh digest lookup
    can disagree with any proposed fixed answer while every bad flag is clear. -/
theorem fixed_digest_disagreement (low : BlindCore.Table Address) (residual h : Hash)
    (high : BlindCore.Table Address) (grinds : Address → BlindCore.GrindPrefix)
    (sk : SecretKey) (m : Message) :
    let q := reqHMsg (0, 0) m
    let tape := List.replicate LIFETIME ((0, 2) : SecAdvance.Row)
    let s := initialBlind tape 374784
    let params : BlindParameters := ⟨high, grinds, SecCoverage.history tape⟩
    tape ∈ support (SecAdvance.sample LIFETIME) ∧
    ∃ z ∈ support (monitoredRun low residual (blindHash params q s) s.circuit.seen false),
      z.1.1 ≠ some (h q) ∧ ¬ blindBad (tape, ((false, z.1.2), z.2), sk) := by
  classical
  dsimp only
  let q := reqHMsg (0, 0) m
  let tape := List.replicate LIFETIME ((0, 2) : SecAdvance.Row)
  let s := initialBlind tape 374784
  let params : BlindParameters := ⟨high, grinds, SecCoverage.history tape⟩
  let y : BitVec 256 := h q
  let x : BitVec 256 := if y = 0 then 1 else 0
  have different : x ≠ y := by
    by_cases zero : y = 0
    · simp [x, zero]
    · simpa only [x, if_neg zero, ne_comm] using zero
  have fresh : s.digests.cache q = none := rfl
  have hx : (x, {s.digests with cache := s.digests.cache.cacheQuery q x}) ∈
      support (SecAdvance.raw q s.digests) := by
    rw [SecAdvance.raw, support_map, randomOracle.run_eq, fresh]
    exact ⟨(x, s.digests.cache.cacheQuery q x), by simp, rfl⟩
  have digest := digest_step low residual params s q false (by decide) (tagOf_reqHMsg _ _)
  refine ⟨replicate_tape_support LIFETIME _, ?_⟩
  change ∃ z ∈ support (monitoredRun low residual (blindHash params q s) s.circuit.seen false),
    z.1.1 ≠ some (h q) ∧ ¬ blindBad (tape, ((false, z.1.2), z.2), sk)
  rw [digest, support_map]
  refine ⟨_, ⟨_, hx, rfl⟩, ?_, ?_⟩
  · exact fun eq => different (Option.some.inj eq)
  · have noSecret : ¬ SecretRequest sk q := by
      rintro (⟨k, l, p, t, req⟩ | ⟨msg, req⟩) <;>
        have tags := congrArg tagOf req
      · rw [tagOf_reqPrfSecret, show tagOf q = 3 from tagOf_reqHMsg _ _] at tags
        exact (by decide : (1 : Nat) ≠ 3) tags
      · rw [tagOf_reqPrfMsg, show tagOf q = 3 from tagOf_reqHMsg _ _] at tags
        exact (by decide : (2 : Nat) ≠ 3) tags
    have uncovered : ¬ SecCoverage.Covered params.history (SecCoverage.fields x) := by
      intro c
      obtain ⟨d, mem, same, _⟩ := c 0
      change d ∈ List.map (SecCoverage.fields ∘ Prod.snd) tape at mem
      rw [show tape = List.replicate LIFETIME ((0, 2) : SecAdvance.Row) from rfl, List.map_replicate] at mem
      have hd : d = SecCoverage.fields 2 := (List.mem_replicate.mp mem).2
      rw [hd] at same
      by_cases zero : y = 0
      · exact (by decide : (SecCoverage.fields 2).1 ≠ (SecCoverage.fields 1).1)
          (by simpa only [x, if_pos zero] using same)
      · exact (by decide : (SecCoverage.fields 2).1 ≠ (SecCoverage.fields 0).1)
          (by simpa only [x, if_neg zero] using same)
    have clear : (s.covered || (by
        classical
        exact decide (s.digests.cache q = none ∧ SecCoverage.Covered params.history (SecCoverage.fields x)))) = false := by
      exact Bool.or_eq_false_iff.mpr ⟨rfl, decide_eq_false (fun h => uncovered h.2)⟩
    rintro (((⟨r, mr, hr⟩ | advanced) | covered) | bind)
    · exact noSecret (List.mem_singleton.mp mr ▸ hr)
    · cases advanced
    · exact Bool.noConfusion (clear.symm.trans covered)
    · cases bind

structure Tables where
  queries : Finset Query
  structured : SecPlanting.structuredQueries ⊆ queries
  sk : SecretKey
  seeds : SecPlanting.Words SecPlanting.SeedSite
  labels : SecPlanting.Words Address
  grinds : Address → BitVec 16 → BitVec 256
  ordinary : SecPlanting.Words queries

namespace Tables

attribute [local irreducible] SecFinalTransfer.plantedReference SecFinalTransfer.signedHash
  SecFinalTransfer.selectPrefix SecTransfer.extend Extraction.childAt

abbrev low (t : Tables) : BlindCore.Table Address :=
  SecFinalTransfer.lowLabels (SecFinalTransfer.seedOverride t.seeds) t.labels

abbrev high (t : Tables) : BlindCore.Table Address := SecFinalTransfer.highLabels t.labels

abbrev prefixes (t : Tables) : Address → BlindCore.GrindPrefix := fun d =>
  SecFinalTransfer.selectPrefix (t.grinds d)

abbrev params (t : Tables) (history : List SecCoverage.Fields) : BlindParameters :=
  ⟨t.high, t.prefixes, history⟩

noncomputable abbrev residual (t : Tables) : Hash := SecTransfer.extend t.queries ∅ t.ordinary

noncomputable abbrev base (t : Tables) : Hash :=
  SecFinalTransfer.plantedReference t.queries t.structured t.sk t.seeds t.labels
    (SecFinalTransfer.restrictGrinds t.grinds) t.ordinary

noncomputable abbrev hash (t : Tables) (s : SecAdvance.State) : Hash :=
  SecFinalTransfer.signedHash t.base t.sk s

theorem installed (t : Tables) (s : SecAdvance.State) :
    SecFinalTransfer.InstalledCircuit (t.hash s) t.sk t.low t.high :=
  SecFinalTransfer.signedHash_installed (SecFinalTransfer.plantedReference_installed ..)

theorem installedPrefix (t : Tables) (s : SecAdvance.State) (tree : BitVec 64) (l : Fin 5) :
    SecFinalTransfer.InstalledPrefix (t.hash s) l.val (Extraction.leafAt tree l.val)
      (Extraction.treeAt tree (l.val + 1)) (Extraction.childAt (t.hash s) t.sk tree l.val)
      (signingGrind (t.params []) tree l) := by
  have hc : SecFinalTransfer.InstalledCircuit t.base t.sk t.low t.high :=
    SecFinalTransfer.plantedReference_installed t.queries t.structured t.sk t.seeds t.labels
      (SecFinalTransfer.restrictGrinds t.grinds) t.ordinary
  have p := SecFinalTransfer.plantedReference_prefix t.queries t.structured t.sk t.seeds t.labels
    (SecFinalTransfer.restrictGrinds t.grinds) t.ordinary tree l
  exact SecPlantedTransfer.signedHash_prefix hc s tree l (signingGrind (t.params []) tree l) p

theorem hash_of_public (t : Tables) (s : SecAdvance.State) {q : Query}
    (tag : tagOf q ≠ 3) (secret : ¬ SecretRequest t.sk q) : t.hash s q = t.base q :=
  SecFinalTransfer.signedHash_other _ _ _ _ tag (fun m eq => secret (.inr ⟨m, eq⟩))

end Tables

structure PublicReads (t : Tables) (s : BlindState) : Prop where
  coherent : SecBlindGame.Coherent SecBlindGame.decodeFrame t.low t.residual s.circuit
  frames : FrameReads t.base t.low s.trace s.circuit.seen
  grinds : GrindReads t.base t.low t.prefixes s.trace
  grindCache : ∀ q input, SecBlindGame.decodeGrind q = some input →
    ∀ x, s.circuit.cache q = some x →
      x = t.residual q ∧ x.extractLsb' 0 128 ≠ (t.prefixes input.position).target ∧ x = t.base q

private theorem noGrind_frame {q : Query} {input : SecBlindGame.GrindInput}
    (grind : SecBlindGame.decodeGrind q = some input) : SecBlindGame.decodeFrame q = none := by
  cases hg : SecBlindGame.decodeGrindSite q with
  | none => rw [(SecBlindGame.decodeGrindSite_none q).mp hg] at grind; cases grind
  | some site =>
    cases hf : SecBlindGame.decodeFrame q with
    | none => rfl
    | some frame =>
      have kind := (SecBlindGame.decodeFrame_domain hf).2.1
      rw [SecBlindGame.decodeGrindSite_sound hg, kindOf_reqWotsGrind] at kind
      exact (kind rfl).elim

private theorem frame_step (t : Tables) (history : List SecCoverage.Fields) (s : BlindState)
    (inv : PublicReads t s) (q : Query) (remaining : s.remaining ≠ 0) (tag : tagOf q ≠ 3)
    (secret : ¬ SecretRequest t.sk q) (noGrind : SecBlindGame.decodeGrind q = none)
    (out : (Option (BitVec 256) × BlindState) × MonitorState)
    (run : out ∈ support (monitoredRun t.low t.residual (blindHash (t.params history) q s)
      s.circuit.seen false)) (clear : out.2.2 = false) :
    out.1.1 = some (t.hash s.digests q) ∧ out.2.1 = out.1.2.circuit.seen ∧
      PublicReads t out.1.2 ∧ out.1.2.trace = q :: s.trace ∧
      out.1.2.remaining = s.remaining - 1 ∧ out.1.2.log = s.log ∧
      out.1.2.digests = s.digests ∧ out.1.2.tape = s.tape := by
  simp only [monitoredRun, blindHash, remaining, tag, noGrind, if_false, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run
  obtain ⟨⟨⟨x, circuit⟩, seen, bad⟩, request, rfl⟩ := run
  have agree := SecPlantedTransfer.request_clear t.low t.high t.residual q s.circuit inv.coherent
    ((x, circuit), seen, bad) request clear
  have gs := (SecBlindGame.decodeGrindSite_none q).mpr noGrind
  have sameAnswer : t.base q = SecBlindGame.reference SecBlindGame.decodeFrame t.low t.high t.residual q :=
    SecFinalTransfer.plantedReference_public t.queries t.structured t.sk t.seeds t.labels
    (SecFinalTransfer.restrictGrinds t.grinds) t.ordinary q gs (fun a l p tree eq =>
      secret (.inl ⟨a, l, p, tree, eq⟩))
  have answer : x = t.base q := agree.1.trans sameAnswer.symm
  refine ⟨congrArg some (answer.trans (t.hash_of_public _ tag secret).symm), agree.2.1,
    ⟨agree.2.2.1, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  · intro r hr f decoded hit
    rcases List.mem_cons.mp hr with rfl | old
    · rw [sameAnswer] at hit
      exact agree.2.2.2.2 _ (List.mem_singleton_self _) f decoded hit
    · exact (inv.frames.extend agree.2.2.2.1) r old f decoded hit
  · intro r hr input decoded
    rcases List.mem_cons.mp hr with rfl | old
    · rw [noGrind] at decoded
      cases decoded
    · exact inv.grinds r old input decoded
  · intro r input decoded y cached
    apply inv.grindCache r input decoded y
    by_cases same : r = q
    · subst r
      rw [noGrind] at decoded
      cases decoded
    · cases hc : s.circuit.cache q with
      | some v =>
        simp only [SecBlindGame.request, hc, simulateQ_pure, StateT.run_pure,
          mem_support_pure_iff] at request
        cases request
        exact cached
      | none =>
        cases hf : SecBlindGame.decodeFrame q with
        | none =>
          simp only [SecBlindGame.request, hc, hf, SecBlindGame.readResidual, SecBlindGame.raw,
            simulateQ_bind, simulateQ_spec_query, simulateQ_pure, BlindCore.fixedMonitor,
            StateT.run] at request
          cases request
          simpa only [QueryCache.cacheQuery_of_ne _ _ same] using cached
        | some f =>
          cases hs : SecBlindGame.inspect s.circuit.seen f.inputs with
          | known =>
            simp only [SecBlindGame.request, hc, hf, hs, SecBlindGame.disclose, simulateQ_bind,
              simulateQ_spec_query, simulateQ_pure, BlindCore.fixedMonitor, BlindCore.records,
              StateT.run] at request
            cases request
            exact cached
          | different =>
            simp only [SecBlindGame.request, hc, hf, hs, SecBlindGame.readResidual, BlindCore.test,
              simulateQ_bind, simulateQ_spec_query, simulateQ_pure, BlindCore.fixedMonitor,
              StateT.run] at request
            cases request
            simpa only [QueryCache.cacheQuery_of_ne _ _ same] using cached
          | guess d y =>
            simp only [SecBlindGame.request, hc, hf, hs, SecBlindGame.readResidual, BlindCore.test,
              BlindCore.guess, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
              BlindCore.fixedMonitor, BlindCore.records, StateT.run] at request
            cases request
            simpa only [QueryCache.cacheQuery_of_ne _ _ same] using cached

attribute [local irreducible] SecBlindGame.decodeFrame SecBlindGame.decodeGrind
  SecBlindGame.decodeGrindSite SecBlindGame.grindRequest BlindCore.grindQuery
  Security.blindHash Security.blindSign Spec.v1KeygenF Spec.v1SignStructF Spec.v1VerifyStructF
  Digits.extractDigit Digits.digitSum SecFinalTransfer.selectPrefix SecFinalTransfer.signedHash
  SecFinalTransfer.plantedReference SecTransfer.extend Extraction.childAt

/-- The non-digest grind branch agrees with the installed grind prefix. -/
theorem grind_step_reply (t : Tables) (history : List SecCoverage.Fields) (s : BlindState)
    (inv : PublicReads t s) (q : Query) (remaining : s.remaining ≠ 0)
    (i : SecBlindGame.GrindSite) (claim : Node)
    (read : SecBlindGame.decodeGrindSite q = some (i, claim))
    (out : (Option (BitVec 256) × BlindState) × MonitorState)
    (run : out ∈ support (monitoredRun t.low t.residual (blindHash (t.params history) q s)
      s.circuit.seen false)) (clear : out.2.2 = false) : out.1.1 = some (t.hash s.digests q) := by
  have tag : tagOf q = 0 := by rw [SecBlindGame.decodeGrindSite_sound read, tagOf_reqWotsGrind]
  have decoded := SecBlindGame.decodeGrind_of_site read
  have cached (y : BitVec 256) (stored : s.circuit.cache q = some y) : y = t.base q :=
    (inv.grindCache q _ decoded y stored).2.2
  simp only [monitoredRun, blindHash, remaining, show tagOf q ≠ 3 from tag.trans_ne (by decide),
    decoded, if_false, simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
    StateT.run_pure, mem_support_pure_iff, SecBlindGame.grindRequest] at run
  obtain ⟨⟨x, seen, bad⟩, request, rfl⟩ := run
  have answer : x = t.base q := SecFinalTransfer.planted_grind_reply t.queries t.structured
    t.sk t.seeds t.labels (SecFinalTransfer.restrictGrinds t.grinds) t.ordinary q i claim read
    s.circuit inv.coherent.seen cached (x, seen, bad) request clear
  have hashEq : t.hash s.digests q = t.base q := SecFinalTransfer.signedHash_other _ _ _ _
    (tag.trans_ne (by decide)) (fun m eq => by
      have tags := congrArg tagOf eq
      rw [tagOf_reqPrfMsg, tag] at tags
      exact (by decide : (2 : Nat) ≠ 0) tags)
  exact congrArg some (answer.trans hashEq.symm)

private theorem grind_step (t : Tables) (history : List SecCoverage.Fields) (s : BlindState)
    (inv : PublicReads t s) (q : Query) (remaining : s.remaining ≠ 0)
    (i : SecBlindGame.GrindSite) (claim : Node) (read : SecBlindGame.decodeGrindSite q = some (i, claim))
    (out : (Option (BitVec 256) × BlindState) × MonitorState)
    (run : out ∈ support (monitoredRun t.low t.residual (blindHash (t.params history) q s)
      s.circuit.seen false)) (clear : out.2.2 = false) :
    out.1.1 = some (t.hash s.digests q) ∧ out.2.1 = out.1.2.circuit.seen ∧
      PublicReads t out.1.2 ∧ out.1.2.trace = q :: s.trace ∧
      out.1.2.remaining = s.remaining - 1 ∧ out.1.2.log = s.log ∧
      out.1.2.digests = s.digests ∧ out.1.2.tape = s.tape := by
  have reply := grind_step_reply t history s inv q remaining i claim read out run clear
  let input : SecBlindGame.GrindInput := ⟨SecBlindGame.grindAddress i.1,
    SecBlindGame.grindChild i.1.1.val i.1.2.1.val i.1.2.2, Spec.packNode claim, i.2⟩
  have decoded : SecBlindGame.decodeGrind q = some input := SecBlindGame.decodeGrind_of_site read
  have noFrame := noGrind_frame decoded
  have tag : tagOf q = 0 := by rw [SecBlindGame.decodeGrindSite_sound read, tagOf_reqWotsGrind]
  have noDigest : tagOf q ≠ 3 := tag.trans_ne (by decide)
  have hashEq : t.hash s.digests q = t.base q := SecFinalTransfer.signedHash_other _ _ _ _ noDigest
    (fun m eq => by
      have tags := congrArg tagOf eq
      rw [tagOf_reqPrfMsg, tag] at tags
      exact (by decide : (2 : Nat) ≠ 0) tags)
  simp only [monitoredRun, blindHash, remaining, noDigest, decoded, if_false, simulateQ_bind,
    StateT.run_bind, mem_support_bind_iff, simulateQ_pure, StateT.run_pure, mem_support_pure_iff,
    SecBlindGame.grindRequest] at run
  obtain ⟨⟨x, seen, bad⟩, request, rfl⟩ := run
  have answer : x = t.base q := (Option.some.inj reply).trans hashEq
  let pre := t.prefixes input.position
  let usePlant := s.circuit.seen input.child = some input.payload ∧ input.ctr.toNat ≤ pre.last.toNat
  have hc := inv.grindCache q input decoded
  have handled := SecPlantedTransfer.grind_clear_cache t.low t.residual s.circuit.seen pre input.child
    q input.payload input.ctr (s.circuit.cache q) (fun y stored => ⟨(hc y stored).1, (hc y stored).2.1⟩)
    (x, seen, bad) request clear
  let nextCache : QueryCache HashSpec := if usePlant then s.circuit.cache else s.circuit.cache.cacheQuery q x
  let next : BlindState := {s with
    remaining := s.remaining - 1
    trace := q :: s.trace
    circuit := {s.circuit with cache := nextCache}}
  have previous (r : Query) (y : BitVec 256) (stored : nextCache r = some y) :
      s.circuit.cache r = some y ∨ r = q ∧ y = x ∧ ¬ usePlant := by
    by_cases active : usePlant
    · exact .inl (by simpa only [nextCache, if_pos active] using stored)
    · simp only [nextCache, if_neg active] at stored
      by_cases same : r = q
      · subst r
        exact .inr ⟨rfl, (Option.some.inj ((QueryCache.cacheQuery_self _ _ _).symm.trans stored)).symm,
          active⟩
      · rw [QueryCache.cacheQuery_of_ne _ _ same] at stored
        exact .inl stored
  change some x = some (t.hash s.digests q) ∧ seen = s.circuit.seen ∧ PublicReads t next ∧ _
  refine ⟨reply, handled.1, ⟨⟨inv.coherent.seen, ?_, ?_⟩, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl, rfl⟩
  · intro r y stored
    rcases previous r y stored with old | ⟨rfl, rfl, fresh⟩
    · exact inv.coherent.cache r y old
    · exact (handled.2 fresh).1
  · intro r y f stored frame
    rcases previous r y stored with old | ⟨rfl, _, _⟩
    · exact inv.coherent.separated r y f old frame
    · rw [noFrame] at frame
      cases frame
  · intro r hr f frame
    rcases List.mem_cons.mp hr with rfl | old
    · rw [noFrame] at frame
      cases frame
    · exact inv.frames r old f frame
  · intro r hr data readData
    dsimp only
    intro hit
    rcases List.mem_cons.mp hr with same | old
    · subst r
      have eq := Option.some.inj (readData.symm.trans decoded)
      subst data
      have hitAnswer : x.extractLsb' 0 128 = pre.target := by rw [answer]; exact hit
      obtain ⟨known, within, matched⟩ := BlindCore.grindQuery_clear_target t.low t.residual
        s.circuit.seen pre input.child q input.payload input.ctr (s.circuit.cache q) false
        (fun y stored => (hc y stored).2.1) (x, seen, bad) request clear hitAnswer
      exact ⟨inv.coherent.seen _ _ known, within, answer.symm.trans matched⟩
    · exact inv.grinds r old data readData hit
  · intro r data readData y stored
    rcases previous r y stored with old | ⟨same, rfl, fresh⟩
    · exact inv.grindCache r data readData y old
    · subst r
      have eq := Option.some.inj (readData.symm.trans decoded)
      subst data
      exact ⟨(handled.2 fresh).1, (handled.2 fresh).2, answer⟩

/-- A funded ordinary hash query on a clear trace reads the planted answer
    and preserves the public read invariant. -/
theorem step_coupling (t : Tables) (history : List SecCoverage.Fields) (s : BlindState)
    (inv : PublicReads t s) (q : Query) (remaining : s.remaining ≠ 0) (tag : tagOf q ≠ 3)
    (secret : ¬ SecretRequest t.sk q)
    (out : (Option (BitVec 256) × BlindState) × MonitorState)
    (run : out ∈ support (monitoredRun t.low t.residual (blindHash (t.params history) q s)
      s.circuit.seen false)) (clear : out.2.2 = false) :
    out.1.1 = some (t.hash s.digests q) ∧ out.2.1 = out.1.2.circuit.seen ∧
      PublicReads t out.1.2 ∧ out.1.2.trace = q :: s.trace ∧
      out.1.2.remaining = s.remaining - 1 ∧ out.1.2.log = s.log ∧
      out.1.2.digests = s.digests ∧ out.1.2.tape = s.tape := by
  cases decoded : SecBlindGame.decodeGrindSite q with
  | none =>
    exact frame_step t history s inv q remaining tag secret
      ((SecBlindGame.decodeGrindSite_none q).mp decoded) out run clear
  | some i => exact grind_step t history s inv q remaining i.1 i.2 decoded out run clear

private theorem getGrindTag {q : Query} {input : SecBlindGame.GrindInput}
    (decoded : SecBlindGame.decodeGrind q = some input) : tagOf q = 0 := by
  cases hg : SecBlindGame.decodeGrindSite q with
  | none => rw [(SecBlindGame.decodeGrindSite_none q).mp hg] at decoded; cases decoded
  | some a => rw [SecBlindGame.decodeGrindSite_sound hg, tagOf_reqWotsGrind]

/-- The digest cache binds the observed answer in the completed hash and
    preserves all earlier digest answers. -/
theorem digest_coupling (t : Tables) (history : List SecCoverage.Fields) (s : BlindState)
    (inv : PublicReads t s) (q : Query) (remaining : s.remaining ≠ 0) (tag : tagOf q = 3)
    (out : (Option (BitVec 256) × BlindState) × MonitorState)
    (run : out ∈ support (monitoredRun t.low t.residual (blindHash (t.params history) q s)
      s.circuit.seen false)) :
    out.1.1 = some (t.hash out.1.2.digests q) ∧ out.2.1 = out.1.2.circuit.seen ∧
      PublicReads t out.1.2 ∧ out.1.2.trace = q :: s.trace ∧
      out.1.2.remaining = s.remaining - 1 ∧ out.1.2.log = s.log ∧
      out.1.2.tape = s.tape ∧ out.2.2 = false ∧
      SecAdvance.Extends s.digests out.1.2.digests ∧
      out.1.2.digests.cache q = some (t.hash out.1.2.digests q) := by
  rw [digest_step _ _ _ _ _ _ remaining tag, support_map] at run
  obtain ⟨⟨x, d⟩, raw, rfl⟩ := run
  obtain ⟨extended, cached⟩ := SecAdvance.raw_extends s.digests q (x, d) raw
  have answer : t.hash d q = x := SecPlantedTransfer.signedHash_digest t.base t.sk d q tag x cached
  refine ⟨congrArg some answer.symm, rfl, ⟨inv.coherent, ?_, ?_, inv.grindCache⟩,
    rfl, rfl, rfl, rfl, rfl, extended, cached.trans (congrArg some answer.symm)⟩
  · intro r hr frame hf hit
    rcases List.mem_cons.mp hr with same | old
    · subst r
      have kind := (SecBlindGame.decodeFrame_domain hf).1
      rw [tag] at kind
      contradiction
    · exact inv.frames r old frame hf hit
  · intro r hr input hg
    rcases List.mem_cons.mp hr with same | old
    · subst r
      have kind := getGrindTag hg
      rw [tag] at kind
      contradiction
    · exact inv.grinds r old input hg

private theorem monitored_bind {α β : Type} (low : BlindCore.Table Address) (residual : Hash)
    (p : BlindProgram α) (k : α → BlindProgram β) (seen : BlindCore.Record Address) (bad : Bool) :
    monitoredRun low residual (p >>= k) seen bad =
      monitoredRun low residual p seen bad >>= fun out => monitoredRun low residual (k out.1) out.2.1 out.2.2 := by
  simp only [monitoredRun, simulateQ_bind, StateT.run_bind]

private theorem monitored_pure {α : Type} (low : BlindCore.Table Address) (residual : Hash)
    (x : α) (seen : BlindCore.Record Address) (bad : Bool) :
    monitoredRun low residual (pure x) seen bad = pure (x, seen, bad) := by
  simp only [monitoredRun, simulateQ_pure, StateT.run_pure]

private theorem monitored_sticky {α : Type} (low : BlindCore.Table Address) (residual : Hash)
    (p : BlindProgram α) (seen : BlindCore.Record Address) (out : α × MonitorState)
    (run : out ∈ support (monitoredRun low residual p seen true)) : out.2.2 = true := by
  induction p using OracleComp.inductionOn generalizing seen with
  | pure a =>
    simp only [monitoredRun, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run
    rw [run]
  | query_bind q k ih =>
    rw [monitored_bind, mem_support_bind_iff] at run
    obtain ⟨⟨value, next, bad⟩, step, rest⟩ := run
    have after : bad = true := by
      rcases q with (((n | r) | (d | ⟨d, y⟩)) | ⟨r, target⟩)
      · change (value, next, bad) ∈ support ((fun x => (x, seen, true)) <$> query (spec := unifSpec) n) at step
        rw [support_map] at step
        obtain ⟨x, _, same⟩ := step
        exact (congrArg (fun z => z.2.2) same).symm
      all_goals
        simp only [monitoredRun, simulateQ_spec_query, BlindCore.fixedMonitor, BlindCore.records,
          StateT.run, Bool.true_or, mem_support_pure_iff, Prod.mk.injEq] at step
        exact step.2.2
    subst bad
    exact ih value next rest

private theorem tracked_hash_trace (t : Tables) (history : List SecCoverage.Fields) (s : BlindState)
    (q : Query) (seen : BlindCore.Record Address) (bad : Bool)
    (out : (Option (BitVec 256) × BlindState) × MonitorState)
    (run : out ∈ support (monitoredRun t.low t.residual (blindHash (t.params history) q s) seen bad)) :
    s.trace ⊆ out.1.2.trace ∧ (out.1.1.isSome → q ∈ out.1.2.trace) := by
  by_cases empty : s.remaining = 0
  · simp only [blindHash, empty, if_true, monitoredRun, simulateQ_pure, StateT.run_pure,
      mem_support_pure_iff] at run
    subst out
    exact ⟨fun _ h => h, by simp⟩
  · by_cases tagged : tagOf q = 3
    · simp only [blindHash, empty, tagged, if_true, if_false, monitored_bind, mem_support_bind_iff,
        monitored_pure, mem_support_pure_iff] at run
      obtain ⟨z, _, rfl⟩ := run
      exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ => List.mem_cons_self⟩
    · cases decoded : SecBlindGame.decodeGrind q <;>
        simp only [blindHash, empty, tagged, decoded, if_false, monitored_bind, mem_support_bind_iff,
          monitored_pure, mem_support_pure_iff] at run <;>
        obtain ⟨z, _, rfl⟩ := run <;>
        exact ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ => List.mem_cons_self⟩

abbrev AdversarySpec := World + SigningSpec Images.submission.sizes

private def liftVerifier {α : Type} (p : OracleComp HashSpec α) : OracleComp AdversarySpec α :=
  liftM (liftM p : OracleComp World α)

private theorem verifier_trace_extends {α : Type} (t : Tables) (history : List SecCoverage.Fields)
    (p : OracleComp HashSpec α) (s : BlindState) (seen : BlindCore.Record Address) (bad : Bool)
    (out : (Option α × BlindState) × MonitorState)
    (run : out ∈ support (monitoredRun t.low t.residual
      (blindRun (t.params history) (liftVerifier p) s) seen bad)) : s.trace ⊆ out.1.2.trace := by
  induction p using OracleComp.inductionOn generalizing s seen bad with
  | pure x =>
    simp only [liftVerifier, liftM_pure, blindRun, construct_pure, monitoredRun, simulateQ_pure,
      StateT.run_pure, mem_support_pure_iff] at run
    subst out
    exact fun _ h => h
  | query_bind q k ih =>
    simp only [liftVerifier, liftM_bind] at run
    change out ∈ support (monitoredRun t.low t.residual
      (blindRun (t.params history) ((AdversarySpec.query (.inl (.inr q))) >>= fun x => liftVerifier (k x)) s)
      seen bad) at run
    simp only [blindRun, construct_query_bind, blindHandler, monitored_bind, mem_support_bind_iff] at run
    obtain ⟨⟨⟨_ | x, next⟩, observed, flagged⟩, head, tail⟩ := run
    · simp only [monitoredRun, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at tail
      subst out
      exact (tracked_hash_trace t history s q seen bad _ head).1
    · exact fun _ member => ih x next observed flagged tail
        ((tracked_hash_trace t history s q seen bad _ head).1 member)

/-- Replay a successful public verification program under the hash completed
    from its final cache. Every replayed digest read is bound by that cache. -/
theorem verifier_coupling {α : Type} (t : Tables) (history : List SecCoverage.Fields)
    (p : OracleComp HashSpec α) (s : BlindState) (seen : BlindCore.Record Address) (bad : Bool)
    (inv : PublicReads t s) (agrees : seen = s.circuit.seen)
    (out : (Option α × BlindState) × MonitorState)
    (run : out ∈ support (monitoredRun t.low t.residual
      (blindRun (t.params history) (liftVerifier p) s) seen bad))
    (clear : out.2.2 = false) (secret : ∀ q ∈ out.1.2.trace, ¬ SecretRequest t.sk q)
    (value : α) (returned : out.1.1 = some value) :
    let h := t.hash out.1.2.digests
    value = evalWithAnswerFn h p ∧ PublicReads t out.1.2 ∧
      out.2.1 = out.1.2.circuit.seen ∧ out.1.2.log = s.log ∧ s.trace ⊆ out.1.2.trace ∧
      SecAdvance.Extends s.digests out.1.2.digests ∧
      ∀ q ∈ SecBlindGame.queryTrace h p, q ∈ out.1.2.trace ∧
        (tagOf q = 3 → out.1.2.digests.cache q = some (h q)) := by
  induction p using OracleComp.inductionOn generalizing s seen bad with
  | pure x =>
    simp only [liftVerifier, liftM_pure, blindRun, construct_pure, monitoredRun, simulateQ_pure,
      StateT.run_pure, mem_support_pure_iff] at run
    subst out
    cases returned
    exact ⟨rfl, inv, agrees, rfl, fun _ h => h, SecAdvance.Extends.refl _, fun _ mem => nomatch mem⟩
  | query_bind q k ih =>
    have startClear : bad = false := by
      cases bad
      · rfl
      · exact Bool.noConfusion (clear.symm.trans (monitored_sticky _ _ _ _ _ run))
    subst bad
    subst seen
    simp only [liftVerifier, liftM_bind] at run
    change out ∈ support (monitoredRun t.low t.residual
      (blindRun (t.params history) ((AdversarySpec.query (.inl (.inr q))) >>= fun x => liftVerifier (k x)) s)
      s.circuit.seen false) at run
    simp only [blindRun, construct_query_bind, blindHandler, monitored_bind, mem_support_bind_iff] at run
    obtain ⟨⟨⟨_ | x, next⟩, observed, flagged⟩, head, tail⟩ := run
    · simp only [monitoredRun, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at tail
      subst out
      cases returned
    · have stepClear : flagged = false := by
        cases flagged
        · rfl
        · exact Bool.noConfusion (clear.symm.trans (monitored_sticky _ _ _ _ _ tail))
      subst flagged
      have paid : s.remaining ≠ 0 := by
        intro empty
        simp only [blindHash, empty, if_true, monitoredRun, simulateQ_pure, StateT.run_pure,
          mem_support_pure_iff] at head
        have noAnswer : some x = none := congrArg (fun z => z.1.1) head
        cases noAnswer
      let answer := ((some x, next), observed, false)
      have trace := tracked_hash_trace t history s q s.circuit.seen false answer head
      have validate (reads : PublicReads t next) (record : observed = next.circuit.seen)
          (sameLog : next.log = s.log) (extension : SecAdvance.Extends s.digests next.digests)
          (correct : ∀ final : SecAdvance.State, SecAdvance.Extends next.digests final →
            x = t.hash final q ∧ (tagOf q = 3 → final.cache q = some (t.hash final q))) :
          let h := t.hash out.1.2.digests
          value = evalWithAnswerFn h ((HashSpec.query q) >>= k) ∧ PublicReads t out.1.2 ∧
            out.2.1 = out.1.2.circuit.seen ∧ out.1.2.log = s.log ∧ s.trace ⊆ out.1.2.trace ∧
            SecAdvance.Extends s.digests out.1.2.digests ∧
            ∀ r ∈ SecBlindGame.queryTrace h ((HashSpec.query q) >>= k), r ∈ out.1.2.trace ∧
              (tagOf r = 3 → out.1.2.digests.cache r = some (h r)) := by
        obtain ⟨ok, rds, seenEq, same, traces, grows, query⟩ :=
          ih x next observed false reads record tail
        obtain ⟨agree, cache⟩ := correct out.1.2.digests grows
        refine ⟨?_, rds, seenEq, same.trans sameLog, ?_, extension.trans grows, ?_⟩
        · rw [agree] at ok
          rw [evalWithAnswerFn_bind]
          exact ok
        · exact fun _ mem => traces (trace.1 mem)
        · intro r hr
          change r ∈ q :: SecBlindGame.queryTrace (t.hash out.1.2.digests) (k (t.hash out.1.2.digests q)) at hr
          rcases List.mem_cons.mp hr with rfl | earlier
          · exact ⟨traces (trace.2 rfl), cache⟩
          · rw [← agree] at earlier
            exact query r earlier
      by_cases digest : tagOf q = 3
      · have state := digest_coupling t history s inv q paid digest answer head
        apply validate state.2.2.1 state.2.1 state.2.2.2.2.2.1 state.2.2.2.2.2.2.2.2.1
        intro final grows
        have cached := grows q _ state.2.2.2.2.2.2.2.2.2
        have fixed : t.hash final q = t.hash next.digests q :=
          SecPlantedTransfer.signedHash_digest t.base t.sk final q digest _ cached
        rw [fixed]
        exact ⟨Option.some.inj state.1, fun _ => cached⟩
      · have nextTrace := verifier_trace_extends t history (k x) next observed false out tail
        have noSecret := secret q (nextTrace (trace.2 rfl))
        have state := step_coupling t history s inv q paid digest noSecret answer head rfl
        have sameDigest : next.digests = s.digests := state.2.2.2.2.2.2.1
        have extension : SecAdvance.Extends s.digests next.digests := sameDigest.symm ▸ SecAdvance.Extends.refl _
        apply validate state.2.2.1 state.2.1 state.2.2.2.2.2.1 extension
        intro final _
        exact ⟨(Option.some.inj state.1).trans ((t.hash_of_public _ digest noSecret).trans
          (t.hash_of_public final digest noSecret).symm), fun h => (digest h).elim⟩

structure Coupled (t : Tables) (original : List SecAdvance.Row) (Q used : Nat)
    (log : SigningLog Images.submission.sizes) (s : BlindState) (seen : BlindCore.Record Address) : Prop where
  publicReads : PublicReads t s
  record : seen = s.circuit.seen
  cost : used + s.remaining = Q
  signingLog : s.log = log
  cache : SecAdvance.Coherent s.digests
  logged : ∀ m r, s.digests.signed m = some r →
    ∃ e ∈ log, e.1 = m ∧ e.2 = (Spec.v1SignStructF (t.hash s.digests) t.sk m).map Spec.encodeSig
  forsExposed : ∀ tree (k : Fin 9) i, i < 65536 →
    seen (SecBlindGame.forsSecretAt k.val i tree) ≠ none →
    ∃ d ∈ original.map Prod.snd, (Spec.parseDigest d).1 = tree ∧ (Spec.parseDigest d).2 k = i
  wotsExposed : ∀ (tree : BitVec 64) (l : Fin 5) (c : Fin 21) i, i < Digits.digitMax c →
    seen (SecBlindGame.chainAt l.val (Extraction.leafAt tree l.val) c.val i
      (Extraction.treeAt tree (l.val + 1))) ≠ none →
    ∃ g, Spec.grindCtrF (t.hash s.digests) l.val (Extraction.leafAt tree l.val)
      (Extraction.treeAt tree (l.val + 1)) (Extraction.childAt (t.hash s.digests) t.sk tree l.val) = some g ∧
      Digits.extractDigit g.2.1 g.2.2 c ≤ i

private theorem frame_reads_signed (t : Tables) (s : BlindState) (reads : PublicReads t s) :
    FrameReads (t.hash s.digests) t.low s.trace s.circuit.seen := by
  intro q hq frame decoded hit
  have tg := (SecBlindGame.decodeFrame_domain decoded).1
  have same := SecFinalTransfer.signedHash_other t.base t.sk s.digests q
    (by rw [tg]; decide) (fun m eq => by
      have tags := congrArg tagOf eq
      rw [tagOf_reqPrfMsg, tg] at tags
      contradiction)
  exact reads.frames q hq frame decoded (same ▸ hit)

private theorem grind_reads_signed (t : Tables) (s : BlindState) (reads : PublicReads t s) :
    GrindReads (t.hash s.digests) t.low t.prefixes s.trace := by
  intro q hq input decoded
  have tag := getGrindTag decoded
  have same : t.hash s.digests q = t.base q := SecFinalTransfer.signedHash_other t.base t.sk s.digests q
    (by rw [tag]; decide) (fun m eq => by
      have tags := congrArg tagOf eq
      rw [tagOf_reqPrfMsg, tag] at tags
      contradiction)
  rw [same]
  exact reads.grinds q hq input decoded

/-- An accepted fresh verification transcript that satisfies the coupling
    invariant forces one of the monitored bad events. -/
theorem terminal_win_implies_bad (t : Tables) (a : V1Adversary) (original : List SecAdvance.Row)
    (Q used : Nat) (log : SigningLog Images.submission.sizes) (msg : Message) (wire : Bytes 4794)
    (x : (Bool × BlindState) × MonitorState)
    (run : x ∈ support (monitoredRun t.low t.residual
      (blindExperiment a (t.params (SecCoverage.history original)) original Q) (fun _ => none) false))
    (inv : Coupled t original Q used log x.1.2 x.2.1)
    (verified : Spec.v1VerifyStructF (t.hash x.1.2.digests) msg
      (Spec.v1KeygenF (t.hash x.1.2.digests) t.sk) (Spec.decodeSig wire) = true)
    (fresh : ¬ log.Contains msg wire)
    (queried : ∀ q ∈ SecBlindGame.queryTrace (t.hash x.1.2.digests)
      (SecBlindGame.verifyOracle msg (Spec.v1KeygenF (t.hash x.1.2.digests) t.sk) (Spec.decodeSig wire)),
      q ∈ x.1.2.trace)
    (cached : x.1.2.digests.cache (reqHMsg (Spec.decodeSig wire).rand msg) ≠ none) :
    blindBad (original, x, t.sk) := by
  classical
  by_contra good
  have clear : x.1.2.covered = false := Bool.eq_false_iff.mpr (fun hit => good (.inl (.inr hit)))
  have cacheClear := blindExperiment_fixed_clear_cache a (t.params (SecCoverage.history original))
    t.low t.residual original Q x run clear
  let s := x.1.2
  let h := t.hash s.digests
  let q := reqHMsg (Spec.decodeSig wire).rand msg
  have cachedAnswer : s.digests.cache q = some (h q) := by
    cases found : s.digests.cache q with
    | none => exact (cached found).elim
    | some y =>
      have eq := SecPlantedTransfer.signedHash_digest t.base t.sk s.digests q (tagOf_reqHMsg _ _) y found
      exact congrArg some eq.symm
  have cleanSound : SecBlindGame.Sound t.low x.2.1 := by
    rw [inv.record]
    exact inv.publicReads.coherent.seen
  have frameRead : FrameReads h t.low s.trace x.2.1 := by
    rw [inv.record]
    exact frame_reads_signed t s inv.publicReads
  refine terminal_clear_of_reads h t.sk msg wire log s.digests (original.map Prod.snd)
    t.low t.high t.prefixes x.2.1 s.trace (t.installed s.digests) cleanSound
    (fun d => SecFinalTransfer.selectPrefix_target (t.grinds d))
    (fun tree l => t.installedPrefix s.digests tree l) frameRead (grind_reads_signed t s inv.publicReads)
    verified fresh queried cachedAnswer ?_ ?_ inv.forsExposed inv.wotsExposed
  · simpa only [SecCoverage.history, List.map_map] using cacheClear
  · intro m r hr
    exact ⟨(congrArg loNode
      (SecFinalTransfer.signedHash_signing_row t.base t.sk inv.cache m r hr).1).symm, inv.logged m r hr⟩

/-- The terminal contradiction applies directly to the result of a successful
    blind verifier replay once the disclosure and signing invariants hold. -/
theorem terminal_verifier_implies_bad (t : Tables) (a : V1Adversary) (original : List SecAdvance.Row)
    (Q used : Nat) (log : SigningLog Images.submission.sizes) (msg : Message) (wire : Bytes 4794)
    (before : BlindState) (seen : BlindCore.Record Address) (flagged : Bool)
    (after : (Option Bool × BlindState) × MonitorState) (accepted : after.1.1 = some true)
    (pk : PublicKey) (key : pk = Spec.v1KeygenF (t.hash after.1.2.digests) t.sk)
    (beforeReads : PublicReads t before) (record : seen = before.circuit.seen)
    (replay : after ∈ support (monitoredRun t.low t.residual
      (blindRun (t.params (SecCoverage.history original))
        (liftVerifier (SecBlindGame.verifyOracle msg pk (Spec.decodeSig wire))) before) seen flagged))
    (x : (Bool × BlindState) × MonitorState) (same : x.1.2 = after.1.2) (sameRecord : x.2 = after.2)
    (run : x ∈ support (monitoredRun t.low t.residual
      (blindExperiment a (t.params (SecCoverage.history original)) original Q) (fun _ => none) false))
    (inv : Coupled t original Q used log x.1.2 x.2.1) (fresh : ¬ log.Contains msg wire) :
    blindBad (original, x, t.sk) := by
  by_contra good
  have clear : after.2.2 = false := Bool.eq_false_iff.mpr (fun bad => good (.inr (sameRecord ▸ bad)))
  have noSecret : ∀ q ∈ after.1.2.trace, ¬ SecretRequest t.sk q := by
    intro q mem found
    have seenTrace : q ∈ x.1.2.trace := by rw [same]; exact mem
    exact good (.inl (.inl (.inl ⟨q, seenTrace, found⟩)))
  obtain ⟨verify, _, _, _, _, _, read⟩ := verifier_coupling t (SecCoverage.history original)
    (SecBlindGame.verifyOracle msg pk (Spec.decodeSig wire)) before seen flagged beforeReads record
    after replay clear noSecret true accepted
  rw [SecBlindGame.eval_verifyOracle, key] at verify
  have wires : ∀ q ∈ SecBlindGame.queryTrace (t.hash after.1.2.digests)
      (SecBlindGame.verifyOracle msg (Spec.v1KeygenF (t.hash after.1.2.digests) t.sk) (Spec.decodeSig wire)),
      q ∈ after.1.2.trace := fun q h => (read q (key ▸ h)).1
  let digest := reqHMsg (Spec.decodeSig wire).rand msg
  have head : digest ∈ SecBlindGame.queryTrace (t.hash after.1.2.digests)
      (SecBlindGame.verifyOracle msg pk (Spec.decodeSig wire)) := by
    unfold SecBlindGame.verifyOracle SecBlindGame.queryTrace
    exact List.mem_cons_self
  have cache : after.1.2.digests.cache digest ≠ none := by
    rw [(read digest head).2 (tagOf_reqHMsg _ _)]
    exact Option.some_ne_none _
  apply good (terminal_win_implies_bad t a original Q used log msg wire x run inv ?_ fresh ?_ ?_)
  · rw [same]
    exact verify.symm
  · rw [same]
    exact wires
  · rw [same]
    exact cache

/-- Once a signing draw has been installed, the charged reply has the ideal
    signing output and cost. -/
theorem signing_coupling (t : Tables) (history : List SecCoverage.Fields) (s : BlindState)
    (msg : Message) (row : SecAdvance.Row) (coherent : SecAdvance.Coherent s.digests)
    (assigned : s.digests.signed msg = some row)
    (budget : (entries (t.hash s.digests) .sign (t.sk, msg)).2 ≤ s.remaining) :
    ∃ c : SecBlindGame.State Address, c.cache = s.circuit.cache ∧
      (SecBlindGame.Sound t.low s.circuit.seen → SecBlindGame.Sound t.low c.seen) ∧
      let ideal := entries (t.hash s.digests) .sign (t.sk, msg)
      let next := {s with
        circuit := c
        remaining := s.remaining - ideal.2
        log := ⟨msg, ideal.1⟩ :: s.log}
      monitoredRun t.low t.residual (finishSign (t.params history) msg row s)
        s.circuit.seen false = pure ((some ideal.1, next), c.seen, false) := by
  obtain ⟨prf, digest⟩ := SecFinalTransfer.signedHash_signing_row t.base t.sk coherent msg row assigned
  exact finishSign_fixed (t.hash s.digests) t.residual t.sk msg (t.params history) row t.low s false
    (congrArg loNode prf.symm) digest (t.installed s.digests)
    (fun l => t.installedPrefix s.digests (Spec.parseDigest row.2).1 l) budget

private theorem prfQuery_mem (t : Tables) (m : Message) :
    reqPrfMsg (Spec.skPrf t.sk) m ∈ t.queries :=
  t.structured ((SecPlanting.mem_structuredQueries _).mpr (by change 0 < 6; decide))

private theorem hmsgQuery_mem (t : Tables) (m : Message) (r : BitVec 256) :
    reqHMsg (loNode r) m ∈ t.queries :=
  t.structured ((SecPlanting.mem_structuredQueries _).mpr (by change 0 < 6; decide))

/-- Read the two signing coordinates on demand while leaving every unread
    coordinate uniformly distributed. -/
theorem signing_row_eager (t : Tables) (c : QueryCache HashSpec) (m : Message)
    {α : Type} (k : SecAdvance.Row → Hash → ProbComp α) :
    𝒮[(do
      let digest ← $ᵗ SecPlanting.Words t.queries
      let h := SecTransfer.extend t.queries c digest
      let r : BitVec 256 := h (reqPrfMsg (Spec.skPrf t.sk) m)
      k (r, h (reqHMsg (loNode r) m)) h)] =
    𝒮[(do
      let prf ← (HashSpec.randomOracle (reqPrfMsg (Spec.skPrf t.sk) m)).run c
      let digest ← (HashSpec.randomOracle (reqHMsg (loNode prf.1) m)).run prf.2
      let draws ← $ᵗ SecPlanting.Words t.queries
      k (prf.1, digest.1) (SecTransfer.extend t.queries digest.2 draws))] := by
  refine (SecTransfer.extend_sample_query t.queries c _ (prfQuery_mem t m)
    (fun r h => k (r, h (reqHMsg (loNode r) m)) h)).trans ?_
  apply evalSPMF_bind_congr' _
  intro prf
  exact SecTransfer.extend_sample_query t.queries prf.2 _ (hmsgQuery_mem t m prf.1)
    (fun digest h => k (prf.1, digest) h)

private theorem cache_query_reply (c : QueryCache HashSpec) (q p : Query) (r : BitVec 256)
    (different : q ≠ p) :
    Prod.fst <$> (HashSpec.randomOracle q).run (c.cacheQuery p r) =
      Prod.fst <$> (HashSpec.randomOracle q).run c := by
  rw [randomOracle.run_eq, randomOracle.run_eq, QueryCache.cacheQuery_of_ne _ _ different]
  cases c q <;> simp only [map_pure, map_bind]

/-- The signer may draw a full tape row even when the digest coordinate is
    already cached. In that case the ideal game uses the cached digest. -/
theorem signing_row_lazy (t : Tables) (s : SecAdvance.State) (m : Message)
    (fresh : s.cache (reqPrfMsg (Spec.skPrf t.sk) m) = none) :
    𝒮[(do
      let prf ← (HashSpec.randomOracle (reqPrfMsg (Spec.skPrf t.sk) m)).run s.cache
      let digest ← (HashSpec.randomOracle (reqHMsg (loNode prf.1) m)).run prf.2
      pure (prf.1, digest.1))] = 𝒮[SecAdvance.sharedRow s m <$> SecAdvance.draw] := by
  refine Eq.trans ?_ (SecAdvance.shared_draw s m).symm
  rw [randomOracle.run_eq, fresh]
  simp only [bind_assoc, pure_bind]
  apply evalSPMF_bind_congr' _
  intro r
  let p := reqPrfMsg (Spec.skPrf t.sk) m
  let q := reqHMsg (loNode r) m
  have different : q ≠ p := by
    intro eq
    have tags := congrArg tagOf eq
    rw [show tagOf q = 3 from tagOf_reqHMsg _ _, show tagOf p = 2 from tagOf_reqPrfMsg _ _] at tags
    exact (by decide : (3 : Nat) ≠ 2) tags
  have same := congrArg (fun (d : ProbComp (BitVec 256)) => (fun x => (r, x)) <$> d)
    (cache_query_reply s.cache q p r different)
  simp only [Functor.map_map] at same
  simpa only [map_eq_pure_bind, q, p] using congrArg evalSPMF same

private noncomputable abbrev plantedQueries (a : V1Adversary) : Finset Query :=
  SecTransfer.footprint (SecTransfer.count (Images.submission.game a) 0) ∪ SecPlanting.structuredQueries

noncomputable def mixedExperiment (a : V1Adversary) : ProbComp (Bool × Nat) := do
  let sk ← $ᵗ SecretKey
  let seeds ← $ᵗ SecPlanting.Words SecPlanting.SeedSite
  let rows ← $ᵗ SecPlanting.Words Address
  let grinds ← $ᵗ (Address → BitVec 16 → BitVec 256)
  let ordinary ← $ᵗ SecPlanting.Words (plantedQueries a)
  let digest ← $ᵗ SecPlanting.Words (plantedQueries a)
  let t : Tables := ⟨plantedQueries a, Finset.subset_union_right, sk, seeds, rows, grinds, ordinary⟩
  let h := SecPlantedTransfer.digestHash sk t.base (SecTransfer.extend t.queries ∅ digest)
  (SecTransfer.specGameWithKey h (entries h) a sk).run 0

/-- The ideal game can draw the ordinary and digest coordinates independently. -/
theorem planted_mixed_law (a : V1Adversary) :
    𝒮[plantedExperiment a] = 𝒮[mixedExperiment a] := by
  simp only [plantedExperiment, mixedExperiment, plantedQueries]
  apply evalSPMF_bind_congr' _
  intro sk
  apply evalSPMF_bind_congr' _
  intro seeds
  apply evalSPMF_bind_congr' _
  intro rows
  apply evalSPMF_bind_congr' _
  intro grinds
  let E := plantedQueries a
  let all : SecPlanting.structuredQueries ⊆ E := Finset.subset_union_right
  let run (base : SecPlanting.Words E) :=
    let h := SecFinalTransfer.plantedReference E all sk seeds rows (SecFinalTransfer.restrictGrinds grinds) base
    (SecTransfer.specGameWithKey h (entries h) a sk).run 0
  refine (SecPlantedTransfer.mixTables_uniform sk E run).symm.trans ?_
  apply evalSPMF_bind_congr' _
  intro ordinary
  apply evalSPMF_bind_congr' _
  intro digest
  dsimp only [run]
  rw [SecPlantedTransfer.plantedReference_mix]

/-- Eager sampling of the monitored residual table preserves the bad event
    after averaging over the complete signing tape. -/
theorem blind_eager_event (a : V1Adversary) (Q : Nat)
    (E : List SecAdvance.Row → Finset Query)
    (covers : ∀ tape (high low : BlindCore.Table Address) (grinds : Address → BitVec 16 → BitVec 256),
      let params : BlindParameters := ⟨high, fun pos => SecFinalTransfer.selectPrefix (grinds pos),
        SecCoverage.history tape⟩
      SecTransfer.footprint ((simulateQ (SecBlindMemo.worldMonitor low)
        (blindExperiment a params tape Q)).run (fun _ => none, false)) ⊆ E tape) :
    Pr[blindBad | withSigningTape LIFETIME (blindLaw a Q)] =
      Pr[blindBad | withSigningTape LIFETIME (fun tape => blindLawPlantedEager (E tape) a Q tape)] := by
  have law : 𝒮[withSigningTape LIFETIME (blindLaw a Q)] =
      𝒮[withSigningTape LIFETIME (fun tape => blindLawPlantedEager (E tape) a Q tape)] := by
    unfold withSigningTape
    apply evalSPMF_bind_congr' _
    intro tape
    simp only [evalSPMF_map, blindLaw_planted_eager a Q tape (E tape) (covers tape)]
  rw [← probEvent_evalSPMF, law, probEvent_evalSPMF]

/-- A joint law with the two required marginals transfers the event bound
    once each successful supported sample forces a monitored bad event. -/
theorem planted_transfer_of_coupling (a : V1Adversary) (Q : Nat)
    (E : List SecAdvance.Row → Finset Query)
    (covers : ∀ tape (high low : BlindCore.Table Address) (grinds : Address → BitVec 16 → BitVec 256),
      let params : BlindParameters := ⟨high, fun pos => SecFinalTransfer.selectPrefix (grinds pos),
        SecCoverage.history tape⟩
      SecTransfer.footprint ((simulateQ (SecBlindMemo.worldMonitor low)
        (blindExperiment a params tape Q)).run (fun _ => none, false)) ⊆ E tape)
    (joint : ProbComp ((Bool × Nat) × (List SecAdvance.Row × MonitoredOutput)))
    (ideal : 𝒮[Prod.fst <$> joint] = 𝒮[mixedExperiment a])
    (blind : 𝒮[Prod.snd <$> joint] =
      𝒮[withSigningTape LIFETIME (fun tape => blindLawPlantedEager (E tape) a Q tape)])
    (wy : ∀ x ∈ support joint, x.1.1 = true ∧ x.1.2 ≤ Q → blindBad x.2) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | plantedExperiment a] ≤
      Pr[blindBad | withSigningTape LIFETIME (blindLaw a Q)] := by
  have lhs := congrArg (fun law => probEvent law (fun r : Bool × Nat => r.1 = true ∧ r.2 ≤ Q))
    ((planted_mixed_law a).trans ideal.symm)
  have rhs := congrArg (fun law => probEvent law blindBad) blind
  simp only [probEvent_evalSPMF, probEvent_map] at lhs rhs
  rw [lhs, blind_eager_event a Q E covers, ← rhs]
  exact probEvent_mono wy

end ShrincsGolfCandidate.V1.SecFinish

namespace ShrincsGolfCandidate.V1.SecFinish.AdaptiveTransfer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests
open Spec Extraction Digits SecPlantedTransfer
open Security (BlindState BlindParameters)
open SecBlindGame (Address)

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option exponentiation.threshold 512
set_option linter.constructorNameAsVariable false

structure Tables where
  queries : Finset Query
  all : SecPlanting.structuredQueries ⊆ queries
  key : SecretKey
  seeds : SecPlanting.Words SecPlanting.SeedSite
  rows : SecPlanting.Words Address
  grinds : Address → BitVec 16 → BitVec 256
  base : SecPlanting.Words queries

namespace Tables

def low (t : Tables) : BlindCore.Table Address :=
  SecFinalTransfer.lowLabels (SecFinalTransfer.seedOverride t.seeds) t.rows

def high (t : Tables) : BlindCore.Table Address := SecFinalTransfer.highLabels t.rows

def prefixes (t : Tables) (p : Address) : BlindCore.GrindPrefix :=
  SecFinalTransfer.selectPrefix (t.grinds p)

noncomputable def residual (t : Tables) : Hash := SecTransfer.extend t.queries ∅ t.base

noncomputable def planted (t : Tables) : Hash :=
  SecFinalTransfer.plantedReference t.queries t.all t.key t.seeds t.rows
    (SecFinalTransfer.restrictGrinds t.grinds) t.base

noncomputable def hash (t : Tables) (digest : SecAdvance.State) : Hash :=
  SecFinalTransfer.signedHash t.planted t.key digest

def params (t : Tables) (history : List SecCoverage.Fields) : BlindParameters :=
  ⟨t.high, t.prefixes, history⟩

theorem installed (t : Tables) : SecFinalTransfer.InstalledCircuit t.planted t.key t.low t.high :=
  SecFinalTransfer.plantedReference_installed t.queries t.all t.key t.seeds t.rows _ t.base

theorem hash_installed (t : Tables) (d : SecAdvance.State) :
    SecFinalTransfer.InstalledCircuit (t.hash d) t.key t.low t.high :=
  SecFinalTransfer.signedHash_installed t.installed

theorem installed_prefix (t : Tables) (tree : BitVec 64) (l : Fin 5) :
    SecFinalTransfer.InstalledPrefix t.planted l.val (leafAt tree l.val) (treeAt tree (l.val + 1))
      (childAt t.planted t.key tree l.val)
      (t.prefixes (SecBlindGame.grindPosition l.val (leafAt tree l.val) (treeAt tree (l.val + 1)))) := by
  exact SecFinalTransfer.plantedReference_prefix t.queries t.all t.key t.seeds t.rows
    (SecFinalTransfer.restrictGrinds t.grinds) t.base tree l

theorem prefix_answer (t : Tables) (p : Address) (c : BitVec 16) :
    (t.prefixes p).answer c = t.grinds p c := by
  unfold prefixes SecFinalTransfer.selectPrefix
  split <;> rfl

theorem hash_prefix (t : Tables) (d : SecAdvance.State) (tree : BitVec 64) (l : Fin 5) :
    SecFinalTransfer.InstalledPrefix (t.hash d) l.val (leafAt tree l.val) (treeAt tree (l.val + 1))
      (childAt (t.hash d) t.key tree l.val)
      (t.prefixes (SecBlindGame.grindPosition l.val (leafAt tree l.val) (treeAt tree (l.val + 1)))) :=
  signedHash_prefix t.installed d tree l _ (t.installed_prefix tree l)

theorem hash_public (t : Tables) (d : SecAdvance.State) (q : Query) (tag : tagOf q = 0) :
    t.hash d q = t.planted q := by
  apply SecFinalTransfer.signedHash_other
  · simp [tag]
  · intro m eq
    have ht := congrArg tagOf eq
    rw [tag, tagOf_reqPrfMsg] at ht
    contradiction

end Tables

private theorem grind_tag {q : Query} {input : SecBlindGame.GrindInput}
    (h : SecBlindGame.decodeGrind q = some input) : tagOf q = 0 := by
  cases hs : SecBlindGame.decodeGrindSite q with
  | none => rw [(SecBlindGame.decodeGrindSite_none q).mp hs] at h; contradiction
  | some site => rw [SecBlindGame.decodeGrindSite_sound hs, tagOf_reqWotsGrind]

theorem frameReads_hash (t : Tables) (d : SecAdvance.State) (trace : List Query)
    (seen : BlindCore.Record Address) :
    FrameReads (t.hash d) t.low trace seen ↔ FrameReads t.planted t.low trace seen := by
  constructor <;> intro reads q hq frame decoded hit
  · apply reads q hq frame decoded
    rwa [t.hash_public d q (SecBlindGame.decodeFrame_domain decoded).1]
  · apply reads q hq frame decoded
    rwa [t.hash_public d q (SecBlindGame.decodeFrame_domain decoded).1] at hit

theorem grindReads_hash (t : Tables) (d : SecAdvance.State) (trace : List Query) :
    GrindReads (t.hash d) t.low t.prefixes trace ↔ GrindReads t.planted t.low t.prefixes trace := by
  constructor <;> intro reads q hq input decoded
  · simpa only [t.hash_public d q (grind_tag decoded)] using reads q hq input decoded
  · simpa only [t.hash_public d q (grind_tag decoded)] using reads q hq input decoded

def CacheValid (t : Tables) (s : SecBlindGame.State Address) : Prop :=
  SecBlindGame.Coherent SecBlindGame.decodeFrame t.low t.residual s ∧
  ∀ q y input, s.cache q = some y → SecBlindGame.decodeGrind q = some input →
    y = t.planted q ∧ y.extractLsb' 0 128 ≠ (t.prefixes input.position).target

private theorem frame_no_grind {q : Query} {f : SecBlindGame.Frame Address}
    (frame : SecBlindGame.decodeFrame q = some f) : SecBlindGame.decodeGrind q = none := by
  apply (SecBlindGame.decodeGrindSite_none q).mp
  cases hs : SecBlindGame.decodeGrindSite q with
  | none => rfl
  | some i =>
    have wire := SecBlindGame.decodeGrindSite_sound hs
    exact ((SecBlindGame.decodeFrame_domain frame).2.1 (by rw [wire, kindOf_reqWotsGrind])).elim

private theorem request_cache_of_ne (t : Tables) (q r : Query) (ne : r ≠ q)
    (s : SecBlindGame.State Address) (out : BitVec 256 × SecBlindGame.State Address)
    (run : out ∈ support (SecBlindGame.request SecBlindGame.decodeFrame t.high q s)) :
    out.2.cache r = s.cache r := by
  have residual (target : Option Address)
      (run : out ∈ support (SecBlindGame.readResidual q target s)) :
      out.2.cache r = s.cache r := by
    cases target <;> simp only [SecBlindGame.readResidual, mem_support_bind_iff,
      mem_support_pure_iff] at run <;> obtain ⟨_, _, rfl⟩ := run <;>
      exact QueryCache.cacheQuery_of_ne _ _ ne
  cases cache : s.cache q with
  | some y =>
    simp only [SecBlindGame.request, cache, mem_support_pure_iff] at run
    subst out
    rfl
  | none =>
    cases decoded : SecBlindGame.decodeFrame q with
    | none => exact residual none (by simpa only [SecBlindGame.request, cache, decoded] using run)
    | some f =>
      cases inspection : SecBlindGame.inspect s.seen f.inputs with
      | known =>
        simp only [SecBlindGame.request, cache, decoded, inspection, mem_support_bind_iff,
          mem_support_pure_iff] at run
        obtain ⟨_, _, rfl⟩ := run
        rfl
      | different =>
        exact residual (some f.site) (by simpa only [SecBlindGame.request, cache, decoded, inspection] using run)
      | guess d x =>
        simp only [SecBlindGame.request, cache, decoded, inspection, mem_support_bind_iff] at run
        exact residual (some f.site) run.choose_spec.2

private theorem support_fixed {α : Type} (t : Tables) (p : Security.BlindProgram α)
    (m : BlindCore.Record Address × Bool)
    (out : α × (BlindCore.Record Address × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor t.low t.residual) p).run m)) :
    out.1 ∈ support p := by
  induction p using OracleComp.inductionOn generalizing m with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run ⊢
    rw [run]
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at run
    obtain ⟨z, _, tail⟩ := run
    rw [mem_support_bind_iff]
    exact ⟨z.1, by simp, ih z.1 z.2 tail⟩

private theorem frame_step (t : Tables) (q : Query) (s : SecBlindGame.State Address)
    (valid : CacheValid t s) (noGrind : SecBlindGame.decodeGrind q = none)
    (noSecret : ¬ Security.SecretRequest t.key q)
    (out : (BitVec 256 × SecBlindGame.State Address) × (BlindCore.Record Address × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor t.low t.residual)
      (SecBlindGame.request SecBlindGame.decodeFrame t.high q s)).run (s.seen, false)))
    (clear : out.2.2 = false) :
    out.1.1 = t.planted q ∧ out.2.1 = out.1.2.seen ∧ CacheValid t out.1.2 ∧
      RecordExtends s.seen out.1.2.seen ∧ FrameReads t.planted t.low [q] out.1.2.seen := by
  obtain ⟨answer, seen, coherent, extended, read⟩ :=
    request_clear t.low t.high t.residual q s valid.1 out run clear
  have same := SecFinalTransfer.plantedReference_public t.queries t.all t.key t.seeds t.rows
    (SecFinalTransfer.restrictGrinds t.grinds) t.base q
    ((SecBlindGame.decodeGrindSite_none q).mpr noGrind)
    (fun k l p a eq => noSecret (Or.inl ⟨k, l, p, a, eq⟩))
  change t.planted q = _ at same
  refine ⟨answer.trans same.symm, seen, ⟨coherent, ?_⟩, extended, ?_⟩
  · intro r y input cached decoded
    have ne : r ≠ q := by rintro rfl; rw [noGrind] at decoded; contradiction
    rw [request_cache_of_ne t q r ne s out.1 (support_fixed t _ _ out run)] at cached
    exact valid.2 r y input cached decoded
  · intro r hr
    rcases List.mem_singleton.mp hr with rfl
    rw [same]
    exact read _ List.mem_cons_self

attribute [local irreducible] SecFinalTransfer.selectPrefix SecFinalTransfer.plantedReference in
private theorem grind_step (t : Tables) (q : Query) (s : SecBlindGame.State Address)
    (valid : CacheValid t s) (input : SecBlindGame.GrindInput)
    (decoded : SecBlindGame.decodeGrind q = some input)
    (out : BitVec 256 × (BlindCore.Record Address × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor t.low t.residual)
      (SecBlindGame.grindRequest t.prefixes q input s)).run (s.seen, false)))
    (clear : out.2.2 = false) :
    let cache := if s.seen input.child = some input.payload ∧
        input.ctr.toNat ≤ (t.prefixes input.position).last.toNat then s.cache
      else s.cache.cacheQuery q out.1
    out.1 = t.planted q ∧ out.2.1 = s.seen ∧ CacheValid t {s with cache} ∧
      GrindReads t.planted t.low t.prefixes [q] := by
  cases hs : SecBlindGame.decodeGrindSite q with
  | none => rw [(SecBlindGame.decodeGrindSite_none q).mp hs] at decoded; contradiction
  | some pair =>
    rcases pair with ⟨i, claim⟩
    have same := Option.some.inj (decoded.symm.trans (SecBlindGame.decodeGrind_of_site hs))
    subst input
    let pos := SecBlindGame.grindPosition i.1.1.val i.1.2.1.val i.1.2.2
    let child := SecBlindGame.grindChild i.1.1.val i.1.2.1.val i.1.2.2
    let pre := t.prefixes pos
    have answered : out.1 = t.planted q :=
      SecFinalTransfer.planted_grind_reply t.queries t.all t.key t.seeds t.rows _ t.base
        q i claim hs s valid.1.seen (fun y hy => (valid.2 q y _ hy decoded).1) out run clear
    obtain ⟨seen, residual⟩ := grind_clear_cache t.low t.residual s.seen pre child q
      (packNode claim) i.2 (s.cache q)
      (fun y hy => ⟨valid.1.cache q y hy, (valid.2 q y _ hy decoded).2⟩) out run clear
    change out.2.1 = s.seen at seen
    let usePlant := s.seen child = some (packNode claim) ∧ i.2.toNat ≤ pre.last.toNat
    have facts : usePlant →
        packNode claim = t.low child ∧ i.2.toNat ≤ pre.last.toNat ∧ t.planted q = pre.answer i.2 := by
      intro used
      have payload := valid.1.seen child _ used.1
      have canonical : claim = SecFinalTransfer.grindChildLabel t.low i.1 := by
        simpa only [SecFinalTransfer.grindChildLabel, unpackNode_packNode] using
          congrArg unpackNode payload
      refine ⟨payload, used.2, ?_⟩
      have eq := SecFinalTransfer.plantedReference_grind t.queries t.all t.key t.seeds t.rows
        (SecFinalTransfer.restrictGrinds t.grinds) t.base q i claim hs
      change t.planted q = _ at eq
      rw [if_pos ⟨canonical, used.2⟩] at eq
      have row : t.planted q = t.grinds pos i.2 := eq
      rw [show pre = t.prefixes pos from rfl, t.prefix_answer]
      exact row
    refine ⟨answered, seen, ?_, ?_⟩
    · change CacheValid t {s with cache := if usePlant then s.cache else s.cache.cacheQuery q out.1}
      by_cases used : usePlant
      · simpa only [if_pos used] using valid
      · rw [if_neg used]
        refine ⟨⟨valid.1.seen, ?_, ?_⟩, ?_⟩
        · intro r y cached
          change s.cache.cacheQuery q out.1 r = some y at cached
          by_cases eq : r = q
          · subst r
            rw [QueryCache.cacheQuery_self, Option.some.injEq] at cached
            exact cached.symm.trans (residual used).1
          · rw [QueryCache.cacheQuery_of_ne _ _ eq] at cached
            exact valid.1.cache r y cached
        · intro r y f cached frame
          change s.cache.cacheQuery q out.1 r = some y at cached
          have ne : r ≠ q := by
            rintro rfl
            rw [frame_no_grind frame] at decoded
            contradiction
          rw [QueryCache.cacheQuery_of_ne _ _ ne] at cached
          exact valid.1.separated r y f cached frame
        · intro r y j cached hj
          change s.cache.cacheQuery q out.1 r = some y at cached
          by_cases eq : r = q
          · subst r
            have he := Option.some.inj (decoded.symm.trans hj)
            subst j
            rw [QueryCache.cacheQuery_self, Option.some.injEq] at cached
            exact ⟨cached.symm.trans answered, cached ▸ (residual used).2⟩
          · rw [QueryCache.cacheQuery_of_ne _ _ eq] at cached
            exact valid.2 r y j cached hj
    · intro r hr j hj
      rcases List.mem_singleton.mp hr with rfl
      have he := Option.some.inj (decoded.symm.trans hj)
      subst j
      dsimp only
      intro hit
      by_cases used : usePlant
      · exact facts used
      · exact ((residual used).2 (answered ▸ hit)).elim

open private decodeFrame_layout layoutDecode_some address_injective publicLayout
  fields_hdr slot word node hdr_fields from ShrincsGolfCandidate.V1.SecBlindGame

private theorem site_tag (hdr tree : BitVec 64) :
    ((SecBlindGame.address hdr tree).extractLsb' 0 2).toNat = hdr.toNat % 4 := by
  simp only [SecBlindGame.address, BitVec.extractLsb'_append_eq_of_add_le
    (by decide : 0 + 2 ≤ 64), BitVec.extractLsb'_toNat, Nat.shiftRight_zero]

private theorem secret_tag (kind l pair : Nat) (tree : BitVec 64) (high : Bool) :
    ((SecBlindGame.secretAddress kind l pair tree high).extractLsb' 0 2).toNat = 1 := by
  simp only [SecBlindGame.secretAddress, SecBlindGame.address, BitVec.extractLsb'_append_eq_of_add_le
    (by decide : 0 + 2 ≤ 64), BitVec.extractLsb'_or]
  cases high <;>
    simp only [Bool.false_eq_true, if_false, if_true,
      show (1#64 <<< 63).extractLsb' 0 2 = 0#2 from rfl,
      show (0#64).extractLsb' 0 2 = 0#2 from rfl, BitVec.or_zero,
      w0PrfSecret, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero] <;> omega

private theorem public_tag (kind a b c d : Nat) (tree : BitVec 64) :
    ((SecBlindGame.address (w0Hdr 0 kind a b c d) tree).extractLsb' 0 2).toNat = 0 := by
  simp only [site_tag, w0Hdr, BitVec.toNat_ofNat]
  omega

private theorem wots_frame_parent {q : Query} {f : SecBlindGame.Frame Address}
    (decoded : SecBlindGame.decodeFrame q = some f)
    (l lf c j : Nat) (tree : BitVec 64)
    (hl : l < 256) (hf : lf < 256) (hc : c < 256) (hj : j < 65536)
    (site : f.site = SecBlindGame.wotsAt l lf c j tree) :
    ∃ x, (SecBlindGame.chainAt l lf c j tree, x) ∈ f.inputs := by
  rw [decodeFrame_layout] at decoded
  obtain ⟨lay, layout, _, rfl⟩ := layoutDecode_some decoded
  have eq : SecBlindGame.address (word0Of q) (word q 1) =
      SecBlindGame.address (w0Hdr 0 1 l lf c j) tree := site
  obtain ⟨hdr, ht⟩ := address_injective eq
  have htag : (word0Of q).toNat % 4 = 0 := by
    rw [hdr]
    exact (site_tag _ tree).symm.trans (public_tag 1 l lf c j tree)
  have hkind : (word0Of q).toNat / 4 % 64 = 1 := by
    rw [hdr]
    exact (hdr_fields 1 l lf c j (by decide)).1
  obtain ⟨a, b, cc, d⟩ := fields_hdr q 1 l lf c j hdr hl hf hc hj
  simp only [slot] at a b cc d
  simp only [publicLayout, htag, ne_eq, not_true_eq_false, if_false, hkind, a, b, cc, d, ht,
    Option.some.injEq] at layout
  subst lay
  exact ⟨packNode (node q 2), List.mem_map.mpr ⟨(0 : Fin 1), List.mem_finRange _, rfl⟩⟩

private theorem secret_fields (kind l p : Nat) (high : Bool) :
    let hdr := w0PrfSecret kind l p ||| (if high then (1#64 <<< 63) else 0#64)
    (hdr.extractLsb' 0 56).toNat =
      1 + 256 * (kind % 256) + 65536 * (l % 256) + 16777216 * (p % 4294967296) ∧
      (hdr.extractLsb' 63 1).toNat = high.toNat := by
  dsimp only
  simp only [BitVec.extractLsb'_or]
  have low : (w0PrfSecret kind l p).extractLsb' 0 56 =
      BitVec.ofNat 56 (1 + 256 * (kind % 256) + 65536 * (l % 256) +
        16777216 * (p % 4294967296)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [w0PrfSecret, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
    omega
  have top : (w0PrfSecret kind l p).extractLsb' 63 1 = 0#1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [w0PrfSecret, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  have value : (BitVec.ofNat 56 (1 + 256 * (kind % 256) + 65536 * (l % 256) +
      16777216 * (p % 4294967296))).toNat =
      1 + 256 * (kind % 256) + 65536 * (l % 256) + 16777216 * (p % 4294967296) := by
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    omega
  rw [low, top]
  cases high <;> simp only [Bool.false_eq_true, if_false, if_true,
    show (1#64 <<< 63).extractLsb' 0 56 = 0#56 from rfl,
    show (1#64 <<< 63).extractLsb' 63 1 = 1#1 from rfl,
    show (0#64).extractLsb' 0 56 = 0#56 from rfl,
    show (0#64).extractLsb' 63 1 = 0#1 from rfl,
    BitVec.zero_or, BitVec.or_zero, value, true_and] <;> rfl

private theorem secret_components {kind l p kind' l' p' : Nat} {tree tree' : BitVec 64}
    {high high' : Bool} (hk : kind < 256) (hk' : kind' < 256) (hl : l < 256) (hl' : l' < 256)
    (hp : p < 4294967296) (hp' : p' < 4294967296)
    (eq : SecBlindGame.secretAddress kind l p tree high =
      SecBlindGame.secretAddress kind' l' p' tree' high') :
    kind = kind' ∧ l = l' ∧ p = p' ∧ tree = tree' ∧ high = high' := by
  obtain ⟨hdr, ht⟩ := address_injective eq
  have a := (secret_fields kind l p high).1
  have b := (secret_fields kind' l' p' high').1
  have c := (secret_fields kind l p high).2
  have d := (secret_fields kind' l' p' high').2
  change (w0PrfSecret kind l p ||| (if high then (1#64 <<< 63) else 0#64)) =
    (w0PrfSecret kind' l' p' ||| (if high' then (1#64 <<< 63) else 0#64)) at hdr
  rw [hdr] at a c
  simp only [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hl',
    Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hp'] at a b
  refine ⟨by omega, by omega, by omega, ht, ?_⟩
  have same := c.symm.trans d
  cases high <;> cases high'
  · rfl
  · have impossible : (0 : Nat) = 1 := same
    contradiction
  · have impossible : (1 : Nat) = 0 := same
    contradiction
  · rfl

private theorem wots_components {l f c j l' f' c' j' : Nat} {tree tree' : BitVec 64}
    (hl : l < 256) (hf : f < 256) (hc : c < 256) (hj : j < 65536)
    (hl' : l' < 256) (hf' : f' < 256) (hc' : c' < 256) (hj' : j' < 65536)
    (eq : SecBlindGame.wotsAt l f c j tree = SecBlindGame.wotsAt l' f' c' j' tree') :
    l = l' ∧ f = f' ∧ c = c' ∧ j = j' ∧ tree = tree' := by
  obtain ⟨head, ht⟩ := address_injective eq
  have hn := congrArg BitVec.toNat head
  change (w0Hdr 0 1 l f c j).toNat = (w0Hdr 0 1 l' f' c' j').toNat at hn
  simp only [w0Hdr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hf,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hl', Nat.mod_eq_of_lt hf',
    Nat.mod_eq_of_lt hc', Nat.mod_eq_of_lt hj'] at hn
  exact ⟨by omega, by omega, by omega, by omega, ht⟩

private theorem max_digit (c : Fin 21) : digitMax c ≤ 127 := by
  unfold digitMax
  split <;> omega

private theorem same_parity {i j : Nat} (h : (i % 2 == 1) = (j % 2 == 1)) :
    i % 2 = j % 2 := by
  by_cases a : i % 2 = 1 <;> by_cases b : j % 2 = 1
  · exact a.trans b.symm
  · simp [a, b] at h
  · simp [a, b] at h
  · omega

private theorem fors_address_components {k k' : Fin 9} {i i' : Nat} {tree tree' : BitVec 64}
    (hi : i < 65536) (hi' : i' < 65536)
    (eq : SecBlindGame.forsSecretAt k.val i tree = SecBlindGame.forsSecretAt k'.val i' tree') :
    k = k' ∧ i = i' ∧ tree = tree' := by
  obtain ⟨_, layer, pair, ht, high⟩ := secret_components (kind := 1) (kind' := 1)
    (by decide) (by decide) (k.isLt.trans (by decide)) (k'.isLt.trans (by decide)) (by omega) (by omega) eq
  have parity := same_parity high
  exact ⟨Fin.ext layer, by omega, ht⟩

private def Exposure (t : Tables) (history : List (BitVec 256)) (a : Address) : Prop :=
  (∀ tree (k : Fin 9) i, i < 65536 → a = SecBlindGame.forsSecretAt k.val i tree →
    ∃ d ∈ history, (parseDigest d).1 = tree ∧ (parseDigest d).2 k = i) ∧
  (∀ tree (l : Fin 5) (c : Fin 21) i, i < digitMax c →
    a = SecBlindGame.chainAt l.val (leafAt tree l.val) c.val i (treeAt tree (l.val + 1)) →
    ∃ g, Security.signingGrindResult (t.params []) tree l = some g ∧
      extractDigit g.2.1 g.2.2 c ≤ i)

private theorem exposure_frame (t : Tables) (history : List (BitVec 256))
    (q : Query) (frame : SecBlindGame.Frame Address) (decoded : SecBlindGame.decodeFrame q = some frame)
    (allowed : ∀ p ∈ frame.inputs, Exposure t history p.1) : Exposure t history frame.site := by
  have tag := congrArg BitVec.toNat (SecBlindGame.decodeFrame_domain decoded).2.2
  change (frame.site.extractLsb' 0 2).toNat = 0 at tag
  constructor
  · intro tree k i hi eq
    rw [eq, SecBlindGame.forsSecretAt, secret_tag] at tag
    contradiction
  · intro tree l c i hi eq
    cases i with
    | zero =>
      rw [eq, SecBlindGame.chainAt, if_pos rfl, secret_tag] at tag
      contradiction
    | succ i =>
      have site : frame.site = SecBlindGame.wotsAt l.val (leafAt tree l.val) c.val i
          (treeAt tree (l.val + 1)) := by
        simpa only [SecBlindGame.chainAt, Nat.succ_ne_zero, if_false, Nat.succ_sub_one] using eq
      obtain ⟨x, hx⟩ := wots_frame_parent decoded l.val (leafAt tree l.val) c.val i
        (treeAt tree (l.val + 1)) (l.isLt.trans (by decide)) (SecFinalTransfer.leafAt_lt tree l.val)
        (c.isLt.trans (by decide)) (by have := max_digit c; omega) site
      obtain ⟨g, found, le⟩ := (allowed _ hx).2 tree l c i (by omega) rfl
      exact ⟨g, found, by omega⟩

private theorem chain_tag (l lf c i : Nat) (tree : BitVec 64) :
    ((SecBlindGame.chainAt l lf c i tree).extractLsb' 0 2).toNat = if i = 0 then 1 else 0 := by
  unfold SecBlindGame.chainAt
  split
  · exact secret_tag .. 
  · exact public_tag 1 l lf c (i - 1) tree

private theorem chain_components {l f c i l' f' c' i' : Nat} {tree tree' : BitVec 64}
    (hl : l < 256) (hf : f < 256) (hc : c < 21) (hi : i ≤ 127)
    (hl' : l' < 256) (hf' : f' < 256) (hc' : c' < 21) (hi' : i' ≤ 127)
    (eq : SecBlindGame.chainAt l f c i tree = SecBlindGame.chainAt l' f' c' i' tree') :
    l = l' ∧ f = f' ∧ c = c' ∧ i = i' ∧ tree = tree' := by
  have tags := congrArg (fun a : Address => (a.extractLsb' 0 2).toNat) eq
  simp only [chain_tag] at tags
  by_cases zero : i = 0
  · have zero' : i' = 0 := by by_contra hn; simp [zero, hn] at tags
    subst i
    subst i'
    simp only [SecBlindGame.chainAt, if_true] at eq
    obtain ⟨_, layer, pair, ht, half⟩ := secret_components (kind := 0) (kind' := 0)
      (by decide) (by decide) hl hl' (by omega) (by omega) eq
    have parity := same_parity half
    exact ⟨layer, by omega, by omega, rfl, ht⟩
  · have nz' : i' ≠ 0 := by rintro rfl; simp [zero] at tags
    simp only [SecBlindGame.chainAt, if_neg zero, if_neg nz'] at eq
    obtain ⟨layer, leaf, chain, counter, ht⟩ := wots_components hl hf (by omega) (by omega)
      hl' hf' (by omega) (by omega) eq
    exact ⟨layer, leaf, chain, by omega, ht⟩

private theorem chain_ne_fors (l f c i : Nat) (tree : BitVec 64)
    (k : Fin 9) (j : Nat) (tree' : BitVec 64)
    (hl : l < 256) (hf : f < 256) (hc : c < 21) (hj : j < 65536) :
    SecBlindGame.chainAt l f c i tree ≠ SecBlindGame.forsSecretAt k.val j tree' := by
  intro eq
  by_cases hz : i = 0
  · subst i
    simp only [SecBlindGame.chainAt, SecBlindGame.forsSecretAt, if_true] at eq
    have cross := (secret_components (kind := 0) (kind' := 1) (by decide) (by decide)
      hl (k.isLt.trans (by decide)) (by omega) (by omega) eq).1
    contradiction
  · have tags := congrArg (fun a : Address => (a.extractLsb' 0 2).toNat) eq
    simp only [chain_tag, if_neg hz, SecBlindGame.forsSecretAt, secret_tag] at tags
    contradiction

private def publicKind (a : Address) : Nat := (a.extractLsb' 0 64).toNat / 4 % 64

private theorem address_kind (hdr tree : BitVec 64) :
    publicKind (SecBlindGame.address hdr tree) = hdr.toNat / 4 % 64 := by
  simp only [publicKind, SecBlindGame.address, BitVec.extractLsb'_append_eq_of_add_le
    (by decide : 0 + 64 ≤ 64), BitVec.extractLsb'_eq_self]

private theorem ordinary_exposure (t : Tables) (history : List (BitVec 256)) (a : Address)
    (tag : (a.extractLsb' 0 2).toNat = 0) (kind : publicKind a ≠ 1) :
    Exposure t history a := by
  constructor
  · intro tree k i hi eq
    rw [eq, SecBlindGame.forsSecretAt, secret_tag] at tag
    contradiction
  · intro tree l c i hi eq
    by_cases zero : i = 0
    · rw [eq, chain_tag, if_pos zero] at tag
      contradiction
    · rw [eq, SecBlindGame.chainAt, if_neg zero, SecBlindGame.wotsAt, address_kind,
        (hdr_fields 1 l.val (leafAt tree l.val) c.val (i - 1) (by decide)).1] at kind
      exact (kind rfl).elim

private theorem xmss_exposure (t : Tables) (history : List (BitVec 256))
    (l height p : Nat) (tree : BitVec 64) :
    Exposure t history (SecBlindGame.xmssAt l height p tree) :=
  ordinary_exposure t history _ (public_tag 4 l height p 0 tree)
    (by rw [SecBlindGame.xmssAt, address_kind, (hdr_fields 4 l height p 0 (by decide)).1]; decide)

private theorem fors_auth_exposure (t : Tables) (history : List (BitVec 256))
    (k i j : Nat) (tree : BitVec 64) :
    Exposure t history (SecBlindGame.forsAuthAt k i j tree) := by
  unfold SecBlindGame.forsAuthAt
  split
  · apply ordinary_exposure t history
    · simp only [SecBlindGame.forsLeafAt, site_tag, w0ForsLeaf, BitVec.toNat_ofNat]
      omega
    · simp only [SecBlindGame.forsLeafAt, address_kind, w0ForsLeaf, BitVec.toNat_ofNat]
      omega
  · apply ordinary_exposure t history
    · simp only [SecBlindGame.forsAt, site_tag, w0ForsNode, BitVec.toNat_ofNat]
      omega
    · simp only [SecBlindGame.forsAt, address_kind, w0ForsNode, BitVec.toNat_ofNat]
      omega

private theorem xmss_auth_exposure (t : Tables) (history : List (BitVec 256))
    (l f j : Nat) (tree : BitVec 64) :
    Exposure t history (SecBlindGame.xmssAuthAt l f j tree) := by
  unfold SecBlindGame.xmssAuthAt
  split
  · apply ordinary_exposure t history
    · exact public_tag 2 l _ 0 0 tree
    · rw [SecBlindGame.xmssLeafAt, address_kind, (hdr_fields 2 l _ 0 0 (by decide)).1]
      decide
  · exact xmss_exposure t history l j _ tree

private theorem fors_receipt_exposure (t : Tables) (history : List (BitVec 256))
    (d : BitVec 256) (mem : d ∈ history) (k : Fin 9) :
    Exposure t history (SecBlindGame.forsSecretAt k.val ((parseDigest d).2 k) (parseDigest d).1) := by
  constructor
  · intro tree k' i hi eq
    obtain ⟨same, index, addr⟩ := fors_address_components (SecFinalTransfer.forsIndex_lt d k) hi eq
    exact ⟨d, mem, addr, by rwa [← same]⟩
  · intro tree l c i hi eq
    exact (chain_ne_fors _ _ _ _ _ k _ _ (l.isLt.trans (by decide))
      (SecFinalTransfer.leafAt_lt tree l.val) c.isLt (SecFinalTransfer.forsIndex_lt d k) eq.symm).elim

attribute [local irreducible] SecFinalTransfer.selectPrefix SecFinalTransfer.plantedReference
  parseDigest encodeSig SecBlindGame.signReceipt Security.grindSuccess

private theorem chain_receipt_exposure (t : Tables) (history : List (BitVec 256))
    (tree : BitVec 64) (l : Fin 5) (g : BitVec 16 × Node)
    (found : Security.signingGrindResult (t.params []) tree l = some g) (c : Fin 21) :
    Exposure t history (SecBlindGame.chainAt l.val (leafAt tree l.val) c.val
      (extractDigit g.2.1 g.2.2 c) (treeAt tree (l.val + 1))) := by
  constructor
  · intro tree' k i hi eq
    exact (chain_ne_fors _ _ _ _ _ k _ _ (l.isLt.trans (by decide)) (SecFinalTransfer.leafAt_lt tree l.val)
      c.isLt hi eq).elim
  · intro tree' l' c' i hi eq
    have hd := (extractDigit_le_max g.2.1 g.2.2 c).trans (max_digit c)
    obtain ⟨layer, leaf, chain, step, addr⟩ := chain_components
      (l.isLt.trans (by decide)) (SecFinalTransfer.leafAt_lt tree l.val) c.isLt hd
      (l'.isLt.trans (by decide)) (SecFinalTransfer.leafAt_lt tree' l'.val) c'.isLt
      ((Nat.le_of_lt hi).trans (max_digit c')) eq
    have he : l = l' := Fin.ext layer
    have ce : c = c' := Fin.ext chain
    subst l'
    subst c'
    have same : Security.signingGrind (t.params []) tree l = Security.signingGrind (t.params []) tree' l :=
      congrArg t.prefixes (congrArg₂ (SecBlindGame.grindPosition l.val) leaf addr)
    refine ⟨g, ?_, by omega⟩
    unfold Security.signingGrindResult at *
    rw [← same]
    exact found

private theorem reply_exposure (t : Tables) (history : List (BitVec 256)) (fields : List SecCoverage.Fields)
    (r : SecAdvance.Row) (mem : r.2 ∈ history) :
    SecBlindGame.ReceiptWithin (Exposure t history) (Security.blindReply (t.params fields) r) := by
  classical
  let tree := (parseDigest r.2).1
  let gs (l : Fin 5) : BitVec 16 × Node :=
    let p := Security.signingGrind (t.params fields) tree l
    (p.last, loNode (p.answer p.last))
  by_cases good : ∀ l : Fin 5, Security.grindSuccess (Security.signingGrind (t.params fields) tree l)
  · have eq : Security.blindReply (t.params fields) r =
        (fun sig => some (encodeSig sig)) <$> SecBlindGame.signReceipt (loNode r.1) r.2 gs := by
      unfold Security.blindReply
      exact if_pos good
    rw [eq, map_eq_pure_bind]
    refine SecBlindGame.receiptWithin_bind _ _ _ ?_ (fun _ => SecBlindGame.receiptWithin_pure _ _)
    apply SecBlindGame.signReceipt_within
    · exact fun k => fors_receipt_exposure t history r.2 mem k
    · exact fun k j => fors_auth_exposure t history k.val _ j.val _
    · intro l c
      apply chain_receipt_exposure
      unfold Security.signingGrindResult
      exact if_pos (good l)
    · exact fun l j => xmss_auth_exposure t history l.val _ j.val _
  · have eq : Security.blindReply (t.params fields) r = pure none := by
      unfold Security.blindReply
      exact if_neg good
    rw [eq]
    exact SecBlindGame.receiptWithin_pure _ _

private theorem reply_history (t : Tables) (fields : List SecCoverage.Fields) (r : SecAdvance.Row) :
    Security.blindReply (t.params fields) r = Security.blindReply (t.params []) r := by
  unfold Security.blindReply
  rfl

attribute [local irreducible] Security.blindReply Security.signingCost

private noncomputable def monitor {α : Type} (t : Tables) (p : Security.BlindProgram α)
    (s : BlindCore.Record Address × Bool) : ProbComp (α × (BlindCore.Record Address × Bool)) :=
  (simulateQ (BlindCore.fixedMonitor t.low t.residual) p).run s

private theorem monitor_bind {α β : Type} (t : Tables) (p : Security.BlindProgram α)
    (k : α → Security.BlindProgram β) (s : BlindCore.Record Address × Bool) :
    monitor t (p >>= k) s = monitor t p s >>= fun x => monitor t (k x.1) x.2 := by
  simp only [monitor, simulateQ_bind, StateT.run_bind]

private theorem monitor_pure {α : Type} (t : Tables) (x : α)
    (s : BlindCore.Record Address × Bool) : monitor t (pure x) s = pure (x, s) := by
  simp only [monitor, simulateQ_pure, StateT.run_pure]

private theorem monitor_coins {α : Type} (t : Tables) (p : ProbComp α)
    (m : BlindCore.Record Address × Bool) :
    monitor t (Security.coins p) m = (fun x => (x, m)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind q k ih =>
    simp only [Security.coins, simulateQ_bind, simulateQ_spec_query, monitor_bind, map_bind]
    change ((fun x => (x, m)) <$> query (spec := unifSpec) q) >>= _ = _
    rw [bind_map_left]
    exact bind_congr fun x => ih x

private theorem monitor_sticky {α : Type} (t : Tables) (p : Security.BlindProgram α)
    (seen : BlindCore.Record Address) (z : α × (BlindCore.Record Address × Bool))
    (run : z ∈ support (monitor t p (seen, true))) : z.2.2 = true := by
  induction p using OracleComp.inductionOn generalizing seen with
  | pure x =>
    rw [monitor_pure, mem_support_pure_iff] at run
    rw [run]
  | query_bind q k ih =>
    rw [monitor, run_simulateQ_query_bind, mem_support_bind_iff] at run
    obtain ⟨step, head, tail⟩ := run
    have sticky : step.2.2 = true := by
      rcases q with (⟨coin | raw⟩ | (access | guess)) | ⟨test, target⟩
      · change step ∈ support ((fun x => (x, seen, true)) <$> query (spec := unifSpec) coin) at head
        rw [support_map] at head
        obtain ⟨_, _, rfl⟩ := head
        rfl
      all_goals
        simp only [BlindCore.fixedMonitor, BlindCore.records, StateT.run, Bool.true_or,
          mem_support_pure_iff] at head
        rw [head]
    rcases step with ⟨value, record, flag⟩
    change flag = true at sticky
    subst flag
    exact ih value record tail

private theorem monitor_disclose {α : Type} (t : Tables) (p : OracleComp SecBlindGame.ReceiptSpec α)
    (s : BlindState) (was : Bool) (valid : CacheValid t s.circuit)
    (history : List (BitVec 256)) (authorized : SecBlindGame.ReceiptWithin (Exposure t history) p)
    (within : SecBlindGame.Within (Exposure t history) s.circuit) :
    ∃ c : SecBlindGame.State Address, CacheValid t c ∧
      RecordExtends s.circuit.seen c.seen ∧ SecBlindGame.Within (Exposure t history) c ∧
      monitor t (Security.disclose p s) (s.circuit.seen, was) =
        pure ((evalWithAnswerFn t.low p, {s with circuit := c}), c.seen, was) := by
  obtain ⟨c, same, sound, effect⟩ :=
    SecFinalTransfer.receipt_run_fixed t.low t.residual p s.circuit was
  have ran : ((evalWithAnswerFn t.low p, c), c.seen, was) ∈ support
      (monitor t ((simulateQ SecBlindGame.receiptOracle p).run s.circuit) (s.circuit.seen, was)) := by
    rw [monitor, effect, mem_support_pure_iff]
  have extension := receipt_extends t.low t.residual p s.circuit was valid.1.seen _ ran
  have exposed := SecBlindGame.receipt_preserves_within _ p authorized s.circuit within _
    (support_fixed t _ _ _ ran)
  refine ⟨c, ⟨⟨sound valid.1.seen, ?_, ?_⟩, ?_⟩, extension, exposed, ?_⟩
  · intro q y hy
    exact valid.1.cache q y (same ▸ hy)
  · intro q y f hy hf
    exact valid.1.separated q y f (same ▸ hy) hf
  · intro q y input hy hd
    exact valid.2 q y input (same ▸ hy) hd
  · rw [Security.disclose, monitor_bind]
    simp only [monitor, effect, pure_bind, simulateQ_pure, StateT.run_pure]

private theorem frame_reads_cons {h : Hash} {low : BlindCore.Table Address}
    {trace : List Query} {seen : BlindCore.Record Address} {q : Query}
    (head : FrameReads h low [q] seen) (tail : FrameReads h low trace seen) :
    FrameReads h low (q :: trace) seen := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact head _ List.mem_cons_self
  · exact tail _ hr

private theorem grind_reads_cons {h : Hash} {low : BlindCore.Table Address}
    {prefixes : Address → BlindCore.GrindPrefix} {trace : List Query} {q : Query}
    (head : GrindReads h low prefixes [q]) (tail : GrindReads h low prefixes trace) :
    GrindReads h low prefixes (q :: trace) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact head _ List.mem_cons_self
  · exact tail _ hr

private theorem frames_ignore {h : Hash} {low : BlindCore.Table Address}
    {seen : BlindCore.Record Address} {q : Query}
    (empty : SecBlindGame.decodeFrame q = none) : FrameReads h low [q] seen := by
  intro r hr frame hf
  rcases List.mem_singleton.mp hr with rfl
  rw [empty] at hf
  contradiction

private theorem grinds_ignore {h : Hash} {low : BlindCore.Table Address}
    {prefixes : Address → BlindCore.GrindPrefix} {q : Query}
    (empty : SecBlindGame.decodeGrind q = none) : GrindReads h low prefixes [q] := by
  intro r hr input hf
  rcases List.mem_singleton.mp hr with rfl
  rw [empty] at hf
  contradiction

private theorem no_frame_nonzero {q : Query} (tag : tagOf q ≠ 0) : SecBlindGame.decodeFrame q = none := by
  rw [SecBlindGame.decodeFrame, if_pos tag]

private theorem no_grind_nonzero {q : Query} (tag : tagOf q ≠ 0) : SecBlindGame.decodeGrind q = none := by
  unfold SecBlindGame.decodeGrind
  simp only [tag, false_and, if_false]

private def SignedAt (t : Tables) (history : List (BitVec 256)) (s : BlindState) : Prop :=
  ∀ m r, s.digests.signed m = some r →
    r.2 ∈ history ∧ ∃ e ∈ s.log, e.1 = m ∧ e.2 = evalWithAnswerFn t.low (Security.blindReply (t.params []) r)

private structure Valid (t : Tables) (history : List (BitVec 256)) (s : BlindState) : Prop where
  cache : CacheValid t s.circuit
  frames : FrameReads t.planted t.low s.trace s.circuit.seen
  grinds : GrindReads t.planted t.low t.prefixes s.trace
  within : SecBlindGame.Within (Exposure t history) s.circuit
  coherent : SecAdvance.Coherent s.digests
  tags : ∀ q y, s.digests.cache q = some y → tagOf q = 3
  traceDigest : ∀ q ∈ s.trace, tagOf q = 3 → ∃ y, s.digests.cache q = some y
  signed : SignedAt t history s
  tape : ∀ r ∈ s.tape, r.2 ∈ history
  tapeEnough : LIFETIME ≤ s.log.length + s.tape.length

private theorem valid_initial (t : Tables) (tape : List SecAdvance.Row) (Q : Nat)
    (len : tape.length = LIFETIME) :
    Valid t (tape.map Prod.snd) (Security.initialBlind tape Q) := by
  refine ⟨⟨SecBlindGame.initial_coherent _ _ _, ?_⟩, ?_, ?_, ?_,
    SecAdvance.initial_coherent, ?_, ?_, ?_, ?_, ?_⟩
  · intro q y input hy _
    change (∅ : QueryCache HashSpec) q = some y at hy
    simp at hy
  · intro q hq
    cases hq
  · intro q hq
    cases hq
  · intro a ha
    exact (ha rfl).elim
  · intro q y hr
    nomatch hr
  · intro q hq
    cases hq
  · intro m r hr
    nomatch hr
  · intro r hr
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
  · simpa only [Security.initialBlind, List.length_nil, Nat.zero_add] using len.ge

private theorem raw_signed (d : SecAdvance.State) (q : Query) (out : BitVec 256 × SecAdvance.State)
    (ran : out ∈ support (SecAdvance.raw q d)) : out.2.signed = d.signed := by
  rw [SecAdvance.raw, support_map] at ran
  obtain ⟨_, _, rfl⟩ := ran
  rfl

private theorem cache_tags_raw (d : SecAdvance.State) (q : Query) (tag : tagOf q = 3)
    (out : BitVec 256 × SecAdvance.State) (ran : out ∈ support (SecAdvance.raw q d))
    (tags : ∀ r y, d.cache r = some y → tagOf r = 3) :
    ∀ r y, out.2.cache r = some y → tagOf r = 3 := by
  rw [SecAdvance.raw, support_map] at ran
  obtain ⟨⟨value, cache⟩, run, rfl⟩ := ran
  rw [randomOracle.run_eq] at run
  cases hq : d.cache q with
  | some x =>
    simp only [hq, mem_support_pure_iff] at run
    cases run
    exact tags
  | none =>
    simp only [hq, mem_support_bind_iff, mem_support_pure_iff] at run
    obtain ⟨y, _, eq⟩ := run
    cases eq
    intro r w hit
    by_cases same : r = q
    · exact same ▸ tag
    · change d.cache.cacheQuery q value r = some w at hit
      rw [QueryCache.cacheQuery_of_ne _ _ same] at hit
      exact tags r w hit

private theorem cache_tags_sign (d : SecAdvance.State) (m : Message) (tape : List SecAdvance.Row)
    (out : SecAdvance.Row × SecAdvance.State × List SecAdvance.Row)
    (ran : out ∈ support (SecAdvance.signFrom d m tape))
    (tags : ∀ r y, d.cache r = some y → tagOf r = 3) :
    ∀ r y, out.2.1.cache r = some y → tagOf r = 3 := by
  have installed (row : SecAdvance.Row) (r : Query) (y : BitVec 256)
      (hit : (SecAdvance.install d m row).cache r = some y) : tagOf r = 3 := by
    by_cases same : r = SecAdvance.digestQuery m row
    · rw [same]
      exact tagOf_reqHMsg .. 
    · change d.cache.cacheQuery (SecAdvance.digestQuery m row) row.2 r = some y at hit
      rw [QueryCache.cacheQuery_of_ne _ _ same] at hit
      exact tags _ _ hit
  cases hm : d.signed m with
  | some row =>
    simp only [SecAdvance.signFrom, hm, mem_support_pure_iff] at ran
    subst out
    exact tags
  | none =>
    cases tape with
    | nil =>
      simp only [SecAdvance.signFrom, hm, support_map] at ran
      obtain ⟨row, _, rfl⟩ := ran
      exact installed row
    | cons row rest =>
      simp only [SecAdvance.signFrom, hm, mem_support_pure_iff] at ran
      subst out
      exact installed row

private theorem cache_domain_sign (d : SecAdvance.State) (m : Message) (tape : List SecAdvance.Row)
    (out : SecAdvance.Row × SecAdvance.State × List SecAdvance.Row)
    (ran : out ∈ support (SecAdvance.signFrom d m tape))
    (q : Query) (y : BitVec 256) (cached : d.cache q = some y) :
    ∃ x, out.2.1.cache q = some x := by
  have installed (row : SecAdvance.Row) : ∃ x, (SecAdvance.install d m row).cache q = some x := by
    by_cases same : q = SecAdvance.digestQuery m row
    · subst q
      exact ⟨_, QueryCache.cacheQuery_self _ _ _⟩
    · exact ⟨y, (QueryCache.cacheQuery_of_ne _ _ same).trans cached⟩
  cases hm : d.signed m with
  | some row =>
    simp only [SecAdvance.signFrom, hm, mem_support_pure_iff] at ran
    subst out
    exact ⟨y, cached⟩
  | none =>
    cases tape with
    | nil =>
      simp only [SecAdvance.signFrom, hm, support_map] at ran
      obtain ⟨row, _, rfl⟩ := ran
      exact installed row
    | cons row rest =>
      simp only [SecAdvance.signFrom, hm, mem_support_pure_iff] at ran
      subst out
      exact installed row

private theorem digest_valid (t : Tables) (history : List (BitVec 256)) (s : BlindState)
    (q : Query) (tag : tagOf q = 3) (out : BitVec 256 × SecAdvance.State)
    (ran : out ∈ support (SecAdvance.raw q s.digests))
    (valid : Valid t history s) (covered : Bool) :
    Valid t history {s with
      trace := q :: s.trace
      remaining := s.remaining - 1
      digests := out.2
      covered := covered} := by
  have nonzero : tagOf q ≠ 0 := by simp [tag]
  have keep := raw_signed _ _ _ ran
  obtain ⟨extended, cached⟩ := SecAdvance.raw_extends _ _ _ ran
  refine ⟨valid.cache, frame_reads_cons (frames_ignore (no_frame_nonzero nonzero)) valid.frames,
    grind_reads_cons (grinds_ignore (no_grind_nonzero nonzero)) valid.grinds, valid.within,
    SecAdvance.raw_coherent valid.coherent _ _ ran, cache_tags_raw _ _ tag _ ran valid.tags,
    ?_, fun m r hr => valid.signed m r (congrFun keep m ▸ hr), valid.tape, valid.tapeEnough⟩
  intro r hr ht
  rcases List.mem_cons.mp hr with rfl | prior
  · exact ⟨out.1, cached⟩
  · obtain ⟨y, hy⟩ := valid.traceDigest r prior ht
    exact ⟨y, extended r y hy⟩

private theorem frame_valid (t : Tables) (history : List (BitVec 256)) (s : BlindState)
    (valid : Valid t history s) (q : Query) (noGrind : SecBlindGame.decodeGrind q = none)
    (noDigest : tagOf q ≠ 3) (noSecret : ¬ Security.SecretRequest t.key q)
    (out : (BitVec 256 × SecBlindGame.State Address) × (BlindCore.Record Address × Bool))
    (ran : out ∈ support (monitor t (SecBlindGame.request SecBlindGame.decodeFrame t.high q s.circuit)
      (s.circuit.seen, false)))
    (clear : out.2.2 = false) :
    out.1.1 = t.planted q ∧ out.2.1 = out.1.2.seen ∧
      Valid t history {s with trace := q :: s.trace, remaining := s.remaining - 1, circuit := out.1.2} := by
  obtain ⟨reply, seen, cache, extended, frames⟩ := frame_step t q s.circuit valid.cache noGrind noSecret out ran clear
  have within := SecBlindGame.request_within SecBlindGame.decodeFrame t.high q s.circuit
    (Exposure t history) valid.within (exposure_frame t history q) out.1
    (support_fixed t _ _ out ran)
  refine ⟨reply, seen, ⟨cache, frame_reads_cons frames (valid.frames.extend extended),
    grind_reads_cons (grinds_ignore noGrind) valid.grinds, within, valid.coherent, valid.tags, ?_,
    valid.signed, valid.tape, valid.tapeEnough⟩⟩
  intro r hr ht
  rcases List.mem_cons.mp hr with rfl | prior
  · exact ((show tagOf r ≠ 3 from noDigest) ht).elim
  · exact valid.traceDigest r prior ht

private theorem grind_valid (t : Tables) (history : List (BitVec 256)) (s : BlindState)
    (valid : Valid t history s) (q : Query) (input : SecBlindGame.GrindInput)
    (decoded : SecBlindGame.decodeGrind q = some input)
    (out : BitVec 256 × (BlindCore.Record Address × Bool))
    (ran : out ∈ support (monitor t (SecBlindGame.grindRequest t.prefixes q input s.circuit)
      (s.circuit.seen, false))) (clear : out.2.2 = false) :
    let cache := if s.circuit.seen input.child = some input.payload ∧
        input.ctr.toNat ≤ (t.prefixes input.position).last.toNat then s.circuit.cache
      else s.circuit.cache.cacheQuery q out.1
    out.1 = t.planted q ∧ out.2.1 = s.circuit.seen ∧
      Valid t history {s with
        trace := q :: s.trace
        remaining := s.remaining - 1
        circuit := {s.circuit with cache}} := by
  obtain ⟨reply, seen, cache, grinds⟩ := grind_step t q s.circuit valid.cache input decoded out ran clear
  have nf : SecBlindGame.decodeFrame q = none := by
    cases hf : SecBlindGame.decodeFrame q with
    | none => rfl
    | some f => rw [frame_no_grind hf] at decoded; contradiction
  refine ⟨reply, seen, ⟨cache, frame_reads_cons (frames_ignore nf) valid.frames,
    grind_reads_cons grinds valid.grinds, valid.within, valid.coherent, valid.tags, ?_, valid.signed,
    valid.tape, valid.tapeEnough⟩⟩
  intro r hr ht
  rcases List.mem_cons.mp hr with rfl | prior
  · rw [grind_tag decoded] at ht
    contradiction
  · exact valid.traceDigest r prior ht

private theorem signed_from (t : Tables) (history : List (BitVec 256)) (s : BlindState)
    (valid : Valid t history s) (m : Message) (available : s.log.length < LIFETIME)
    (z : SecAdvance.Row × SecAdvance.State × List SecAdvance.Row)
    (ran : z ∈ support (SecAdvance.signFrom s.digests m s.tape)) :
    z.1.2 ∈ history ∧ z.2.1.signed m = some z.1 ∧ SecAdvance.Coherent z.2.1 ∧
      (∀ r ∈ z.2.2, r.2 ∈ history) ∧ LIFETIME ≤ (s.log.length + 1) + z.2.2.length ∧
      (∀ n r, n ≠ m → z.2.1.signed n = some r → s.digests.signed n = some r) := by
  cases hs : s.digests.signed m with
  | some r =>
    simp only [SecAdvance.signFrom, hs, mem_support_pure_iff] at ran
    subst z
    exact ⟨(valid.signed m r hs).1, hs, valid.coherent, valid.tape, by linarith [valid.tapeEnough],
      fun _ _ _ hr => hr⟩
  | none =>
    cases ht : s.tape with
    | nil =>
      have bound := valid.tapeEnough
      rw [ht, List.length_nil, Nat.add_zero] at bound
      exact (Nat.not_lt_of_ge bound available).elim
    | cons r rs =>
      simp only [SecAdvance.signFrom, hs, ht, mem_support_pure_iff] at ran
      subst z
      refine ⟨valid.tape r (by simp [ht]), ?_, SecAdvance.install_coherent valid.coherent m r,
        fun r hr => valid.tape r (by simpa only [ht] using List.mem_cons_of_mem _ hr), ?_, ?_⟩
      · simp only [SecAdvance.install, Function.update_self]
      · have bound := valid.tapeEnough
        rw [ht, List.length_cons] at bound
        change LIFETIME ≤ (s.log.length + 1) + rs.length
        omega
      · intro n row diff present
        simpa only [SecAdvance.install, Function.update_of_ne diff] using present

private theorem signing_valid (t : Tables) (history : List (BitVec 256)) (fields : List SecCoverage.Fields)
    (s : BlindState) (valid : Valid t history s) (m : Message) (available : s.log.length < LIFETIME)
    (z : SecAdvance.Row × SecAdvance.State × List SecAdvance.Row)
    (ran : z ∈ support (SecAdvance.signFrom s.digests m s.tape)) (advanced : Bool)
    (cost : 1474554 + Security.signingCost (t.params fields) (parseDigest z.1.2).1 ≤ s.remaining) :
    ∃ c : SecBlindGame.State Address,
      let r := evalWithAnswerFn t.low (Security.blindReply (t.params fields) z.1)
      let after : BlindState := {s with
        circuit := c
        digests := z.2.1
        tape := z.2.2
        advanced := advanced
        remaining := s.remaining - (1474554 + Security.signingCost (t.params fields) (parseDigest z.1.2).1)
        log := ⟨m, r⟩ :: s.log}
      Valid t history after ∧
      monitor t (Security.finishSign (t.params fields) m z.1
        {s with digests := z.2.1, tape := z.2.2, advanced}) (s.circuit.seen, false) =
        pure ((some r, after), c.seen, false) := by
  obtain ⟨mem, assigned, coherent, tape, enough, prior⟩ := signed_from t history s valid m available z ran
  let charge := 1474554 + Security.signingCost (t.params fields) (parseDigest z.1.2).1
  let funded : BlindState := {s with
    digests := z.2.1
    tape := z.2.2
    advanced := advanced
    remaining := s.remaining - charge}
  obtain ⟨c, cache, extended, within, effect⟩ :=
    monitor_disclose t (Security.blindReply (t.params fields) z.1) funded false valid.cache history
      (reply_exposure t history fields z.1 mem) valid.within
  refine ⟨c, ⟨cache, valid.frames.extend extended, valid.grinds, within, coherent, cache_tags_sign _ _ _ _ ran valid.tags, ?_, ?_, tape, ?_⟩, ?_⟩
  · intro q hq ht
    obtain ⟨y, hy⟩ := valid.traceDigest q hq ht
    exact cache_domain_sign _ _ _ _ ran q y hy
  · intro n r present
    by_cases same : n = m
    · subst n
      have eq := Option.some.inj (present.symm.trans assigned)
      subst r
      exact ⟨mem, _, List.mem_cons_self, rfl, congrArg (evalWithAnswerFn t.low) (reply_history t fields z.1)⟩
    · obtain ⟨hm, e, he, em, er⟩ := valid.signed n r (prior n r same present)
      exact ⟨hm, e, List.mem_cons_of_mem _ he, em, er⟩
  · simpa only [List.length_cons] using enough
  · simp only [Security.finishSign, show
      ¬ (1474554 + Security.signingCost (t.params fields) (parseDigest z.1.2).1 > s.remaining)
      from Nat.not_lt_of_ge cost, if_false, monitor_bind]
    change (monitor t (Security.disclose (Security.blindReply (t.params fields) z.1) funded) _ >>= _) = _
    rw [effect, pure_bind, monitor_pure]

private abbrev GameSpec := World + SigningSpec Images.submission.sizes
private abbrev GameLog := SigningLog Images.submission.sizes

private structure Reference (t : Tables) (h : Hash) : Prop where
  ordinary : ∀ q, ¬ DigestRegion t.key q → h q = t.planted q
  installed : SecFinalTransfer.InstalledCircuit h t.key t.low t.high
  prefixes : ∀ (tree : BitVec 64) (l : Fin 5), SecFinalTransfer.InstalledPrefix h l.val
    (leafAt tree l.val) (treeAt tree (l.val + 1)) (childAt h t.key tree l.val)
    (t.prefixes (SecBlindGame.grindPosition l.val (leafAt tree l.val) (treeAt tree (l.val + 1))))

private structure Agrees (t : Tables) (h : Hash) (s : SecAdvance.State) : Prop where
  cache : ∀ q x, s.cache q = some x → h q = x
  prf : ∀ m r, s.signed m = some r → h (reqPrfMsg (skPrf t.key) m) = r.1

private def SignedExtends (s d : SecAdvance.State) : Prop :=
  ∀ m r, s.signed m = some r → d.signed m = some r

private theorem signed_from_extends {s : SecAdvance.State} {m : Message} {tape : List SecAdvance.Row}
    {z : SecAdvance.Row × SecAdvance.State × List SecAdvance.Row}
    (ran : z ∈ support (SecAdvance.signFrom s m tape)) : SignedExtends s z.2.1 := by
  intro n r present
  cases hs : s.signed m with
  | some old =>
    simp only [SecAdvance.signFrom, hs, mem_support_pure_iff] at ran
    subst z
    exact present
  | none =>
    have ne : n ≠ m := by rintro rfl; rw [hs] at present; contradiction
    cases tape with
    | nil =>
      simp only [SecAdvance.signFrom, hs, support_map] at ran
      obtain ⟨_, _, rfl⟩ := ran
      simpa only [SecAdvance.install, Function.update_of_ne ne] using present
    | cons row rest =>
      simp only [SecAdvance.signFrom, hs, mem_support_pure_iff] at ran
      subst z
      simpa only [SecAdvance.install, Function.update_of_ne ne] using present

private theorem agrees_before {t : Tables} {h : Hash} {s d : SecAdvance.State}
    (cached : SecAdvance.Extends s d) (signed : SignedExtends s d) (h₂ : Agrees t h d) :
    Agrees t h s :=
  ⟨fun q x hx => h₂.cache q x (cached q x hx), fun m r hr => h₂.prf m r (signed m r hr)⟩

attribute [local irreducible] v1SignStructF signCallsF v1KeygenF v1VerifyStructF verifyCallsF childAt evalWithAnswerFn

private theorem sign_entry (t : Tables) (h : Hash) (reference : Reference t h)
    (d : SecAdvance.State) (agrees : Agrees t h d) (coherent : SecAdvance.Coherent d)
    (m : Message) (r : SecAdvance.Row) (assigned : d.signed m = some r)
    (fields : List SecCoverage.Fields) :
    Security.entries h .sign (t.key, m) =
      (evalWithAnswerFn t.low (Security.blindReply (t.params fields) r),
       1474554 + Security.signingCost (t.params fields) (parseDigest r.2).1) := by
  have randomizer := (congrArg loNode (agrees.prf m r assigned)).symm
  have digest : h (reqHMsg (loNode r.1) m) = r.2 := agrees.cache _ _ (coherent m r assigned)
  have pref (l : Fin 5) : SecFinalTransfer.InstalledPrefix h l.val (leafAt (parseDigest r.2).1 l.val)
      (treeAt (parseDigest r.2).1 (l.val + 1)) (childAt h t.key (parseDigest r.2).1 l.val)
      (Security.signingGrind (t.params fields) (parseDigest r.2).1 l) := reference.prefixes _ l
  change ((v1SignStructF h t.key m).map encodeSig, signCallsF h t.key m) = _
  exact Prod.ext
    (Security.signing_reply_agrees h t.key m (t.params fields) r t.low randomizer digest reference.installed
      pref).symm
    (Security.signing_cost_agrees h t.key m (t.params fields) r randomizer digest pref)

private def idealAnswer (h : Hash) (sk : SecretKey) :
    (q : GameSpec.Domain) → ProbComp (GameSpec.Range q)
  | .inl (.inl n) => query (spec := unifSpec) n
  | .inl (.inr q) => pure (h q)
  | .inr m => pure (Security.entries h .sign (sk, m)).1

private def idealCost (h : Hash) (sk : SecretKey) : GameSpec.Domain → Nat
  | .inl (.inl _) => 0
  | .inl (.inr _) => 1
  | .inr m => (Security.entries h .sign (sk, m)).2

private def addLog (q : GameSpec.Domain) (x : GameSpec.Range q) (log : GameLog) : GameLog :=
  match q with
  | .inl _ => log
  | .inr m => ⟨m, x⟩ :: log

private def addTrace (q : GameSpec.Domain) (trace : List Query) : List Query :=
  match q with
  | .inl (.inr q) => q :: trace
  | _ => trace

private def idealRun {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α) :
    Nat → GameLog → List Query → ProbComp (α × Nat × GameLog × List Query) :=
  OracleComp.construct (fun x u log trace => pure (x, u, log, trace))
    (fun q _ tail u log trace => do
      let x ← idealAnswer h sk q
      tail x (u + idealCost h sk q) (addLog q x log) (addTrace q trace)) p

private structure Transition (t : Tables) (history : List (BitVec 256)) (s next : BlindState)
    (seen : BlindCore.Record Address) (q : GameSpec.Domain) (reply : GameSpec.Range q) : Prop where
  valid : Valid t history next
  seen_eq : seen = next.circuit.seen
  digestExt : SecAdvance.Extends s.digests next.digests
  signedExt : SignedExtends s.digests next.digests
  log : next.log = addLog q reply s.log
  trace : next.trace = addTrace q s.trace
  matchStep : ∀ h, Reference t h → Agrees t h next.digests →
    reply ∈ support (idealAnswer h t.key q) ∧ next.remaining + idealCost h t.key q = s.remaining

private theorem reject_secret {t : Tables} {q : Query} (safe : ¬ Security.SecretRequest t.key q)
    (tag : tagOf q ≠ 3) : ¬ DigestRegion t.key q :=
  fun h => h.elim tag (fun hit => safe (Or.inr hit))

private theorem hash_transition (t : Tables) (history : List (BitVec 256)) (fields : List SecCoverage.Fields)
    (s : BlindState) (valid : Valid t history s) (q : Query) (x : BitVec 256)
    (next : BlindState) (seen : BlindCore.Record Address)
    (ran : ((some x, next), seen, false) ∈ support
      (monitor t (Security.blindHash (t.params fields) q s) (s.circuit.seen, false)))
    (safe : ¬ Security.SecretRequest t.key q) :
    Transition t history s next seen (.inl (.inr q)) x := by
  by_cases empty : s.remaining = 0
  · simp only [Security.blindHash, empty, if_true, monitor_pure, mem_support_pure_iff,
      Prod.mk.injEq, reduceCtorEq, false_and] at ran
  have spent : s.remaining - 1 + 1 = s.remaining := by omega
  by_cases tag : tagOf q = 3
  · simp only [Security.blindHash, empty, tag, if_false, if_true, monitor_bind, monitor_coins,
      mem_support_bind_iff, support_map, monitor_pure, mem_support_pure_iff] at ran
    obtain ⟨_, ⟨out, draw, rfl⟩, eq⟩ := ran
    cases eq
    obtain ⟨extended, cached⟩ := SecAdvance.raw_extends s.digests q out draw
    have same := raw_signed _ _ _ draw
    refine ⟨digest_valid t history s q tag out draw valid _, rfl, extended,
      fun m r hr => (congrFun same m).trans hr, rfl, rfl, ?_⟩
    intro h _ agree
    refine ⟨?_, spent⟩
    change out.1 ∈ support (pure (h q) : ProbComp _)
    rw [mem_support_pure_iff]
    exact (agree.cache q _ cached).symm
  · have ordinary := reject_secret safe tag
    cases decoded : SecBlindGame.decodeGrind q with
    | none =>
      simp only [Security.blindHash, empty, tag, decoded, if_false, monitor_bind, mem_support_bind_iff,
        monitor_pure, mem_support_pure_iff] at ran
      obtain ⟨⟨⟨y, circuit⟩, v, mark⟩, head, equal⟩ := ran
      cases equal
      obtain ⟨reply, matched, state⟩ := frame_valid t history s valid q decoded tag safe _ head rfl
      refine ⟨state, matched, SecAdvance.Extends.refl _, fun _ _ h => h, rfl, rfl, ?_⟩
      intro h ref _
      refine ⟨?_, spent⟩
      change y ∈ support (pure (h q) : ProbComp _)
      rw [mem_support_pure_iff]
      exact reply.trans (ref.ordinary q ordinary).symm
    | some input =>
      simp only [Security.blindHash, empty, tag, decoded, if_false, monitor_bind, mem_support_bind_iff,
        monitor_pure, mem_support_pure_iff] at ran
      obtain ⟨⟨y, v, mark⟩, head, equal⟩ := ran
      cases equal
      obtain ⟨reply, matched, state⟩ := grind_valid t history s valid q input decoded _ head rfl
      refine ⟨state, matched, SecAdvance.Extends.refl _, fun _ _ h => h, rfl, rfl, ?_⟩
      intro h ref _
      refine ⟨?_, spent⟩
      change y ∈ support (pure (h q) : ProbComp _)
      rw [mem_support_pure_iff]
      exact reply.trans (ref.ordinary q ordinary).symm

private theorem sign_transition (t : Tables) (history : List (BitVec 256)) (fields : List SecCoverage.Fields)
    (s : BlindState) (valid : Valid t history s) (m : Message) (x : Option (Bytes 4794))
    (next : BlindState) (seen : BlindCore.Record Address)
    (ran : ((some x, next), seen, false) ∈ support
      (monitor t (Security.blindSign (t.params fields) m s) (s.circuit.seen, false)))
    (advanceClear : next.advanced = false) :
    Transition t history s next seen (.inr m) x := by
  classical
  by_cases capped : s.log.length ≥ LIFETIME
  · simp only [Security.blindSign, capped, if_true, monitor_pure, mem_support_pure_iff,
      Prod.mk.injEq, reduceCtorEq, false_and] at ran
  simp only [Security.blindSign, capped, if_false, monitor_bind, monitor_coins, mem_support_bind_iff,
    support_map] at ran
  obtain ⟨step, ⟨z, ran, rfl⟩, finish⟩ := ran
  let advanced := s.advanced || decide (s.digests.signed m = none ∧ SecAdvance.advance s.digests m z.1)
  let state : BlindState := {s with digests := z.2.1, tape := z.2.2, advanced := advanced}
  let charge := 1474554 + Security.signingCost (t.params fields) (parseDigest z.1.2).1
  change ((some x, next), seen, false) ∈ support
    (monitor t (Security.finishSign (t.params fields) m z.1 state) (s.circuit.seen, false)) at finish
  have affordable : charge ≤ s.remaining := by
    by_contra hn
    have exceed : 1474554 + Security.signingCost (t.params fields) (parseDigest z.1.2).1 > state.remaining :=
      Nat.lt_of_not_ge hn
    simp only [Security.finishSign, exceed, if_true, monitor_pure, mem_support_pure_iff,
      Prod.mk.injEq, reduceCtorEq, false_and] at finish
  have available : s.log.length < LIFETIME := Nat.lt_of_not_ge capped
  obtain ⟨c, hv, effect⟩ := signing_valid t history fields s valid m available z ran advanced affordable
  rw [effect, mem_support_pure_iff] at finish
  cases finish
  have mark : advanced = false := advanceClear
  have noAdvance := of_decide_eq_false (Bool.or_eq_false_iff.mp mark).2
  obtain ⟨_, assigned, coherent, _, _⟩ := signed_from t history s valid m available z ran
  refine ⟨hv, rfl, SecAdvance.signFrom_extends _ _ _ _ ran noAdvance,
    signed_from_extends ran, rfl, rfl, ?_⟩
  intro h ref agree
  have cost := sign_entry t h ref z.2.1 agree coherent m z.1 assigned fields
  constructor
  · change evalWithAnswerFn t.low (Security.blindReply (t.params fields) z.1) ∈
      support (pure (Security.entries h .sign (t.key, m)).1 : ProbComp _)
    rw [cost, mem_support_pure_iff]
  · change s.remaining - charge + (Security.entries h .sign (t.key, m)).2 = s.remaining
    rw [cost]
    exact Nat.sub_add_cancel affordable

open private blindHash_recorded from ShrincsGolfCandidate.V1.Security

private theorem handler_transition (t : Tables) (history : List (BitVec 256)) (fields : List SecCoverage.Fields)
    (s : BlindState) (valid : Valid t history s) (q : GameSpec.Domain) (x : GameSpec.Range q)
    (next : BlindState) (seen : BlindCore.Record Address)
    (ran : ((some x, next), seen, false) ∈ support
      (monitor t (Security.blindHandler (t.params fields) q s) (s.circuit.seen, false)))
    (advanceClear : next.advanced = false)
    (noSecret : ∀ r ∈ next.trace, ¬ Security.SecretRequest t.key r) :
    Transition t history s next seen q x := by
  rcases q with (⟨coin | q⟩ | msg)
  · change ((some x, next), seen, false) ∈ support
      (monitor t (Security.coins (query (spec := unifSpec) coin) >>= fun v => pure (some v, s))
        (s.circuit.seen, false)) at ran
    simp only [monitor_bind, monitor_coins, mem_support_bind_iff, support_map, monitor_pure,
      mem_support_pure_iff] at ran
    obtain ⟨_, ⟨v, hv, rfl⟩, eq⟩ := ran
    cases eq
    exact ⟨valid, rfl, SecAdvance.Extends.refl _, fun _ _ h => h, rfl, rfl,
      fun _ _ _ => ⟨hv, Nat.add_zero _⟩⟩
  · change ((some x, next), seen, false) ∈ support
      (monitor t (Security.blindHash (t.params fields) q s) (s.circuit.seen, false)) at ran
    have observed : q ∈ next.trace := by
      by_cases empty : s.remaining = 0
      · simp only [Security.blindHash, empty, if_true, monitor_pure, mem_support_pure_iff,
          Prod.mk.injEq, reduceCtorEq, false_and] at ran
      rw [blindHash_recorded (t.params fields) q s empty (some x, next) (support_fixed t _ _ _ ran)]
      exact List.mem_cons_self
    exact hash_transition t history fields s valid q x next seen ran (noSecret _ observed)
  · exact sign_transition t history fields s valid msg x next seen ran advanceClear

private structure StateExtends (s d : BlindState) : Prop where
  trace : s.trace ⊆ d.trace
  advanced : d.advanced = false → s.advanced = false
  covered : d.covered = false → s.covered = false

private theorem StateExtends.refl (s : BlindState) : StateExtends s s :=
  ⟨fun _ h => h, id, id⟩

private theorem StateExtends.trans {s m d : BlindState}
    (first : StateExtends s m) (last : StateExtends m d) : StateExtends s d :=
  ⟨fun _ h => last.trace (first.trace h), first.advanced ∘ last.advanced, first.covered ∘ last.covered⟩

private theorem handler_extends (params : BlindParameters) (q : GameSpec.Domain) (s : BlindState)
    (out : Option (GameSpec.Range q) × BlindState)
    (run : out ∈ support (Security.blindHandler params q s)) : StateExtends s out.2 := by
  classical
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [Security.blindHandler, support_map] at run
    obtain ⟨_, _, rfl⟩ := run
    exact StateExtends.refl s
  · by_cases empty : s.remaining = 0
    · simp only [Security.blindHandler, Security.blindHash, empty, if_true, mem_support_pure_iff] at run
      subst out
      exact StateExtends.refl s
    · by_cases digest : tagOf q = 3
      · simp only [Security.blindHandler, Security.blindHash, empty, digest, if_true, if_false,
          mem_support_bind_iff, mem_support_pure_iff] at run
        obtain ⟨⟨_, _⟩, _, rfl⟩ := run
        exact ⟨fun _ h => List.mem_cons_of_mem _ h, id, fun h => (Bool.or_eq_false_iff.mp h).1⟩
      · cases decoded : SecBlindGame.decodeGrind q <;>
          simp only [Security.blindHandler, Security.blindHash, empty, digest, decoded, if_false,
            mem_support_bind_iff, mem_support_pure_iff] at run
        · obtain ⟨⟨_, _⟩, _, rfl⟩ := run
          exact ⟨fun _ h => List.mem_cons_of_mem _ h, id, id⟩
        · obtain ⟨_, _, rfl⟩ := run
          exact ⟨fun _ h => List.mem_cons_of_mem _ h, id, id⟩
  · by_cases lifetime : s.log.length ≥ LIFETIME
    · simp only [Security.blindHandler, Security.blindSign, lifetime, if_true, mem_support_pure_iff] at run
      subst out
      exact StateExtends.refl s
    · simp only [Security.blindHandler, Security.blindSign, lifetime, if_false, mem_support_bind_iff] at run
      obtain ⟨⟨row, d, tape⟩, _, rest⟩ := run
      let advanced := s.advanced || decide (s.digests.signed msg = none ∧ SecAdvance.advance s.digests msg row)
      let next := {s with digests := d, tape := tape, advanced := advanced}
      have step : StateExtends s next := ⟨fun _ h => h, fun h => (Bool.or_eq_false_iff.mp h).1, id⟩
      change out ∈ support (Security.finishSign params msg row next) at rest
      apply step.trans
      by_cases budget : 1474554 + Security.signingCost params (parseDigest row.2).1 > next.remaining
      · simp only [Security.finishSign, budget, if_true, mem_support_pure_iff] at rest
        subst out
        exact StateExtends.refl next
      · simp only [Security.finishSign, budget, if_false, Security.disclose, bind_assoc,
          mem_support_bind_iff, mem_support_pure_iff, pure_bind] at rest
        obtain ⟨⟨_, _⟩, _, rfl⟩ := rest
        exact ⟨fun _ h => h, id, id⟩

private theorem run_extends {α : Type} (params : BlindParameters) (p : OracleComp GameSpec α)
    (s : BlindState) (out : Option α × BlindState)
    (ran : out ∈ support (Security.blindRun params p s)) : StateExtends s out.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x =>
    simp only [Security.blindRun, construct_pure, mem_support_pure_iff] at ran
    subst out
    exact StateExtends.refl s
  | query_bind q k ih =>
    simp only [Security.blindRun, construct_query_bind, mem_support_bind_iff] at ran
    obtain ⟨⟨_ | v, next⟩, step, rest⟩ := ran
    · rw [mem_support_pure_iff] at rest
      subst out
      exact handler_extends params q s _ step
    · exact (handler_extends params q s _ step).trans (ih v next rest)

private structure Coupled (t : Tables) (h : Hash) (history : List (BitVec 256))
    (Q used : Nat) (log : GameLog) (s : BlindState) (seen : BlindCore.Record Address) : Prop where
  valid : Valid t history s
  digest : Agrees t h s.digests
  budget : used + s.remaining = Q
  log_eq : log = s.log
  seen_eq : seen = s.circuit.seen

theorem step_coupling {α : Type} (t : Tables) (history : List (BitVec 256))
    (fields : List SecCoverage.Fields) (p : OracleComp GameSpec α)
    (s : BlindState) (valid : Valid t history s) (x : α) (next : BlindState)
    (seen : BlindCore.Record Address)
    (ran : ((some x, next), seen, false) ∈ support
      (monitor t (Security.blindRun (t.params fields) p s) (s.circuit.seen, false)))
    (advanceClear : next.advanced = false) (secretClear : ∀ r ∈ next.trace, ¬ Security.SecretRequest t.key r) :
    Valid t history next ∧ SecAdvance.Extends s.digests next.digests ∧
      SignedExtends s.digests next.digests ∧ seen = next.circuit.seen ∧
      ∀ h, Reference t h → Agrees t h next.digests → ∀ u Q, u + s.remaining = Q →
        ∃ v, (x, v, next.log, next.trace) ∈ support (idealRun h t.key p u s.log s.trace) ∧
          Coupled t h history Q v next.log next seen := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [Security.blindRun, construct_pure, monitor_pure, mem_support_pure_iff] at ran
    cases ran
    refine ⟨valid, SecAdvance.Extends.refl _, fun _ _ h => h, rfl, ?_⟩
    intro h ref agree u Q budget
    exact ⟨u, by rw [idealRun, construct_pure, mem_support_pure_iff], ⟨valid, agree, budget, rfl, rfl⟩⟩
  | query_bind q k ih =>
    simp only [Security.blindRun, construct_query_bind, monitor_bind, mem_support_bind_iff] at ran
    obtain ⟨⟨⟨ans, st⟩, stSeen, stBad⟩, step, rest⟩ := ran
    cases ans with
    | none =>
      rw [monitor_pure, mem_support_pure_iff] at rest
      cases rest
    | some ans =>
      have good : stBad = false := by
        cases stBad
        · rfl
        · have hb := monitor_sticky t _ _ _ rest
          contradiction
      subst stBad
      have preserved := run_extends (t.params fields) (k ans) st (some x, next)
        (support_fixed t _ _ _ rest)
      have moved := handler_transition t history fields s valid q ans st stSeen step
        (preserved.advanced advanceClear) (fun r hr => secretClear r (preserved.trace hr))
      rw [moved.seen_eq] at rest
      obtain ⟨hv, hd, hs, hseen, hr⟩ := ih ans st moved.valid rest
      refine ⟨hv, moved.digestExt.trans hd, fun m row hm => hs m row (moved.signedExt m row hm),
        hseen, ?_⟩
      intro h ref agree u Q budget
      obtain ⟨reply, remaining⟩ := moved.matchStep h ref (agrees_before hd hs agree)
      have totals : (u + idealCost h t.key q) + st.remaining = Q := by omega
      obtain ⟨v, hrun, coupled⟩ := hr h ref agree _ Q totals
      refine ⟨v, ?_, coupled⟩
      simp only [idealRun, construct_query_bind, mem_support_bind_iff]
      refine ⟨ans, reply, ?_⟩
      rw [← moved.log, ← moved.trace]
      exact hrun

private theorem signed_reference (t : Tables) (d : SecAdvance.State) : Reference t (t.hash d) :=
  ⟨fun _ h => SecFinalTransfer.signedHash_other _ _ _ _
    (fun tag => h (Or.inl tag)) (fun m eq => h (Or.inr ⟨m, eq⟩)),
    t.hash_installed d, t.hash_prefix d⟩

private theorem agrees_signed (t : Tables) (history : List (BitVec 256)) (s : BlindState)
    (valid : Valid t history s) : Agrees t (t.hash s.digests) s.digests :=
  ⟨fun q x hx => signedHash_digest _ _ _ _ (valid.tags q x hx) _ hx,
    fun _ _ hr => (SecFinalTransfer.signedHash_signing_row t.planted t.key valid.coherent _ _ hr).1⟩

private abbrev liftHash {α : Type} (p : OracleComp HashSpec α) : OracleComp GameSpec α :=
  liftM (liftM p : OracleComp World α)

private theorem idealRun_hash {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp HashSpec α)
    (u : Nat) (log : GameLog) (trace : List Query) :
    idealRun h sk (liftHash p) u log trace =
      pure (evalWithAnswerFn h p, u + hashCalls h p, log, (SecBlindGame.queryTrace h p).reverse ++ trace) := by
  induction p using OracleComp.inductionOn generalizing u trace with
  | pure a =>
    simp only [idealRun, construct_pure, evalWithAnswerFn_pure, hashCalls_pure,
      SecBlindGame.queryTrace, Nat.add_zero, List.reverse_nil, List.nil_append]
    rfl
  | query_bind q k ih =>
    unfold liftHash
    rw [liftM_bind, liftM_bind]
    change idealRun h sk ((liftM (GameSpec.query (.inl (.inr q))) : OracleComp GameSpec _) >>=
      fun x => liftHash (k x)) u log trace = _
    simp only [idealRun, construct_query_bind, idealAnswer, pure_bind, idealCost, addLog, addTrace]
    change idealRun h sk (liftHash (k (h q))) (u + 1) log (q :: trace) = _
    rw [ih, evalWithAnswerFn_bind]
    have calls : hashCalls h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        1 + hashCalls h (k (h q)) := rfl
    have traceStep : SecBlindGame.queryTrace h ((liftM (HashSpec.query q) : OracleComp HashSpec _) >>= k) =
        q :: SecBlindGame.queryTrace h (k (h q)) := rfl
    rw [calls, traceStep, List.reverse_cons, List.append_assoc, List.singleton_append, Nat.add_assoc]
    have answer : evalWithAnswerFn h (liftM (HashSpec.query q) : OracleComp HashSpec _) = h q :=
      evalWithAnswerFn_queryH h q
    rw [answer]

private theorem keygen_valid (t : Tables) (tape : List SecAdvance.Row) (Q : Nat)
    (len : tape.length = LIFETIME) :
    ∃ c : SecBlindGame.State Address,
      let start := Security.initialBlind tape Q
      Valid t (tape.map Prod.snd) {start with circuit := c} ∧
        monitor t (Security.disclose SecBlindGame.keygenReceipt start) (fun _ => none, false) =
          pure ((evalWithAnswerFn t.low SecBlindGame.keygenReceipt, {start with circuit := c}), c.seen, false) := by
  let start := Security.initialBlind tape Q
  have valid := valid_initial t tape Q len
  have authorized : SecBlindGame.ReceiptWithin (Exposure t (tape.map Prod.snd)) SecBlindGame.keygenReceipt := by
    change Exposure t (tape.map Prod.snd) (SecBlindGame.xmssAt 4 8 0 0#64) ∧ _
    exact ⟨xmss_exposure t _ 4 8 0 0#64, fun _ => trivial⟩
  obtain ⟨c, cache, extended, within, effect⟩ :=
    monitor_disclose t SecBlindGame.keygenReceipt start false valid.cache _ authorized valid.within
  exact ⟨c, ⟨cache, valid.frames.extend extended, valid.grinds, within, valid.coherent,
    valid.tags, valid.traceDigest, valid.signed, valid.tape, valid.tapeEnough⟩, effect⟩

private theorem logged_signature (t : Tables) (history : List (BitVec 256)) (s : BlindState)
    (valid : Valid t history s) (m : Message) (r : SecAdvance.Row) (hr : s.digests.signed m = some r) :
    loNode r.1 = loNode (t.hash s.digests (reqPrfMsg (skPrf t.key) m)) ∧
      ∃ e ∈ s.log, e.1 = m ∧ e.2 = (v1SignStructF (t.hash s.digests) t.key m).map encodeSig := by
  have prf := (agrees_signed t history s valid).prf m r hr
  obtain ⟨_, e, he, same, wire⟩ := valid.signed m r hr
  have entry := Security.fixed_sign_entry t.planted t.key m (t.params []) r t.low t.installed
    (fun l => t.installed_prefix (parseDigest r.2).1 l) valid.coherent hr
  have reply :
      (v1SignStructF (t.hash s.digests) t.key m).map encodeSig =
        evalWithAnswerFn t.low (Security.blindReply (t.params []) r) := congrArg Prod.fst entry
  exact ⟨(congrArg loNode prf).symm, e, he, same, wire.trans reply.symm⟩

private theorem accepted_clear_contra (t : Tables) (tape : List SecAdvance.Row) (s : BlindState)
    (valid : Valid t (tape.map Prod.snd) s) (m : Message) (wire : Bytes 4794)
    (verified : v1VerifyStructF (t.hash s.digests) m (v1KeygenF (t.hash s.digests) t.key) (decodeSig wire) = true)
    (fresh : ¬ s.log.Contains m wire)
    (queried : ∀ q ∈ SecBlindGame.queryTrace (t.hash s.digests)
      (SecBlindGame.verifyOracle m (v1KeygenF (t.hash s.digests) t.key) (decodeSig wire)), q ∈ s.trace)
    (clear : SecCoverage.GoodCache (SecCoverage.history tape) s.digests) : False := by
  let h := t.hash s.digests
  let q := reqHMsg (decodeSig wire).rand m
  have onTrace : q ∈ SecBlindGame.queryTrace h
      (SecBlindGame.verifyOracle m (v1KeygenF h t.key) (decodeSig wire)) := by
    unfold SecBlindGame.verifyOracle
    change q ∈ q :: _
    exact List.mem_cons_self
  obtain ⟨y, cache⟩ := valid.traceDigest q (queried q onTrace) (tagOf_reqHMsg ..)
  have digest : h q = y := (agrees_signed t _ s valid).cache q y cache
  refine Security.terminal_clear_of_reads h t.key m wire s.log s.digests (tape.map Prod.snd)
    t.low t.high t.prefixes s.circuit.seen s.trace (t.hash_installed _) valid.cache.1.seen
    (fun a => SecFinalTransfer.selectPrefix_target (t.grinds a)) (t.hash_prefix _)
    ((frameReads_hash t _ _ _).mpr valid.frames) ((grindReads_hash t _ _).mpr valid.grinds)
    verified fresh queried (by change s.digests.cache q = some (h q); rw [digest]; exact cache) ?_ (logged_signature t _ s valid) ?_ ?_
  · simpa only [SecCoverage.history, List.map_map] using clear
  · intro tree k i hi seen
    exact (valid.within _ seen).1 tree k i hi rfl
  · intro tree l c i hi seen
    obtain ⟨g, found, le⟩ := (valid.within _ seen).2 tree l c i hi rfl
    have result := Security.grind_result h t.key (t.params []) tree l (t.hash_prefix _ tree l)
    exact ⟨g, result.trans found, le⟩

theorem terminal_win_implies_bad (t : Tables) (a : Security.V1Adversary) (tape : List SecAdvance.Row)
    (Q : Nat) (enough : 374783 ≤ Q) (len : tape.length = LIFETIME)
    (out : (Bool × BlindState) × (BlindCore.Record Address × Bool))
    (run : out ∈ support (monitor t (Security.blindExperiment a (t.params (SecCoverage.history tape)) tape Q)
      (fun _ => none, false))) (win : out.1.1 = true) :
    Security.blindBad (tape, out, t.key) := by
  classical
  by_contra hb
  have binding : out.2.2 = false := Bool.eq_false_iff.mpr fun mark => hb (Or.inr mark)
  have coverage : out.1.2.covered = false := Bool.eq_false_iff.mpr fun mark => hb (Or.inl (Or.inr mark))
  have advance : out.1.2.advanced = false := Bool.eq_false_iff.mpr fun mark => hb (Or.inl (Or.inl (Or.inr mark)))
  have safe : ∀ q ∈ out.1.2.trace, ¬ Security.SecretRequest t.key q :=
    fun q hq hit => hb (Or.inl (Or.inl (Or.inl ⟨q, hq, hit⟩)))
  have goodCache := Security.blindExperiment_fixed_clear_cache a _ t.low t.residual tape Q out run coverage
  obtain ⟨c, init, disclose⟩ := keygen_valid t tape Q len
  simp only [Security.blindExperiment, Nat.not_lt_of_ge enough, if_false, monitor_bind, disclose,
    pure_bind, mem_support_bind_iff] at run
  obtain ⟨⟨⟨result, st⟩, record, bad⟩, adversary, verify⟩ := run
  cases result with
  | none =>
    simp only [monitor_pure, mem_support_pure_iff] at verify
    rw [verify] at win
    contradiction
  | some result =>
    cases result with
    | none =>
      simp only [monitor_pure, mem_support_pure_iff] at verify
      rw [verify] at win
      contradiction
    | some f =>
      simp only [monitor_bind, mem_support_bind_iff, monitor_pure, mem_support_pure_iff] at verify
      obtain ⟨⟨⟨result, final⟩, endSeen, endBad⟩, checked, rfl⟩ := verify
      change endBad = false at binding
      subst endBad
      obtain ⟨accepted, fresh⟩ := Bool.and_eq_true_iff.mp win
      cases result with
      | none => contradiction
      | some ok =>
        change ok = true at accepted
        subst ok
        have hbad : bad = false := by
          cases bad
          · rfl
          · have badCheck := monitor_sticky t _ _ _ checked
            contradiction
        subst bad
        let verifyProgram := liftHash (SecBlindGame.verifyOracle f.message
          (evalWithAnswerFn t.low SecBlindGame.keygenReceipt) (decodeSig f.signature))
        have kept := run_extends (t.params (SecCoverage.history tape)) verifyProgram st (some true, final)
          (support_fixed t _ _ _ checked)
        obtain ⟨middle, _, _, sameSeen, _⟩ := step_coupling t _ _ _ _ init _ _ _ adversary
          (kept.advanced advance) (fun q hq => safe q (kept.trace hq))
        rw [sameSeen] at checked
        obtain ⟨last, _, _, _, lockstep⟩ := step_coupling t _ _ verifyProgram st middle true final endSeen
          checked advance safe
        let h := t.hash final.digests
        obtain ⟨used, verified, _⟩ := lockstep h (signed_reference t _) (agrees_signed t _ _ last) 0 st.remaining
          (Nat.zero_add _)
        rw [show verifyProgram = liftHash _ from rfl, idealRun_hash, mem_support_pure_iff] at verified
        let pk := evalWithAnswerFn t.low SecBlindGame.keygenReceipt
        have accepted : v1VerifyStructF h f.message pk (decodeSig f.signature) = true :=
          (SecBlindGame.eval_verifyOracle h f.message pk _).symm.trans (congrArg Prod.fst verified).symm
        have pkEq := SecFinalTransfer.installed_keygen (t.hash_installed final.digests)
        have traceEq := congrArg (fun z : Bool × Nat × GameLog × List Query => z.2.2.2) verified
        apply accepted_clear_contra t tape final last f.message f.signature
          (pkEq ▸ accepted) (of_decide_eq_true fresh) _ goodCache
        intro q hq
        rw [← pkEq] at hq
        change final.trace = _ at traceEq
        rw [traceEq]
        exact List.mem_append_left _ (List.mem_reverse.mpr hq)

private theorem tag_not_digest_region (key : SecretKey) (q : Query)
    (tag : tagOf q = 0 ∨ tagOf q = 1) : ¬ DigestRegion key q := by
  rintro (digest | ⟨m, hm⟩)
  · rcases tag with tag | tag <;> rw [tag] at digest <;> contradiction
  · have eq := congrArg tagOf hm
    rw [tagOf_reqPrfMsg] at eq
    rcases tag with tag | tag <;> rw [tag] at eq <;> contradiction

private theorem digest_reference (t : Tables) (digest : Hash) : Reference t (digestHash t.key t.planted digest) := by
  let h := digestHash t.key t.planted digest
  have ordinary (q : Query) (outside : ¬ DigestRegion t.key q) : h q = t.planted q := by
    classical
    unfold h digestHash
    exact if_neg outside
  have labels : SecFinalTransfer.InstalledCircuit h t.key t.low t.high := by
    constructor
    · intro kind l p tree
      rw [ordinary _ (tag_not_digest_region _ _ (Or.inr (tagOf_reqPrfSecret ..)))]
      exact t.installed.privateRow kind l p tree
    · intro q frame decoded matched
      rw [ordinary _ (tag_not_digest_region _ _ (Or.inl (SecBlindGame.decodeFrame_domain decoded).1))]
      exact t.installed.publicRow q frame decoded matched
  refine ⟨ordinary, labels, fun tree l => ⟨?_, (t.installed_prefix tree l).failures,
    (t.installed_prefix tree l).exhausted⟩⟩
  intro c hc
  rw [SecFinalTransfer.installed_child labels tree l, ← SecFinalTransfer.installed_child t.installed tree l]
  change h _ = _
  rw [ordinary _ (tag_not_digest_region _ _ (Or.inl (tagOf_reqWotsGrind ..)))]
  exact (t.installed_prefix tree l).answers c hc

private noncomputable def complete (t : Tables) (memo : QueryCache HashSpec)
    (draws : SecPlanting.Words t.queries) : Hash :=
  digestHash t.key t.planted (SecTransfer.extend t.queries memo draws)

private theorem mean_mono_bind {α β γ : Type} (p : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (P : β → Prop) (R : γ → Prop)
    (bound : ∀ x ∈ support p, Pr[P | f x] ≤ Pr[R | g x]) :
    Pr[P | p >>= f] ≤ Pr[R | p >>= g] := by
  simp only [probEvent_bind_eq_expectedValue]
  exact expectedValue_mono_of_support bound

private theorem mean_event_mono {α : Type} (p : ProbComp α) (P R : α → Prop)
    (h : ∀ x ∈ support p, P x → R x) : Pr[P | p] ≤ Pr[R | p] := by
  classical
  rw [← SecCoverage.mean_indicator p P, ← SecCoverage.mean_indicator p R]
  apply expectedValue_mono_of_support
  intro x hx
  by_cases hp : P x
  · simp [hp, h x hx hp]
  · simp [hp]

private theorem mean_event_one {α : Type} (p : ProbComp α) (P : α → Prop)
    (h : ∀ x ∈ support p, P x) : Pr[P | p] = 1 := by
  classical
  rw [← SecCoverage.mean_indicator p P]
  refine (expectedValue_congr_of_support (fun x hx => ?_)).trans (SecCoverage.mean_const p 1)
  simp [h x hx]

private theorem empty_covered (d : BitVec 256) : ¬ SecCoverage.Covered [] (SecCoverage.fields d) := by
  intro covered
  obtain ⟨_, mem, _⟩ := covered ⟨0, by decide⟩
  cases mem

private theorem eval_law_event {α : Type} (p q : ProbComp α)
    (law : 𝒮[p] = 𝒮[q]) (P : α → Prop) : Pr[P | p] = Pr[P | q] := by
  rw [← probEvent_evalSPMF, law, probEvent_evalSPMF]

private theorem monitor_run_query {α : Type} (t : Tables) (fields : List SecCoverage.Fields)
    (q : GameSpec.Domain) (k : GameSpec.Range q → OracleComp GameSpec α)
    (s : BlindState) (seen : BlindCore.Record Address × Bool) :
    monitor t (Security.blindRun (t.params fields) (GameSpec.query q >>= k) s) seen =
      monitor t (Security.blindHandler (t.params fields) q s) seen >>= fun z =>
        match z.1.1 with
        | none => pure ((none, z.1.2), z.2)
        | some x => monitor t (Security.blindRun (t.params fields) (k x) z.1.2) z.2 := by
  rw [Security.blindRun, construct_query_bind, monitor_bind]
  apply bind_congr
  rintro ⟨⟨_ | x, st⟩, seen⟩
  · exact monitor_pure _ _ _
  · rfl

private theorem run_monitor_bad {α : Type} (t : Tables) (fields : List SecCoverage.Fields)
    (q : OracleComp GameSpec α) (s : BlindState) (m : BlindCore.Record Address × Bool)
    (out : (Option α × BlindState) × (BlindCore.Record Address × Bool))
    (ran : out ∈ support (monitor t (Security.blindRun (t.params fields) q s) m))
    (bad : (∃ r ∈ s.trace, Security.SecretRequest t.key r) ∨ s.advanced = true ∨ m.2 = true) :
    (∃ r ∈ out.1.2.trace, Security.SecretRequest t.key r) ∨ out.1.2.advanced = true ∨ out.2.2 = true := by
  have ext := run_extends (t.params fields) q s out.1 (support_fixed t _ _ out ran)
  rcases bad with ⟨r, hr, hit⟩ | ha | hb
  · exact Or.inl ⟨r, ext.trace hr, hit⟩
  · refine Or.inr (Or.inl ?_)
    cases h : out.1.2.advanced
    · rw [ext.advanced h] at ha
      contradiction
    · rfl
  · refine Or.inr (Or.inr ?_)
    rcases m with ⟨seen, was⟩
    change was = true at hb
    subst was
    exact monitor_sticky t _ _ out ran

open private specHandlers logging_run from ShrincsGolfCandidate.V1.SecTransfer

private theorem idealRun_projection {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (u : Nat) (log : GameLog) (trace : List Query) :
    (fun z => ((z.1, z.2.2.1.reverse), z.2.1)) <$> idealRun h sk p u log trace =
      (fun z => ((z.1.1, log.reverse ++ z.1.2), z.2)) <$>
        ((simulateQ (specHandlers h (Security.entries h) sk) p).run).run u := by
  induction p using OracleComp.inductionOn generalizing u log trace with
  | pure x =>
    simp [idealRun, WriterT.run_pure]
  | query_bind q k ih =>
    rw [idealRun, construct_query_bind, map_bind]
    simp only [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, StateT.run_bind, map_bind]
    have effect :
        ((specHandlers h (Security.entries h) sk q).run).run u =
          (fun x => ((x, (addLog q x []).reverse), u + idealCost h sk q)) <$> idealAnswer h sk q := by
      rcases q with (⟨coin | q⟩ | msg)
      · change (fun z : GameSpec.Range (.inl (.inl coin)) × Nat => ((z.1, []), z.2)) <$>
          (SecTransfer.fixedRun h (World.query (.inl coin))).run u = _
        rw [show (liftM (World.query (.inl coin)) : OracleComp World _) =
            ((liftM (World.query (.inl coin)) : OracleComp World _) >>= pure) by simp]
        rw [SecTransfer.fixedRun_query]
        simp only [SecTransfer.fixedRun_pure, StateT.run_pure, ← map_eq_pure_bind, Functor.map_map]
        rfl
      · change (fun z : BitVec 256 × Nat => ((z.1, []), z.2)) <$>
          (SecTransfer.fixedRun h (World.query (.inr q))).run u = _
        rw [show (liftM (World.query (.inr q)) : OracleComp World _) =
            ((liftM (World.query (.inr q)) : OracleComp World _) >>= pure) by simp]
        rw [SecTransfer.fixedRun_query]
        simp only [SecTransfer.fixedRun_pure, StateT.run_pure]
        rfl
      · change (((QueryImpl.withLogging (spec := SigningSpec Images.submission.sizes)
          (fun m => SecTransfer.entry (Security.entries h) .sign (sk, m)) msg).run)).run u = _
        rw [logging_run, StateT.run_map, SecTransfer.entry_run, map_pure]
        rfl
    rw [effect, bind_map_left]
    apply bind_congr
    intro x
    change (fun z => ((z.1, z.2.2.1.reverse), z.2.1)) <$> idealRun h sk (k x) _ _ _ = _
    rw [ih]
    simp only [StateT.run_map, Functor.map_map]
    have append : (addLog q x log).reverse = log.reverse ++ (addLog q x []).reverse := by
      cases q with
      | inl q => simp [addLog]
      | inr m => simp [addLog]
    simp only [append, List.append_assoc]

private noncomputable def queryGame (a : Security.V1Adversary) (pk : PublicKey) :
    OracleComp GameSpec (Option (Forgery Images.submission.sizes) × Bool) := do
  let f ← a pk
  let some f := f | return (none, false)
  let accepted ← liftHash (SecBlindGame.verifyOracle f.message pk (decodeSig f.signature))
  return (some f, accepted)

private def Won (out : Option (Forgery Images.submission.sizes) × Bool) (log : GameLog) : Prop :=
  ∃ f, out.1 = some f ∧ out.2 = true ∧ ¬ log.Contains f.message f.signature

private theorem idealRun_bind {α β : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (k : α → OracleComp GameSpec β) (u : Nat) (log : GameLog) (trace : List Query) :
    idealRun h sk (p >>= k) u log trace =
      idealRun h sk p u log trace >>= fun x => idealRun h sk (k x.1) x.2.1 x.2.2.1 x.2.2.2 := by
  induction p using OracleComp.inductionOn generalizing u log trace with
  | pure x => simp [idealRun]
  | query_bind q k' ih =>
    simp only [idealRun, bind_assoc, construct_query_bind]
    exact bind_congr fun x => ih x _ _ _

private theorem idealRun_monotone {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (u : Nat) (log : GameLog) (trace : List Query) (out : α × Nat × GameLog × List Query)
    (run : out ∈ support (idealRun h sk p u log trace)) :
    u ≤ out.2.1 ∧ log.length ≤ out.2.2.1.length := by
  induction p using OracleComp.inductionOn generalizing u log trace with
  | pure x =>
    simp only [idealRun, construct_pure, mem_support_pure_iff] at run
    subst out
    exact ⟨le_rfl, le_rfl⟩
  | query_bind q k ih =>
    simp only [idealRun, construct_query_bind, mem_support_bind_iff] at run
    obtain ⟨x, _, tail⟩ := run
    obtain ⟨hu, hl⟩ := ih x _ _ _ tail
    exact ⟨(Nat.le_add_right _ _).trans hu, Nat.le_trans (by cases q <;> simp [addLog]) hl⟩

private theorem terminal_probability (t : Tables) (a : Security.V1Adversary)
    (tape : List SecAdvance.Row) (Q : Nat) (enough : 374783 ≤ Q) (len : tape.length = LIFETIME) :
    let p := monitor t (Security.blindExperiment a (t.params (SecCoverage.history tape)) tape Q)
      (fun _ => none, false)
    Pr[fun out => out.1.1 = true ∨
      (∃ q ∈ out.1.2.trace, Security.SecretRequest t.key q) ∨ out.1.2.advanced = true ∨ out.2.2 = true | p] ≤
    Pr[fun out => Security.blindBad (tape, out, t.key) | p] := by
  dsimp only
  apply mean_event_mono
  intro out run event
  rcases event with win | secret | advance | binding
  · exact terminal_win_implies_bad t a tape Q enough len out run win
  · exact Or.inl (Or.inl (Or.inl secret))
  · exact Or.inl (Or.inl (Or.inr advance))
  · exact Or.inr binding

private def eraseCoverage (s : BlindState) : BlindState := {s with covered := false}

private def mapState {α : Type} (f : BlindState → BlindState) :
    (α × BlindState) × (BlindCore.Record Address × Bool) →
      (α × BlindState) × (BlindCore.Record Address × Bool)
  | ((x, st), m) => ((x, f st), m)

private theorem cost_history (t : Tables) (fields : List SecCoverage.Fields) (tree : BitVec 64) :
    Security.signingCost (t.params fields) tree = Security.signingCost (t.params []) tree := by
  unfold Security.signingCost
  rfl

private theorem finish_erase (t : Tables) (fields : List SecCoverage.Fields) (m : Message)
    (r : SecAdvance.Row) (s : BlindState) (seen : BlindCore.Record Address × Bool) :
    mapState eraseCoverage <$> monitor t (Security.finishSign (t.params fields) m r s) seen =
      monitor t (Security.finishSign (t.params []) m r (eraseCoverage s)) seen := by
  have cost := cost_history t fields (parseDigest r.2).1
  by_cases exceed : 1474554 + Security.signingCost (t.params []) (parseDigest r.2).1 > s.remaining
  · simp only [Security.finishSign, eraseCoverage, cost, exceed, if_true, monitor_pure, map_pure]
    rfl
  · simp only [Security.finishSign, eraseCoverage, cost, exceed, if_false, Security.disclose, bind_assoc, pure_bind,
      reply_history, monitor_bind, map_bind, monitor_pure, map_pure]
    apply bind_congr
    rintro ⟨⟨answer, c⟩, labels⟩
    rfl

private theorem handler_erase (t : Tables) (fields : List SecCoverage.Fields)
    (q : GameSpec.Domain) (s : BlindState) (seen : BlindCore.Record Address × Bool) :
    mapState eraseCoverage <$> monitor t (Security.blindHandler (t.params fields) q s) seen =
      monitor t (Security.blindHandler (t.params []) q (eraseCoverage s)) seen := by
  classical
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [Security.blindHandler, simulateQ_map, monitor, StateT.run_map, Functor.map_map]
    rfl
  · by_cases exhausted : s.remaining = 0
    · simp only [Security.blindHandler, Security.blindHash, eraseCoverage, exhausted, if_true, monitor_pure, map_pure, mapState]
    · by_cases digest : tagOf q = 3
      · simp only [Security.blindHandler, Security.blindHash, eraseCoverage, exhausted, digest, if_false, if_true,
          monitor_bind, map_bind, monitor_pure, map_pure]
        apply bind_congr
        rintro ⟨⟨x, d⟩, labels⟩
        have no : ¬ (s.digests.cache q = none ∧ SecCoverage.Covered [] (SecCoverage.fields x)) :=
          fun h => empty_covered x h.2
        simp only [mapState, eraseCoverage, Tables.params, no, decide_false, Bool.false_or]
      · cases hd : SecBlindGame.decodeGrind q <;>
          simp only [Security.blindHandler, Security.blindHash, eraseCoverage, exhausted, digest, hd, if_false, monitor_bind,
            map_bind, monitor_pure, map_pure] <;> apply bind_congr
        · rintro ⟨⟨x, c⟩, labels⟩
          rfl
        · rintro ⟨x, labels⟩
          rfl
  · by_cases capped : s.log.length ≥ LIFETIME
    · simp only [Security.blindHandler, Security.blindSign, eraseCoverage, capped, if_true, monitor_pure, map_pure]
      rfl
    · simp only [Security.blindHandler, Security.blindSign, eraseCoverage, capped, if_false, monitor_bind, map_bind]
      apply bind_congr
      rintro ⟨⟨row, d, tape⟩, labels⟩
      exact finish_erase t fields msg row _ labels

private theorem blindRun_erase {α : Type} (t : Tables) (fields : List SecCoverage.Fields)
    (p : OracleComp GameSpec α) (s : BlindState) (seen : BlindCore.Record Address × Bool) :
    mapState eraseCoverage <$> monitor t (Security.blindRun (t.params fields) p s) seen =
      monitor t (Security.blindRun (t.params []) p (eraseCoverage s)) seen := by
  induction p using OracleComp.inductionOn generalizing s seen with
  | pure x =>
    simp only [Security.blindRun, construct_pure, monitor_pure, map_pure]
    rfl
  | query_bind q k ih =>
    rw [monitor_run_query, monitor_run_query, map_bind, ← handler_erase, bind_map_left]
    apply bind_congr
    rintro ⟨⟨_ | x, st⟩, labels⟩
    · rw [map_pure]
      rfl
    · exact ih x st labels

private theorem blindRun_bind {α β : Type} (params : BlindParameters) (p : OracleComp GameSpec α)
    (k : α → OracleComp GameSpec β) (s : BlindState) :
    Security.blindRun params (p >>= k) s = Security.blindRun params p s >>= fun x =>
      match x.1 with
      | none => pure (none, x.2)
      | some a => Security.blindRun params (k a) x.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => simp [Security.blindRun]
  | query_bind q k' ih =>
    simp only [Security.blindRun, bind_assoc, construct_query_bind]
    apply bind_congr
    rintro ⟨_ | v, st⟩
    · rw [pure_bind]
    · exact ih v st

private theorem blindGame_eq {α : Type} (t : Tables) (fields : List SecCoverage.Fields)
    (a : Security.V1Adversary) (tape : List SecAdvance.Row) (Q : Nat) (enough : 374783 ≤ Q)
    (P : (Bool × BlindState) × (BlindCore.Record Address × Bool) → α) :
    P <$> monitor t (Security.blindExperiment a (t.params fields) tape Q) (fun _ => none, false) =
      monitor t (Security.disclose SecBlindGame.keygenReceipt (Security.initialBlind tape Q)) (fun _ => none, false) >>=
        fun z => (fun r =>
          let win : Bool := match r.1.1 with
            | some (some f, b) => b && decide (¬ r.1.2.log.Contains f.message f.signature)
            | _ => false
          P ((win, r.1.2), r.2)) <$>
          monitor t (Security.blindRun (t.params fields) (queryGame a z.1.1) z.1.2) z.2 := by
  classical
  simp only [Security.blindExperiment, Nat.not_lt_of_ge enough, if_false, monitor_bind, map_bind,
    queryGame, blindRun_bind]
  apply bind_congr
  rintro ⟨⟨pk, s⟩, seen⟩
  apply bind_congr
  rintro ⟨⟨_ | (_ | f), st⟩, labels⟩
  · simp only [monitor_pure, map_pure]
  · simp only [Security.blindRun, construct_pure, monitor_pure, map_pure]
  · simp only [blindRun_bind, monitor_bind, map_bind]
    apply bind_congr
    rintro ⟨⟨_ | accepted, fin⟩, final⟩ <;>
      simp only [Security.blindRun, construct_pure, monitor_pure, map_pure] <;> rfl

private def putTape (s : BlindState) (tape : List SecAdvance.Row) : BlindState := {s with tape := tape}

private theorem finish_tape (t : Tables) (fields : List SecCoverage.Fields) (m : Message)
    (r : SecAdvance.Row) (s : BlindState) (seen : BlindCore.Record Address × Bool)
    (tape : List SecAdvance.Row) :
    monitor t (Security.finishSign (t.params fields) m r (putTape s tape)) seen =
      mapState (fun s => putTape s tape) <$> monitor t (Security.finishSign (t.params fields) m r s) seen := by
  by_cases exceed : 1474554 + Security.signingCost (t.params fields) (parseDigest r.2).1 > s.remaining
  · simp only [Security.finishSign, putTape, exceed, if_true, monitor_pure, map_pure, mapState]
  · simp only [Security.finishSign, putTape, exceed, if_false, Security.disclose, bind_assoc, pure_bind,
      monitor_bind, map_bind, monitor_pure, map_pure]
    apply bind_congr
    rintro ⟨⟨answer, c⟩, labels⟩
    rfl

private theorem hash_tape (t : Tables) (fields : List SecCoverage.Fields) (q : Query)
    (s : BlindState) (seen : BlindCore.Record Address × Bool) (tape : List SecAdvance.Row) :
    monitor t (Security.blindHash (t.params fields) q (putTape s tape)) seen =
      mapState (fun s => putTape s tape) <$> monitor t (Security.blindHash (t.params fields) q s) seen := by
  by_cases exhausted : s.remaining = 0
  · simp only [Security.blindHash, putTape, exhausted, if_true, monitor_pure, map_pure, mapState]
  · by_cases digest : tagOf q = 3
    · simp only [Security.blindHash, putTape, exhausted, digest, if_false, if_true,
        monitor_bind, map_bind, monitor_pure, map_pure]
      apply bind_congr
      rintro ⟨⟨x, d⟩, labels⟩
      rfl
    · cases hd : SecBlindGame.decodeGrind q <;>
        simp only [Security.blindHash, putTape, exhausted, digest, hd, if_false, monitor_bind,
          map_bind, monitor_pure, map_pure] <;> apply bind_congr
      · rintro ⟨⟨x, c⟩, labels⟩
        rfl
      · rintro ⟨x, labels⟩
        rfl

private def takesRow (s : BlindState) (q : GameSpec.Domain) : Prop :=
  match q with
  | .inl _ => False
  | .inr m => s.log.length < LIFETIME ∧ s.digests.signed m = none

private theorem handler_tape (t : Tables) (fields : List SecCoverage.Fields) (q : GameSpec.Domain)
    (s : BlindState) (seen : BlindCore.Record Address × Bool) (tape : List SecAdvance.Row)
    (no : ¬ takesRow s q) :
    monitor t (Security.blindHandler (t.params fields) q (putTape s tape)) seen =
      mapState (fun s => putTape s tape) <$> monitor t (Security.blindHandler (t.params fields) q s) seen := by
  classical
  rcases q with (⟨coin | q⟩ | msg)
  · simp only [Security.blindHandler, simulateQ_map, monitor, StateT.run_map, Functor.map_map]
    rfl
  · exact hash_tape t fields q s seen tape
  · by_cases capped : s.log.length ≥ LIFETIME
    · simp only [Security.blindHandler, Security.blindSign, putTape, capped, if_true, monitor_pure, map_pure, mapState]
    · cases assigned : s.digests.signed msg with
      | none => exact (no ⟨Nat.lt_of_not_ge capped, assigned⟩).elim
      | some row =>
        simp only [Security.blindHandler, Security.blindSign, SecAdvance.signFrom, putTape,
          capped, assigned, if_false, monitor_bind, monitor_coins, map_pure, pure_bind]
        simpa only [putTape] using finish_tape t fields msg row
          {s with advanced := s.advanced || decide (some row = none ∧ SecAdvance.advance s.digests msg row)}
          seen tape

private theorem handler_cons (t : Tables) (fields : List SecCoverage.Fields) (s : BlindState)
    (seen : BlindCore.Record Address × Bool) (msg : Message) (r : SecAdvance.Row) (tail : List SecAdvance.Row)
    (fresh : takesRow s (.inr msg)) :
    monitor t (Security.blindHandler (t.params fields) (.inr msg) (putTape s (r :: tail))) seen =
      let after := {s with
        digests := SecAdvance.install s.digests msg r
        advanced := s.advanced || @decide (SecAdvance.advance s.digests msg r) (Classical.propDecidable _)}
      mapState (fun st => putTape st tail) <$> monitor t (Security.finishSign (t.params fields) msg r after) seen := by
  classical
  obtain ⟨available, assigned⟩ := fresh
  simp only [Security.blindHandler, Security.blindSign, putTape, Nat.not_le_of_lt available,
    SecAdvance.signFrom, assigned, if_false, monitor_bind, monitor_coins, map_pure, pure_bind,
    true_and]
  simpa only [putTape] using finish_tape t fields msg r
    {s with
      digests := SecAdvance.install s.digests msg r
      advanced := s.advanced || decide (SecAdvance.advance s.digests msg r)} seen tail

private theorem handler_nil (t : Tables) (fields : List SecCoverage.Fields) (s : BlindState)
    (seen : BlindCore.Record Address × Bool) (msg : Message) (fresh : takesRow s (.inr msg)) :
    monitor t (Security.blindHandler (t.params fields) (.inr msg) (putTape s [])) seen =
      SecAdvance.draw >>= fun r =>
        let after := {s with
          digests := SecAdvance.install s.digests msg r
          advanced := s.advanced || @decide (SecAdvance.advance s.digests msg r) (Classical.propDecidable _)}
        mapState (fun st => putTape st []) <$> monitor t (Security.finishSign (t.params fields) msg r after) seen := by
  classical
  obtain ⟨available, assigned⟩ := fresh
  simp only [Security.blindHandler, Security.blindSign, putTape, Nat.not_le_of_lt available,
    SecAdvance.signFrom, assigned, if_false, monitor_bind, monitor_coins, true_and,
    Functor.map_map, bind_map_left]
  apply bind_congr
  intro r
  simpa only [putTape] using finish_tape t fields msg r
    {s with
      digests := SecAdvance.install s.digests msg r
      advanced := s.advanced || decide (SecAdvance.advance s.digests msg r)} seen []

private theorem mapState_eq {α : Type} (f : BlindState → BlindState)
    (x : (α × BlindState) × (BlindCore.Record Address × Bool)) :
    mapState f x = ((x.1.1, f x.1.2), x.2) := by
  rcases x with ⟨⟨_, _⟩, _⟩
  rfl

private theorem tape_law {α : Type} (t : Tables) (fields : List SecCoverage.Fields)
    (p : OracleComp GameSpec α) (s : BlindState) (seen : BlindCore.Record Address × Bool) (n : Nat) :
    let run (rows : List SecAdvance.Row) :=
      mapState (fun st => putTape st []) <$>
        monitor t (Security.blindRun (t.params fields) p (putTape s rows)) seen
    𝒮[SecAdvance.sample n >>= run] = 𝒮[run []] := by
  dsimp only
  induction p using OracleComp.inductionOn generalizing s seen n with
  | pure x =>
    simp only [Security.blindRun, construct_pure, monitor_pure, map_pure]
    change 𝒮[SecAdvance.sample n >>= fun _ => pure ((some x, putTape s []), seen)] = _
    apply evalSPMF_ext
    intro z
    rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
    rfl
  | query_bind q k ih =>
    simp only [monitor_run_query, map_bind]
    let finish (x : Option (GameSpec.Range q) × BlindState × (BlindCore.Record Address × Bool)) :
        List SecAdvance.Row → ProbComp ((Option α × BlindState) × (BlindCore.Record Address × Bool)) :=
      fun rows => mapState (fun st => putTape st []) <$>
        (match x.1 with
        | none => pure ((none, putTape x.2.1 rows), x.2.2)
        | some v => monitor t (Security.blindRun (t.params fields) (k v) (putTape x.2.1 rows)) x.2.2)
    have law (x : (Option (GameSpec.Range q) × BlindState) × (BlindCore.Record Address × Bool))
        (n : Nat) : 𝒮[SecAdvance.sample n >>= finish (x.1.1, x.1.2, x.2)] =
          𝒮[finish (x.1.1, x.1.2, x.2) []] := by
      rcases x with ⟨⟨_ | v, st⟩, labels⟩
      · simp only [finish, map_pure, mapState, putTape]
        apply evalSPMF_ext
        intro z
        rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]
      · exact ih v st labels n
    by_cases new : takesRow s q
    · cases q with
      | inl w => exact new.elim
      | inr msg =>
        cases n with
        | zero => simp only [SecAdvance.sample, pure_bind]
        | succ n =>
          simp only [SecAdvance.sample, bind_assoc, pure_bind, handler_cons t fields s seen msg _ _ new,
            handler_nil t fields s seen msg new, bind_map_left, mapState_eq]
          apply evalSPMF_bind_congr' _
          intro row
          let after := {s with
            digests := SecAdvance.install s.digests msg row
            advanced := s.advanced || @decide (SecAdvance.advance s.digests msg row) (Classical.propDecidable _)}
          let step := monitor t (Security.finishSign (t.params fields) msg row after) seen
          change 𝒮[SecAdvance.sample n >>= fun rows => step >>= fun x =>
            finish (x.1.1, x.1.2, x.2) rows] = 𝒮[step >>= fun x =>
              finish (x.1.1, x.1.2, x.2) []]
          rw [evalSPMF_bind_bind_swap]
          exact evalSPMF_bind_congr' _ fun x => law x n
    · simp only [handler_tape t fields q s seen _ new, bind_map_left, mapState_eq]
      let step := monitor t (Security.blindHandler (t.params fields) q s) seen
      change 𝒮[SecAdvance.sample n >>= fun rows => step >>= fun x =>
        finish (x.1.1, x.1.2, x.2) rows] = 𝒮[step >>= fun x =>
          finish (x.1.1, x.1.2, x.2) []]
      rw [evalSPMF_bind_bind_swap]
      exact evalSPMF_bind_congr' _ fun x => law x n

open private prfMsg_injective from ShrincsGolfCandidate.V1.SecFinalTransfer
open private request_fixed from ShrincsGolfCandidate.V1.SecBlindGame

private structure MemoAgrees (t : Tables) (memo : QueryCache HashSpec) (d : SecAdvance.State) : Prop where
  digest : ∀ q, tagOf q = 3 → memo q = d.cache q
  prf : ∀ m, memo (reqPrfMsg (skPrf t.key) m) = (d.signed m).map Prod.fst

private theorem MemoAgrees.initial (t : Tables) : MemoAgrees t ∅ SecAdvance.initial := by
  constructor <;> simp [SecAdvance.initial]

private theorem MemoAgrees.opened {t : Tables} {memo : QueryCache HashSpec} {d : SecAdvance.State}
    (inv : MemoAgrees t memo d) (q : Query) (tag : tagOf q = 3) (y : BitVec 256) :
    MemoAgrees t (memo.cacheQuery q y) {d with cache := d.cache.cacheQuery q y} := by
  constructor
  · intro r hr
    by_cases same : r = q
    · subst r
      simp only [QueryCache.cacheQuery_self]
    · simp only [QueryCache.cacheQuery_of_ne _ _ same]
      exact inv.digest r hr
  · intro m
    have ne : reqPrfMsg (skPrf t.key) m ≠ q := by
      intro eq
      have tags := congrArg tagOf eq
      rw [tag, tagOf_reqPrfMsg] at tags
      contradiction
    rw [QueryCache.cacheQuery_of_ne _ _ ne]
    exact inv.prf m

private theorem MemoAgrees.installed {t : Tables} {memo : QueryCache HashSpec} {d : SecAdvance.State}
    (inv : MemoAgrees t memo d) (m : Message) (r : SecAdvance.Row) :
    MemoAgrees t
      ((memo.cacheQuery (reqPrfMsg (skPrf t.key) m) r.1).cacheQuery (SecAdvance.digestQuery m r) r.2)
      (SecAdvance.install d m r) := by
  constructor
  · intro q hq
    have ne : q ≠ reqPrfMsg (skPrf t.key) m := by
      intro eq
      rw [eq, tagOf_reqPrfMsg] at hq
      contradiction
    by_cases same : q = SecAdvance.digestQuery m r
    · subst q
      simp only [SecAdvance.install, QueryCache.cacheQuery_self]
    · simp only [SecAdvance.install, QueryCache.cacheQuery_of_ne _ _ same, QueryCache.cacheQuery_of_ne _ _ ne]
      exact inv.digest q hq
  · intro n
    have ne : reqPrfMsg (skPrf t.key) n ≠ SecAdvance.digestQuery m r := by
      intro eq
      have tags := congrArg tagOf eq
      rw [tagOf_reqPrfMsg] at tags
      change 2 = tagOf (reqHMsg (loNode r.1) m) at tags
      rw [tagOf_reqHMsg] at tags
      contradiction
    rw [QueryCache.cacheQuery_of_ne _ _ ne]
    by_cases same : n = m
    · subst n
      simp only [SecAdvance.install, QueryCache.cacheQuery_self, Function.update_self, Option.map_some]
    · simp only [SecAdvance.install, QueryCache.cacheQuery_of_ne _ _ (fun eq =>
        same (prfMsg_injective (skPrf t.key) eq)), Function.update_of_ne same]
      exact inv.prf n

private theorem read_completion (t : Tables) (memo : QueryCache HashSpec) (q : Query)
    (inside : q ∈ t.queries) (region : DigestRegion t.key q) {α : Type}
    (k : BitVec 256 → Hash → ProbComp α) :
    𝒮[($ᵗ SecPlanting.Words t.queries) >>= fun draws =>
        k (complete t memo draws q) (complete t memo draws)] =
      𝒮[(HashSpec.randomOracle q).run memo >>= fun z =>
        ($ᵗ SecPlanting.Words t.queries) >>= fun draws => k z.1 (complete t z.2 draws)] := by
  simpa only [complete, show ∀ d : Hash, digestHash t.key t.planted d q = d q from
    fun _ => if_pos region] using
    SecTransfer.extend_sample_query t.queries memo q inside (fun y h => k y (digestHash t.key t.planted h))

private theorem read_open (t : Tables) (memo : QueryCache HashSpec) (q : Query)
    (inside : q ∈ t.queries) (region : DigestRegion t.key q)
    (fresh : memo q = none) {α : Type} (k : BitVec 256 → Hash → ProbComp α) :
    𝒮[($ᵗ SecPlanting.Words t.queries) >>= fun draws =>
        k (complete t memo draws q) (complete t memo draws)] =
      𝒮[($ᵗ BitVec 256) >>= fun y =>
        ($ᵗ SecPlanting.Words t.queries) >>= fun draws =>
          k y (complete t (memo.cacheQuery q y) draws)] := by
  rw [read_completion t memo q inside region, randomOracle.run_eq]
  simp only [fresh, bind_assoc, pure_bind]

private theorem complete_cached (t : Tables) (memo : QueryCache HashSpec) (q : Query)
    (region : DigestRegion t.key q) (y : BitVec 256) (cached : memo q = some y)
    (w : SecPlanting.Words t.queries) : complete t memo w q = y := by
  simp only [complete, digestHash, if_pos region, SecTransfer.extend, cached, Option.getD_some]

private theorem complete_sign_open (t : Tables) (memo : QueryCache HashSpec) (m : Message)
    (fresh : memo (reqPrfMsg (skPrf t.key) m) = none) {α : Type}
    (result : SecAdvance.Row → Hash → ProbComp α) :
    let prf := reqPrfMsg (skPrf t.key) m
    let H := fun y => reqHMsg (loNode y) m
    𝒮[($ᵗ SecPlanting.Words t.queries) >>= fun w =>
      let h := complete t memo w
      result (h prf, h (H (h prf))) h] =
      𝒮[($ᵗ BitVec 256) >>= fun y =>
        let withPrf := memo.cacheQuery prf y
        (HashSpec.randomOracle (H y)).run withPrf >>= fun z =>
          ($ᵗ SecPlanting.Words t.queries) >>= fun w => result (y, z.1) (complete t z.2 w)] := by
  dsimp only
  let prf := reqPrfMsg (skPrf t.key) m
  let digest (y : BitVec 256) := reqHMsg (loNode y) m
  have inside : prf ∈ t.queries := t.all ((SecPlanting.mem_structuredQueries _).mpr (by change (0 : Nat) < 6; decide))
  rw [read_open t memo prf inside (Or.inr ⟨m, rfl⟩) fresh
    (fun y h => result (y, h (digest y)) h)]
  apply evalSPMF_bind_congr' _
  intro y
  exact read_completion t (memo.cacheQuery prf y) (digest y)
    (t.all ((SecPlanting.mem_structuredQueries _).mpr (by change (0 : Nat) < 6; decide)))
    (Or.inl (tagOf_reqHMsg ..)) (fun d h => result (y, d) h)

private theorem ordinary_deterministic (t : Tables) (fields : List SecCoverage.Fields)
    (s : BlindState) (q : Query) (tag : tagOf q ≠ 3) :
    ∃ z, monitor t (Security.blindHash (t.params fields) q s) (s.circuit.seen, false) = pure z := by
  by_cases empty : s.remaining = 0
  · exact ⟨((none, s), s.circuit.seen, false), by simp only [Security.blindHash, empty, if_true, monitor_pure]⟩
  cases h : SecBlindGame.decodeGrind q with
  | none =>
    obtain ⟨z, step⟩ := request_fixed SecBlindGame.decodeFrame t.low t.high t.residual q s.circuit false
    have step' : monitor t (SecBlindGame.request SecBlindGame.decodeFrame (t.params fields).high q s.circuit)
        (s.circuit.seen, false) = pure z := step
    simp only [Security.blindHash, empty, tag, h, if_false, monitor_bind, step', pure_bind, monitor_pure]
    exact ⟨_, rfl⟩
  | some input =>
    have step : ∃ z, monitor t (SecBlindGame.grindRequest t.prefixes q input s.circuit)
        (s.circuit.seen, false) = pure z := by
      unfold SecBlindGame.grindRequest BlindCore.grindQuery
      split
      · exact ⟨_, monitor_pure ..⟩
      · split
        · exact ⟨_, rfl⟩
        · split <;> first | exact ⟨_, monitor_pure ..⟩ | exact ⟨_, rfl⟩
    obtain ⟨z, step⟩ := step
    have step' : monitor t (SecBlindGame.grindRequest (t.params fields).grinds q input s.circuit)
        (s.circuit.seen, false) = pure z := step
    simp only [Security.blindHash, empty, tag, h, if_false, monitor_bind, step', pure_bind, monitor_pure]
    exact ⟨_, rfl⟩

private def CutWin {α : Type} (P : α → GameLog → Prop) (Q : Nat)
    (z : α × Nat × GameLog × List Query) : Prop :=
  P z.1 z.2.2.1 ∧ z.2.1 ≤ Q ∧ z.2.2.1.WithinLifetime

private def BadState (t : Tables) (s : BlindState) (bad : Bool) : Prop :=
  (∃ q ∈ s.trace, Security.SecretRequest t.key q) ∨ s.advanced = true ∨ bad = true

private def BlindWin {α : Type} (t : Tables) (P : α → GameLog → Prop)
    (z : (Option α × BlindState) × (BlindCore.Record Address × Bool)) : Prop :=
  (∃ x, z.1.1 = some x ∧ P x z.1.2.log) ∨ BadState t z.1.2 z.2.2

private def QueryCover {α : Type} (E : Finset Query) (p : OracleComp GameSpec α) : Prop :=
  OracleComp.construct (fun _ => True) (fun q _ tails =>
    (match q with | .inl (.inr q) => q ∈ E | _ => True) ∧ ∀ x, tails x) p

private noncomputable def eagerRun {α : Type} (t : Tables) (memo : QueryCache HashSpec)
    (p : OracleComp GameSpec α) (u : Nat) (s : BlindState) : ProbComp (α × Nat × GameLog × List Query) :=
  ($ᵗ SecPlanting.Words t.queries) >>= fun w => idealRun (complete t memo w) t.key p u s.log s.trace

private theorem eager_next {α : Type} (t : Tables) (memo : QueryCache HashSpec)
    (q : GameSpec.Domain) (k : GameSpec.Range q → OracleComp GameSpec α) (u : Nat) (s : BlindState) :
    eagerRun t memo (GameSpec.query q >>= k) u s =
      ($ᵗ SecPlanting.Words t.queries) >>= fun w =>
        let h := complete t memo w
        idealAnswer h t.key q >>= fun x =>
          idealRun h t.key (k x) (u + idealCost h t.key q) (addLog q x s.log) (addTrace q s.trace) := by
  simp only [eagerRun, idealRun, construct_query_bind]

private theorem over_budget {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (P : α → GameLog → Prop) (Q u : Nat) (s : BlindState) (large : Q < u) :
    Pr[CutWin P Q | idealRun h sk p u s.log s.trace] = 0 := by
  apply probEvent_eq_zero_iff.mpr
  intro z hz hWin
  exact Nat.not_le_of_gt large ((idealRun_monotone h sk p u _ _ z hz).1.trans hWin.2.1)

private theorem over_lifetime {α : Type} (h : Hash) (sk : SecretKey) (p : OracleComp GameSpec α)
    (P : α → GameLog → Prop) (Q u : Nat) (log : GameLog) (trace : List Query) (large : LIFETIME < log.length) :
    Pr[CutWin P Q | idealRun h sk p u log trace] = 0 := by
  apply probEvent_eq_zero_iff.mpr
  intro z hz hWin
  exact Nat.not_le_of_gt large ((idealRun_monotone h sk p u _ _ z hz).2.trans hWin.2.2)

private theorem bad_tail_one {α : Type} (t : Tables) (P : α → GameLog → Prop)
    (p : OracleComp GameSpec α) (s : BlindState) (seen : BlindCore.Record Address × Bool)
    (bad : BadState t s seen.2) :
    Pr[BlindWin t P | monitor t (Security.blindRun (t.params []) p s) seen] = 1 := by
  apply mean_event_one
  intro out ran
  exact Or.inr (run_monitor_bad t [] p s seen out ran bad)

private theorem good_signature_step (t : Tables) (m : Message) (r : SecAdvance.Row)
    (h : Hash) (reference : Reference t h)
    (prf : h (reqPrfMsg (skPrf t.key) m) = r.1)
    (digest : h (SecAdvance.digestQuery m r) = r.2) :
    Security.entries h .sign (t.key, m) =
      (evalWithAnswerFn t.low (Security.blindReply (t.params []) r),
       1474554 + Security.signingCost (t.params []) (parseDigest r.2).1) := by
  have randomizer := (congrArg loNode prf).symm
  have pref (l : Fin 5) : SecFinalTransfer.InstalledPrefix h l.val (leafAt (parseDigest r.2).1 l.val)
      (treeAt (parseDigest r.2).1 (l.val + 1)) (childAt h t.key (parseDigest r.2).1 l.val)
      (Security.signingGrind (t.params []) (parseDigest r.2).1 l) := reference.prefixes _ l
  change ((v1SignStructF h t.key m).map encodeSig, signCallsF h t.key m) = _
  exact Prod.ext
    (Security.signing_reply_agrees h t.key m (t.params []) r t.low randomizer digest reference.installed
      pref).symm
    (Security.signing_cost_agrees h t.key m (t.params []) r randomizer digest pref)

private theorem finish_cache (t : Tables) (s : BlindState) (m : Message) (r : SecAdvance.Row)
    (valid : CacheValid t s.circuit)
    (afford : 1474554 + Security.signingCost (t.params []) (parseDigest r.2).1 ≤ s.remaining) :
    ∃ c : SecBlindGame.State Address, CacheValid t c ∧
      let reply := evalWithAnswerFn t.low (Security.blindReply (t.params []) r)
      let after := {s with
        circuit := c
        remaining := s.remaining - (1474554 + Security.signingCost (t.params []) (parseDigest r.2).1)
        log := ⟨m, reply⟩ :: s.log}
      monitor t (Security.finishSign (t.params []) m r s) (s.circuit.seen, false) =
        pure ((some reply, after), c.seen, false) := by
  let receipt := Security.blindReply (t.params []) r
  obtain ⟨c, same, sound, effect⟩ :=
    SecFinalTransfer.receipt_run_fixed t.low t.residual receipt s.circuit false
  refine ⟨c, ⟨⟨sound valid.1.seen, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro q y hy
    exact valid.1.cache q y (same ▸ hy)
  · intro q y f hy hf
    exact valid.1.separated q y f (same ▸ hy) hf
  · intro q y f hy hf
    exact valid.2 q y f (same ▸ hy) hf
  · have eq : monitor t ((simulateQ SecBlindGame.receiptOracle receipt).run s.circuit) (s.circuit.seen, false) =
        pure ((evalWithAnswerFn t.low receipt, c), c.seen, false) := effect
    simp only [Security.finishSign, show ¬ (1474554 + Security.signingCost (t.params []) (parseDigest r.2).1)
      > s.remaining from Nat.not_lt_of_ge afford, if_false, Security.disclose, bind_assoc, pure_bind,
      monitor_bind, monitor_pure]
    dsimp only [receipt] at eq
    rw [eq, pure_bind]

private theorem ordinary_good (t : Tables) (s : BlindState) (q : Query) (tag : tagOf q ≠ 3)
    (safe : ¬ Security.SecretRequest t.key q) (room : s.remaining ≠ 0) (valid : CacheValid t s.circuit)
    (z : (Option (BitVec 256) × BlindState) × (BlindCore.Record Address × Bool))
    (ran : z ∈ support (monitor t (Security.blindHash (t.params []) q s) (s.circuit.seen, false)))
    (clear : z.2.2 = false) :
    z.1.1 = some (t.planted q) ∧ z.2.1 = z.1.2.circuit.seen ∧ CacheValid t z.1.2.circuit ∧
      z.1.2.digests = s.digests ∧ z.1.2.tape = s.tape ∧ z.1.2.log = s.log ∧
      z.1.2.trace = q :: s.trace ∧ z.1.2.remaining = s.remaining - 1 := by
  cases decoded : SecBlindGame.decodeGrind q with
  | none =>
    simp only [Security.blindHash, room, tag, decoded, if_false, monitor_bind, mem_support_bind_iff,
      monitor_pure, mem_support_pure_iff] at ran
    obtain ⟨a, run, rfl⟩ := ran
    obtain ⟨reply, matched, state, _, _⟩ := frame_step t q s.circuit valid decoded safe a run clear
    exact ⟨congrArg some reply, matched, state, rfl, rfl, rfl, rfl, rfl⟩
  | some input =>
    simp only [Security.blindHash, room, tag, decoded, if_false, monitor_bind, mem_support_bind_iff,
      monitor_pure, mem_support_pure_iff] at ran
    obtain ⟨a, run, rfl⟩ := ran
    obtain ⟨reply, matched, state, _⟩ := grind_step t q s.circuit valid input decoded a run clear
    exact ⟨congrArg some reply, matched, state, rfl, rfl, rfl, rfl, rfl⟩

private def Comparison {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q : Nat)
    (p : OracleComp GameSpec α) : Prop :=
  ∀ (memo : QueryCache HashSpec) (u : Nat) (s : BlindState),
    MemoAgrees t memo s.digests → SecAdvance.Coherent s.digests →
    CacheValid t s.circuit → s.tape = [] → u + s.remaining = Q →
    Pr[CutWin P Q | eagerRun t memo p u s] ≤
      Pr[BlindWin t P | monitor t (Security.blindRun (t.params []) p s) (s.circuit.seen, false)]

private noncomputable def afterStep {α : Type} (t : Tables) (q : GameSpec.Domain)
    (k : GameSpec.Range q → OracleComp GameSpec α)
    (z : (Option (GameSpec.Range q) × BlindState) × (BlindCore.Record Address × Bool)) :
    ProbComp ((Option α × BlindState) × (BlindCore.Record Address × Bool)) :=
  match z.1.1 with
  | none => pure ((none, z.1.2), z.2)
  | some x => monitor t (Security.blindRun (t.params []) (k x) z.1.2) z.2

private theorem after_bad {α : Type} (t : Tables) (P : α → GameLog → Prop) (q : GameSpec.Domain)
    (k : GameSpec.Range q → OracleComp GameSpec α)
    (z : (Option (GameSpec.Range q) × BlindState) × (BlindCore.Record Address × Bool))
    (bad : BadState t z.1.2 z.2.2) :
    Pr[BlindWin t P | afterStep t q k z] = 1 := by
  rcases z with ⟨⟨_ | v, st⟩, seen, mark⟩
  · apply mean_event_one
    intro x h
    rw [afterStep, mem_support_pure_iff] at h
    subst x
    exact Or.inr bad
  · exact bad_tail_one t P (k v) st (seen, mark) bad

private theorem hash_budget_empty {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindState) (memo : QueryCache HashSpec) (q : Query) (k : BitVec 256 → OracleComp GameSpec α)
    (total : u + s.remaining = Q) (empty : s.remaining = 0) :
    Pr[CutWin P Q | eagerRun t memo (GameSpec.query (.inl (.inr q)) >>= k) u s] = 0 := by
  rw [eager_next]
  simp only [idealAnswer, pure_bind, idealCost, addLog, addTrace, probEvent_bind_eq_expectedValue]
  have bound : Q < u + 1 := by omega
  refine (expectedValue_congr_of_support (fun w _ => ?_)).trans (SecCoverage.mean_const _ _)
  exact over_budget _ _ _ P Q _ {s with trace := q :: s.trace} bound

private theorem sign_compare_after {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindState) (memo : QueryCache HashSpec)
    (m : Message) (r : SecAdvance.Row) (k : Option (Bytes 4794) → OracleComp GameSpec α)
    (valid : CacheValid t s.circuit) (inv : MemoAgrees t memo s.digests)
    (coherent : SecAdvance.Coherent s.digests) (tape : s.tape = [])
    (total : u + s.remaining = Q) (assigned : s.digests.signed m = some r)
    (ih : ∀ x, Comparison t P Q (k x)) :
    Pr[CutWin P Q | ($ᵗ SecPlanting.Words t.queries) >>= fun w =>
      let h := complete t memo w
      idealRun h t.key (k (Security.entries h .sign (t.key, m)).1)
        (u + (Security.entries h .sign (t.key, m)).2)
        (addLog (.inr m) (Security.entries h .sign (t.key, m)).1 s.log) s.trace] ≤
    Pr[BlindWin t P | monitor t (Security.finishSign (t.params []) m r s) (s.circuit.seen, false) >>=
      afterStep t (.inr m) k] := by
  let reply := evalWithAnswerFn t.low (Security.blindReply (t.params []) r)
  let charge := 1474554 + Security.signingCost (t.params []) (parseDigest r.2).1
  have entry (w : SecPlanting.Words t.queries) :
      Security.entries (complete t memo w) .sign (t.key, m) = (reply, charge) := by
    apply good_signature_step t m r (complete t memo w) (digest_reference t _)
    · apply complete_cached t memo _ (Or.inr ⟨m, rfl⟩)
      simp only [inv.prf m, assigned, Option.map_some]
    · have tag : tagOf (SecAdvance.digestQuery m r) = 3 := tagOf_reqHMsg ..
      exact complete_cached t memo _ (Or.inl tag) r.2 ((inv.digest _ tag).trans (coherent m r assigned)) w
  simp only [entry, addLog]
  by_cases afford : charge ≤ s.remaining
  · obtain ⟨c, cache, effect⟩ := finish_cache t s m r valid afford
    rw [effect, pure_bind]
    let next : BlindState := {s with
      circuit := c
      remaining := s.remaining - charge
      log := ⟨m, reply⟩ :: s.log}
    have budget : (u + charge) + next.remaining = Q := by
      change (u + charge) + (s.remaining - charge) = Q
      omega
    exact ih reply memo _ next inv coherent cache tape budget
  · have budget : Q < u + charge := by omega
    have none : Pr[CutWin P Q | ($ᵗ SecPlanting.Words t.queries) >>= fun w =>
        idealRun (complete t memo w) t.key (k reply) (u + charge) (⟨m, reply⟩ :: s.log) s.trace] = 0 := by
      rw [probEvent_bind_eq_expectedValue]
      refine (expectedValue_congr_of_support (fun w _ => ?_)).trans (SecCoverage.mean_const _ _)
      exact over_budget _ _ _ P Q _ {s with log := ⟨m, reply⟩ :: s.log} budget
    rw [none]
    exact zero_le

private theorem hash_compare_digest {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindState) (memo : QueryCache HashSpec) (q : Query) (k : BitVec 256 → OracleComp GameSpec α)
    (inv : MemoAgrees t memo s.digests) (coherent : SecAdvance.Coherent s.digests)
    (valid : CacheValid t s.circuit) (tape : s.tape = []) (total : u + s.remaining = Q)
    (room : s.remaining ≠ 0) (tag : tagOf q = 3) (inside : q ∈ t.queries)
    (ih : ∀ x, Comparison t P Q (k x)) :
    Pr[CutWin P Q | eagerRun t memo (GameSpec.query (.inl (.inr q)) >>= k) u s] ≤
      Pr[BlindWin t P | monitor t (Security.blindRun (t.params []) (GameSpec.query (.inl (.inr q)) >>= k) s)
        (s.circuit.seen, false)] := by
  classical
  let next (d : SecAdvance.State) : BlindState := {s with
    trace := q :: s.trace
    remaining := s.remaining - 1
    digests := d}
  have budget (d : SecAdvance.State) : u + 1 + (next d).remaining = Q := by
    change u + 1 + (s.remaining - 1) = Q
    omega
  rw [eager_next, monitor_run_query]
  simp only [idealAnswer, idealCost, pure_bind, addLog, addTrace, Security.blindHandler,
    Security.blindHash, room, tag, if_false, if_true, monitor_bind, monitor_coins, bind_assoc,
    bind_map_left, monitor_pure]
  have rhs :
      (SecAdvance.raw q s.digests >>= fun x =>
        monitor t (Security.blindRun (t.params []) (k x.1) {next x.2 with
          covered := s.covered || decide (s.digests.cache q = none ∧
            SecCoverage.Covered (t.params []).history (SecCoverage.fields x.1))}) (s.circuit.seen, false))
        = (SecAdvance.raw q s.digests >>= fun x =>
          monitor t (Security.blindRun (t.params []) (k x.1) (next x.2)) (s.circuit.seen, false)) := by
    apply bind_congr
    intro x
    have no : ¬ (s.digests.cache q = none ∧ SecCoverage.Covered (t.params []).history (SecCoverage.fields x.1)) :=
      fun h => empty_covered x.1 h.2
    simp only [no, decide_false, Bool.or_false, next]
  rw [rhs]
  let run (y : BitVec 256) (h : Hash) := idealRun h t.key (k y) (u + 1) s.log (q :: s.trace)
  rw [eval_law_event _ _ (read_completion t memo q inside (Or.inl tag) run) (CutWin P Q)]
  have same := inv.digest q tag
  cases hq : s.digests.cache q with
  | some value =>
    simp only [SecAdvance.raw, randomOracle.run_eq, hq, same, pure_bind, map_pure, run]
    exact ih value memo _ (next s.digests) inv coherent valid tape (budget _)
  | none =>
    simp only [SecAdvance.raw, randomOracle.run_eq, hq, same, pure_bind, map_bind, map_pure, bind_assoc, run]
    apply mean_mono_bind
    intro y hy
    let d := {s.digests with cache := s.digests.cache.cacheQuery q y}
    have hd : (y, d) ∈ support (SecAdvance.raw q s.digests) := by
      simp only [SecAdvance.raw, randomOracle.run_eq, hq, map_bind, map_pure, mem_support_bind_iff,
        mem_support_pure_iff]
      exact ⟨y, hy, rfl⟩
    exact ih y (memo.cacheQuery q y) _ (next d) (inv.opened q tag y)
      (SecAdvance.raw_coherent coherent q _ hd) valid tape (budget _)

private theorem hash_compare_ordinary {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindState) (memo : QueryCache HashSpec) (q : Query) (k : BitVec 256 → OracleComp GameSpec α)
    (inv : MemoAgrees t memo s.digests) (coherent : SecAdvance.Coherent s.digests)
    (valid : CacheValid t s.circuit) (tape : s.tape = []) (total : u + s.remaining = Q)
    (room : s.remaining ≠ 0) (tag : tagOf q ≠ 3)
    (ih : ∀ x, Comparison t P Q (k x)) :
    Pr[CutWin P Q | eagerRun t memo (GameSpec.query (.inl (.inr q)) >>= k) u s] ≤
      Pr[BlindWin t P | monitor t (Security.blindRun (t.params []) (GameSpec.query (.inl (.inr q)) >>= k) s)
        (s.circuit.seen, false)] := by
  obtain ⟨z, effect⟩ := ordinary_deterministic t [] s q tag
  have ran : z ∈ support (monitor t (Security.blindHash (t.params []) q s) (s.circuit.seen, false)) := by
    rw [effect, mem_support_pure_iff]
  rw [monitor_run_query]
  change _ ≤ Pr[BlindWin t P | monitor t (Security.blindHash (t.params []) q s) (s.circuit.seen, false) >>=
    afterStep t (.inl (.inr q)) k]
  rw [effect, pure_bind]
  by_cases hit : Security.SecretRequest t.key q
  · have recorded := blindHash_recorded (t.params []) q s room z.1 (support_fixed t _ _ z ran)
    rw [after_bad t P (.inl (.inr q)) k z (Or.inl ⟨q, by rw [recorded]; exact List.mem_cons_self, hit⟩)]
    exact probEvent_le_one
  cases flag : z.2.2
  · obtain ⟨reply, matched, cache, digests, ht, log, trace, remaining⟩ :=
      ordinary_good t s q tag hit room valid z ran flag
    have seen : z.2 = (z.1.2.circuit.seen, false) := Prod.ext matched flag
    have equality (w : SecPlanting.Words t.queries) : complete t memo w q = t.planted q :=
      (digest_reference t _).ordinary q (reject_secret hit tag)
    rw [eager_next]
    simp only [idealAnswer, idealCost, pure_bind, equality, addLog, addTrace]
    unfold afterStep
    rw [reply, seen]
    have budget : (u + 1) + z.1.2.remaining = Q := by rw [remaining]; omega
    have claim := ih (t.planted q) memo (u + 1) z.1.2 (digests ▸ inv) (digests ▸ coherent)
      cache (ht.trans tape) budget
    simpa only [eagerRun, log, trace] using claim
  · rw [after_bad t P (.inl (.inr q)) k z (Or.inr (Or.inr flag))]
    exact probEvent_le_one

private theorem finish_preserves_advance (t : Tables) (s : BlindState)
    (m : Message) (r : SecAdvance.Row)
    (x : Option (Option (Bytes 4794)) × BlindState)
    (ran : x ∈ support (Security.finishSign (t.params []) m r s)) :
    x.2.advanced = s.advanced := by
  by_cases large : 1474554 + Security.signingCost (t.params []) (parseDigest r.2).1 > s.remaining
  · simp only [Security.finishSign, large, if_true, mem_support_pure_iff] at ran
    subst x
    rfl
  · simp only [Security.finishSign, large, if_false, Security.disclose, bind_assoc, pure_bind,
      mem_support_bind_iff, mem_support_pure_iff] at ran
    obtain ⟨_, _, rfl⟩ := ran
    rfl

private theorem advance_finish_one {α : Type} (t : Tables) (P : α → GameLog → Prop)
    (s : BlindState) (m : Message) (r : SecAdvance.Row) (k : Option (Bytes 4794) → OracleComp GameSpec α)
    (marked : s.advanced = true) :
    Pr[BlindWin t P | monitor t (Security.finishSign (t.params []) m r s) (s.circuit.seen, false) >>=
      afterStep t (.inr m) k] = 1 := by
  rw [probEvent_bind_eq_expectedValue]
  refine (expectedValue_congr_of_support (fun z hz => ?_)).trans (SecCoverage.mean_const _ _)
  have mark := finish_preserves_advance t s m r z.1 (support_fixed t _ _ z hz)
  exact after_bad t P (.inr m) k z (Or.inr (Or.inl (mark.trans marked)))

attribute [local irreducible] Security.entries SecTransfer.extend

set_option maxHeartbeats 130000
set_option maxRecDepth 1000

private noncomputable def signContinuation {α : Type} (t : Tables) (u : Nat) (s : BlindState)
    (m : Message) (k : Option (Bytes 4794) → OracleComp GameSpec α) (h : Hash) :
    ProbComp (α × Nat × GameLog × List Query) :=
  let entry := Security.entries h .sign (t.key, m)
  idealRun h t.key (k entry.1) (u + entry.2) (addLog (.inr m) entry.1 s.log) s.trace

private noncomputable def freshSignState (s : BlindState) (m : Message) (r : SecAdvance.Row) : BlindState := by
  classical
  exact {s with
    digests := SecAdvance.install s.digests m r
    tape := []
    advanced := s.advanced || decide (SecAdvance.advance s.digests m r)}

private theorem cached_sign_event_one {α : Type} (t : Tables) (P : α → GameLog → Prop)
    (s : BlindState) (m : Message) (k : Option (Bytes 4794) → OracleComp GameSpec α)
    (y digest : BitVec 256) (stored : s.digests.cache (reqHMsg (loNode y) m) = some digest) :
    Pr[BlindWin t P | ($ᵗ BitVec 256) >>= fun v =>
      monitor t (Security.finishSign (t.params []) m (y, v) (freshSignState s m (y, v)))
        (s.circuit.seen, false) >>= afterStep t (.inr m) k] = 1 := by
  rw [probEvent_bind_eq_expectedValue]
  refine (expectedValue_congr_of_support (fun v _ => ?_)).trans (SecCoverage.mean_const _ _)
  let r : SecAdvance.Row := (y, v)
  have advance : SecAdvance.advance s.digests m r := by
    change (s.digests.cache (reqHMsg (loNode y) m)).isSome
    rw [stored]
    rfl
  exact advance_finish_one t P (freshSignState s m r) m r k
    (by simp only [freshSignState, advance, decide_true, Bool.or_true])

private theorem oracle_run_fresh (memo : QueryCache HashSpec) (q : Query) (fresh : memo q = none) :
    (HashSpec.randomOracle q).run memo =
      ($ᵗ BitVec 256) >>= fun v => pure (v, memo.cacheQuery q v) := by
  rw [randomOracle.run_eq, fresh]

set_option maxHeartbeats 36000 in
set_option backward.isDefEq.respectTransparency true in
private theorem sign_compare_after_prf_fresh {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindState) (memo : QueryCache HashSpec) (m : Message) (k : Option (Bytes 4794) → OracleComp GameSpec α)
    (inv : MemoAgrees t memo s.digests) (coherent : SecAdvance.Coherent s.digests)
    (valid : CacheValid t s.circuit) (total : u + s.remaining = Q)
    (ih : ∀ x, Comparison t P Q (k x)) (y : BitVec 256) (stored : s.digests.cache (reqHMsg (loNode y) m) = none) :
    Pr[CutWin P Q | do
      let z ← (HashSpec.randomOracle (reqHMsg (loNode y) m)).run
        (memo.cacheQuery (reqPrfMsg (skPrf t.key) m) y)
      let w ← $ᵗ SecPlanting.Words t.queries
      signContinuation t u s m k (complete t z.2 w)] ≤
    Pr[BlindWin t P | ($ᵗ BitVec 256) >>= fun v =>
      monitor t (Security.finishSign (t.params []) m (y, v) (freshSignState s m (y, v)))
        (s.circuit.seen, false) >>= afterStep t (.inr m) k] := by
  classical
  let prf := reqPrfMsg (skPrf t.key) m
  let q := reqHMsg (loNode y) m
  let withPrf := memo.cacheQuery prf y
  have tag : tagOf q = 3 := tagOf_reqHMsg ..
  have ne : q ≠ prf := by
    intro eq
    rw [eq, tagOf_reqPrfMsg] at tag
    contradiction
  have memoRead : withPrf q = s.digests.cache q :=
    (QueryCache.cacheQuery_of_ne _ _ ne).trans (inv.digest q tag)
  change Pr[CutWin P Q | (HashSpec.randomOracle q).run withPrf >>= fun z =>
    ($ᵗ SecPlanting.Words t.queries) >>= fun w => signContinuation t u s m k (complete t z.2 w)] ≤ _
  have fresh : withPrf q = none := memoRead.trans stored
  rw [oracle_run_fresh withPrf q fresh]
  simp only [bind_assoc, pure_bind]
  apply mean_mono_bind ($ᵗ BitVec 256)
  intro v _
  let r : SecAdvance.Row := (y, v)
  let after := freshSignState s m r
  have installed : after.digests.signed m = some r := by
    simp only [after, freshSignState, SecAdvance.install, Function.update_self]
  have step := sign_compare_after t P Q u after (withPrf.cacheQuery q v) m r k valid
    (inv.installed m r) (SecAdvance.install_coherent coherent m r) rfl total installed ih
  simpa only [signContinuation, after, freshSignState, r] using step

set_option backward.isDefEq.respectTransparency true in
private theorem sign_compare_after_prf {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindState) (memo : QueryCache HashSpec) (m : Message) (k : Option (Bytes 4794) → OracleComp GameSpec α)
    (inv : MemoAgrees t memo s.digests) (coherent : SecAdvance.Coherent s.digests)
    (valid : CacheValid t s.circuit) (total : u + s.remaining = Q)
    (ih : ∀ x, Comparison t P Q (k x)) (y : BitVec 256) :
    Pr[CutWin P Q | do
      let z ← (HashSpec.randomOracle (reqHMsg (loNode y) m)).run
        (memo.cacheQuery (reqPrfMsg (skPrf t.key) m) y)
      let w ← $ᵗ SecPlanting.Words t.queries
      signContinuation t u s m k (complete t z.2 w)] ≤
    Pr[BlindWin t P | ($ᵗ BitVec 256) >>= fun v =>
      monitor t (Security.finishSign (t.params []) m (y, v) (freshSignState s m (y, v)))
        (s.circuit.seen, false) >>= afterStep t (.inr m) k] := by
  cases stored : s.digests.cache (reqHMsg (loNode y) m) with
  | some digest =>
    rw [cached_sign_event_one t P s m k y digest stored]
    exact probEvent_le_one
  | none => exact sign_compare_after_prf_fresh t P Q u s memo m k inv coherent valid total ih y stored

private theorem sign_compare_fresh {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindState) (memo : QueryCache HashSpec) (m : Message) (k : Option (Bytes 4794) → OracleComp GameSpec α)
    (inv : MemoAgrees t memo s.digests) (coherent : SecAdvance.Coherent s.digests)
    (valid : CacheValid t s.circuit) (total : u + s.remaining = Q)
    (unassigned : s.digests.signed m = none) (ih : ∀ x, Comparison t P Q (k x)) :
    Pr[CutWin P Q | ($ᵗ SecPlanting.Words t.queries) >>= fun w =>
      signContinuation t u s m k (complete t memo w)] ≤
    Pr[BlindWin t P | SecAdvance.draw >>= fun r =>
      monitor t (Security.finishSign (t.params []) m r (freshSignState s m r)) (s.circuit.seen, false) >>=
        afterStep t (.inr m) k] := by
  classical
  let prf := reqPrfMsg (skPrf t.key) m
  have memoFresh : memo prf = none := by simp only [prf, inv.prf m, unassigned, Option.map_none]
  have opened := complete_sign_open t memo m memoFresh (fun _ => signContinuation t u s m k)
  rw [eval_law_event _ _ opened (CutWin P Q)]
  simp only [SecAdvance.draw, bind_assoc, pure_bind]
  apply mean_mono_bind ($ᵗ BitVec 256)
  intro y _
  exact sign_compare_after_prf t P Q u s memo m k inv coherent valid total ih y

private theorem sign_compare {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q u : Nat)
    (s : BlindState) (memo : QueryCache HashSpec) (m : Message) (k : Option (Bytes 4794) → OracleComp GameSpec α)
    (inv : MemoAgrees t memo s.digests) (coherent : SecAdvance.Coherent s.digests)
    (valid : CacheValid t s.circuit) (tape : s.tape = []) (total : u + s.remaining = Q)
    (ih : ∀ x, Comparison t P Q (k x)) :
    Pr[CutWin P Q | eagerRun t memo (GameSpec.query (.inr m) >>= k) u s] ≤
      Pr[BlindWin t P | monitor t (Security.blindRun (t.params []) (GameSpec.query (.inr m) >>= k) s)
        (s.circuit.seen, false)] := by
  classical
  rw [eager_next, monitor_run_query]
  simp only [idealAnswer, idealCost, pure_bind, addTrace]
  change Pr[CutWin P Q | ($ᵗ SecPlanting.Words t.queries) >>= fun w =>
    signContinuation t u s m k (complete t memo w)] ≤
    Pr[BlindWin t P | monitor t (Security.blindSign (t.params []) m s) (s.circuit.seen, false) >>=
      afterStep t (.inr m) k]
  by_cases cap : LIFETIME ≤ s.log.length
  · have zero :
        Pr[CutWin P Q | ($ᵗ SecPlanting.Words t.queries) >>= fun w =>
          signContinuation t u s m k (complete t memo w)] = 0 := by
      rw [probEvent_bind_eq_expectedValue]
      refine (expectedValue_congr_of_support (fun w _ => ?_)).trans (SecCoverage.mean_const _ _)
      unfold signContinuation
      apply over_lifetime
      simp only [addLog, List.length_cons]
      omega
    rw [zero]
    exact zero_le
  cases assigned : s.digests.signed m with
  | some r =>
    simp only [Security.blindSign, cap, assigned, if_false, SecAdvance.signFrom, monitor_bind,
      monitor_coins, map_pure, pure_bind, reduceCtorEq, false_and, decide_false, Bool.or_false]
    exact sign_compare_after t P Q u s memo m r k valid inv coherent tape total assigned ih
  | none =>
    simp only [Security.blindSign, cap, assigned, if_false, SecAdvance.signFrom, tape, monitor_bind,
      monitor_coins, true_and, Functor.map_map, bind_map_left, bind_assoc]
    exact sign_compare_fresh t P Q u s memo m k inv coherent valid total assigned ih

set_option maxRecDepth 8192
set_option maxHeartbeats 260000

private theorem run_compare {α : Type} (t : Tables) (P : α → GameLog → Prop) (Q : Nat)
    (p : OracleComp GameSpec α) (covers : QueryCover t.queries p) :
    Comparison t P Q p := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro memo u s inv coherent cache tape total
    simp only [eagerRun, idealRun, Security.blindRun, construct_pure, monitor_pure, probEvent_bind_eq_expectedValue]
    rw [SecCoverage.mean_const]
    classical
    rw [probEvent_pure, probEvent_pure]
    split
    · rename_i win
      rw [if_pos (show BlindWin t P ((some x, s), s.circuit.seen, false) from
        Or.inl ⟨x, rfl, win.1⟩)]
    · exact zero_le
  | query_bind q k ih =>
    simp only [QueryCover, construct_query_bind] at covers
    have tail (x : GameSpec.Range q) : Comparison t P Q (k x) := ih x (covers.2 x)
    intro memo u s inv coherent cache tape total
    rcases q with (⟨coin | q⟩ | msg)
    · rw [eager_next, monitor_run_query]
      simp only [idealAnswer, idealCost, addLog, addTrace, Nat.add_zero]
      rw [eval_law_event _ _ (evalSPMF_bind_bind_swap _ _ _) (CutWin P Q)]
      change _ ≤ Pr[BlindWin t P | monitor t (Security.coins (query (spec := unifSpec) coin) >>=
        fun v => pure (some v, s)) (s.circuit.seen, false) >>= _]
      simp only [monitor_bind, monitor_coins, bind_map_left, bind_assoc, monitor_pure, pure_bind]
      exact mean_mono_bind _ _ _ _ _ fun x _ => tail x memo u s inv coherent cache tape total
    · by_cases room : s.remaining = 0
      · rw [hash_budget_empty t P Q u s memo q k total room]
        exact zero_le
      · by_cases tag : tagOf q = 3
        · exact hash_compare_digest t P Q u s memo q k inv coherent cache tape total room tag covers.1 tail
        · exact hash_compare_ordinary t P Q u s memo q k inv coherent cache tape total room tag tail
    · exact sign_compare t P Q u s memo msg k inv coherent cache tape total tail

private abbrev GameOutput := Option (Forgery Images.submission.sizes) × Bool

private noncomputable def score (z : GameOutput × Nat × GameLog × List Query) : Bool × Nat := by
  classical
  exact (decide z.2.2.1.WithinLifetime && decide (Won z.1 z.2.2.1), z.2.1)

private theorem score_event (Q : Nat) (z : GameOutput × Nat × GameLog × List Query) :
    ((score z).1 = true ∧ (score z).2 ≤ Q) ↔ CutWin Won Q z := by
  simp only [score, CutWin, Bool.and_eq_true_iff, decide_eq_true_eq]
  tauto

private theorem score_from_spec (h : Hash) (sk : SecretKey) (a : Security.V1Adversary) :
    (SecTransfer.specGameWithKey h (Security.entries h) a sk).run 0 =
      score <$> idealRun h sk (queryGame a (v1KeygenF h sk)) 374783 [] [] := by
  classical
  let pk := v1KeygenF h sk
  rw [queryGame, idealRun_bind, map_bind]
  simp only [SecTransfer.specGameWithKey, StateT.run_bind, SecTransfer.entry_run, Security.entries,
    Nat.zero_add, pure_bind]
  have proj := idealRun_projection h sk (a pk) 374783 [] []
  simp only [List.reverse_nil, List.nil_append, id_map'] at proj
  rw [← proj, bind_map_left]
  apply bind_congr
  rintro ⟨_ | f, u, log, trace⟩
  · simp only [idealRun, construct_pure, map_pure, StateT.run_pure, score, Won]
    simp
  · rw [idealRun_bind, idealRun_hash, pure_bind]
    simp only [idealRun, construct_pure, map_pure, StateT.run_bind, StateT.run_pure,
      SecTransfer.entry_run, Security.entries, SecBlindGame.eval_verifyOracle, SecBlindGame.calls_verifyOracle,
      pure_bind, score, Won, SigningLog.Contains, List.mem_reverse]
    cases v1VerifyStructF h f.message pk (decodeSig f.signature) <;> simp

private theorem ideal_event (h : Hash) (sk : SecretKey) (a : Security.V1Adversary) (Q : Nat) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q | (SecTransfer.specGameWithKey h (Security.entries h) a sk).run 0] =
      Pr[CutWin Won Q | idealRun h sk (queryGame a (v1KeygenF h sk)) 374783 [] []] := by
  rw [score_from_spec, probEvent_map]
  apply probEvent_ext
  intro z _
  exact score_event Q z

private theorem keygen_effect (t : Tables) (Q : Nat) :
    ∃ c : SecBlindGame.State Address, CacheValid t c ∧
      ∀ tape : List SecAdvance.Row,
      let start := Security.initialBlind tape Q
      monitor t (Security.disclose SecBlindGame.keygenReceipt start) (fun _ => none, false) =
        pure ((evalWithAnswerFn t.low SecBlindGame.keygenReceipt, {start with circuit := c}), c.seen, false) := by
  have valid : CacheValid t SecBlindGame.initial :=
    ⟨SecBlindGame.initial_coherent _ _ _, by intro q y input hy; simp [SecBlindGame.initial] at hy⟩
  obtain ⟨c, same, sound, effect⟩ :=
    SecFinalTransfer.receipt_run_fixed t.low t.residual SecBlindGame.keygenReceipt SecBlindGame.initial false
  refine ⟨c, ⟨⟨sound valid.1.seen, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro q y hy
    exact valid.1.cache q y (same ▸ hy)
  · intro q y f hy hf
    exact valid.1.separated q y f (same ▸ hy) hf
  · intro q y f hy hf
    exact valid.2 q y f (same ▸ hy) hf
  · intro tape
    have result : monitor t ((simulateQ SecBlindGame.receiptOracle SecBlindGame.keygenReceipt).run
          (Security.initialBlind tape Q).circuit) (fun _ => none, false) =
        pure ((evalWithAnswerFn t.low SecBlindGame.keygenReceipt, c), c.seen, false) := effect
    simp only [Security.disclose, monitor_bind, result, pure_bind, monitor_pure]

private abbrev BlindOutput := (Bool × BlindState) × (BlindCore.Record Address × Bool)

private def BlindGameWin (t : Tables) (out : BlindOutput) : Prop :=
  out.1.1 = true ∨ BadState t out.1.2 out.2.2

private theorem blind_game_event (t : Tables) (a : Security.V1Adversary)
    (fields : List SecCoverage.Fields) (tape : List SecAdvance.Row)
    (Q : Nat) (enough : 374783 ≤ Q) (c : SecBlindGame.State Address)
    (effect : monitor t (Security.disclose SecBlindGame.keygenReceipt (Security.initialBlind tape Q))
      (fun _ => none, false) =
        pure ((evalWithAnswerFn t.low SecBlindGame.keygenReceipt,
          {Security.initialBlind tape Q with circuit := c}), c.seen, false)) :
    Pr[BlindGameWin t | monitor t (Security.blindExperiment a (t.params fields) tape Q)
      (fun _ => none, false)] =
    Pr[BlindWin t Won | monitor t
      (Security.blindRun (t.params fields) (queryGame a (evalWithAnswerFn t.low SecBlindGame.keygenReceipt))
        {Security.initialBlind tape Q with circuit := c}) (c.seen, false)] := by
  have eq := blindGame_eq t fields a tape Q enough (id : BlindOutput → BlindOutput)
  change (fun out : BlindOutput => out) <$> monitor t
    (Security.blindExperiment a (t.params fields) tape Q) (fun _ => none, false) = _ at eq
  rw [id_map', effect, pure_bind] at eq
  rw [eq, probEvent_map]
  apply probEvent_ext
  rintro ⟨⟨out, s⟩, labels⟩ _
  rcases out with _ | ⟨_ | f, ok⟩ <;> simp [BlindGameWin, BlindWin, Won]

private theorem blindWin_erase (t : Tables) (r : (Option GameOutput × BlindState) × (BlindCore.Record Address × Bool)) :
    BlindWin t Won (mapState eraseCoverage r) ↔ BlindWin t Won r := by
  cases r
  rfl

private theorem blindWin_tape (t : Tables) (r : (Option GameOutput × BlindState) × (BlindCore.Record Address × Bool)) :
    BlindWin t Won (mapState (fun s => putTape s []) r) ↔ BlindWin t Won r := by
  cases r
  rfl

private theorem fixed_tables_transfer (t : Tables) (a : Security.V1Adversary) (Q : Nat)
    (enough : 374783 ≤ Q)
    (cover : QueryCover t.queries (queryGame a (evalWithAnswerFn t.low SecBlindGame.keygenReceipt))) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
      ($ᵗ SecPlanting.Words t.queries) >>= fun w =>
        let h := SecFinalTransfer.plantedReference t.queries t.all t.key t.seeds t.rows
          (SecFinalTransfer.restrictGrinds t.grinds) (mixTables t.key t.queries t.base w)
        (SecTransfer.specGameWithKey h (Security.entries h) a t.key).run 0] ≤
    Pr[fun z => Security.blindBad z |
      SecAdvance.sample LIFETIME >>= fun tape =>
        (fun out => (tape, out, t.key)) <$> monitor t
          (Security.blindExperiment a (t.params (SecCoverage.history tape)) tape Q) (fun _ => none, false)] := by
  obtain ⟨c, cache, effect⟩ := keygen_effect t Q
  let s : BlindState := {Security.initialBlind [] Q with circuit := c}
  let p := queryGame a (evalWithAnswerFn t.low SecBlindGame.keygenReceipt)
  let run (w : SecPlanting.Words t.queries) :=
    let h := SecFinalTransfer.plantedReference t.queries t.all t.key t.seeds t.rows
      (SecFinalTransfer.restrictGrinds t.grinds) w
    (SecTransfer.specGameWithKey h (Security.entries h) a t.key).run 0
  have blindBound := run_compare t Won Q p cover ∅ 374783 s (MemoAgrees.initial t)
    SecAdvance.initial_coherent cache rfl (by change 374783 + (Q - 374783) = Q; omega)
  -- The residual table will be averaged together with the digest table.
  have digestBound :
      Pr[fun r => r.1 = true ∧ r.2 ≤ Q | ($ᵗ SecPlanting.Words t.queries) >>= fun w =>
        run (mixTables t.key t.queries t.base w)] ≤
        Pr[BlindWin t Won | monitor t (Security.blindRun (t.params []) p s) (c.seen, false)] := by
    refine le_trans (le_of_eq ?_) blindBound
    rw [probEvent_bind_eq_expectedValue, eagerRun, probEvent_bind_eq_expectedValue]
    apply expectedValue_congr_of_support
    intro w _
    have h : SecFinalTransfer.plantedReference t.queries t.all t.key t.seeds t.rows
        (SecFinalTransfer.restrictGrinds t.grinds) (mixTables t.key t.queries t.base w) = complete t ∅ w :=
      plantedReference_mix t.key t.queries t.all t.seeds t.rows _ t.base w
    dsimp only [run]
    have key : evalWithAnswerFn t.low SecBlindGame.keygenReceipt = v1KeygenF (complete t ∅ w) t.key :=
      SecFinalTransfer.installed_keygen (digest_reference t (SecTransfer.extend t.queries ∅ w)).installed
    rw [h, ideal_event, ← key]
    rfl
  have tapeBound :
      Pr[BlindWin t Won | monitor t (Security.blindRun (t.params []) p s) (c.seen, false)] ≤
      Pr[fun z => Security.blindBad z |
        SecAdvance.sample LIFETIME >>= fun tape =>
          (fun out => (tape, out, t.key)) <$> monitor t
            (Security.blindExperiment a (t.params (SecCoverage.history tape)) tape Q) (fun _ => none, false)] := by
    have past : ∀ rows : List SecAdvance.Row,
        {Security.initialBlind rows Q with circuit := c} = putTape s rows := fun _ => rfl
    have erase (rows : List SecAdvance.Row) :
        eraseCoverage (putTape s rows) = putTape s rows := rfl
    have preserve :
        Pr[BlindWin t Won | SecAdvance.sample LIFETIME >>= fun rows =>
          monitor t (Security.blindRun (t.params []) p (putTape s rows)) (c.seen, false)] =
        Pr[BlindWin t Won | monitor t (Security.blindRun (t.params []) p s) (c.seen, false)] := by
      have subset := eval_law_event _ _ (tape_law t [] p s (c.seen, false) LIFETIME) (BlindWin t Won)
      rw [probEvent_bind_eq_expectedValue, probEvent_map] at subset
      rw [probEvent_bind_eq_expectedValue]
      refine Eq.trans (expectedValue_congr_of_support (fun rows _ => ?_)) (subset.trans ?_)
      · rw [probEvent_map]
        exact probEvent_ext (fun x _ => (blindWin_tape t x).symm)
      · exact probEvent_ext (fun x _ => blindWin_tape t x)
    rw [← preserve]
    apply mean_mono_bind
    intro rows drawn
    rw [probEvent_map]
    have refl :
        Pr[BlindWin t Won | monitor t (Security.blindRun (t.params []) p (putTape s rows)) (c.seen, false)] =
          Pr[BlindGameWin t | monitor t
            (Security.blindExperiment a (t.params (SecCoverage.history rows)) rows Q) (fun _ => none, false)] := by
      rw [blind_game_event t _ _ _ _ enough c (effect rows), past rows,
        ← erase rows, ← blindRun_erase t (SecCoverage.history rows), probEvent_map]
      exact probEvent_ext (fun x _ => blindWin_erase t x)
    rw [refl]
    exact terminal_probability t a rows Q enough (SecAdvance.sample_length drawn)
  exact digestBound.trans tapeBound

private theorem common_residual_footprint (a : Security.V1Adversary) (Q : Nat) :
    ∃ E : Finset Query, ∀ tape ∈ support (SecAdvance.sample LIFETIME),
      ∀ (high low : BlindCore.Table Address) (grinds : Address → BitVec 16 → BitVec 256),
      let params : BlindParameters := ⟨high, fun pos => SecFinalTransfer.selectPrefix (grinds pos),
        SecCoverage.history tape⟩
      SecTransfer.footprint ((simulateQ (SecBlindMemo.worldMonitor low)
        (Security.blindExperiment a params tape Q)).run (fun _ => none, false)) ⊆ E := by
  let draws : ProbComp (BlindCore.Table Address × BlindCore.Table Address ×
      (Address → BitVec 16 → BitVec 256)) := $ᵗ _
  let run (tape : List SecAdvance.Row)
      (tables : BlindCore.Table Address × BlindCore.Table Address ×
        (Address → BitVec 16 → BitVec 256)) :=
    (simulateQ (SecBlindMemo.worldMonitor tables.2.1)
      (Security.blindExperiment a ⟨tables.1, fun pos => SecFinalTransfer.selectPrefix (tables.2.2 pos),
        SecCoverage.history tape⟩ tape Q)).run (fun _ => none, false)
  let afterTape (tape : List SecAdvance.Row) :=
    (liftM draws : OracleComp World _) >>= run tape
  refine ⟨SecTransfer.footprint ((liftM (SecAdvance.sample LIFETIME) : OracleComp World _) >>=
    afterTape), ?_⟩
  intro tape ht high low grinds
  exact (SecTransfer.footprint_after_coins draws (run tape) (high, low, grinds)
    (by simp [draws])).trans (SecTransfer.footprint_after_coins _ afterTape tape ht)

private noncomputable def interactionFootprint {α : Type} (p : OracleComp GameSpec α) :
    Finset Query := by
  classical
  exact OracleComp.construct (fun _ => ∅) (fun q _ tail =>
    match q with
    | .inl (.inl _) => Finset.univ.biUnion tail
    | .inl (.inr r) => insert r (Finset.univ.biUnion tail)
    | .inr _ => Finset.univ.biUnion tail) p

set_option backward.isDefEq.respectTransparency true in
private theorem queryCover_of_footprint {α : Type} (p : OracleComp GameSpec α)
    (E : Finset Query) (covers : interactionFootprint p ⊆ E) : QueryCover E p := by
  classical
  induction p using OracleComp.inductionOn with
  | pure x => trivial
  | query_bind q k ih =>
    simp only [QueryCover, construct_query_bind]
    simp only [interactionFootprint, construct_query_bind] at covers
    rcases q with (⟨coin | r⟩ | msg)
    · exact ⟨trivial, fun x => ih x fun _ mem =>
        covers (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, mem⟩)⟩
    · refine ⟨?_, ?_⟩
      · apply @covers r
        rw [Finset.mem_insert]
        exact Or.inl rfl
      · intro x
        apply ih x
        intro q mem
        apply @covers q
        rw [Finset.mem_insert, Finset.mem_biUnion]
        exact Or.inr ⟨x, Finset.mem_univ x, mem⟩
    · exact ⟨trivial, fun x => ih x fun _ mem =>
        covers (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, mem⟩)⟩

private noncomputable def gameFootprint (a : Security.V1Adversary) : Finset Query := by
  classical
  exact Finset.univ.biUnion fun pk => interactionFootprint (queryGame a pk)

set_option backward.isDefEq.respectTransparency true in
private theorem game_covers (a : Security.V1Adversary) (E : Finset Query) (pk : PublicKey)
    (covers : gameFootprint a ⊆ E) : QueryCover E (queryGame a pk) := by
  classical
  apply queryCover_of_footprint
  intro q hq
  apply @covers q
  rw [gameFootprint, Finset.mem_biUnion]
  exact ⟨pk, Finset.mem_univ pk, hq⟩

private noncomputable def residualFootprint (a : Security.V1Adversary) (Q : Nat) : Finset Query :=
  (common_residual_footprint a Q).choose

private noncomputable def addedQueries (a : Security.V1Adversary) (Q : Nat) : Finset Query :=
  (SecPlanting.structuredQueries ∪ gameFootprint a) ∪ residualFootprint a Q

private noncomputable def gameQueries (a : Security.V1Adversary) (Q : Nat) : Finset Query :=
  SecTransfer.footprint (SecTransfer.count (Images.submission.game a) 0) ∪ addedQueries a Q

private theorem structured_in_game (a : Security.V1Adversary) (Q : Nat) :
    SecPlanting.structuredQueries ⊆ gameQueries a Q :=
  Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_right)

private theorem covers_game (a : Security.V1Adversary) (Q : Nat) (pk : PublicKey) :
    QueryCover (gameQueries a Q) (queryGame a pk) :=
  game_covers a _ pk (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_right))

private noncomputable def tablesDraw (a : Security.V1Adversary) (Q : Nat) : ProbComp Tables := do
  let key ← $ᵗ SecretKey
  let seeds ← $ᵗ SecPlanting.Words SecPlanting.SeedSite
  let rows ← $ᵗ SecPlanting.Words Address
  let grinds ← $ᵗ (Address → BitVec 16 → BitVec 256)
  let base ← $ᵗ SecPlanting.Words (gameQueries a Q)
  return ⟨gameQueries a Q, structured_in_game a Q, key, seeds, rows, grinds, base⟩

private theorem tablesDraw_queries (a : Security.V1Adversary) (Q : Nat) (t : Tables)
    (drawn : t ∈ support (tablesDraw a Q)) : t.queries = gameQueries a Q := by
  simp only [tablesDraw, mem_support_bind_iff, mem_support_pure_iff] at drawn
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := drawn
  rfl

private noncomputable def mixedRun (a : Security.V1Adversary) (t : Tables) : ProbComp (Bool × Nat) :=
  ($ᵗ SecPlanting.Words t.queries) >>= fun w =>
    let h := SecFinalTransfer.plantedReference t.queries t.all t.key t.seeds t.rows
      (SecFinalTransfer.restrictGrinds t.grinds) (mixTables t.key t.queries t.base w)
    (SecTransfer.specGameWithKey h (Security.entries h) a t.key).run 0

private theorem mixed_law (a : Security.V1Adversary) (Q : Nat) :
    𝒮[SecTransfer.idealExperiment Images.submission Security.entries a (addedQueries a Q)] =
      𝒮[tablesDraw a Q >>= mixedRun a] := by
  let E := gameQueries a Q
  have all := structured_in_game a Q
  simp only [SecTransfer.idealExperiment, SecTransfer.specGame_run_key, tablesDraw, bind_assoc, pure_bind]
  rw [evalSPMF_bind_bind_swap]
  apply evalSPMF_bind_congr' _
  intro sk
  refine (SecFinalTransfer.plantedReference_law E all sk
    (fun h => (SecTransfer.specGameWithKey h (Security.entries h) a sk).run 0)).trans ?_
  apply evalSPMF_bind_congr' _
  intro seeds
  apply evalSPMF_bind_congr' _
  intro rows
  let run (grinds : SecPlanting.Words SecBlindGame.GrindSite) (base : SecPlanting.Words E) :=
    let h := SecFinalTransfer.plantedReference E all sk seeds rows grinds base
    (SecTransfer.specGameWithKey h (Security.entries h) a sk).run 0
  have restrict := congrArg (fun law => law >>= fun grinds =>
    𝒮[($ᵗ SecPlanting.Words E) >>= run grinds]) SecFinalTransfer.restrictGrinds_uniform
  have aligned : 𝒮[($ᵗ SecPlanting.Words SecBlindGame.GrindSite) >>= fun g =>
      ($ᵗ SecPlanting.Words E) >>= run g] =
    𝒮[($ᵗ (Address → BitVec 16 → BitVec 256)) >>= fun g =>
      ($ᵗ SecPlanting.Words E) >>= run (SecFinalTransfer.restrictGrinds g)] := by
    simpa only [← evalSPMF_bind, bind_map_left] using restrict.symm
  refine aligned.trans ?_
  apply evalSPMF_bind_congr' _
  intro g
  exact (mixTables_uniform sk E (run (SecFinalTransfer.restrictGrinds g))).symm

private noncomputable def monitoredRun (a : Security.V1Adversary) (Q : Nat) (t : Tables)
    (rows : List SecAdvance.Row) : ProbComp (List SecAdvance.Row × Security.MonitoredOutput) :=
  (fun out => (rows, out, t.key)) <$> monitor t
    (Security.blindExperiment a (t.params (SecCoverage.history rows)) rows Q) (fun _ => none, false)

set_option backward.isDefEq.respectTransparency true in
private theorem monitored_law_fixed_tape (a : Security.V1Adversary) (Q : Nat) (tape : List SecAdvance.Row)
    (drawn : tape ∈ support (SecAdvance.sample LIFETIME)) :
    𝒮[(fun out => (tape, out)) <$> Security.blindLaw a Q tape] =
      𝒮[tablesDraw a Q >>= fun t => monitoredRun a Q t tape] := by
  let E := gameQueries a Q
  have cover (hi lo : BlindCore.Table Address) (g : Address → BitVec 16 → BitVec 256) :
      let params : BlindParameters := ⟨hi, fun pos => SecFinalTransfer.selectPrefix (g pos),
        SecCoverage.history tape⟩
      SecTransfer.footprint ((simulateQ (SecBlindMemo.worldMonitor lo)
        (Security.blindExperiment a params tape Q)).run (fun _ => none, false)) ⊆ E := by
    refine ((common_residual_footprint a Q).choose_spec tape drawn hi lo g).trans ?_
    change residualFootprint a Q ⊆ gameQueries a Q
    exact Finset.subset_union_right.trans Finset.subset_union_right
  have aligned : 𝒮[Security.blindLaw a Q tape] = 𝒮[Security.blindLawPlantedEager E a Q tape] := by
    apply Security.blindLaw_planted_eager
    intro hi lo g
    exact cover hi lo g
  have mapped : 𝒮[(fun out => (tape, out)) <$> Security.blindLaw a Q tape] =
      𝒮[(fun out => (tape, out)) <$> Security.blindLawPlantedEager E a Q tape] := by
    simp only [evalSPMF_map, aligned]
  refine mapped.trans ?_
  simp only [Security.blindLawPlantedEager, tablesDraw, bind_assoc, pure_bind, map_bind, map_pure]
  simp only [monitoredRun, monitor, Tables.low, Tables.params, Tables.high, Tables.residual, E,
    map_eq_pure_bind]
  rfl

private theorem monitored_event (a : Security.V1Adversary) (Q : Nat) :
    Pr[Security.blindBad | Security.withSigningTape LIFETIME (Security.blindLaw a Q)] =
      Pr[Security.blindBad | tablesDraw a Q >>= fun t =>
        SecAdvance.sample LIFETIME >>= monitoredRun a Q t] := by
  have swapped := evalSPMF_bind_bind_swap (SecAdvance.sample LIFETIME) (tablesDraw a Q)
    (fun tape t => monitoredRun a Q t tape)
  rw [← eval_law_event _ _ swapped Security.blindBad]
  rw [Security.withSigningTape, probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
  apply expectedValue_congr_of_support
  intro tape draw
  exact eval_law_event _ _ (monitored_law_fixed_tape a Q tape draw) _

/-- The expanded footprint covers the ideal interaction and every supported blind tape. -/
theorem transfer_with_extra_queries (a : Security.V1Adversary) (Q : Nat) (enough : 374783 ≤ Q) :
    Pr[fun r => r.1 = true ∧ r.2 ≤ Q |
      SecTransfer.idealExperiment Images.submission Security.entries a (addedQueries a Q)] ≤
    Pr[Security.blindBad | Security.withSigningTape LIFETIME (Security.blindLaw a Q)] := by
  rw [eval_law_event _ _ (mixed_law a Q), monitored_event]
  apply mean_mono_bind
  intro t drawn
  have covers : QueryCover t.queries (queryGame a (evalWithAnswerFn t.low SecBlindGame.keygenReceipt)) := by
    rw [tablesDraw_queries a Q t drawn]
    exact covers_game a Q _
  exact fixed_tables_transfer t a Q enough covers

theorem v1_security (href : Security.V1OutputRefines) (hcalls : Security.V1CallsLowerBound) :
    Images.submission.Security := by
  intro a Q _
  change Pr[fun r => r.1 = true ∧ r.2 ≤ Q | Images.submission.securityExperiment a] ≤ _
  by_cases enough : 374783 ≤ Q
  · exact (Security.experiment_dom href hcalls a (addedQueries a Q) Q).trans
      ((transfer_with_extra_queries a Q enough).trans (Security.blindLaw_risk a Q enough))
  · rw [Security.security_below_keygen href hcalls a Q (Nat.lt_of_not_ge enough)]
    exact zero_le

end ShrincsGolfCandidate.V1.SecFinish.AdaptiveTransfer

namespace ShrincsGolfCandidate.V1.SecFinish

theorem v1_security (href : Security.V1OutputRefines) (hcalls : Security.V1CallsLowerBound) :
    Images.submission.Security :=
  AdaptiveTransfer.v1_security href hcalls

end ShrincsGolfCandidate.V1.SecFinish
