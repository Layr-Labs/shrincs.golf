import ShrincsGolfCandidate.Sparse2928.Proof.SparseJointInteraction
import ShrincsGolfCandidate.Sparse2928.Proof.SparseCoverageMonitor
namespace ShrincsGolfCandidate.Sparse2928.JointSecurity
open ShrincsGolf OracleComp OracleSpec V3 V3.Requests V3.SparseAdvance
open scoped ENNReal
set_option maxHeartbeats 320000
set_option maxRecDepth 6800
def CertifiedDigestCache (history : List SampleTape.Fields) (s : SparseAdvance.State) : Prop :=
  ∀ q y, _root_.Sparse2928.tag q=3 → s.cache q = some y → SampleTape.listed history y →
    InstalledPrefix s q

theorem initial_certified (history : List SampleTape.Fields) :
    CertifiedDigestCache history SparseAdvance.initial := by
  intro q y tag cached _
  simp [SparseAdvance.initial] at cached

theorem install_certified (history : List SampleTape.Fields) (s : SparseAdvance.State)
    (ok : CertifiedDigestCache history s) (m : Message) (r : Row) (fresh : s.signed m = none) :
    CertifiedDigestCache history (SparseAdvance.install s m r) := by
  intro q y tag cached covered
  rw [install_cache] at cached
  cases h : programmedAnswer m r q with
  | none =>
    rw [h, Option.none_or] at cached
    obtain ⟨msg, row, assigned, c, active, addr⟩ := ok q y tag cached covered
    have ne : msg ≠ m := by
      rintro rfl
      rw [fresh] at assigned
      cases assigned
    exact ⟨msg, row, by simpa only [SparseAdvance.install, Function.update_of_ne ne] using assigned,
      c, active, addr⟩
  | some w =>
    unfold programmedAnswer at h
    split at h
    next hit =>
      obtain ⟨c, active, addr⟩ := hit
      exact ⟨m, r, Function.update_self _ _ _, c, active, addr⟩
    next => cases h

theorem raw_certified (history : List SampleTape.Fields) (s : SparseAdvance.State)
    (ok : CertifiedDigestCache history s) (q : Query) (out : BitVec 256 × SparseAdvance.State)
    (run : out ∈ support (SparseAdvance.raw q s))
    (clear : _root_.Sparse2928.tag q=3 → s.cache q = none → ¬ SampleTape.listed history out.1) : CertifiedDigestCache history out.2 := by
  rw [SparseAdvance.raw, support_map] at run
  obtain ⟨⟨y, c⟩, hc, rfl⟩ := run
  rw [randomOracle.run_eq] at hc
  cases hq : s.cache q with
  | some x =>
    simp only [hq, mem_support_pure_iff, Prod.mk.injEq] at hc
    obtain ⟨_, rfl⟩ := hc
    exact ok
  | none =>
    simp only [hq, mem_support_bind_iff, mem_support_pure_iff, Prod.mk.injEq] at hc
    obtain ⟨_, _, rfl, rfl⟩ := hc
    intro p z tag cached covered
    by_cases eq : p = q
    · subst p
      change s.cache.cacheQuery q y q = some z at cached
      rw [QueryCache.cacheQuery_self, Option.some.injEq] at cached
      subst z
      exact (clear tag hq covered).elim
    · change s.cache.cacheQuery q y p = some z at cached
      rw [QueryCache.cacheQuery_of_ne _ _ eq] at cached
      exact ok p z tag cached covered

theorem coherent_of_extends {a b : SparseAdvance.State} (extend : SparseAdvance.Extends a b)
    (same : a.signed = b.signed) (coh : SparseAdvance.Coherent a) :
    SparseAdvance.Coherent b := by
  intro m r hr c act
  exact extend _ _ (coh m r (by rwa [same]) c act)

theorem raw_keeps_signed (s : SparseAdvance.State) (q : Query)
    (out : BitVec 256 × SparseAdvance.State) (run : out ∈ support (SparseAdvance.raw q s)) :
    s.signed = out.2.signed := by
  rw [SparseAdvance.raw, support_map] at run
  obtain ⟨_, _, rfl⟩ := run
  rfl

theorem signFrom_cache (history : List SampleTape.Fields) (s : SparseCoverageMonitor.TapeState)
    (coherent : SparseAdvance.Coherent s.1) (certified : CertifiedDigestCache history s.1)
    (m : Message) (out : Row × SparseCoverageMonitor.TapeState)
    (run : out ∈ support (SparseAdvance.signFrom s.1 m s.2)) :
    SparseAdvance.Coherent out.2.1 ∧ CertifiedDigestCache history out.2.1 := by
  cases assigned : s.1.signed m with
  | some r =>
    simp only [SparseAdvance.signFrom, assigned, mem_support_pure_iff] at run
    subst out
    exact ⟨coherent, certified⟩
  | none =>
    have installed (r : Row) : SparseAdvance.Coherent (SparseAdvance.install s.1 m r) ∧
        CertifiedDigestCache history (SparseAdvance.install s.1 m r) :=
      ⟨SparseAdvance.install_coherent coherent m r, install_certified history s.1 certified m r assigned⟩
    cases tape : s.2 with
    | nil =>
      simp only [SparseAdvance.signFrom, assigned, tape, support_map] at run
      obtain ⟨r, _, rfl⟩ := run
      exact installed (SparseAdvance.effective s.1 m r)
    | cons r rs =>
      simp only [SparseAdvance.signFrom, assigned, tape, mem_support_pure_iff] at run
      subst out
      exact installed (SparseAdvance.effective s.1 m r)

theorem observe_clear_cache {α : Type} (history : List SampleTape.Fields)
    (p : OracleComp SparseAdvance.TapeSpec α) 
    (s : SparseCoverageMonitor.TapeState) (coherent : SparseAdvance.Coherent s.1)
    (certified : CertifiedDigestCache history s.1)
    (out : SparseCoverageMonitor.Observed α) (run : out ∈ support (SparseCoverageMonitor.observe history p s))
    (clear : out.hit = false) :
    SparseAdvance.Coherent out.state.1 ∧ CertifiedDigestCache history out.state.1 := by
  classical
  induction p using OracleComp.inductionOn generalizing s out with
  | pure x =>
    simp only [SparseCoverageMonitor.observe, construct_pure, mem_support_pure_iff] at run
    subst out
    exact ⟨coherent, certified⟩
  | query_bind q k ih =>
    simp only [SparseCoverageMonitor.observe, construct_query_bind, mem_support_bind_iff, support_map] at run
    obtain ⟨⟨response, next⟩, step, tail, rest, rfl⟩ := run
    obtain ⟨unmarked, noTail⟩ := Bool.or_eq_false_iff.mp clear
    have invariants : SparseAdvance.Coherent next.1 ∧ CertifiedDigestCache history next.1 := by
      rcases q with (⟨coin | q⟩ | msg)
      · change (response, next) ∈ support ((fun x => (x, s)) <$> query (spec := unifSpec) coin) at step
        rw [support_map] at step
        obtain ⟨_, _, same⟩ := step
        have eq : s = next := congrArg Prod.snd same
        subst next
        exact ⟨coherent, certified⟩
      · change (response, next) ∈ support
          ((fun z : BitVec 256 × SparseAdvance.State => (z.1, z.2, s.2)) <$> SparseAdvance.raw q s.1) at step
        rw [support_map] at step
        obtain ⟨raw, ran, same⟩ := step
        have answer : raw.1 = response := congrArg Prod.fst same
        have state : raw.2 = next.1 := congrArg (fun z => z.2.1) same
        rw [← state]
        exact ⟨coherent_of_extends (SparseAdvance.raw_extends _ _ _ ran).1 (raw_keeps_signed _ _ _ ran) coherent,
          raw_certified history _ certified q raw ran (fun tag fresh covered =>
            of_decide_eq_false unmarked ⟨tag, fresh, answer ▸ covered⟩)⟩
      · exact signFrom_cache history s coherent certified msg (response, next) step
    exact ih response next invariants.1 invariants.2 tail rest noTail


theorem fresh_impossible (history : List SampleTape.Fields) (s : SparseAdvance.State)
    (cert : CertifiedDigestCache history s) (q : Query) (y : BitVec 256)
    (tag : _root_.Sparse2928.tag q=3) (seen : s.cache q=some y)
    (fresh : ¬InstalledPrefix s q) (listed : SampleTape.listed history y) : False :=
  fresh (cert q y tag seen listed)

end ShrincsGolfCandidate.Sparse2928.JointSecurity
#print axioms ShrincsGolfCandidate.Sparse2928.JointSecurity.observe_clear_cache
