/- Adapted from the public V3 entry 807e59fc. Parameterizes output widths for the sparse circuit. -/
import ShrincsGolfCandidate.V3.BlindCore
import ShrincsGolfCandidate.V3.SecTransfer
import ShrincsGolfCandidate.V3.SecCodec

namespace ShrincsGolfCandidate.V3.SparseBlindGame

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open BlindCore (Blind Table Record Label)

abbrev HighTable (D : Type) := D → BitVec 127

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- The output site and inputs decoded from an addressed public hash query. -/
structure Frame (D : Type) where
  site : D
  inputs : List (D × Label)

inductive Inspection (D : Type) where
  | known
  | different
  | guess (site : D) (value : Label)

def inspect {D : Type} (seen : Record D) : List (D × Label) → Inspection D
  | [] => .known
  | (d, x) :: rest =>
    match seen d with
    | none => .guess d x
    | some y => if x.Matches y then inspect seen rest else .different

variable {D : Type}

def Visible (seen : Record D) (p : D × Label) : Prop :=
  ∃ x, seen p.1 = some x ∧ p.2.Matches x

/-- Labels known to the blind interpreter are always their planted values. -/
def Sound (g : Table D) (seen : Record D) : Prop :=
  ∀ d x, seen d = some x → x = g d

def Frame.Matches (f : Frame D) (g : Table D) : Prop :=
  ∀ p ∈ f.inputs, p.2.Matches (g p.1)

private theorem inspect_known {g : Table D} {seen : Record D} (sound : Sound g seen)
    {xs : List (D × Label)} (h : inspect seen xs = .known) :
    ∀ p ∈ xs, Visible seen p ∧ p.2.Matches (g p.1) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨d, x⟩ := p
    cases hs : seen d with
    | none => simp [inspect, hs] at h
    | some y =>
      by_cases he : x.Matches y
      · simp only [inspect, hs, if_pos he] at h
        intro p hp
        rcases List.mem_cons.mp hp with rfl | ht
        · exact ⟨⟨y, hs, he⟩, sound d y hs ▸ he⟩
        · exact ih h p ht
      · simp [inspect, hs, he] at h

private theorem inspect_different {g : Table D} {seen : Record D} (sound : Sound g seen)
    {xs : List (D × Label)} (h : inspect seen xs = .different) :
    ¬ ∀ p ∈ xs, p.2.Matches (g p.1) := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    obtain ⟨d, x⟩ := p
    cases hs : seen d with
    | none => simp [inspect, hs] at h
    | some y =>
      by_cases he : x.Matches y
      · simp only [inspect, hs, if_pos he] at h
        exact fun hall => ih h fun p hp => hall p (List.mem_cons_of_mem _ hp)
      · exact fun hall => he ((sound d y hs).symm ▸ hall _ (List.mem_cons_self ..))

private theorem inspect_guess {seen : Record D} {xs : List (D × Label)}
    {d : D} {x : Label} (h : inspect seen xs = .guess d x) :
    seen d = none ∧ (d, x) ∈ xs := by
  induction xs with
  | nil => cases h
  | cons p xs ih =>
    obtain ⟨e, y⟩ := p
    cases hs : seen e with
    | none =>
      simp only [inspect, hs, Inspection.guess.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hs, List.mem_cons_self ..⟩
    | some z =>
      by_cases he : y.Matches z
      · simp only [inspect, hs, if_pos he] at h
        exact ⟨(ih h).1, List.mem_cons_of_mem _ (ih h).2⟩
      · simp [inspect, hs, he] at h

/-- A public query format determines the truncation of its registered result. -/
class OutputWidth where
  isWide : Query → Bool

variable [OutputWidth]

def wideOutput (q : Query) : Bool := OutputWidth.isWide q

private def outputTarget (q : Query) (d : D) : BlindCore.Target D :=
  .inl (d, wideOutput q)

def OutputHit (g : Table D) (q : Query) (d : D) (y : BitVec 256) : Prop :=
  (BlindCore.resolveTarget g (outputTarget q d)).Hit y

instance (g : Table D) (q : Query) (d : D) (y : BitVec 256) :
    Decidable (OutputHit g q d y) := by
  unfold OutputHit
  infer_instance

private def lowLabel : Label → BitVec 128
  | .inl x => x
  | .inr x => x.extractLsb' 0 128

private theorem lowLabel_matches {x : Label} {v : BitVec 129} (h : x.Matches v) :
    v.extractLsb' 0 128 = lowLabel x := by
  cases x with
  | inl x => exact h
  | inr x => exact congrArg (fun w : BitVec 129 => w.extractLsb' 0 128) h

/-- Two distinct hidden sites appearing in the input frame. -/
def HiddenPair (seen : Record D) (inputs : List (D × Label)) : Prop :=
  ∃ a b, a ∈ inputs ∧ b ∈ inputs ∧ a.1 ≠ b.1 ∧ seen a.1 = none ∧ seen b.1 = none

private noncomputable def bindingProbe (wide : Bool) (seen : Record D) (inputs : List (D × Label))
    (d : D) (x : Label) : BlindCore.Test D := by
  classical
  exact if wide then BlindCore.labelTest d x
    else if h : HiddenPair seen inputs then
      .pair128 h.choose.1 h.choose_spec.choose.1 h.choose_spec.choose_spec.2.2.1
        (lowLabel h.choose.2) (lowLabel h.choose_spec.choose.2)
    else BlindCore.labelTest d x

private theorem matching_probe (g : Table D) (seen : Record D) (f : Frame D) (wide : Bool)
    (d : D) (x : Label) (hd : seen d = none) (hx : (d, x) ∈ f.inputs) (matched : f.Matches g) :
    (bindingProbe wide seen f.inputs d x).Hit seen g := by
  classical
  have one : (BlindCore.labelTest d x).Hit seen g :=
    (BlindCore.labelTest_hit d x seen g).mpr ⟨by simp [hd], matched _ hx⟩
  unfold bindingProbe
  split
  · exact one
  · split
    · rename_i h
      obtain ⟨ha, hb, _, hs₁, hs₂⟩ := h.choose_spec.choose_spec
      exact ⟨hs₁, hs₂, lowLabel_matches (matched _ ha), lowLabel_matches (matched _ hb)⟩
    · exact one

private theorem bindingProbe_weight_wide (seen : Record D) (inputs : List (D × Label))
    (d : D) (x : BitVec 129) :
    (bindingProbe true seen inputs d (.inr x)).weight = 2 ^ 127 := by
  simp [bindingProbe, BlindCore.labelTest, BlindCore.Test.weight]

private theorem bindingProbe_weight_pair (seen : Record D) (inputs : List (D × Label))
    (d : D) (x : Label) (pair : HiddenPair seen inputs) :
    (bindingProbe false seen inputs d x).weight = 1 := by
  simp [bindingProbe, pair, BlindCore.Test.weight]

def BindingReady (q : Query) (seen : Record D) (f : Frame D) : Prop :=
  ∀ d x, inspect seen f.inputs = .guess d x →
    if wideOutput q then ∃ v, x = .inr v else HiddenPair seen f.inputs

theorem BindingReady.of_wide {q : Query} {seen : Record D} {f : Frame D}
    (wide : wideOutput q = true)
    (inputs : ∀ p ∈ f.inputs, ∃ v, p.2 = .inr v) : BindingReady q seen f := by
  intro d x guessed
  simpa only [wide, if_true] using inputs (d, x) (inspect_guess guessed).2

theorem BindingReady.of_symmetric {q : Query} {seen : Record D} {f : Frame D}
    (narrow : wideOutput q = false) {a b : D × Label}
    (ha : a ∈ f.inputs) (hb : b ∈ f.inputs) (distinct : a.1 ≠ b.1)
    (visible : ∀ p ∈ f.inputs, (seen p.1 = none ↔ seen a.1 = none) ∧
      (seen p.1 = none ↔ seen b.1 = none)) : BindingReady q seen f := by
  intro d x guessed
  obtain ⟨hidden, mem⟩ := inspect_guess guessed
  obtain ⟨left, right⟩ := visible (d, x) mem
  simpa only [narrow, Bool.false_eq_true, if_false] using
    (show HiddenPair seen f.inputs from ⟨a, b, ha, hb, distinct, left.mp hidden, right.mp hidden⟩)

/-- Only residual answers are cached here. A planted answer is assembled from
its disclosed 129-bit label and its independent upper 127 bits. -/
structure State (D : Type) where
  seen : Record D
  cache : QueryCache HashSpec

def initial : State D := ⟨fun _ => none, ∅⟩

noncomputable def reference (decode : Query → Option (Frame D)) (g : Table D) (hi : HighTable D)
    (residual : Hash) (q : Query) : BitVec 256 := by
  classical
  exact match decode q with
    | none => residual q
    | some f => if f.Matches g then hi f.site ++ g f.site else residual q

structure Coherent (decode : Query → Option (Frame D)) (g : Table D)
    (residual : Hash) (s : State D) : Prop where
  seen : Sound g s.seen
  cache : ∀ q y, s.cache q = some y → y = residual q
  separated : ∀ q y f, s.cache q = some y → decode q = some f →
    ¬ f.Matches g ∧ ¬ OutputHit g q f.site y

theorem initial_coherent (decode : Query → Option (Frame D)) (g : Table D) (residual : Hash) :
    Coherent decode g residual initial := by
  constructor <;> simp [initial, Sound]

variable [DecidableEq D]

def disclose (d : D) : OracleComp (Blind D) (BitVec 129) :=
  (Blind D).query (.inl (.inr (.inl d)))

def raw (q : Query) : OracleComp (Blind D) (BitVec 256) :=
  (Blind D).query (.inl (.inl (.inr q)))

def readResidual (q : Query) (target : Option D) (s : State D) :
    OracleComp (Blind D) (BitVec 256 × State D) := do
  let y ← match target with
    | none => raw q
    | some d => BlindCore.test q (outputTarget q d)
  return (y, {s with cache := s.cache.cacheQuery q y})

/-- Probe a hidden input claim, then check a fresh residual answer at the
    width used by the verifier. Both flags are private to the monitor. -/
noncomputable def request (decode : Query → Option (Frame D)) (hi : HighTable D) (q : Query) (s : State D) :
    OracleComp (Blind D) (BitVec 256 × State D) :=
  match s.cache q with
  | some y => pure (y, s)
  | none =>
    match decode q with
    | none => readResidual q none s
    | some f =>
      match inspect s.seen f.inputs with
      | .known => do
        let y ← disclose f.site
        return (hi f.site ++ y, {s with seen := Function.update s.seen f.site (some y)})
      | .different => readResidual q (some f.site) s
      | .guess d x => do
        BlindCore.probe (bindingProbe (wideOutput q) s.seen f.inputs d x)
        readResidual q (some f.site) s

private theorem coherent_reveal {decode : Query → Option (Frame D)} {g : Table D}
    {residual : Hash} {s : State D} (h : Coherent decode g residual s) (d : D) :
    Coherent decode g residual {s with seen := Function.update s.seen d (some (g d))} := by
  refine ⟨?_, h.cache, h.separated⟩
  intro e x hx
  by_cases he : e = d
  · subst e
    simpa using hx.symm
  · exact h.seen e x (by simpa only [Function.update_of_ne he] using hx)

omit [DecidableEq D] in
private theorem coherent_store {decode : Query → Option (Frame D)} {g : Table D}
    {residual : Hash} {s : State D} (h : Coherent decode g residual s) (q : Query)
    (clear : ∀ f, decode q = some f → ¬ f.Matches g ∧ ¬ OutputHit g q f.site (residual q)) :
    Coherent decode g residual {s with cache := s.cache.cacheQuery q (residual q)} := by
  refine ⟨h.seen, ?_, ?_⟩
  · intro r y hr
    change s.cache.cacheQuery q (residual q) r = some y at hr
    by_cases e : r = q
    · subst r
      rw [QueryCache.cacheQuery_self, Option.some.injEq] at hr
      exact hr.symm
    · exact h.cache r y (by simpa only [QueryCache.cacheQuery_of_ne _ _ e] using hr)
  · intro r y f hr hf
    change s.cache.cacheQuery q (residual q) r = some y at hr
    by_cases e : r = q
    · subst r
      rw [QueryCache.cacheQuery_self, Option.some.injEq] at hr
      subst y
      exact clear f hf
    · exact h.separated r y f (by simpa only [QueryCache.cacheQuery_of_ne _ _ e] using hr) hf

private theorem readResidual_fixed (g : Table D) (residual : Hash) (q : Query)
    (target : Option D) (s : State D) (bad : Bool) :
    ((simulateQ (BlindCore.fixedMonitor g residual) (readResidual q target s)).run (s.seen, bad)) =
      pure ((residual q, {s with cache := s.cache.cacheQuery q (residual q)}), s.seen,
        bad || (target.map (fun d => decide (OutputHit g q d (residual q)))).getD false) := by
  cases target <;>
    simp only [readResidual, raw, BlindCore.test, simulateQ_bind, simulateQ_spec_query,
      simulateQ_pure, BlindCore.fixedMonitor, OutputHit, Option.map_none, Option.map_some,
      Option.getD_none, Option.getD_some, Bool.or_false] <;> rfl

/-- With clear flags, a raw step returns the same full answer as the planted oracle.
A matching output label at an addressed site requires every input to have been seen. -/
theorem request_agrees (decode : Query → Option (Frame D)) (g : Table D) (hi : HighTable D)
    (residual : Hash) (q : Query) (s : State D) (bad : Bool)
    (valid : Coherent decode g residual s)
    (out : (BitVec 256 × State D) × (Record D × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
      (request decode hi q s)).run (s.seen, bad))) (clear : out.2.2 = false) :
    bad = false ∧ out.1.1 = reference decode g hi residual q ∧
      out.2.1 = out.1.2.seen ∧ Coherent decode g residual out.1.2 ∧
      ∀ f, decode q = some f → OutputHit g q f.site out.1.1 →
        inspect s.seen f.inputs = .known := by
  classical
  have residualStep (target : Option D)
      (htarget : target = (decode q).map Frame.site)
      (noMatch : ∀ f, decode q = some f → ¬ f.Matches g)
      (b : Bool) (hb : b = false → bad = false)
      (hr : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
        (readResidual q target s)).run (s.seen, b))) :
      bad = false ∧ out.1.1 = reference decode g hi residual q ∧
        out.2.1 = out.1.2.seen ∧ Coherent decode g residual out.1.2 ∧
        ∀ f, decode q = some f → OutputHit g q f.site out.1.1 →
          inspect s.seen f.inputs = .known := by
    rw [readResidual_fixed, mem_support_pure_iff] at hr
    subst out
    have hb' := Bool.or_eq_false_iff.mp clear
    have separated (f : Frame D) (hf : decode q = some f) :
        ¬ f.Matches g ∧ ¬ OutputHit g q f.site (residual q) := by
      refine ⟨noMatch f hf, ?_⟩
      simpa only [htarget, hf, Option.map_some, Option.getD_some, decide_eq_false_iff_not] using hb'.2
    refine ⟨hb hb'.1, ?_, rfl, coherent_store valid q separated, ?_⟩
    · unfold reference
      cases hf : decode q with
      | none => rfl
      | some f => simp only [if_neg (noMatch f hf)]
    · intro f hf hit
      exact ((separated f hf).2 hit).elim
  cases hc : s.cache q with
  | some y =>
    simp only [request, hc, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run
    subst out
    refine ⟨clear, ?_, rfl, valid, ?_⟩
    · unfold reference
      cases hf : decode q with
      | none => exact valid.cache q y hc
      | some f =>
        simp only [if_neg (valid.separated q y f hc hf).1]
        exact valid.cache q y hc
    · intro f hf hit
      exact ((valid.separated q y f hc hf).2 hit).elim
  | none =>
    cases hf : decode q with
    | none =>
      simp only [request, hc, hf] at run
      simpa only [hf] using residualStep none (by rw [hf]; rfl) (by simp [hf]) bad id run
    | some f =>
      cases hs : inspect s.seen f.inputs with
      | known =>
        have hm : f.Matches g := fun p hp => (inspect_known valid.seen hs p hp).2
        simp only [request, hc, hf, hs, disclose, simulateQ_bind, simulateQ_spec_query,
          simulateQ_pure, BlindCore.fixedMonitor, BlindCore.records, StateT.run] at run
        subst out
        exact ⟨clear, by simp only [reference, hf, if_pos hm], rfl,
          coherent_reveal valid _, by intro f' he _; cases he; exact hs⟩
      | different =>
        simp only [request, hc, hf, hs] at run
        simpa only [hf] using residualStep (some f.site) (by rw [hf]; rfl)
          (by intro f' he; cases hf.symm.trans he; exact inspect_different valid.seen hs) bad id run
      | guess d x =>
        obtain ⟨hd, hin⟩ := inspect_guess hs
        let hit := (bindingProbe (wideOutput q) s.seen f.inputs d x).Hit s.seen g
        have ran : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
            (readResidual q (some f.site) s)).run (s.seen, bad || decide hit)) := by
          simp only [request, hc, hf, hs, BlindCore.probe, simulateQ_bind, simulateQ_spec_query,
            StateT.run_bind, BlindCore.fixedMonitor, BlindCore.records] at run
          simpa only [StateT.run, pure_bind] using run
        have eq := ran
        rw [readResidual_fixed, mem_support_pure_iff] at eq
        have hc' : (bad || decide hit) = false := by
          rw [eq] at clear
          exact (Bool.or_eq_false_iff.mp clear).1
        simpa only [hf] using residualStep (some f.site) (by rw [hf]; rfl)
          (by
            intro f' he hm
            cases hf.symm.trans he
            exact (of_decide_eq_false (Bool.or_eq_false_iff.mp hc').2)
              (matching_probe g s.seen f (wideOutput q) d x hd hin hm))
          _ (fun h => (Bool.or_eq_false_iff.mp h).1) ran

omit [DecidableEq D] in
private theorem billed_residual (g : Table D) (q : Query) (target : Option D) (s : State D) :
    BlindCore.billed g (readResidual q target s) =
      (fun y => ((y, {s with cache := s.cache.cacheQuery q y}),
        (target.map fun d => (outputTarget q d).weight).getD 0)) <$> ($ᵗ BitVec 256) := by
  cases target <;>
    simp only [readResidual, raw, BlindCore.test, BlindCore.billed, construct_query_bind, construct_pure,
      BlindCore.observe, map_eq_pure_bind, pure_bind, Option.map_none, Option.map_some,
      Option.getD_none, Option.getD_some, Nat.zero_add]
  rfl

theorem request_bill (decode : Query → Option (Frame D)) (g : Table D) (hi : HighTable D)
    (q : Query) (s : State D) (out : (BitVec 256 × State D) × Nat)
    (ready : ∀ f, decode q = some f → BindingReady q s.seen f)
    (run : out ∈ support (BlindCore.billed g (request decode hi q s))) :
    out.2 ≤ if (decode q).isSome then 2 ^ 128 + 1 else 0 := by
  cases hc : s.cache q with
  | some y =>
    simp only [request, hc, BlindCore.billed, construct_pure, mem_support_pure_iff] at run
    subst out
    exact Nat.zero_le _
  | none =>
    cases hf : decode q with
    | none =>
      simp only [request, hc, hf, billed_residual, Option.map_none, Option.getD_none, support_map] at run
      obtain ⟨_, _, rfl⟩ := run
      exact Nat.zero_le _
    | some f =>
      cases hs : inspect s.seen f.inputs with
      | known =>
        simp only [request, hc, hf, hs, disclose, BlindCore.billed, construct_query_bind, construct_pure,
          mem_support_pure_iff] at run
        subst out
        exact Nat.zero_le _
      | different =>
        simp only [request, hc, hf, hs, billed_residual, Option.map_some, Option.getD_some, support_map] at run
        obtain ⟨_, _, rfl⟩ := run
        cases hw : wideOutput q <;> simp only [outputTarget, hw, BlindCore.Target.weight,
          Option.isSome_some, if_true] <;> omega
      | guess d x =>
        have hg (p : OracleComp (Blind D) (BitVec 256 × State D)) :
            BlindCore.billed g (BlindCore.probe (bindingProbe (wideOutput q) s.seen f.inputs d x) >>= fun _ => p) =
              (fun z => (z.1, z.2 + (bindingProbe (wideOutput q) s.seen f.inputs d x).weight)) <$>
                BlindCore.billed g p := rfl
        simp only [request, hc, hf, hs, hg, billed_residual, Option.map_some, Option.getD_some,
          Functor.map_map, support_map] at run
        obtain ⟨_, _, rfl⟩ := run
        have h := ready f hf d x hs
        cases hw : wideOutput q
        · simp only [hw, Bool.false_eq_true, if_false] at h
          simp only [outputTarget, hw, BlindCore.Target.weight, Option.isSome_some, if_true,
            bindingProbe_weight_pair _ _ _ _ h]
          exact le_rfl
        · simp only [hw, if_true] at h
          obtain ⟨v, rfl⟩ := h
          simp only [outputTarget, hw, BlindCore.Target.weight, Option.isSome_some, if_true,
            bindingProbe_weight_wide]
          have sum : (2 : Nat)^127 + 2^127 = 2^128 := by
            calc
              _ = 2 * 2^127 := (Nat.two_mul _).symm
              _ = 2^127 * 2 := Nat.mul_comm _ _
              _ = 2^128 := (pow_succ 2 127).symm
          exact sum.le.trans (Nat.le_succ _)

theorem request_risk (decode : Query → Option (Frame D)) (g : Table D) (hi : HighTable D)
    (q : Query) (s : State D) (out : (BitVec 256 × State D) × Nat)
    (tag_zero : (decode q).isSome → Requests.tagOf q = 0)
    (ready : ∀ f, decode q = some f → BindingReady q s.seen f)
    (run : out ∈ support (BlindCore.billed g (request decode hi q s))) :
    BlindCore.invoice out ≤
      if Requests.tagOf q = 0 then BlindCore.risk + BlindCore.unitRisk else 0 := by
  have bill := request_bill decode g hi q s out ready run
  cases h : decode q with
  | none =>
    simp only [h, Option.isSome_none, Bool.false_eq_true, if_false, Nat.le_zero] at bill
    rw [BlindCore.invoice, bill, Nat.cast_zero, zero_mul]
    exact zero_le
  | some f =>
    rw [if_pos (tag_zero (by simp [h]))]
    simp only [h, Option.isSome_some, if_true] at bill
    have scale : (((2 ^ 128 : Nat) : ENNReal) * BlindCore.unitRisk) = BlindCore.risk :=
      BlindCore.Target.weight_rate g (.inr 0)
    calc
      _ ≤ ((2 ^ 128 + 1 : Nat) : ENNReal) * BlindCore.unitRisk :=
        mul_le_mul' (by exact_mod_cast bill) le_rfl
      _ = _ := by rw [Nat.cast_add, add_mul, Nat.cast_one, one_mul, scale]

/-- Abstract disclosure invariant. Only an explicit reveal or a query with
    all its input labels already known can extend the visible record. -/
def Within (allowed : D → Prop) (s : State D) : Prop :=
  ∀ d, s.seen d ≠ none → allowed d

omit [DecidableEq D] in
theorem inspect_seen {seen : Record D} {xs : List (D × Label)}
    (h : inspect seen xs = .known) : ∀ p ∈ xs, Visible seen p :=
  fun p hp => (inspect_known (g := fun d => (seen d).getD 0)
    (fun d x hx => by simp [hx]) h p hp).1

omit [DecidableEq D] in
private theorem residual_within (allowed : D → Prop) (q : Query) (target : Option D)
    (s : State D) (h : Within allowed s) (out : BitVec 256 × State D)
    (run : out ∈ support (readResidual q target s)) : Within allowed out.2 := by
  cases target <;>
    simp only [readResidual, mem_support_bind_iff, mem_support_pure_iff] at run <;>
    obtain ⟨_, _, rfl⟩ := run <;> exact h

theorem request_within_from_seen (decode : Query → Option (Frame D)) (hi : HighTable D) (q : Query)
    (s : State D) (allowed : D → Prop) (h : Within allowed s)
    (closed : ∀ f, decode q = some f → (∀ p ∈ f.inputs, Visible s.seen p) → allowed f.site)
    (out : BitVec 256 × State D) (run : out ∈ support (request decode hi q s)) : Within allowed out.2 := by
  cases hc : s.cache q with
  | some y =>
    simp only [request, hc, mem_support_pure_iff] at run
    subst out
    exact h
  | none =>
    cases hf : decode q with
    | none => exact residual_within allowed q none s h out (by simpa only [request, hc, hf] using run)
    | some f =>
      cases hs : inspect s.seen f.inputs with
      | known =>
        have label := closed f hf (inspect_seen hs)
        simp only [request, hc, hf, hs, mem_support_bind_iff, mem_support_pure_iff] at run
        obtain ⟨y, _, rfl⟩ := run
        intro d hd
        by_cases he : d = f.site
        · exact he ▸ label
        · exact h d (by simpa only [Function.update_of_ne he] using hd)
      | different =>
        exact residual_within allowed q (some f.site) s h out (by simpa only [request, hc, hf, hs] using run)
      | guess d x =>
        simp only [request, hc, hf, hs, mem_support_bind_iff] at run
        obtain ⟨_, _, run⟩ := run
        exact residual_within allowed q (some f.site) s h out run

theorem request_within (decode : Query → Option (Frame D)) (hi : HighTable D) (q : Query)
    (s : State D) (allowed : D → Prop) (h : Within allowed s)
    (closed : ∀ f, decode q = some f → (∀ p ∈ f.inputs, allowed p.1) → allowed f.site)
    (out : BitVec 256 × State D) (run : out ∈ support (request decode hi q s)) : Within allowed out.2 :=
  request_within_from_seen decode hi q s allowed h
    (fun f hf inputs => closed f hf fun p hp => h p.1 (by obtain ⟨x, hx, _⟩ := inputs p hp; rw [hx]; simp)) out run

/-- A residual response cannot be a second preimage of a planted response at
    the decoded site on a run whose binding flag is clear. -/
theorem request_no_collision (decode : Query → Option (Frame D)) (g : Table D) (hi : HighTable D)
    (residual : Hash) (q canonical : Query) (s : State D) (bad : Bool)
    (valid : Coherent decode g residual s) (f : Frame D)
    (frame : decode q = some f) (unique : f.Matches g → q = canonical)
    (out : (BitVec 256 × State D) × (Record D × Bool))
    (run : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
      (request decode hi q s)).run (s.seen, bad))) (clear : out.2.2 = false)
    (hit : OutputHit g q f.site (reference decode g hi residual q)) :
    q = canonical ∧ ∀ p ∈ f.inputs, Visible s.seen p := by
  obtain ⟨_, value, _, _, exposed⟩ := request_agrees decode g hi residual q s bad valid out run clear
  rw [← value] at hit
  have seen := inspect_known valid.seen (exposed f frame hit)
  exact ⟨unique (fun p hp => (seen p hp).2), fun p hp => (seen p hp).1⟩

/-- Compile a public computation by disclosing planted labels selectively and
    memoizing residual answers. The program itself sees only ordinary replies. -/
noncomputable def compile {α : Type} (decode : Query → Option (Frame D)) (hi : HighTable D)
    (p : OracleComp World α) : State D → OracleComp (Blind D) (α × State D) :=
  OracleComp.construct (fun x s => pure (x, s)) (fun q _ rec s =>
    match q with
    | .inl n => do
      let y ← (Blind D).query (.inl (.inl (.inl n)))
      rec y s
    | .inr q => do
      let (y, s') ← request decode hi q s
      rec y s') p


private theorem request_fixed (decode : Query → Option (Frame D)) (g : Table D) (hi : HighTable D)
    (residual : Hash) (q : Query) (s : State D) (bad : Bool) :
    ∃ out, ((simulateQ (BlindCore.fixedMonitor g residual) (request decode hi q s)).run
      (s.seen, bad)) = pure out := by
  cases hc : s.cache q with
  | some y => exact ⟨((y, s), s.seen, bad), by simp only [request, hc, simulateQ_pure, StateT.run_pure]⟩
  | none =>
    cases hf : decode q with
    | none => exact ⟨_, by rw [request, hc, hf, readResidual_fixed]⟩
    | some f =>
      cases hs : inspect s.seen f.inputs with
      | known => exact ⟨_, by
          simp only [request, hc, hf, hs, disclose, simulateQ_bind, simulateQ_spec_query,
            simulateQ_pure, BlindCore.fixedMonitor, BlindCore.records]; rfl⟩
      | different => exact ⟨_, by simp only [request, hc, hf, hs, readResidual_fixed]; rfl⟩
      | guess d x =>
        let flag := bad || decide ((bindingProbe (wideOutput q) s.seen f.inputs d x).Hit s.seen g)
        refine ⟨((residual q, {s with cache := s.cache.cacheQuery q (residual q)}), s.seen,
          flag || decide (OutputHit g q f.site (residual q))), ?_⟩
        simp only [request, hc, hf, hs, BlindCore.probe, simulateQ_bind, simulateQ_spec_query,
          BlindCore.fixedMonitor, BlindCore.records, StateT.run]
        exact readResidual_fixed g residual q (some f.site) s flag

private theorem sticky {α : Type} (g : Table D) (residual : Hash)
    (p : OracleComp (Blind D) α) (s : Record D) (z : α × (Record D × Bool))
    (run : z ∈ support ((simulateQ (BlindCore.fixedMonitor g residual) p).run (s, true))) :
    z.2.2 = true := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure y =>
    have he : z = (y, s, true) := by simpa only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] using run
    rw [he]
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, mem_support_bind_iff] at run
    obtain ⟨⟨y, s', b'⟩, step, rest⟩ := run
    have hb : b' = true := by
      cases q with
      | inr request =>
        rcases request with ⟨r, t⟩
        simpa [BlindCore.fixedMonitor, StateT.run] using congrArg (fun z => z.2.2)
          ((mem_support_pure_iff _ _).mp step)
      | inl action =>
        cases action with
        | inr access =>
          cases access <;> simpa [BlindCore.fixedMonitor, BlindCore.records, StateT.run] using
            congrArg (fun z => z.2.2) ((mem_support_pure_iff _ _).mp step)
        | inl w =>
          cases w with
          | inr r => exact congrArg (fun z => z.2.2) ((mem_support_pure_iff _ _).mp step)
          | inl n =>
            change (y, s', b') ∈ support ((fun v => (v, s, true)) <$> query (spec := unifSpec) n) at step
            rw [support_map] at step
            obtain ⟨v, _, he⟩ := step
            exact (congrArg (fun z => z.2.2) he).symm
    subst b'
    exact ih y s' rest

/-- On fixed planted and residual tables, a public computation either agrees
    with its blind interpretation or trips a silent binding flag. -/
theorem public_transfer {α : Type} (decode : Query → Option (Frame D)) (g : Table D) (hi : HighTable D)
    (residual : Hash) (p : OracleComp World α) (event : α → Prop)
    (s : State D) (valid : Coherent decode g residual s) :
    Pr[event | simulateQ (SecTransfer.fixed (reference decode g hi residual)) p] ≤
      Pr[fun z => event z.1.1 ∨ z.2.2 = true |
        (simulateQ (BlindCore.fixedMonitor g residual) (compile decode hi p s)).run (s.seen, false)] := by
  classical
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => simp [compile]
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    cases q with
    | inl n =>
      simp only [compile, construct_query_bind, SecTransfer.fixed, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, BlindCore.fixedMonitor, BlindCore.records, BlindCore.observe]
      change Pr[event | query (spec := unifSpec) n >>= fun x =>
        simulateQ (SecTransfer.fixed (reference decode g hi residual)) (k x)] ≤
        Pr[fun z => event z.1.1 ∨ z.2.2 = true |
          ((fun x => (x, s.seen, false)) <$> query (spec := unifSpec) n) >>= fun z =>
            (simulateQ (BlindCore.fixedMonitor g residual) (compile decode hi (k z.1) s)).run z.2]
      rw [bind_map_left, probEvent_bind_eq_expectedValue, probEvent_bind_eq_expectedValue]
      exact expectedValue_mono _ (fun x => ih x s valid)
    | inr q =>
      obtain ⟨out, step⟩ := request_fixed decode g hi residual q s false
      simp only [compile, construct_query_bind, SecTransfer.fixed, pure_bind, simulateQ_bind, StateT.run_bind]
      rw [step, pure_bind]
      cases hb : out.2.2 with
      | false =>
        have hit : out ∈ support ((simulateQ (BlindCore.fixedMonitor g residual)
            (request decode hi q s)).run (s.seen, false)) := by rw [step]; simp
        obtain ⟨_, hy, hh, hv, _⟩ := request_agrees decode g hi residual q s false valid out hit hb
        have hs : out.2 = (out.1.2.seen, false) := Prod.ext hh hb
        rw [← hy, hs]
        exact ih out.1.1 out.1.2 hv
      | true =>
        apply probEvent_le_one.trans
        have hs : out.2 = (out.2.1, true) := Prod.ext rfl hb
        rw [hs]
        have he : Pr[fun _ => True | (simulateQ (BlindCore.fixedMonitor g residual)
            (compile decode hi (k out.1.1) out.1.2)).run (out.2.1, true)] = 1 := by simp
        rw [← he]
        exact probEvent_mono (fun z hz _ => Or.inr (sticky g residual _ _ z hz))


theorem flag_sticky {α : Type} (g : Table D) (residual : Hash) (p : OracleComp (Blind D) α)
    (s : Record D) (z : α × (Record D × Bool))
    (run : z ∈ support ((simulateQ (BlindCore.fixedMonitor g residual) p).run (s,true))) :
    z.2.2=true := sticky g residual p s z run

end ShrincsGolfCandidate.V3.SparseBlindGame
#print axioms ShrincsGolfCandidate.V3.SparseBlindGame.public_transfer
#print axioms ShrincsGolfCandidate.V3.SparseBlindGame.request_risk
