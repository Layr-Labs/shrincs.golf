import ShrincsGolfCandidate.Caps2833.Security.LabelHitM

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Security.Blind
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist

open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option linter.style.haveILetI false
set_option linter.constructorNameAsVariable false
variable (D : Type)
variable {D}

/-- Silent probes of one planted label or two distinct planted labels. -/
inductive Test (D : Type) where
  | single (d : D) (x : Label)
  | pair (d₁ d₂ : D) (distinct : d₁ ≠ d₂) (x₁ x₂ : Label)

def Test.Hit (t : Test D) (st : Record D) (g : Table D) : Prop :=
  match t with
  | .single d x => st d = none ∧ x.Matches (g d)
  | .pair d₁ d₂ _ x₁ x₂ =>
    st d₁ = none ∧ st d₂ = none ∧ x₁.Matches (g d₁) ∧ x₂.Matches (g d₂)

def Test.weight : Test D → Nat
  | .single _ x => x.weight
  | .pair .. => pairWeight

noncomputable def Test.rate (t : Test D) : ENNReal :=
  (t.weight : ENNReal) * baseUnit

theorem Test.weight_rate (t : Test D) : (t.weight : ENNReal) * baseUnit = t.rate := rfl

instance (t : Test D) (st : Record D) (g : Table D) : Decidable (t.Hit st g) := by
  cases t <;> unfold Test.Hit <;> infer_instance

abbrev Interaction (D : Type) := World + ((D →ₒ Sample) + (Test D →ₒ Unit))
variable [Fintype D] [DecidableEq D] [SampleableType (Table D)]

def cost : (Interaction D).Domain → Nat
  | .inl q => hashCost q
  | .inr (.inl _) => 0
  | .inr (.inr t) => t.weight

def observe : (q : World.Domain) → ProbComp (World.Range q)
  | .inl n => query (spec := unifSpec) n
  | .inr _ => ($ᵗ BitVec 256)

def records (table : Table D) : QueryImpl (Interaction D) (StateT (Record D × Bool) ProbComp)
  | .inl q => fun (st, bad) => (fun y => (y, st, bad)) <$> observe q
  | .inr (.inl d) => fun (st, bad) => pure (table d, Function.update st d (some (table d)), bad)
  | .inr (.inr t) => fun (st, bad) => pure ((), st, bad || decide (t.Hit st table))

def table (seen : D → Option (Sample)) (raw : Table D) : Table D := fun d => (seen d).getD (raw d)

theorem resample {α : Type} (d : D) (k : Table D → ProbComp α) :
    𝒮[do let v ← $ᵗ Sample; let g ← $ᵗ Table D; k (Function.update g d v)] =
      𝒮[($ᵗ Table D) >>= k] := by
  have h := evalSPMF_uniformSample_bind_update (R := Sample) d
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

omit [Fintype D] [SampleableType (Table D)] in
theorem seen_update (seen : D → Option (Sample)) (g : Table D) (d : D) (v : Sample)
    (fresh : seen d = none) : table seen (Function.update g d v) = table (Function.update seen d (some v)) g := by
  funext e
  by_cases h : e = d
  · subst e; simp [table, fresh]
  · simp [table, Function.update_of_ne h]

omit [Fintype D] [DecidableEq D] in
private theorem discard_table {α : Type} (x : α) :
    𝒮[($ᵗ Table D) >>= fun _ => pure x] = 𝒮[(pure x : ProbComp α)] := by
  apply evalSPMF_ext
  intro y
  rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]

private theorem coordinate_law (d : D) :
    𝒮[(fun g : Table D => g d) <$> ($ᵗ Table D)] = 𝒮[$ᵗ Sample] := by
  rw [map_eq_bind_pure_comp, ← resample d]
  simp only [Function.comp_def, Function.update_self]
  exact (evalSPMF_bind_congr' _ discard_table).trans (by rw [bind_pure])

theorem coordinate_hit (d : D) (x : Label) :
    Pr[fun g : Table D => x.Matches (g d) | ($ᵗ Table D)] ≤ x.hitRisk := by
  change Pr[x.Hit ∘ (fun g : Table D => g d) | ($ᵗ Table D)] ≤ x.hitRisk
  rw [← probEvent_map, probEvent_def, coordinate_law d, ← probEvent_def]
  exact uniform_hit_le x

theorem coordinate_pair_law (d₁ d₂ : D) (hne : d₁ ≠ d₂) :
    𝒮[(fun g : Table D => (g d₁, g d₂)) <$> ($ᵗ Table D)] =
      𝒮[(do let v ← $ᵗ Sample
            let w ← $ᵗ Sample
            pure (v, w))] := by
  rw [map_eq_bind_pure_comp, ← resample d₁]
  simp only [Function.comp_def, Function.update_self, Function.update_of_ne hne.symm]
  apply evalSPMF_bind_congr' _
  intro v
  rw [← resample d₂]
  simp only [Function.update_self]
  exact evalSPMF_bind_congr' _ (fun w => discard_table (v, w))

theorem coordinate_pair (d₁ d₂ : D) (hne : d₁ ≠ d₂) (x₁ x₂ : Label) :
    Pr[fun g : Table D => x₁.Matches (g d₁) ∧ x₂.Matches (g d₂) | ($ᵗ Table D)] ≤
      (pairWeight : ENNReal) * baseUnit := by
  classical
  let event := fun z : Sample × Sample => x₁.Hit z.1 ∧ x₂.Hit z.2
  change Pr[event ∘ (fun g : Table D => (g d₁, g d₂)) | ($ᵗ Table D)] ≤ _
  rw [← probEvent_map, probEvent_def, coordinate_pair_law d₁ d₂ hne, ← probEvent_def,
    probEvent_bind_eq_expectedValue]
  have step (v : Sample) :
      Pr[event | (($ᵗ Sample) >>= fun w => pure (v, w))] =
        if x₁.Hit v then Pr[x₂.Hit | ($ᵗ Sample)] else 0 := by
    rw [← show (fun w : Sample => (v, w)) <$> ($ᵗ Sample) =
        (($ᵗ Sample) >>= fun w => pure (v, w)) by simp only [map_eq_bind_pure_comp, Function.comp_def],
      probEvent_map]
    by_cases h : x₁.Hit v
    · simp only [event, Function.comp_def, h, true_and, if_true]
    · simp [event, h, Function.comp_def]
  calc
    _ = Pr[x₁.Hit | ($ᵗ Sample)] * Pr[x₂.Hit | ($ᵗ Sample)] := by
      simp only [step, expectedValue, probEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro v
      by_cases hv : x₁.Hit v
      · simp only [hv, if_true]
      · simp only [hv, if_false, mul_zero, zero_mul]
    _ ≤ x₁.hitRisk * x₂.hitRisk := mul_le_mul' (uniform_hit_le x₁) (uniform_hit_le x₂)
    _ ≤ (pairWeight : ENNReal) * baseUnit := pair_risk_le x₁ x₂

theorem Test.charge (t : Test D) (st : Record D) :
    Pr[fun g : Table D => t.Hit st (table st g) | ($ᵗ Table D)] ≤ t.rate := by
  cases t with
  | single d x =>
    cases hd : st d with
    | none =>
      simpa only [Test.Hit, Test.rate, Test.weight, Label.hitRisk, hd, table, Option.getD_none,
        true_and] using coordinate_hit d x
    | some v => simp [Test.Hit, Test.rate, hd]
  | pair d₁ d₂ hne x₁ x₂ =>
    cases h₁ : st d₁ <;> cases h₂ : st d₂
    · simpa only [Test.Hit, Test.rate, Test.weight, h₁, h₂, table, Option.getD_none,
        true_and] using coordinate_pair d₁ d₂ hne x₁ x₂
    · simp [Test.Hit, Test.rate, h₁, h₂]
    · simp [Test.Hit, Test.rate, h₁, h₂]
    · simp [Test.Hit, Test.rate, h₁, h₂]

/-- A target can be an undisclosed site label (in a given form) or an explicit label. -/
abbrev Target (D : Type) := (D × Form) ⊕ Label

def resolveTarget {D : Type} (g : Table D) : Target D → Label
  | .inl (d, f) => f.label (g d)
  | .inr x => x

def Target.weight : Target D → Nat
  | .inl (_, f) => f.weight
  | .inr x => x.weight

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem Target.weight_rate (g : Table D) (t : Target D) :
    (t.weight : ENNReal) * baseUnit = (resolveTarget g t).hitRisk := by
  rcases t with ⟨d, f⟩ | x
  · simp only [Target.weight, resolveTarget, Label.hitRisk, Form.label_weight]
  · rfl

abbrev Blind (D : Type) := Interaction D + ((Query × Target D) →ₒ Sample)

def monitor (g : Table D) : QueryImpl (Blind D) (StateT (Record D × Bool) ProbComp)
  | .inl q => records g q
  | .inr (_, d) => fun (st, bad) =>
      (fun y : Sample => (y, st, bad || decide ((resolveTarget g d).Hit y))) <$> ($ᵗ Sample)

def billed {α : Type} (g : Table D) (p : OracleComp (Blind D) α) : ProbComp (α × Nat) :=
  OracleComp.construct (fun a => pure (a, 0)) (fun q _ tail =>
    match q with
    | .inl (.inl q) => observe q >>= tail
    | .inl (.inr (.inl d)) => tail (g d)
    | .inl (.inr (.inr t)) => (fun z => (z.1, z.2 + t.weight)) <$> tail ()
    | .inr (_, t) => do
        let y ← $ᵗ Sample
        (fun z => (z.1, z.2 + t.weight)) <$> tail y) p

def answer (g : Table D) : QueryImpl (Blind D) ProbComp
  | .inl (.inl q) => observe q
  | .inl (.inr (.inl d)) => pure (g d)
  | .inl (.inr (.inr _)) => pure ()
  | .inr _ => $ᵗ Sample

omit [Fintype D] [SampleableType (Table D)] in
private theorem monitor_answer (g : Table D) (q : (Blind D).Domain) (s : Record D × Bool) :
    Prod.fst <$> (monitor g q).run s = answer g q := by
  rcases s with ⟨seen, flag⟩
  rcases q with ((w | (d | p)) | ⟨q, target⟩)
  · cases w <;> simp [monitor, records, StateT.run, answer]
  · simp [monitor, records, StateT.run, answer]
  · simp [monitor, records, StateT.run, answer]
  · simp [monitor, StateT.run, answer]

omit [Fintype D] [SampleableType (Table D)] in
theorem monitor_projection {α : Type} (g : Table D) (p : OracleComp (Blind D) α)
    (s : Record D × Bool) :
    Prod.fst <$> (simulateQ (monitor g) p).run s = simulateQ (answer g) p := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind q k ih =>
    rw [run_simulateQ_query_bind, map_bind, simulateQ_bind, simulateQ_spec_query]
    simp only [ih]
    have step := congrArg (fun p : ProbComp ((Blind D).Range q) =>
      p >>= fun x => simulateQ (answer g) (k x)) (monitor_answer g q s)
    rw [bind_map_left] at step
    exact step

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem answer_support {α : Type} (g : Table D) (p : OracleComp (Blind D) α) :
    support (simulateQ (answer g) p) ⊆ support p := by
  intro z hz
  induction p using OracleComp.inductionOn with
  | pure x => simpa only [simulateQ_pure, mem_support_pure_iff] using hz
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, mem_support_bind_iff] at hz
    rw [mem_support_bind_iff]
    obtain ⟨x, _, tail⟩ := hz
    exact ⟨x, by simp, ih x tail⟩

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem billed_projection {α : Type} (g : Table D) (p : OracleComp (Blind D) α) :
    Prod.fst <$> billed g p = simulateQ (answer g) p := by
  induction p using OracleComp.inductionOn with
  | pure x => simp [billed, construct_pure]
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    rcases q with ((w | (d | p)) | ⟨r, t⟩)
    · change Prod.fst <$> (observe w >>= fun u => billed g (k u)) = _
      simp only [answer, map_bind, ih]
      rfl
    · change Prod.fst <$> billed g (k (g d)) = _
      simpa only [answer, pure_bind] using ih (g d)
    · change Prod.fst <$> ((fun z : α × Nat => (z.1, z.2 + p.weight)) <$> billed g (k ())) = _
      simp only [answer, pure_bind, Functor.map_map]
      exact ih ()
    · change Prod.fst <$> (($ᵗ Sample) >>= fun u =>
        (fun z : α × Nat => (z.1, z.2 + t.weight)) <$> billed g (k u)) = _
      simp only [answer, map_bind, Functor.map_map]
      exact bind_congr fun u => ih u

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem billed_bind {α β : Type} (g : Table D) (p : OracleComp (Blind D) α)
    (k : α → OracleComp (Blind D) β) :
    billed g (p >>= k) = billed g p >>= fun a =>
      (fun z : β × Nat => (z.1, z.2 + a.2)) <$> billed g (k a.1) := by
  have next {γ : Type} (q' : (Blind D).Domain) (f' : (Blind D).Range q' → OracleComp (Blind D) γ) :
      billed g ((liftM ((Blind D).query q') : OracleComp (Blind D) _) >>= f') =
        match q', f' with
        | .inl (.inl w), f' => observe w >>= fun u => billed g (f' u)
        | .inl (.inr (.inl d)), f' => billed g (f' (g d))
        | .inl (.inr (.inr t)), f' => (fun z => (z.1, z.2 + t.weight)) <$> billed g (f' ())
        | .inr (_, t), f' => ($ᵗ Sample) >>= fun u => (fun z => (z.1, z.2 + t.weight)) <$> billed g (f' u) := by
    rcases q' with ((w | (d | p)) | ⟨r, t⟩) <;> rfl
  induction p using OracleComp.inductionOn with
  | pure x =>
    simp only [pure_bind]
    change billed g (k x) = (pure (x, 0) : ProbComp _) >>= _
    simp only [pure_bind, Nat.add_zero]
    exact (id_map _).symm
  | query_bind q f ih =>
    rw [bind_assoc]
    rw [next, next]
    rcases q with ((w | (d | p)) | ⟨r, t⟩)
    · simp only [bind_assoc, ih]
    · exact ih (g d)
    · simp only [ih, map_bind, bind_map_left, Functor.map_map, Nat.add_assoc]
    · simp only [ih, bind_assoc, map_bind, bind_map_left, Functor.map_map, Nat.add_assoc]

noncomputable def invoice {α : Type} (out : α × Nat) : ENNReal := (out.2 : ENNReal) * baseUnit

theorem invoice_add {α : Type} (out : α × Nat) (weight : Nat) :
    invoice (out.1, out.2 + weight) = (weight : ENNReal) * baseUnit + invoice out := by
  simp only [invoice, Nat.cast_add, add_mul, add_comm]

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem billed_pure {α : Type} (g : Table D) (x : α) :
    billed g (pure x) = pure (x, 0) := rfl

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem billed_map {α β : Type} (g : Table D) (p : OracleComp (Blind D) α) (f : α → β) :
    billed g (f <$> p) = (fun z => (f z.1, z.2)) <$> billed g p := by
  simp only [map_eq_pure_bind, billed_bind, billed_pure, pure_bind, Nat.zero_add]

private theorem expectedValue_congr {α : Type} {p q : ProbComp α}
    (law : ∀ x, Pr[= x | p] = Pr[= x | q]) (f : α → ENNReal) :
    expectedValue p f = expectedValue q f := by
  simp only [expectedValue, law]

private theorem expectedValue_bind {α β : Type} (p : ProbComp α) (q : α → ProbComp β)
    (f : β → ENNReal) :
    expectedValue (p >>= q) f = expectedValue p (fun x => expectedValue (q x) f) := by
  simp only [expectedValue, probOutput_bind_eq_tsum, ← ENNReal.tsum_mul_left,
    ← ENNReal.tsum_mul_right, mul_assoc]
  exact ENNReal.tsum_comm

private theorem expectedValue_pure {α : Type} (x : α) (f : α → ENNReal) :
    expectedValue (pure x : ProbComp α) f = f x := by
  letI : DecidableEq α := Classical.decEq α
  simp [expectedValue, probOutput_pure, eq_comm]

private theorem expectedValue_map {α β : Type} (p : ProbComp α) (f : α → β)
    (g : β → ENNReal) :
    expectedValue (f <$> p) g = expectedValue p (fun x => g (f x)) := by
  simp only [map_eq_pure_bind, expectedValue_bind, expectedValue_pure]

private theorem expectedValue_add {α : Type} (p : ProbComp α) (f g : α → ENNReal) :
    expectedValue p (fun x => f x + g x) = expectedValue p f + expectedValue p g := by
  simp only [expectedValue, mul_add, ENNReal.tsum_add]

private theorem expectedValue_const {α : Type} {p : ProbComp α} (c : ENNReal) :
    expectedValue p (fun _ => c) = c := by
  have total : (∑' x : α, Pr[= x | p]) = 1 := by simp
  rw [expectedValue, ENNReal.tsum_mul_right, total, one_mul]

private theorem same_mean {α : Type} {p q : ProbComp α} (e : 𝒮[p] = 𝒮[q]) (f : α → ENNReal) :
    expectedValue p f = expectedValue q f := expectedValue_congr (evalSPMF_ext_iff.mp e) f

private theorem fresh_step {α : Type} (target : Label) (k : Sample → Bool → ProbComp α) (ev : α → Prop) :
    Pr[ev | (($ᵗ Sample) >>= fun y => k y (decide (target.Hit y)))] ≤
      target.hitRisk + Pr[ev | (($ᵗ Sample) >>= fun y => k y false)] := by
  classical
  refine le_trans ?_ (add_le_add (uniform_hit_le target) le_rfl)
  rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro y
  by_cases hit : target.Hit y
  · simp only [hit, if_true, decide_true]
    exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_self_add
  · simp only [hit, if_false, decide_false, zero_add]; exact le_rfl

theorem charged {α : Type} (p : OracleComp (Blind D) α) (st : Record D) :
    Pr[fun z => z.2.2 = true | (($ᵗ Table D) >>= fun g => (simulateQ (monitor (table st g)) p).run (st, false))] ≤
      expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) p) invoice := by
  classical
  induction p using OracleComp.inductionOn generalizing st with
  | pure a =>
    change _ ≤ expectedValue (($ᵗ Table D) >>= fun _ => pure (a, 0)) invoice
    simp
  | query_bind q k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind]
    cases q with
    | inl op =>
      cases op with
      | inl q =>
        change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
          ((fun y => (y, st, false)) <$> observe q) >>= fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
          expectedValue (($ᵗ Table D) >>= fun g => observe q >>= fun y => billed (table st g) (k y)) invoice
        simp only [bind_map_left]
        rw [probEvent_bind_bind_swap, probEvent_bind_eq_expectedValue,
          same_mean (evalSPMF_bind_bind_swap _ _ _) invoice, expectedValue_bind]
        exact expectedValue_mono _ fun y => ih y st
      | inr q =>
        cases q with
        | inl d =>
          change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
            pure (table st g d, Function.update st d (some (table st g d)), false) >>=
              fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
            expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) (k (table st g d))) invoice
          simp only [pure_bind]
          cases hd : st d with
          | some v =>
            have hv (g : Table D) : table st g d = v := by simp [table, hd]
            have hu : Function.update st d (some v) = st := by funext e; by_cases he : e = d <;> simp [he, hd, Function.update_of_ne]
            simp only [hv, hu]
            exact ih v st
          | none =>
            let K := fun g : Table D => (simulateQ (monitor (table st g)) (k (table st g d))).run
              (Function.update st d (some (table st g d)), false)
            let L := fun g : Table D => billed (table st g) (k (table st g d))
            change Pr[(fun z => z.2.2 = true) | (($ᵗ Table D) >>= K)] ≤ expectedValue (($ᵗ Table D) >>= L) invoice
            rw [probEvent_def, ← resample d K, ← probEvent_def, ← same_mean (resample d L) invoice,
              probEvent_bind_eq_expectedValue, expectedValue_bind]
            apply expectedValue_mono
            intro v
            have hv (g : Table D) : table st (Function.update g d v) d = v := by simp [table, hd]
            simp only [K, L, hv, seen_update _ _ _ _ hd]
            exact ih v (Function.update st d (some v))
        | inr probe =>
          let miss (g : Table D) := (simulateQ (monitor (table st g)) (k ())).run (st, false)
          change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
            pure ((), st, false || decide (probe.Hit st (table st g))) >>=
              fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
            expectedValue (($ᵗ Table D) >>= fun g => (fun z : α × Nat => (z.1, z.2 + probe.weight)) <$> billed (table st g) (k ())) invoice
          simp only [pure_bind, Bool.false_or]
          rw [← map_bind, expectedValue_map]
          simp only [invoice_add, Test.weight_rate, expectedValue_add, expectedValue_const]
          calc
            _ ≤ Pr[fun g : Table D => probe.Hit st (table st g) | ($ᵗ Table D)] +
                Pr[(fun z => z.2.2 = true) | (($ᵗ Table D) >>= miss)] := by
              rw [probEvent_bind_eq_tsum, probEvent_bind_eq_tsum, probEvent_eq_tsum_ite, ← ENNReal.tsum_add]
              apply ENNReal.tsum_le_tsum
              intro g
              by_cases hit : probe.Hit st (table st g)
              · simp only [hit, if_true, decide_true]
                exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_self_add
              · simp only [hit, if_false, decide_false, zero_add, miss]
                exact le_rfl
            _ ≤ _ := add_le_add (Test.charge probe st) (ih () st)
    | inr test =>
      obtain ⟨request, d⟩ := test
      let rest (g : Table D) (y : Sample) (b : Bool) := (simulateQ (monitor (table st g)) (k y)).run (st, b)
      let rate := (d.weight : ENNReal) * baseUnit
      let ev := fun z : α × Record D × Bool => z.2.2 = true
      change Pr[ev | (($ᵗ Table D) >>= fun g =>
        ((fun y : Sample => (y, st, false || decide ((resolveTarget (table st g) d).Hit y))) <$> ($ᵗ Sample)) >>=
          fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
        expectedValue (($ᵗ Table D) >>= fun g => ($ᵗ Sample) >>= fun y =>
          (fun z : α × Nat => (z.1, z.2 + d.weight)) <$> billed (table st g) (k y)) invoice
      simp only [bind_map_left, Bool.false_or]
      rw [probEvent_bind_eq_expectedValue, same_mean (evalSPMF_bind_bind_swap _ _ _) invoice, expectedValue_bind]
      calc
        _ ≤ expectedValue ($ᵗ Table D) (fun g => rate + Pr[ev | (($ᵗ Sample) >>= fun y => rest g y false)]) := by
          apply expectedValue_mono
          intro g
          rw [show rate = (resolveTarget (table st g) d).hitRisk from d.weight_rate _]
          exact fresh_step (resolveTarget (table st g) d) (rest g) ev
        _ = rate + expectedValue ($ᵗ Sample) (fun y => Pr[ev | (($ᵗ Table D) >>= fun g => rest g y false)]) := by
          rw [expectedValue_add, expectedValue_const, ← probEvent_bind_eq_expectedValue,
            probEvent_bind_bind_swap, probEvent_bind_eq_expectedValue]
        _ ≤ rate + expectedValue ($ᵗ Sample) (fun y => expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) (k y)) invoice) :=
          add_le_add le_rfl (expectedValue_mono _ (fun y => ih y st))
        _ = _ := by
          conv_rhs => arg 2; ext y; rw [← map_bind, expectedValue_map]; simp only [invoice_add, expectedValue_add, expectedValue_const]
          rw [expectedValue_add, expectedValue_const]

theorem from_empty {α : Type} (p : OracleComp (Blind D) α) :
    Pr[fun z => z.2.2 = true | (($ᵗ Table D) >>= fun g => (simulateQ (monitor g) p).run (fun _ => none, false))] ≤
      expectedValue (($ᵗ Table D) >>= fun g => billed g p) invoice := charged p (fun _ => none)

def probe {D : Type} (t : Test D) : OracleComp (Blind D) Unit :=
  (Blind D).query (.inl (.inr (.inr t)))

def labelTest {D : Type} (d : D) (x : Label) : Test D := .single d x

def guess {D : Type} (d : D) (value : Label) : OracleComp (Blind D) Unit :=
  probe (labelTest d value)

theorem labelTest_hit {D : Type} (d : D) (x : Label) (st : Record D) (g : Table D) :
    (labelTest d x).Hit st g ↔ (st d).isNone = true ∧ x.Matches (g d) := by
  cases hs : st d <;> simp [labelTest, Test.Hit, hs]

def test {D : Type} (q : Query) (target : Target D) : OracleComp (Blind D) (Sample) :=
  (Blind D).query (.inr (q, target))


#print axioms from_empty
end ShrincsGolfCandidate.Caps2833.Security.Blind
