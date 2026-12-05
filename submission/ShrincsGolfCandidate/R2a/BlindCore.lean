import ShrincsGolf
import ShrincsGolfCandidate.R2a.R2aRates

namespace ShrincsGolfCandidate.R2a.BlindCore

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist Requests
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option linter.style.haveILetI false

def splitWord (low high : Nat) : BitVec (high + low) ≃ BitVec low × BitVec high where
  toFun value := (value.extractLsb' 0 low, value.extractLsb' low high)
  invFun pair := pair.2 ++ pair.1
  left_inv value := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    split <;> simp_all
    omega
  right_inv pair := by
    dsimp
    apply Prod.ext
    · dsimp only
      rw [BitVec.extractLsb'_append_eq_of_add_le (by omega)]
      exact BitVec.extractLsb'_eq_self
    · dsimp only
      rw [BitVec.extractLsb'_append_eq_of_le (by omega), Nat.sub_self]
      exact BitVec.extractLsb'_eq_self

/-- Preserve both the circuit label and the remaining answer bits. -/
def splitAnswer : BitVec 256 ≃ BitVec 129 × BitVec 127 := splitWord 129 127

theorem uniform_split_low (low high : Nat) :
    𝒮[(fun value : BitVec (high + low) => value.extractLsb' 0 low) <$>
        ($ᵗ BitVec (high + low))] = 𝒮[$ᵗ BitVec low] := by
  let split := splitWord low high
  have equidistributed := evalSPMF_map_bijective_uniform_cross _ split split.bijective
  have projected := congrArg (fun distribution => Prod.fst <$> distribution) equidistributed
  calc
    _ = 𝒮[Prod.fst <$> (split <$> ($ᵗ BitVec (high + low)))] := by
      simp only [Functor.map_map, split, splitWord, Equiv.coe_fn_mk]
    _ = 𝒮[Prod.fst <$> ($ᵗ (BitVec low × BitVec high))] := by
      simpa only [evalSPMF_map] using projected
    _ = _ := evalSPMF_map_fst_uniformSample_prod

noncomputable abbrev risk : ENNReal := R2aRates.risk
noncomputable abbrev risk129 : ENNReal := ((2 : ENNReal)^129)⁻¹
noncomputable abbrev unitRisk : ENNReal := R2aRates.unitRisk

theorem risk_mul_risk : risk * risk = unitRisk := by
  have hn : (2 : ENNReal)^128 ≠ 0 := pow_ne_zero _ (by norm_num)
  change _ = ((2 : ENNReal)^(128 + 128 : Nat))⁻¹
  rw [pow_add, ENNReal.mul_inv (Or.inl hn) (Or.inr hn)]

theorem risk129_add_risk129 : risk129 + risk129 = risk := by
  have hn : (2 : ENNReal) ≠ 0 := by norm_num
  have ht : (2 : ENNReal) ≠ ⊤ := by norm_num
  have hp : (2 : ENNReal)^128 ≠ 0 := pow_ne_zero _ hn
  change ((2 : ENNReal)^(128 + 1 : Nat))⁻¹ + ((2 : ENNReal)^129)⁻¹ = _
  rw [← two_mul, pow_succ, ENNReal.mul_inv (Or.inl hp) (Or.inr hn)]
  rw [mul_left_comm, ENNReal.mul_inv_cancel hn ht, mul_one]

theorem uniform_low_answer (target : BitVec 128) :
    Pr[fun value : BitVec 256 => value.extractLsb' 0 128 = target |
      ($ᵗ BitVec 256)] = risk := by
  rw [← probOutput_map, probOutput_def, uniform_split_low 128 128]
  change Pr[= target | ($ᵗ BitVec 128)] = risk
  norm_num [probOutput_uniformSample, risk]

theorem uniform_low129_answer (target : BitVec 129) :
    Pr[fun value : BitVec 256 => value.extractLsb' 0 129 = target |
      ($ᵗ BitVec 256)] = ((2 : ENNReal)^129)⁻¹ := by
  rw [← probOutput_map, probOutput_def, uniform_split_low 129 127]
  change Pr[= target | ($ᵗ BitVec 129)] = _
  norm_num [probOutput_uniformSample]

theorem uniform_high_answer (target : BitVec 128) :
    Pr[fun value : BitVec 256 => value.extractLsb' 128 128 = target |
      ($ᵗ BitVec 256)] = risk := by
  let splitHigh := (splitWord 128 128).trans (Equiv.prodComm _ _)
  have he := evalSPMF_map_bijective_uniform_cross (BitVec 256) splitHigh splitHigh.bijective
  have he' := congrArg (fun distribution => Prod.fst <$> distribution) he
  have hmap :
      𝒮[(fun value : BitVec 256 => value.extractLsb' 128 128) <$> ($ᵗ BitVec 256)] =
        𝒮[$ᵗ BitVec 128] := by
    calc
      _ = 𝒮[Prod.fst <$> (splitHigh <$> ($ᵗ BitVec 256))] := by
        simp only [Functor.map_map, splitHigh, splitWord, Equiv.trans_apply,
          Equiv.prodComm_apply, Prod.swap, Equiv.coe_fn_mk]
      _ = 𝒮[Prod.fst <$> ($ᵗ (BitVec 128 × BitVec 128))] := by
        simpa only [evalSPMF_map] using he'
      _ = _ := evalSPMF_map_fst_uniformSample_prod
  rw [← probOutput_map, probOutput_def, hmap]
  change Pr[= target | ($ᵗ BitVec 128)] = risk
  norm_num [probOutput_uniformSample, risk]

/-- R2a labels: the five forms in which an honest answer is consumed. -/
inductive Label where
  /-- Radix-5 Merkle node `loNode` (auth, uPath, XMSS nodes, leaf roots, WOTS digest). -/
  | merkle (x : Node)
  /-- Radix-5 chain node `loNode129` (WOTS and BGS chains, BGS owner nodes). -/
  | chain (x : Node129)
  /-- Projected chain node `node129To128 ∘ loNode129` (the BGS u-tree leaf). -/
  | proj (x : Node)
  /-- A full 256-bit internal root (`rBgs`, `r0..r2`). -/
  | raw (x : BitVec 256)
  /-- Raw low 128 bits (the public key). -/
  | low (x : Node)
  deriving DecidableEq

def Label.Matches : Label → BitVec 256 → Prop
  | .merkle x, v => loNode v = x
  | .chain x, v => loNode129 v = x
  | .proj x, v => node129To128 (loNode129 v) = x
  | .raw x, v => v = x
  | .low x, v => rawNode v = x

instance (x : Label) (v : BitVec 256) : Decidable (x.Matches v) := by
  cases x <;> unfold Label.Matches <;> infer_instance

/-- On full answers a hit is a match. -/
def Label.Hit (x : Label) (value : BitVec 256) : Prop := x.Matches value

instance (x : Label) (v : BitVec 256) : Decidable (x.Hit v) := by
  unfold Label.Hit; infer_instance

/-- Each form's point mass in units of `unitRisk = 2^-256`. -/
def Label.weight : Label → Nat
  | .merkle _ => (R2aRates.q5 + 1) * 2 ^ 67
  | .chain _ => (R2aRates.q5 + 1) * 2 ^ 66
  | .proj _ => (R2aRates.q5 + 1) * 2 ^ 67
  | .raw _ => 1
  | .low _ => 2 ^ 128

noncomputable def Label.hitRisk (x : Label) : ENNReal := (x.weight : ENNReal) * unitRisk

theorem Label.hitRisk_le_rHi (x : Label) : x.hitRisk ≤ R2aRates.rHi := by
  cases x <;>
    exact R2aRates.nat_mul_unit_le (by simp only [Label.weight]; unfold R2aRates.q5; decide)

theorem uniform_hit (x : Label) :
    Pr[x.Hit | ($ᵗ BitVec 256)] ≤ x.hitRisk := by
  cases x with
  | merkle v => exact R2aRates.uniform_loNode v
  | chain v => exact R2aRates.uniform_loNode129 v
  | proj v => exact R2aRates.uniform_proj129 v
  | raw v =>
    refine (R2aRates.root_guess v).trans (le_of_eq ?_)
    simp only [Label.hitRisk, Label.weight, Nat.cast_one, one_mul]
  | low v => exact R2aRates.uniform_rawNode v

/-- The form in which a site's planted answer is consumed. -/
inductive Form where
  | merkle | chain | proj | raw | low
  deriving DecidableEq

def Form.label : Form → BitVec 256 → Label
  | .merkle, v => .merkle (loNode v)
  | .chain, v => .chain (loNode129 v)
  | .proj, v => .proj (node129To128 (loNode129 v))
  | .raw, v => .raw v
  | .low, v => .low (rawNode v)

def Form.weight : Form → Nat
  | .merkle => (R2aRates.q5 + 1) * 2 ^ 67
  | .chain => (R2aRates.q5 + 1) * 2 ^ 66
  | .proj => (R2aRates.q5 + 1) * 2 ^ 67
  | .raw => 1
  | .low => 2 ^ 128

theorem Form.label_weight (f : Form) (v : BitVec 256) : (f.label v).weight = f.weight := by
  cases f <;> rfl

variable (D : Type)
abbrev Table := D → BitVec 256
abbrev Record := D → Option (BitVec 256)
variable {D}

/-- Silent probes: one hidden label, or two distinct hidden labels at once. -/
inductive Test (D : Type) where
  | single (d : D) (x : Label)
  | pair (d₁ d₂ : D) (distinct : d₁ ≠ d₂) (x₁ x₂ : Label)

def Test.Hit (t : Test D) (st : Record D) (g : Table D) : Prop :=
  match t with
  | .single d x => st d = none ∧ x.Matches (g d)
  | .pair d₁ d₂ _ x₁ x₂ => st d₁ = none ∧ st d₂ = none ∧ x₁.Matches (g d₁) ∧ x₂.Matches (g d₂)

noncomputable def Test.rate : Test D → ENNReal
  | .single _ x => x.hitRisk
  | .pair .. => R2aRates.pairRisk

def Test.weight : Test D → Nat
  | .single _ x => x.weight
  | .pair .. => 3

theorem Test.weight_rate (t : Test D) : (t.weight : ENNReal) * unitRisk = t.rate := by
  cases t <;> rfl

instance (t : Test D) (st : Record D) (g : Table D) : Decidable (t.Hit st g) := by
  cases t <;> unfold Test.Hit <;> infer_instance

abbrev Interaction (D : Type) := World + ((D →ₒ BitVec 256) + (Test D →ₒ Unit))
variable [Fintype D] [DecidableEq D] [SampleableType (Table D)]

def cost : (Interaction D).Domain → Nat
  | .inl q => hashCost q
  | .inr (.inl _) => 0
  | .inr (.inr t) => t.weight

def observe : (q : World.Domain) → ProbComp (World.Range q)
  | .inl n => query (spec := unifSpec) n
  | .inr _ => ($ᵗ BitVec 256)

def records (table : Table D) : QueryImpl (Interaction D) (StateT (Record D × Bool) ProbComp)
  | .inl q => fun (st,bad) => (fun y => (y,st,bad)) <$> observe q
  | .inr (.inl d) => fun (st,bad) => pure (table d,Function.update st d (some (table d)),bad)
  | .inr (.inr t) => fun (st,bad) => pure ((),st,bad || decide (t.Hit st table))

/-- In a speculative table, the seen entries are fixed; still-hidden
coordinates are atomically resampled without informing the program. -/
def table (seen : D → Option (BitVec 256)) (raw : Table D) : Table D := fun d => (seen d).getD (raw d)

theorem resample {α : Type} (d : D) (k : Table D → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 256; let g ← $ᵗ Table D; k (Function.update g d v)] =
      𝒮[($ᵗ Table D) >>= k] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) d
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

omit [Fintype D] [SampleableType (Table D)] in
theorem seen_update (seen : D → Option (BitVec 256)) (g : Table D) (d : D) (v : BitVec 256)
    (fresh : seen d = none) : table seen (Function.update g d v) = table (Function.update seen d (some v)) g := by
  funext e
  by_cases h : e = d
  · subst e; simp [table,fresh]
  · simp [table, Function.update_of_ne h]

omit [Fintype D] [DecidableEq D] in
private theorem discard_table {α : Type} (x : α) :
    𝒮[($ᵗ Table D) >>= fun _ => pure x] = 𝒮[(pure x : ProbComp α)] := by
  apply evalSPMF_ext
  intro y
  rw [probOutput_bind_const, probFailure_eq_zero, tsub_zero, one_mul]

private theorem coordinate_law (d : D) :
    𝒮[(fun g : Table D => g d) <$> ($ᵗ Table D)] = 𝒮[$ᵗ BitVec 256] := by
  rw [map_eq_bind_pure_comp, ← resample d]
  simp only [Function.comp_def, Function.update_self]
  exact (evalSPMF_bind_congr' _ discard_table).trans (by rw [bind_pure])

theorem coordinate (d : D) (x : Label) :
    Pr[fun g : Table D => x.Matches (g d) | ($ᵗ Table D)] ≤ x.hitRisk := by
  change Pr[x.Matches ∘ (fun g : Table D => g d) | ($ᵗ Table D)] ≤ _
  rw [← probEvent_map, probEvent_def, coordinate_law, ← probEvent_def]
  exact uniform_hit x

theorem coordinate_pair_law (d₁ d₂ : D) (hne : d₁ ≠ d₂) :
    𝒮[(fun g : Table D => (g d₁, g d₂)) <$> ($ᵗ Table D)] =
      𝒮[(do let v ← $ᵗ BitVec 256
            let w ← $ᵗ BitVec 256
            pure (v, w))] := by
  rw [map_eq_bind_pure_comp, ← resample d₁]
  simp only [Function.comp_def, Function.update_self, Function.update_of_ne hne.symm]
  apply evalSPMF_bind_congr' _
  intro v
  rw [← resample d₂]
  simp only [Function.update_self]
  exact evalSPMF_bind_congr' _ (fun w => discard_table (v, w))

/-- Two distinct hidden labels at once: at most `rHi^2 <= pairRisk`. -/
theorem coordinate_pair (d₁ d₂ : D) (hne : d₁ ≠ d₂) (x₁ x₂ : Label) :
    Pr[fun g : Table D => x₁.Matches (g d₁) ∧ x₂.Matches (g d₂) | ($ᵗ Table D)] ≤
      R2aRates.pairRisk := by
  classical
  let event := fun z : BitVec 256 × BitVec 256 => x₁.Matches z.1 ∧ x₂.Matches z.2
  change Pr[event ∘ (fun g : Table D => (g d₁, g d₂)) | ($ᵗ Table D)] ≤ _
  rw [← probEvent_map, probEvent_def, coordinate_pair_law d₁ d₂ hne, ← probEvent_def,
    probEvent_bind_eq_expectedValue]
  have step (v : BitVec 256) :
      Pr[event | (($ᵗ BitVec 256) >>= fun w => pure (v, w))] ≤
        if x₁.Matches v then R2aRates.rHi else 0 := by
    rw [← show (fun w : BitVec 256 => (v, w)) <$> ($ᵗ BitVec 256) =
        (($ᵗ BitVec 256) >>= fun w => pure (v, w)) by simp only [map_eq_bind_pure_comp, Function.comp_def],
      probEvent_map]
    by_cases h : x₁.Matches v
    · simp only [event, Function.comp_def, h, true_and, if_true]
      exact (uniform_hit x₂).trans x₂.hitRisk_le_rHi
    · simp [event, h, Function.comp_def]
  calc
    _ ≤ expectedValue ($ᵗ BitVec 256) (fun v => if x₁.Matches v then R2aRates.rHi else 0) :=
        expectedValue_mono _ step
    _ = Pr[fun v : BitVec 256 => x₁.Matches v | ($ᵗ BitVec 256)] * R2aRates.rHi := by
        simp only [expectedValue, probEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro v
        by_cases hv : x₁.Matches v <;> simp [hv]
    _ ≤ R2aRates.rHi * R2aRates.rHi :=
        mul_le_mul' ((uniform_hit x₁).trans x₁.hitRisk_le_rHi) le_rfl
    _ ≤ _ := R2aRates.rHi_mul_rHi

theorem Test.charge (t : Test D) (st : Record D) :
    Pr[fun g : Table D => t.Hit st (table st g) | ($ᵗ Table D)] ≤ t.rate := by
  cases t with
  | single d x =>
    cases hd : st d with
    | none =>
      simpa only [Test.Hit, Test.rate, hd, table, Option.getD_none, true_and] using coordinate d x
    | some v => simp [Test.Hit, hd]
  | pair d₁ d₂ hne x₁ x₂ =>
    cases h₁ : st d₁ with
    | some v => simp [Test.Hit, h₁]
    | none =>
      cases h₂ : st d₂ with
      | some v => simp [Test.Hit, h₁, h₂]
      | none =>
        simpa only [Test.Hit, Test.rate, h₁, h₂, table, Option.getD_none, true_and] using
          coordinate_pair d₁ d₂ hne x₁ x₂

/-- A target can be an undisclosed label or a fixed value, such as a
    canonical grind digest whose distribution need not be uniform. -/
abbrev Target (D : Type) := (D × Form) ⊕ Label

def resolveTarget {D : Type} (g : Table D) : Target D → Label
  | .inl (d, f) => f.label (g d)
  | .inr x => x

def Target.weight : Target D → Nat
  | .inl (_, f) => f.weight
  | .inr x => x.weight

omit [Fintype D] [DecidableEq D] [SampleableType (Table D)] in
theorem Target.weight_rate (g : Table D) (t : Target D) :
    (t.weight : ENNReal) * unitRisk = (resolveTarget g t).hitRisk := by
  rcases t with ⟨d, f⟩ | x
  · cases f <;> rfl
  · rfl

abbrev Blind (D : Type) := Interaction D + ((Query × Target D) →ₒ BitVec 256)

/-- At a fresh residual public query, test the random answer against the site's
planted label at the target width. The observer receives the full answer. -/
def monitor (g : Table D) : QueryImpl (Blind D) (StateT (Record D × Bool) ProbComp)
  | .inl q => records g q
  | .inr (_,d) => fun (st,bad) => (fun y : BitVec 256 => (y,st,bad || decide ((resolveTarget g d).Hit y))) <$> ($ᵗ BitVec 256)

/-- Sum the probe weights along the execution that produces the returned value. -/
def billed {α : Type} (g : Table D) (p : OracleComp (Blind D) α) : ProbComp (α × Nat) :=
  OracleComp.construct (fun a => pure (a,0)) (fun q _ tail =>
    match q with
    | .inl (.inl q) => observe q >>= tail
    | .inl (.inr (.inl d)) => tail (g d)
    | .inl (.inr (.inr t)) => (fun z => (z.1,z.2+t.weight)) <$> tail ()
    | .inr (_, t) => do
        let y ← $ᵗ BitVec 256
        (fun z => (z.1,z.2+t.weight)) <$> tail y) p

/-- The answers visible to the program when the binding observer is erased. -/
def answer (g : Table D) : QueryImpl (Blind D) ProbComp
  | .inl (.inl q) => observe q
  | .inl (.inr (.inl d)) => pure (g d)
  | .inl (.inr (.inr _)) => pure ()
  | .inr _ => $ᵗ BitVec 256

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
    · change Prod.fst <$> (($ᵗ BitVec 256) >>= fun u =>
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
        | .inr (_, t), f' => ($ᵗ BitVec 256) >>= fun u => (fun z => (z.1, z.2 + t.weight)) <$> billed g (f' u) := by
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

noncomputable def invoice {α : Type} (out : α × Nat) : ENNReal := (out.2 : ENNReal) * unitRisk

theorem invoice_add {α : Type} (out : α × Nat) (weight : Nat) :
    invoice (out.1, out.2 + weight) = (weight : ENNReal) * unitRisk + invoice out := by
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

private theorem fresh_step {α : Type} (target : Label) (k : BitVec 256 → Bool → ProbComp α) (ev : α → Prop) :
    Pr[ev | (($ᵗ BitVec 256) >>= fun y => k y (decide (target.Hit y)))] ≤
      target.hitRisk + Pr[ev | (($ᵗ BitVec 256) >>= fun y => k y false)] := by
  classical
  refine le_trans ?_ (add_le_add (uniform_hit target) le_rfl)
  rw [probEvent_bind_eq_tsum,probEvent_bind_eq_tsum, probEvent_eq_tsum_ite,←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro y
  by_cases hit : target.Hit y
  · simp only [hit,if_true,decide_true]
    exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_self_add
  · simp only [hit,if_false,decide_false,zero_add]; exact le_rfl

/-- Bound the probability of any successful hidden guess by the expected number
of hidden-input probes and fresh public output tests on this blind run. Reveals and repetitions may depend on previous answers. -/
theorem charged {α : Type} (p : OracleComp (Blind D) α) (st : Record D) :
    Pr[fun z => z.2.2 = true | (($ᵗ Table D) >>= fun g => (simulateQ (monitor (table st g)) p).run (st,false))] ≤
      expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) p) invoice := by
  classical
  induction p using OracleComp.inductionOn generalizing st with
  | pure a =>
    change _ ≤ expectedValue (($ᵗ Table D) >>= fun _ => pure (a,0)) invoice
    simp
  | query_bind q k ih =>
    simp only [simulateQ_query_bind, StateT.run_bind]
    cases q with
    | inl op =>
      cases op with
      | inl q =>
        change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
          ((fun y => (y,st,false)) <$> observe q) >>= fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
          expectedValue (($ᵗ Table D) >>= fun g => observe q >>= fun y => billed (table st g) (k y)) invoice
        simp only [bind_map_left]
        rw [probEvent_bind_bind_swap, probEvent_bind_eq_expectedValue,
          same_mean (evalSPMF_bind_bind_swap _ _ _) invoice, expectedValue_bind]
        exact expectedValue_mono _ fun y => ih y st
      | inr q =>
        cases q with
        | inl d =>
          change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
            pure (table st g d,Function.update st d (some (table st g d)),false) >>=
              fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
            expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) (k (table st g d))) invoice
          simp only [pure_bind]
          cases hd : st d with
          | some v =>
            have hv (g : Table D) : table st g d = v := by simp [table, hd]
            have hu : Function.update st d (some v) = st := by funext e; by_cases he : e=d <;> simp [he,hd,Function.update_of_ne]
            simp only [hv,hu]
            exact ih v st
          | none =>
            let K := fun g : Table D => (simulateQ (monitor (table st g)) (k (table st g d))).run
              (Function.update st d (some (table st g d)),false)
            let L := fun g : Table D => billed (table st g) (k (table st g d))
            change Pr[(fun z => z.2.2 = true) | (($ᵗ Table D) >>= K)] ≤ expectedValue (($ᵗ Table D) >>= L) invoice
            rw [probEvent_def, ← resample d K, ← probEvent_def, ← same_mean (resample d L) invoice,
              probEvent_bind_eq_expectedValue, expectedValue_bind]
            apply expectedValue_mono
            intro v
            have hv (g : Table D) : table st (Function.update g d v) d = v := by simp [table,hd]
            simp only [K,L,hv,seen_update _ _ _ _ hd]
            exact ih v (Function.update st d (some v))
        | inr probe =>
          let miss (g : Table D) := (simulateQ (monitor (table st g)) (k ())).run (st,false)
          change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
            pure ((),st,false || decide (probe.Hit st (table st g))) >>=
              fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
            expectedValue (($ᵗ Table D) >>= fun g => (fun z : α × Nat => (z.1,z.2+probe.weight)) <$> billed (table st g) (k ())) invoice
          simp only [pure_bind, Bool.false_or]
          rw [← map_bind,expectedValue_map]
          simp only [invoice_add, Test.weight_rate, expectedValue_add, expectedValue_const]
          calc
            _ ≤ Pr[fun g : Table D => probe.Hit st (table st g) | ($ᵗ Table D)] +
                Pr[(fun z => z.2.2 = true) | (($ᵗ Table D) >>= miss)] := by
              rw [probEvent_bind_eq_tsum,probEvent_bind_eq_tsum,probEvent_eq_tsum_ite,←ENNReal.tsum_add]
              apply ENNReal.tsum_le_tsum
              intro g
              by_cases hit : probe.Hit st (table st g)
              · simp only [hit,if_true,decide_true]
                exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_self_add
              · simp only [hit,if_false,decide_false,zero_add,miss]
                exact le_rfl
            _ ≤ _ := add_le_add (Test.charge probe st) (ih () st)
    | inr test =>
      obtain ⟨request,d⟩ := test
      let rest (g : Table D) (y : BitVec 256) (b : Bool) := (simulateQ (monitor (table st g)) (k y)).run (st,b)
      let rate := (d.weight : ENNReal) * unitRisk
      let ev := fun z : α × Record D × Bool => z.2.2 = true
      change Pr[ev | (($ᵗ Table D) >>= fun g =>
        ((fun y : BitVec 256 => (y,st,false || decide ((resolveTarget (table st g) d).Hit y))) <$> ($ᵗ BitVec 256)) >>=
          fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
        expectedValue (($ᵗ Table D) >>= fun g => ($ᵗ BitVec 256) >>= fun y =>
          (fun z : α × Nat => (z.1,z.2+d.weight)) <$> billed (table st g) (k y)) invoice
      simp only [bind_map_left,Bool.false_or]
      rw [probEvent_bind_eq_expectedValue, same_mean (evalSPMF_bind_bind_swap _ _ _) invoice,expectedValue_bind]
      calc
        _ ≤ expectedValue ($ᵗ Table D) (fun g => rate + Pr[ev | (($ᵗ BitVec 256) >>= fun y => rest g y false)]) := by
          apply expectedValue_mono
          intro g
          rw [show rate = (resolveTarget (table st g) d).hitRisk from d.weight_rate _]
          exact fresh_step (resolveTarget (table st g) d) (rest g) ev
        _ = rate + expectedValue ($ᵗ BitVec 256) (fun y => Pr[ev | (($ᵗ Table D) >>= fun g => rest g y false)]) := by
          rw [expectedValue_add,expectedValue_const,←probEvent_bind_eq_expectedValue,
            probEvent_bind_bind_swap,probEvent_bind_eq_expectedValue]
        _ ≤ rate + expectedValue ($ᵗ BitVec 256) (fun y => expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) (k y)) invoice) :=
          add_le_add le_rfl (expectedValue_mono _ (fun y => ih y st))
        _ = _ := by
          conv_rhs => arg 2; ext y; rw [←map_bind,expectedValue_map]; simp only [invoice_add,expectedValue_add,expectedValue_const]
          rw [expectedValue_add,expectedValue_const]

theorem from_empty {α : Type} (p : OracleComp (Blind D) α) :
    Pr[fun z => z.2.2 = true | (($ᵗ Table D) >>= fun g => (simulateQ (monitor g) p).run (fun _ => none,false))] ≤
      expectedValue (($ᵗ Table D) >>= fun g => billed g p) invoice := charged p (fun _ => none)

/-- The first-success prefix of the pre-sampled grind answers at one position.
    When grinding fails, `last` is the final counter and the target is unused
    by extraction. -/
structure GrindPrefix where
  answer : BitVec 24 → BitVec 256
  last : BitVec 24
  target : Node

def probe {D : Type} (t : Test D) : OracleComp (Blind D) Unit :=
  (Blind D).query (.inl (.inr (.inr t)))

def labelTest {D : Type} (d : D) (x : Label) : Test D := .single d x

def guess {D : Type} (d : D) (value : Label) : OracleComp (Blind D) Unit :=
  probe (labelTest d value)

theorem labelTest_hit {D : Type} (d : D) (x : Label) (st : Record D) (g : Table D) :
    (labelTest d x).Hit st g ↔ (st d).isNone = true ∧ x.Matches (g d) := by
  cases x <;> cases hs : st d <;> simp [labelTest, Test.Hit, Label.Matches, hs]

def test {D : Type} (q : Query) (target : Target D) : OracleComp (Blind D) (BitVec 256) :=
  (Blind D).query (.inr (q, target))

/-- A cached residual query reuses its full answer. On a fresh query the
    canonical prefix can only be used when the child root is already visible.
    A possible match to a hidden root is recorded by a silent guess. -/
def grindQuery {D : Type} (seen : Record D) (honest : GrindPrefix) (child : D)
    (q : Query) (root : BitVec 256) (ctr : BitVec 24) (cached : Option (BitVec 256)) :
    OracleComp (Blind D) (BitVec 256) :=
  match cached with
  | some answer => pure answer
  | none =>
    match seen child with
    | none => probe (.single child (.raw root)) >>= fun _ => test q (.inr (.merkle honest.target))
    | some known =>
      if known = root ∧ ctr.toNat ≤ honest.last.toNat then pure (honest.answer ctr)
      else test q (.inr (.merkle honest.target))

private theorem billed_test {D : Type} (g : Table D) (q : Query) (target : Target D) :
    billed g (test q target) = (fun y => (y, target.weight)) <$> ($ᵗ BitVec 256) := by
  nth_rewrite 1 [← bind_pure (test q target)]
  simp only [test, billed, construct_query_bind, construct_pure, map_eq_pure_bind,
    pure_bind, Nat.zero_add]

private theorem billed_guess_bind {D α : Type} (g : Table D) (d : D) (value : Label)
    (k : Unit → OracleComp (Blind D) α) :
    billed g (guess d value >>= k) = (fun z => (z.1, z.2 + (labelTest d value).weight)) <$> billed g (k ()) := rfl

private theorem billed_probe_bind {D α : Type} (g : Table D) (t : Test D)
    (k : Unit → OracleComp (Blind D) α) :
    billed g (probe t >>= k) = (fun z => (z.1, z.2 + t.weight)) <$> billed g (k ()) := rfl

theorem grindQuery_fee {D : Type} (g : Table D) (seen : Record D) (honest : GrindPrefix)
    (child : D) (q : Query) (root : BitVec 256) (ctr : BitVec 24) (cached : Option (BitVec 256)) :
    expectedValue (billed g (grindQuery seen honest child q root ctr cached)) invoice ≤
      unitRisk + R2aRates.rHi := by
  cases cached with
  | some answer =>
    simp [grindQuery, billed, invoice, expectedValue_pure]
  | none =>
    cases hseen : seen child with
    | none =>
      simp only [grindQuery, hseen, billed_probe_bind, billed_test, expectedValue_map]
      change expectedValue ($ᵗ BitVec 256) (fun _ =>
        ((((R2aRates.q5 + 1) * 2 ^ 67 + 1 : Nat) : ENNReal) * unitRisk)) ≤ _
      rw [expectedValue_const, Nat.cast_add, add_mul, Nat.cast_one, one_mul, add_comm]
      exact le_rfl
    | some known =>
      by_cases good : known = root ∧ ctr.toNat ≤ honest.last.toNat
      · simp [grindQuery, hseen, good, billed, invoice, expectedValue_pure]
      · simp only [grindQuery, hseen, if_neg good, billed_test, expectedValue_map, invoice,
          expectedValue_const]
        change ((((R2aRates.q5 + 1) * 2 ^ 67 : Nat) : ENNReal) * unitRisk) ≤ _
        exact le_add_self

/-- Use a fixed residual hash for reasoning about agreement before a flag is set. -/
def fixedMonitor {D : Type} [DecidableEq D] (g : Table D) (residual : Hash) :
    QueryImpl (Blind D) (StateT (Record D × Bool) ProbComp)
  | .inl (.inl (.inr q)) => fun st => pure (residual q, st)
  | .inl q => records g q
  | .inr (q, target) => fun (st, bad) =>
    let y := residual q
    pure (y, st, bad || decide ((resolveTarget g target).Hit y))

def referenceGrind {D : Type} (g : Table D) (residual : Hash) (honest : GrindPrefix)
    (child : D) (q : Query) (root : BitVec 256) (ctr : BitVec 24) (cached : Option (BitVec 256)) :
    BitVec 256 :=
  cached.getD (if g child = root ∧ ctr.toNat ≤ honest.last.toNat then honest.answer ctr else residual q)

/-- A miss on the silent guess gives the same answer as the reference grind
    lookup. For a residual test, the untouched high bits are also returned. -/
theorem grindQuery_agrees {D : Type} [DecidableEq D] (g : Table D) (residual : Hash)
    (seen : Record D) (honest : GrindPrefix) (child : D) (q : Query) (root : BitVec 256)
    (ctr : BitVec 24) (cached : Option (BitVec 256))
    (seen_correct : ∀ x, seen child = some x → x = g child)
    (result : BitVec 256 × Record D × Bool)
    (run : result ∈ support ((simulateQ (fixedMonitor g residual)
      (grindQuery seen honest child q root ctr cached)).run (seen, false)))
    (clear : result.2.2 = false) :
    result.1 = referenceGrind g residual honest child q root ctr cached := by
  cases cached with
  | some answer =>
    simp only [grindQuery, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at run
    subst result
    rfl
  | none =>
    rcases hc : seen child with _ | known
    · simp only [grindQuery, hc, probe, test, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, fixedMonitor, records] at run
      subst result
      have hne : g child ≠ root := by
        intro he
        simp [Test.Hit, Label.Matches, he, hc] at clear
      simp only [referenceGrind, Option.getD_none, hne, false_and, if_false]
    · have he := seen_correct known hc
      subst known
      by_cases good : g child = root ∧ ctr.toNat ≤ honest.last.toNat
      · simp only [grindQuery, hc, good] at run
        subst result
        simp only [referenceGrind, Option.getD_none, if_pos good]
      · simp only [grindQuery, hc, if_neg good, test, simulateQ_spec_query, fixedMonitor] at run
        subst result
        simp only [referenceGrind, Option.getD_none, if_neg good]

/-- On a clear path, the canonical grind target can only come from a
    planted counter whose child root was already visible. -/
theorem grindQuery_clear_target {D : Type} [DecidableEq D] (g : Table D) (residual : Hash)
    (seen : Record D) (honest : GrindPrefix) (child : D) (q : Query) (root : BitVec 256)
    (ctr : BitVec 24) (cached : Option (BitVec 256)) (bad : Bool)
    (cacheClear : ∀ y, cached = some y → loNode y ≠ honest.target)
    (result : BitVec 256 × Record D × Bool)
    (run : result ∈ support ((simulateQ (fixedMonitor g residual)
      (grindQuery seen honest child q root ctr cached)).run (seen, bad)))
    (clear : result.2.2 = false) (hit : loNode result.1 = honest.target) :
    seen child = some root ∧ ctr.toNat ≤ honest.last.toNat ∧ result.1 = honest.answer ctr := by
  cases cached with
  | some value =>
    simp only [grindQuery, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run
    subst result
    exact (cacheClear value rfl hit).elim
  | none =>
    cases visible : seen child with
    | none =>
      simp only [grindQuery, visible, probe, test, simulateQ_bind, simulateQ_spec_query,
        fixedMonitor, records, StateT.run] at run
      subst result
      have clean := (Bool.or_eq_false_iff.mp clear).2
      exact (of_decide_eq_false clean hit).elim
    | some value =>
      by_cases good : value = root ∧ ctr.toNat ≤ honest.last.toNat
      · simp only [grindQuery, visible, good] at run
        subst result
        exact ⟨congrArg some good.1, good.2, rfl⟩
      · simp only [grindQuery, visible, good, if_false, test, simulateQ_spec_query, fixedMonitor,
          StateT.run, mem_support_pure_iff] at run
        subst result
        have clean := (Bool.or_eq_false_iff.mp clear).2
        exact (of_decide_eq_false clean hit).elim

end ShrincsGolfCandidate.R2a.BlindCore
