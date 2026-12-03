import ShrincsGolf

namespace ShrincsGolfCandidate.V1.BlindCore

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option linter.style.haveILetI false

/-- Split an answer without hiding the unused high bits from an adversary. -/
def splitAnswer : BitVec 256 ≃ BitVec 128 × BitVec 128 where
  toFun value := (value.extractLsb' 0 128, value.extractLsb' 128 128)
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
      rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
      exact BitVec.extractLsb'_eq_self
    · dsimp only
      rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
      exact BitVec.extractLsb'_eq_self

theorem uniform_low_answer (target : BitVec 128) :
    Pr[fun value : BitVec 256 => value.extractLsb' 0 128 = target |
      ($ᵗ BitVec 256)] = ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  have hsplit := evalSPMF_map_bijective_uniform_cross (BitVec 256)
    splitAnswer splitAnswer.bijective
  have hlow := congrArg (fun distribution => Prod.fst <$> distribution) hsplit
  have heval :
      𝒮[(fun value : BitVec 256 => value.extractLsb' 0 128) <$> ($ᵗ BitVec 256)] =
        𝒮[$ᵗ BitVec 128] := by
    calc
      _ = 𝒮[Prod.fst <$> (splitAnswer <$> ($ᵗ BitVec 256))] := by
        simp only [Functor.map_map, splitAnswer, Equiv.coe_fn_mk]
      _ = 𝒮[Prod.fst <$> ($ᵗ (BitVec 128 × BitVec 128))] := by
        simpa only [evalSPMF_map] using hlow
      _ = _ := evalSPMF_map_fst_uniformSample_prod
  rw [← probOutput_map]
  rw [probOutput_def, heval]
  change Pr[= target | ($ᵗ BitVec 128)] = _
  norm_num [probOutput_uniformSample]

noncomputable abbrev risk : ENNReal := ((2 : ENNReal)^128)⁻¹

theorem uniform_high_answer (target : BitVec 128) :
    Pr[fun value : BitVec 256 => value.extractLsb' 128 128 = target |
      ($ᵗ BitVec 256)] = risk := by
  let splitHigh := splitAnswer.trans (Equiv.prodComm _ _)
  have he := evalSPMF_map_bijective_uniform_cross (BitVec 256) splitHigh splitHigh.bijective
  have he' := congrArg (fun distribution => Prod.fst <$> distribution) he
  have hmap :
      𝒮[(fun value : BitVec 256 => value.extractLsb' 128 128) <$> ($ᵗ BitVec 256)] =
        𝒮[$ᵗ BitVec 128] := by
    calc
      _ = 𝒮[Prod.fst <$> (splitHigh <$> ($ᵗ BitVec 256))] := by
        simp only [Functor.map_map, splitHigh, splitAnswer, Equiv.trans_apply,
          Equiv.prodComm_apply, Prod.swap, Equiv.coe_fn_mk]
      _ = 𝒮[Prod.fst <$> ($ᵗ (BitVec 128 × BitVec 128))] := by
        simpa only [evalSPMF_map] using he'
      _ = _ := evalSPMF_map_fst_uniformSample_prod
  rw [← probOutput_map, probOutput_def, hmap]
  change Pr[= target | ($ᵗ BitVec 128)] = risk
  norm_num [probOutput_uniformSample, risk]

variable (D : Type)
abbrev Interaction := World + ((D →ₒ BitVec 128) + ((D × BitVec 128) →ₒ Unit))
abbrev Table := D → BitVec 128
abbrev Record := D → Option (BitVec 128)
variable {D} [Fintype D] [DecidableEq D] [SampleableType (Table D)]

def cost : (Interaction D).Domain → Nat
  | .inl q => hashCost q
  | .inr (.inl _) => 0
  | .inr (.inr _) => 1

def observe : (q : World.Domain) → ProbComp (World.Range q)
  | .inl n => query (spec := unifSpec) n
  | .inr _ => ($ᵗ BitVec 256)

def records (table : Table D) : QueryImpl (Interaction D) (StateT (Record D × Bool) ProbComp)
  | .inl q => fun (st,bad) => (fun y => (y,st,bad)) <$> observe q
  | .inr (.inl d) => fun (st,bad) => pure (table d,Function.update st d (some (table d)),bad)
  | .inr (.inr (d,x)) => fun (st,bad) =>
      pure ((),st,bad || ((st d).isNone && decide (table d = x)))

/-- In a speculative table, the seen entries are fixed; still-hidden
coordinates are atomically resampled without informing the program. -/
def table (seen : D → Option (BitVec 128)) (raw : Table D) : Table D := fun d => (seen d).getD (raw d)

theorem resample {α : Type} (d : D) (k : Table D → ProbComp α) :
    𝒮[do let v ← $ᵗ BitVec 128; let g ← $ᵗ Table D; k (Function.update g d v)] =
      𝒮[($ᵗ Table D) >>= k] := by
  have h := evalSPMF_uniformSample_bind_update (R := BitVec 128) d
  have he := congrArg (fun m => m >>= fun t => 𝒮[k t]) h
  simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he

omit [Fintype D] [SampleableType (Table D)] in
theorem seen_update (seen : D → Option (BitVec 128)) (g : Table D) (d : D) (v : BitVec 128)
    (fresh : seen d = none) : table seen (Function.update g d v) = table (Function.update seen d (some v)) g := by
  funext e
  by_cases h : e = d
  · subst e; simp [table,fresh]
  · simp [table, Function.update_of_ne h]

theorem coordinate (d : D) (x : BitVec 128) :
    Pr[fun g : Table D => g d = x | ($ᵗ Table D)] = ((2 : ENNReal)^128)⁻¹ := by
  have he := resample d (fun g : Table D => pure (g d))
  simp only [Function.update_self] at he
  have h := congrArg (fun dist => dist x) he
  simp only [← probOutput_def] at h
  rw [← probOutput_map]
  change Pr[= x | (fun g : Table D => g d) <$> ($ᵗ Table D)] = _
  rw [map_eq_bind_pure_comp]
  change Pr[= x | ($ᵗ Table D) >>= fun g => pure (g d)] = _
  rw [←h,probOutput_bind_bind_swap]
  simp only [bind_pure,probOutput_bind_const,probFailure_eq_zero,tsub_zero,one_mul,probOutput_uniformSample]
  norm_num

/-- A target can be an undisclosed label or a fixed value, such as a
    canonical grind digest whose distribution need not be uniform. -/
abbrev Target (D : Type) := D ⊕ BitVec 128

abbrev Blind (D : Type) := Interaction D + ((Query × Target D) →ₒ BitVec 256)

/-- At a fresh residual public query, test the random answer against the site's
planted low half. The observer receives all answer bits, and the flag is silent. -/
def monitor (g : Table D) : QueryImpl (Blind D) (StateT (Record D × Bool) ProbComp)
  | .inl q => records g q
  | .inr (_,d) => fun (st,bad) => (fun y : BitVec 256 => (y,st,bad || decide (y.extractLsb' 0 128 = d.elim g id))) <$> ($ᵗ BitVec 256)

/-- Count the silent guess probes on exactly the execution used for the returned value. -/
def billed {α : Type} (g : Table D) (p : OracleComp (Blind D) α) : ProbComp (α × Nat) :=
  OracleComp.construct (fun a => pure (a,0)) (fun q _ tail =>
    match q with
    | .inl (.inl q) => observe q >>= tail
    | .inl (.inr (.inl d)) => tail (g d)
    | .inl (.inr (.inr _)) => (fun z => (z.1,z.2+1)) <$> tail ()
    | .inr _ => do
        let y ← $ᵗ BitVec 256
        (fun z => (z.1,z.2+1)) <$> tail y) p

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
    rcases q with ((w | (d | p)) | test)
    · change Prod.fst <$> (observe w >>= fun u => billed g (k u)) = _
      simp only [answer, map_bind, ih]
      rfl
    · change Prod.fst <$> billed g (k (g d)) = _
      simpa only [answer, pure_bind] using ih (g d)
    · change Prod.fst <$> ((fun z : α × Nat => (z.1, z.2 + 1)) <$> billed g (k ())) = _
      simp only [answer, pure_bind, Functor.map_map]
      exact ih ()
    · change Prod.fst <$> (($ᵗ BitVec 256) >>= fun u =>
        (fun z : α × Nat => (z.1, z.2 + 1)) <$> billed g (k u)) = _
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
        | .inl (.inr (.inr _)), f' => (fun z => (z.1, z.2 + 1)) <$> billed g (f' ())
        | .inr _, f' => ($ᵗ BitVec 256) >>= fun u => (fun z => (z.1, z.2 + 1)) <$> billed g (f' u) := by
    rcases q' with ((w | (d | p)) | test) <;> rfl
  induction p using OracleComp.inductionOn with
  | pure x =>
    simp only [pure_bind]
    change billed g (k x) = (pure (x, 0) : ProbComp _) >>= _
    simp only [pure_bind, Nat.add_zero]
    exact (id_map _).symm
  | query_bind q f ih =>
    rw [bind_assoc]
    rw [next, next]
    rcases q with ((w | (d | p)) | test)
    · simp only [bind_assoc, ih]
    · exact ih (g d)
    · simp only [ih, map_bind, bind_map_left, Functor.map_map, Nat.add_assoc]
    · simp only [ih, bind_assoc, map_bind, bind_map_left, Functor.map_map, Nat.add_assoc]

noncomputable def invoice {α : Type} (out : α × Nat) : ENNReal := (out.2 : ENNReal) * risk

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

private theorem fresh_step {α : Type} (target : BitVec 128) (k : BitVec 256 → Bool → ProbComp α) (ev : α → Prop) :
    Pr[ev | (($ᵗ BitVec 256) >>= fun y => k y (decide (y.extractLsb' 0 128 = target)))] ≤
      risk + Pr[ev | (($ᵗ BitVec 256) >>= fun y => k y false)] := by
  classical
  rw [risk, ← uniform_low_answer target, probEvent_bind_eq_tsum,probEvent_bind_eq_tsum,
    probEvent_eq_tsum_ite,←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro y
  by_cases hit : y.extractLsb' 0 128 = target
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
        | inr guess =>
          obtain ⟨d,x⟩ := guess
          let miss (g : Table D) := (simulateQ (monitor (table st g)) (k ())).run (st,false)
          change Pr[(fun z : α × Record D × Bool => z.2.2 = true) | (($ᵗ Table D) >>= fun g =>
            pure ((),st,false || ((st d).isNone && decide (table st g d = x))) >>=
              fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
            expectedValue (($ᵗ Table D) >>= fun g => (fun z : α × Nat => (z.1,z.2+1)) <$> billed (table st g) (k ())) invoice
          simp only [pure_bind,Bool.false_or]
          rw [← map_bind,expectedValue_map]
          have hplus (z : α × Nat) : invoice (z.1,z.2+1) = risk + invoice z := by simp [invoice,add_mul,add_comm]
          simp only [hplus,expectedValue_add,expectedValue_const]
          cases hd : st d with
          | some v =>
            simp only [Option.isNone_some,Bool.false_and]
            exact (ih () st).trans le_add_self
          | none =>
            simp only [Option.isNone_none,Bool.true_and,table,hd,Option.getD_none]
            calc
              _ ≤ Pr[fun g : Table D => g d = x | ($ᵗ Table D)] +
                  Pr[(fun z => z.2.2 = true) | (($ᵗ Table D) >>= miss)] := by
                rw [probEvent_bind_eq_tsum,probEvent_bind_eq_tsum,probEvent_eq_tsum_ite,←ENNReal.tsum_add]
                apply ENNReal.tsum_le_tsum
                intro g
                by_cases hit : g d = x
                · simp only [hit,if_true,decide_true]
                  exact (mul_le_of_le_one_right zero_le probEvent_le_one).trans le_self_add
                · simp only [hit,if_false,decide_false,zero_add,miss]
                  exact le_rfl
              _ ≤ _ := add_le_add (coordinate d x).le (ih () st)
    | inr test =>
      obtain ⟨request,d⟩ := test
      let rest (g : Table D) (y : BitVec 256) (b : Bool) := (simulateQ (monitor (table st g)) (k y)).run (st,b)
      let ev := fun z : α × Record D × Bool => z.2.2 = true
      change Pr[ev | (($ᵗ Table D) >>= fun g =>
        ((fun y : BitVec 256 => (y,st,false || decide (y.extractLsb' 0 128 = d.elim (table st g) id))) <$> ($ᵗ BitVec 256)) >>=
          fun s => (simulateQ (monitor (table st g)) (k s.1)).run s.2)] ≤
        expectedValue (($ᵗ Table D) >>= fun g => ($ᵗ BitVec 256) >>= fun y =>
          (fun z : α × Nat => (z.1,z.2+1)) <$> billed (table st g) (k y)) invoice
      simp only [bind_map_left,Bool.false_or]
      rw [probEvent_bind_eq_expectedValue, same_mean (evalSPMF_bind_bind_swap _ _ _) invoice,expectedValue_bind]
      calc
        _ ≤ expectedValue ($ᵗ Table D) (fun g => risk + Pr[ev | (($ᵗ BitVec 256) >>= fun y => rest g y false)]) := by
          apply expectedValue_mono
          intro g
          exact fresh_step (d.elim (table st g) id) (rest g) ev
        _ = risk + expectedValue ($ᵗ BitVec 256) (fun y => Pr[ev | (($ᵗ Table D) >>= fun g => rest g y false)]) := by
          rw [expectedValue_add,expectedValue_const,←probEvent_bind_eq_expectedValue,
            probEvent_bind_bind_swap,probEvent_bind_eq_expectedValue]
        _ ≤ risk + expectedValue ($ᵗ BitVec 256) (fun y => expectedValue (($ᵗ Table D) >>= fun g => billed (table st g) (k y)) invoice) :=
          add_le_add le_rfl (expectedValue_mono _ (fun y => ih y st))
        _ = _ := by
          have hplus (z : α × Nat) : invoice (z.1,z.2+1) = risk + invoice z := by simp [invoice,add_mul,add_comm]
          conv_rhs => arg 2; ext y; rw [←map_bind,expectedValue_map]; simp only [hplus,expectedValue_add,expectedValue_const]
          rw [expectedValue_add,expectedValue_const]

theorem from_empty {α : Type} (p : OracleComp (Blind D) α) :
    Pr[fun z => z.2.2 = true | (($ᵗ Table D) >>= fun g => (simulateQ (monitor g) p).run (fun _ => none,false))] ≤
      expectedValue (($ᵗ Table D) >>= fun g => billed g p) invoice := charged p (fun _ => none)

/-- The first-success prefix of the pre-sampled grind answers at one position.
    When grinding fails, `last` is the final counter and the target is unused
    by extraction. -/
structure GrindPrefix where
  answer : BitVec 16 → BitVec 256
  last : BitVec 16
  target : BitVec 128

def guess {D : Type} (d : D) (value : BitVec 128) : OracleComp (Blind D) Unit :=
  (Blind D).query (.inl (.inr (.inr (d, value))))

def test {D : Type} (q : Query) (target : Target D) : OracleComp (Blind D) (BitVec 256) :=
  (Blind D).query (.inr (q, target))

/-- A cached residual query reuses its full answer. On a fresh query the
    canonical prefix can only be used when the child root is already visible.
    A possible match to a hidden root is recorded by a silent guess. -/
def grindQuery {D : Type} (seen : Record D) (honest : GrindPrefix) (child : D)
    (q : Query) (node : BitVec 128) (ctr : BitVec 16) (cached : Option (BitVec 256)) :
    OracleComp (Blind D) (BitVec 256) :=
  match cached with
  | some answer => pure answer
  | none =>
    match seen child with
    | none => guess child node >>= fun _ => test q (.inr honest.target)
    | some known =>
      if node = known ∧ ctr.toNat ≤ honest.last.toNat then pure (honest.answer ctr)
      else test q (.inr honest.target)

private theorem billed_test {D : Type} (g : Table D) (q : Query) (target : Target D) :
    billed g (test q target) = (fun y => (y, 1)) <$> ($ᵗ BitVec 256) := by
  nth_rewrite 1 [← bind_pure (test q target)]
  simp only [test, billed, construct_query_bind, construct_pure, map_eq_pure_bind,
    pure_bind, Nat.zero_add]

private theorem billed_guess_bind {D α : Type} (g : Table D) (d : D) (value : BitVec 128)
    (k : Unit → OracleComp (Blind D) α) :
    billed g (guess d value >>= k) = (fun z => (z.1, z.2 + 1)) <$> billed g (k ()) := rfl

theorem grindQuery_fee {D : Type} (g : Table D) (seen : Record D) (honest : GrindPrefix)
    (child : D) (q : Query) (node : BitVec 128) (ctr : BitVec 16) (cached : Option (BitVec 256)) :
    expectedValue (billed g (grindQuery seen honest child q node ctr cached)) invoice ≤
      2 * risk := by
  cases cached with
  | some answer =>
    simp [grindQuery, billed, invoice, expectedValue_pure]
  | none =>
    cases hseen : seen child with
    | none =>
      simp only [grindQuery, hseen, billed_guess_bind, billed_test, expectedValue_map]
      change expectedValue ($ᵗ BitVec 256) (fun _ => (2 : ENNReal) * risk) ≤ _
      rw [expectedValue_const]
    | some known =>
      by_cases good : node = known ∧ ctr.toNat ≤ honest.last.toNat
      · simp [grindQuery, hseen, good, billed, invoice, expectedValue_pure]
      · simp only [grindQuery, hseen, if_neg good, billed_test, expectedValue_map, invoice,
          Nat.cast_one, one_mul, expectedValue_const, two_mul]
        exact le_self_add

/-- Use a fixed residual hash for reasoning about agreement before a flag is set. -/
def fixedMonitor {D : Type} [DecidableEq D] (g : Table D) (residual : Hash) :
    QueryImpl (Blind D) (StateT (Record D × Bool) ProbComp)
  | .inl (.inl (.inr q)) => fun st => pure (residual q, st)
  | .inl q => records g q
  | .inr (q, target) => fun (st, bad) =>
    let y := residual q
    pure (y, st, bad || decide (y.extractLsb' 0 128 = target.elim g id))

def referenceGrind {D : Type} (g : Table D) (residual : Hash) (honest : GrindPrefix)
    (child : D) (q : Query) (node : BitVec 128) (ctr : BitVec 16) (cached : Option (BitVec 256)) :
    BitVec 256 :=
  cached.getD (if node = g child ∧ ctr.toNat ≤ honest.last.toNat then honest.answer ctr else residual q)

/-- A miss on the silent guess gives the same answer as the reference grind
    lookup. For a residual test, the untouched high bits are also returned. -/
theorem grindQuery_agrees {D : Type} [DecidableEq D] (g : Table D) (residual : Hash)
    (seen : Record D) (honest : GrindPrefix) (child : D) (q : Query) (node : BitVec 128)
    (ctr : BitVec 16) (cached : Option (BitVec 256))
    (seen_correct : ∀ x, seen child = some x → x = g child)
    (result : BitVec 256 × Record D × Bool)
    (run : result ∈ support ((simulateQ (fixedMonitor g residual)
      (grindQuery seen honest child q node ctr cached)).run (seen, false)))
    (clear : result.2.2 = false) :
    result.1 = referenceGrind g residual honest child q node ctr cached := by
  cases cached with
  | some answer =>
    simp only [grindQuery, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at run
    subst result
    rfl
  | none =>
    rcases hc : seen child with _ | known
    · simp only [grindQuery, hc, guess, test, simulateQ_bind, simulateQ_spec_query,
        StateT.run_bind, fixedMonitor, records] at run
      subst result
      have hne : node ≠ g child := by
        intro he
        simp [he, hc] at clear
      simp only [referenceGrind, Option.getD_none, hne, false_and, if_false]
    · have he := seen_correct known hc
      subst known
      by_cases good : node = g child ∧ ctr.toNat ≤ honest.last.toNat
      · simp only [grindQuery, hc, good] at run
        subst result
        simp only [referenceGrind, Option.getD_none, if_pos good]
      · simp only [grindQuery, hc, if_neg good, test, simulateQ_spec_query, fixedMonitor] at run
        subst result
        simp only [referenceGrind, Option.getD_none, if_neg good]

/-- On a clear path, the canonical grind target can only come from a
    planted counter whose child label was already visible. -/
theorem grindQuery_clear_target {D : Type} [DecidableEq D] (g : Table D) (residual : Hash)
    (seen : Record D) (honest : GrindPrefix) (child : D) (q : Query) (node : BitVec 128)
    (ctr : BitVec 16) (cached : Option (BitVec 256)) (bad : Bool)
    (cacheClear : ∀ y, cached = some y → y.extractLsb' 0 128 ≠ honest.target)
    (result : BitVec 256 × Record D × Bool)
    (run : result ∈ support ((simulateQ (fixedMonitor g residual)
      (grindQuery seen honest child q node ctr cached)).run (seen, bad)))
    (clear : result.2.2 = false) (hit : result.1.extractLsb' 0 128 = honest.target) :
    seen child = some node ∧ ctr.toNat ≤ honest.last.toNat ∧ result.1 = honest.answer ctr := by
  cases cached with
  | some value =>
    simp only [grindQuery, simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at run
    subst result
    exact (cacheClear value rfl hit).elim
  | none =>
    cases visible : seen child with
    | none =>
      simp only [grindQuery, visible, guess, test, simulateQ_bind, simulateQ_spec_query,
        fixedMonitor, records, StateT.run] at run
      subst result
      have clean := (Bool.or_eq_false_iff.mp clear).2
      exact (of_decide_eq_false clean hit).elim
    | some value =>
      by_cases good : node = value ∧ ctr.toNat ≤ honest.last.toNat
      · simp only [grindQuery, visible, good] at run
        subst result
        exact ⟨congrArg some good.1.symm, good.2, rfl⟩
      · simp only [grindQuery, visible, good, if_false, test, simulateQ_spec_query, fixedMonitor,
          StateT.run, mem_support_pure_iff] at run
        subst result
        have clean := (Bool.or_eq_false_iff.mp clear).2
        exact (of_decide_eq_false clean hit).elim

end ShrincsGolfCandidate.V1.BlindCore
