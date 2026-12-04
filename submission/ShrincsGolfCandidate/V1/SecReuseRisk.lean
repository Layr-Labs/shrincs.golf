import ShrincsGolfCandidate.V1.SecCoverage

namespace ShrincsGolfCandidate.V1.SecReuseRisk

open ShrincsGolf OracleComp OracleComp.EvalDist Requests

set_option maxRecDepth 2048
set_option maxHeartbeats 300000

private theorem sum_rate_le (h : List SecCoverage.Fields) (qs : List Query) :
    (qs.map (SecCoverage.rate h)).sum ≤ (qs.length : ENNReal) * SecCoverage.density h := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    rw [add_comm ((qs.length : ENNReal) * SecCoverage.density h)]
    refine add_le_add ?_ ih
    by_cases hq : tagOf q = 3 <;> simp [SecCoverage.rate, hq]

/-- Average the conditional coverage charge over the tape, while retaining the
    tape-dependent distribution of the trace in the expectation. -/
theorem tape_charge {α : Type} (n : Nat) (run : List SecAdvance.Row → ProbComp α)
    (trace : α → List Query) (hit : α → Prop)
    (conditional : ∀ t, Pr[hit | run t] ≤
      expectedValue (run t) (fun z => ((trace z).map (SecCoverage.rate (SecCoverage.history t))).sum)) :
    Pr[fun z : List SecAdvance.Row × α => hit z.2 |
      (SecAdvance.sample n >>= fun t => (fun z => (t, z)) <$> run t)] ≤
    expectedValue (SecAdvance.sample n >>= fun t => (fun z => (t, z)) <$> run t)
      (fun z => ((trace z.2).map (SecCoverage.rate (SecCoverage.history z.1))).sum) := by
  rw [probEvent_bind_eq_expectedValue, SecCoverage.mean_bind]
  apply expectedValue_mono
  intro t
  rw [probEvent_map]
  simpa only [map_eq_pure_bind, SecCoverage.mean_bind, SecCoverage.mean_pure, Function.comp_def]
    using conditional t

/-- A deterministic bound on the number of calls allows the density to be
    averaged after bounding the conditional expectation for each tape. -/
theorem tape_budget {α : Type} (n : Nat) (hn : n ≤ LIFETIME)
    (run : List SecAdvance.Row → ProbComp α) (trace : α → List Query) (Q : Nat)
    (bounded : ∀ t ∈ support (SecAdvance.sample n), ∀ z ∈ support (run t), (trace z).length ≤ Q) :
    expectedValue (SecAdvance.sample n >>= fun t => (fun z => (t, z)) <$> run t)
      (fun z => ((trace z.2).map (SecCoverage.rate (SecCoverage.history z.1))).sum) ≤
      (Q : ENNReal) * ((2 : ENNReal) ^ (129 : Nat))⁻¹ := by
  rw [SecCoverage.mean_bind]
  simp only [map_eq_pure_bind, SecCoverage.mean_bind, SecCoverage.mean_pure]
  calc
    _ ≤ expectedValue (SecAdvance.sample n) (fun t => (Q : ENNReal) * SecCoverage.density (SecCoverage.history t)) := by
      apply expectedValue_mono_of_support
      intro t ht
      rw [← SecCoverage.mean_const (run t) ((Q : ENNReal) * SecCoverage.density (SecCoverage.history t))]
      apply expectedValue_mono_of_support
      intro z hz
      exact (sum_rate_le _ _).trans (mul_le_mul' (by exact_mod_cast bounded t ht z hz) le_rfl)
    _ = (Q : ENNReal) * expectedValue (SecAdvance.sample n) (SecCoverage.density ∘ SecCoverage.history) := by
      simp only [expectedValue, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro t
      simp only [Function.comp_apply, mul_left_comm]
    _ ≤ _ := mul_le_mul' le_rfl (SecCoverage.mean_density n hn)

/-- A coverage monitor on an adaptively selected program may use the whole
    signing tape, provided the same deterministic bound applies on each run. -/
theorem adaptive_coverage {α : Type} (n : Nat) (hn : n ≤ LIFETIME)
    (program : List SecAdvance.Row → OracleComp SecAdvance.TapeSpec α) (Q : Nat)
    (bounded : ∀ t ∈ support (SecAdvance.sample n),
      ∀ z ∈ support (SecCoverage.observe (SecCoverage.history t) (program t) (SecAdvance.initial, t)),
        z.calls.length ≤ Q) :
    Pr[fun z : List SecAdvance.Row × SecCoverage.Observed α => z.2.hit = true |
      (SecAdvance.sample n >>= fun t => (fun z => (t, z)) <$>
        SecCoverage.observe (SecCoverage.history t) (program t) (SecAdvance.initial, t))] ≤
      (Q : ENNReal) * ((2 : ENNReal) ^ (129 : Nat))⁻¹ :=
  (tape_charge n _ SecCoverage.Observed.calls (fun z => z.hit = true)
    (fun t => SecCoverage.coverage_charge (SecCoverage.history t) (program t) (SecAdvance.initial, t))).trans
      (tape_budget n hn _ SecCoverage.Observed.calls Q bounded)

structure CoverageCharge {α σ : Type} (p : ProbComp (α × σ)) (initial : σ)
    (fee : σ → ENNReal) (hit : σ → Prop) : Prop where
  monotone : ∀ z ∈ support p, fee initial ≤ fee z.2
  bound : ¬ hit initial →
    Pr[fun z => hit z.2 | p] + fee initial ≤ expectedValue p (fun z => fee z.2)

theorem CoverageCharge.pure {α σ : Type} (x : α) (s : σ) (fee : σ → ENNReal) (hit : σ → Prop) :
    CoverageCharge (pure (x, s)) s fee hit := by
  constructor
  · intro z hz
    rw [mem_support_pure_iff] at hz
    subst z
    exact le_rfl
  · intro clear
    classical
    simp [probEvent_pure, clear, SecCoverage.mean_pure]

theorem CoverageCharge.bind {α β σ : Type} (p : ProbComp (α × σ))
    (k : α × σ → ProbComp (β × σ)) (s : σ) (fee : σ → ENNReal) (hit : σ → Prop)
    (head : CoverageCharge p s fee hit)
    (tail : ∀ x ∈ support p, CoverageCharge (k x) x.2 fee hit) :
    CoverageCharge (p >>= k) s fee hit := by
  classical
  constructor
  · intro z hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨x, hx, ht⟩ := hz
    exact (head.monotone x hx).trans ((tail x hx).monotone z ht)
  · intro clear
    let mid := Pr[fun x => hit x.2 | p]
    let ev := Pr[fun z => hit z.2 | p >>= k]
    let total := expectedValue (p >>= k) (fun z => fee z.2)
    have step : ev + expectedValue p (fun x => fee x.2) ≤ mid + total := by
      dsimp only [ev, mid, total]
      rw [probEvent_bind_eq_expectedValue, SecCoverage.mean_bind, ← SecCoverage.mean_indicator p (fun x => hit x.2),
        ← expectedValue_add, ← expectedValue_add]
      apply expectedValue_mono_of_support
      intro x hx
      by_cases marked : hit x.2
      · simp only [marked, if_true]
        have mono : fee x.2 ≤ expectedValue (k x) (fun z => fee z.2) := by
          rw [← SecCoverage.mean_const (k x) (fee x.2)]
          exact expectedValue_mono_of_support (tail x hx).monotone
        exact add_le_add probEvent_le_one mono
      · simp only [marked, if_false, zero_add]
        exact (tail x hx).bound marked
    have finite : mid ≠ ⊤ := ne_top_of_le_ne_top (by simp) probEvent_le_one
    apply ENNReal.le_of_add_le_add_left finite
    calc
      mid + (ev + fee s) = ev + (mid + fee s) := by ac_rfl
      _ ≤ ev + expectedValue p (fun x => fee x.2) := add_le_add le_rfl (head.bound clear)
      _ ≤ mid + total := step

def occupancyCount (h : List SecCoverage.Fields) (r : Nat) : Nat :=
  ((Finset.univ : Finset (BitVec 40)).filter fun a => r ≤ (SecCoverage.atAddress h a).length).card

/-- Thresholds for the number of addresses having at least `r` rows. The
    additive allowances give room to estimate both common and rare buckets. -/
def countLimit (r : Nat) : Nat :=
  (5 * LIFETIME + 4 * r.factorial - 1) / (4 * r.factorial) + if r ≤ 25 then 1024 else 4

def Regular (h : List SecCoverage.Fields) : Prop :=
  occupancyCount h 40 = 0 ∧ ∀ r < 39, occupancyCount h (r + 1) ≤ countLimit (r + 1)

private def increment (r : Nat) : Nat := (r + 1) ^ 9 - r ^ 9

private theorem sum_increments (n r : Nat) (hr : r ≤ n) :
    (∑ i ∈ Finset.range n, if i < r then increment i else 0) = r ^ 9 := by
  induction n generalizing r with
  | zero =>
    have eq : r = 0 := by omega
    simp [eq]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : n < r
    · have eq : r = n + 1 := by omega
      have sums : (∑ i ∈ Finset.range n, if i < r then increment i else 0) = n ^ 9 := by
        rw [← ih n le_rfl]
        apply Finset.sum_congr rfl
        intro i hi
        have hn := Finset.mem_range.mp hi
        rw [if_pos (hn.trans h), if_pos hn]
      rw [sums, if_pos h, increment, Nat.add_sub_of_le (Nat.pow_le_pow_left (by omega) _), eq]
    · rw [if_neg h, add_zero, ih r (Nat.le_of_not_gt h)]

private theorem occupancy_sum (s : Finset (BitVec 40)) (h : List SecCoverage.Fields)
    (bound : ∀ a, (SecCoverage.atAddress h a).length ≤ 39) :
    (∑ a ∈ s, (SecCoverage.atAddress h a).length ^ 9) =
      ∑ i ∈ Finset.range 39,
        (s.filter fun a => i + 1 ≤ (SecCoverage.atAddress h a).length).card * increment i := by
  calc
    _ = ∑ a ∈ s, ∑ i ∈ Finset.range 39,
        if i < (SecCoverage.atAddress h a).length then increment i else 0 :=
      Finset.sum_congr rfl fun a _ => (sum_increments _ _ (bound a)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [← Nat.succ_le_iff, Nat.succ_eq_add_one, ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul, Nat.cast_id]

private theorem numerical_limit :
    (∑ i ∈ Finset.range 39, countLimit (i + 1) * increment i) ≤ 2 ^ 56 := by
  norm_num [Finset.sum_range_succ, countLimit, increment, LIFETIME, Nat.factorial_succ]

/-- Regular address frequencies give the uniform per-digest allowance needed
    to sum the losses on one adaptive trace. -/
theorem regular_density (h : List SecCoverage.Fields) (hh : Regular h) :
    SecCoverage.density h ≤ ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  have bound (a : BitVec 40) : (SecCoverage.atAddress h a).length ≤ 39 := by
    by_contra! hbad
    have mem : a ∈ (Finset.univ : Finset (BitVec 40)).filter
        (fun a => 40 ≤ (SecCoverage.atAddress h a).length) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩
    have pos := Finset.card_pos.mpr ⟨a, mem⟩
    change 0 < occupancyCount h 40 at pos
    exact (Nat.ne_of_gt pos) hh.1
  let count := ∑ a : BitVec 40, (SecCoverage.atAddress h a).length ^ 9
  have total : count ≤ 2 ^ 56 := by
    change (∑ a : BitVec 40, (SecCoverage.atAddress h a).length ^ 9) ≤ _
    rw [occupancy_sum Finset.univ h bound]
    change (∑ i ∈ Finset.range 39, occupancyCount h (i + 1) * increment i) ≤ _
    exact (Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (hh.2 i (Finset.mem_range.mp hi))).trans numerical_limit
  have cast_total : (count : ENNReal) ≤ (2 : ENNReal) ^ (56 : Nat) := by
    have boundNat : (count : ENNReal) ≤ ((2 ^ 56 : Nat) : ENNReal) := Nat.cast_le.mpr total
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using boundNat
  refine (SecCoverage.density_le _).trans ((ENNReal.div_le_div_right cast_total _).trans_eq ?_)
  have hp : (2 : ENNReal) ^ 184 = 2 ^ 56 * 2 ^ 128 := by rw [← pow_add]
  have h56 : (2 : ENNReal)^56 ≠ 0 := by positivity
  have h128 : (2 : ENNReal)^128 ≠ 0 := by positivity
  rw [hp, div_eq_mul_inv, ENNReal.mul_inv (Or.inl h56) (Or.inr h128), ← mul_assoc,
    ENNReal.mul_inv_cancel h56 (by simp), one_mul]

private theorem fall_factorial (n : Nat) : ForsOccupancy.fall n n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [SecCoverage.fall_head, Nat.factorial_succ, ih]

private theorem fall_mono (n m k : Nat) (h : n ≤ m) :
    ForsOccupancy.fall n k ≤ ForsOccupancy.fall m k := by
  induction k with
  | zero => rfl
  | succ k ih => exact Nat.mul_le_mul ih (Nat.sub_le_sub_right h k)

private theorem fall_lower (m k b : Nat) (h : b + k ≤ m + 1) :
    b ^ k ≤ ForsOccupancy.fall m k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ForsOccupancy.fall]
    exact Nat.mul_le_mul (ih (by omega)) (by omega)

private theorem choose_factorial (n k : Nat) :
    n.choose k * k.factorial = ForsOccupancy.fall n k := by
  rw [← fall_factorial, ForsOccupancy.choose_mul_fall, if_pos le_rfl, Nat.sub_self]
  simp

private theorem all_heavy (n : Nat) (hn : n ≤ LIFETIME) (s : Finset (BitVec 40)) (r : Nat) :
    Pr[fun t => ∀ a ∈ s, r ≤ (SecCoverage.atAddress t a).length | SecCoverage.sampleFields n] ≤
      ((r.factorial : ENNReal) ^ s.card)⁻¹ := by
  classical
  let e (t : List SecCoverage.Fields) := ∀ a ∈ s, r ≤ (SecCoverage.atAddress t a).length
  let scale := (r.factorial : ENNReal) ^ s.card
  have pos : scale ≠ 0 := by
    change (r.factorial : ENNReal) ^ s.card ≠ 0
    positivity
  have finite : scale ≠ ⊤ := by simp [scale]
  have bound : Pr[e | SecCoverage.sampleFields n] * scale ≤ 1 := by
    have eq : expectedValue (SecCoverage.sampleFields n) (fun t => if e t then scale else 0) =
        Pr[e | SecCoverage.sampleFields n] * scale := by
      simp only [expectedValue, probEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro t
      by_cases he : e t <;> simp [he]
    rw [← eq]
    refine (expectedValue_mono _ ?_).trans (SecCoverage.mixed_address_moment n hn s (fun _ => r))
    intro t
    by_cases hz : e t
    · rw [if_pos hz]
      change (r.factorial : ENNReal) ^ s.card ≤ _
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod (fun _ _ => zero_le) fun a ha => ?_
      exact_mod_cast (fall_factorial r).symm.le.trans (fall_mono _ _ _ (hz a ha))
    · rw [if_neg hz]
      exact zero_le
  change Pr[e | SecCoverage.sampleFields n] ≤ scale⁻¹
  calc
    _ = (Pr[e | SecCoverage.sampleFields n] * scale) * scale⁻¹ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel pos finite, mul_one]
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul' bound (le_rfl : scale⁻¹ ≤ scale⁻¹)

private theorem chooseMoment (n : Nat) (hn : n ≤ LIFETIME) (r k : Nat) :
    expectedValue (SecCoverage.sampleFields n) (fun t => ((occupancyCount t r).choose k : ENNReal)) ≤
      (LIFETIME.choose k : ENNReal) * ((r.factorial : ENNReal) ^ k)⁻¹ := by
  classical
  let addresses := (Finset.univ : Finset (BitVec 40))
  let heavy (t : List SecCoverage.Fields) :=
    addresses.filter fun a => r ≤ (SecCoverage.atAddress t a).length
  have eq (t : List SecCoverage.Fields) :
      ((occupancyCount t r).choose k : ENNReal) =
        ∑ s ∈ addresses.powersetCard k, if ∀ a ∈ s, r ≤ (SecCoverage.atAddress t a).length then 1 else 0 := by
    have sets :
        (addresses.powersetCard k).filter (fun s => ∀ a ∈ s, r ≤ (SecCoverage.atAddress t a).length) =
          (heavy t).powersetCard k := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff, heavy]
      constructor
      · rintro ⟨⟨hs, hc⟩, hg⟩
        exact ⟨fun a ha => ⟨hs ha, hg a ha⟩, hc⟩
      · rintro ⟨hs, hc⟩
        exact ⟨⟨fun a ha => (hs ha).1, hc⟩, fun a ha => (hs ha).2⟩
    simp only [← Finset.sum_filter, sets, Finset.sum_const, nsmul_one, Finset.card_powersetCard]
    rfl
  simp only [eq, SecCoverage.mean_sum, SecCoverage.mean_indicator]
  calc
    _ ≤ ∑ _s ∈ addresses.powersetCard k, ((r.factorial : ENNReal) ^ k)⁻¹ := by
      refine Finset.sum_le_sum fun s hs => ?_
      rw [← (Finset.mem_powersetCard.mp hs).2]
      exact all_heavy n hn s r
    _ = _ := by simp [addresses, LIFETIME, Finset.card_powersetCard, nsmul_eq_mul]

/-- A factorial-moment tail bound on the number of addresses with at least
    `r` rows, using `k` distinct addresses in the moment. -/
theorem occupancy_tail (n : Nat) (hn : n ≤ LIFETIME) (r m k : Nat)
    (hk : k ≤ m) :
    Pr[fun t => m ≤ occupancyCount t r | SecCoverage.sampleFields n] ≤
      ((LIFETIME : ENNReal) * ((r.factorial : ENNReal) * ((m + 1 - k : Nat) : ENNReal))⁻¹) ^ k := by
  classical
  let e (t : List SecCoverage.Fields) := m ≤ occupancyCount t r
  let mass := Pr[e | SecCoverage.sampleFields n]
  let base := (m + 1 - k : Nat)
  let factor := (r.factorial : ENNReal) * (base : ENNReal)
  have pos : factor ^ k ≠ 0 := by
    have hbase : 0 < base := by dsimp [base]; omega
    dsimp [factor]
    positivity
  have finite : factor ^ k ≠ ⊤ :=
    ENNReal.pow_ne_top (ENNReal.mul_ne_top (by simp) (by simp))
  have chooseBound :
      mass * (m.choose k : ENNReal) ≤ (LIFETIME.choose k : ENNReal) * ((r.factorial : ENNReal) ^ k)⁻¹ := by
    have eq : expectedValue (SecCoverage.sampleFields n) (fun t => if e t then (m.choose k : ENNReal) else 0) =
        mass * (m.choose k : ENNReal) := by
      simp only [mass, expectedValue, probEvent_eq_tsum_ite, ← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro t
      by_cases he : e t <;> simp [he]
    rw [← eq]
    refine (expectedValue_mono _ ?_).trans (chooseMoment n hn r k)
    intro t
    by_cases hz : e t
    · rw [if_pos hz]
      exact_mod_cast Nat.choose_le_choose k hz
    · rw [if_neg hz]
      exact zero_le
  have castChoose (z : Nat) : (z.choose k : ENNReal) * (k.factorial : ENNReal) =
      (ForsOccupancy.fall z k : ENNReal) := by exact_mod_cast choose_factorial z k
  have fallBound := mul_le_mul' chooseBound (le_rfl : (k.factorial : ENNReal) ≤ _)
  rw [mul_assoc mass, mul_right_comm (↑(LIFETIME.choose k) : ENNReal), castChoose, castChoose] at fallBound
  have bound :
      mass * (factor ^ k) ≤ (LIFETIME : ENNReal) ^ k := by
    have lower : (base : ENNReal) ^ k ≤ (ForsOccupancy.fall m k : ENNReal) := by
      exact_mod_cast fall_lower m k base (by dsimp [base]; omega)
    have hn' : (ForsOccupancy.fall LIFETIME k : ENNReal) ≤ (LIFETIME : ENNReal) ^ k := by
      exact_mod_cast ForsOccupancy.fall_le_pow LIFETIME k
    have h0 : (r.factorial : ENNReal) ^ k ≠ 0 := by positivity
    have ht : (r.factorial : ENNReal) ^ k ≠ ⊤ := by simp
    calc
      _ = (mass * (base : ENNReal) ^ k) * (r.factorial : ENNReal) ^ k := by
        dsimp only [factor]
        rw [mul_pow]
        ac_rfl
      _ ≤ ((ForsOccupancy.fall LIFETIME k : ENNReal) * ((r.factorial : ENNReal) ^ k)⁻¹) *
          (r.factorial : ENNReal) ^ k :=
        mul_le_mul' ((mul_le_mul' le_rfl lower).trans fallBound) le_rfl
      _ ≤ _ := by rwa [mul_assoc, mul_comm ((r.factorial : ENNReal) ^ k)⁻¹,
        ENNReal.mul_inv_cancel h0 ht, mul_one]
  change mass ≤ _
  calc
    mass = (mass * factor ^ k) * (factor ^ k)⁻¹ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel pos finite, mul_one]
    _ ≤ (LIFETIME : ENNReal) ^ k * (factor ^ k)⁻¹ := mul_le_mul' bound le_rfl
    _ = _ := by rw [ENNReal.inv_pow, ← mul_pow]

private theorem ceil_limit (r : Nat) :
    5 * LIFETIME ≤ (4 * r.factorial) * ((5 * LIFETIME + 4 * r.factorial - 1) / (4 * r.factorial)) := by
  let den := 4 * r.factorial
  have pos : 0 < den := Nat.mul_pos (by decide) (Nat.factorial_pos r)
  have add := Nat.mod_add_div (5 * LIFETIME + den - 1) den
  have rem := Nat.mod_lt (5 * LIFETIME + den - 1) pos
  change 5 * LIFETIME ≤ den * ((5 * LIFETIME + den - 1) / den)
  omega

private theorem rate_le {a b c d : ENNReal} (bd : b ≠ 0) (bf : b ≠ ⊤)
    (dd : d ≠ 0) (df : d ≠ ⊤) (h : d * a ≤ c * b) : a * b⁻¹ ≤ c * d⁻¹ := by
  apply (ENNReal.mul_inv_le_iff bd bf).mpr
  rw [mul_right_comm c]
  have le : a ≤ c * b / d := (ENNReal.le_div_iff_mul_le (Or.inl dd) (Or.inl df)).mpr (by
    rwa [mul_comm a d])
  exact le

private theorem limit_tail (n : Nat) (hn : n ≤ LIFETIME) (r : Nat) :
    Pr[fun t => countLimit r < occupancyCount t r | SecCoverage.sampleFields n] ≤
      ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
  let m := countLimit r + 1
  change Pr[fun t => m ≤ occupancyCount t r | SecCoverage.sampleFields n] ≤ _
  by_cases small : r ≤ 25
  · have hm : 512 ≤ m := by simp [m, countLimit, small]
    let b := (r.factorial : ENNReal) * ((m + 1 - 512 : Nat) : ENNReal)
    have hb : 0 < m + 1 - 512 := by omega
    have scale : (5 : ENNReal) * (LIFETIME : ENNReal) ≤ 4 * b := by
      have h := (ceil_limit r).trans (Nat.mul_le_mul_left (4 * r.factorial)
        (show (5 * LIFETIME + 4 * r.factorial - 1) / (4 * r.factorial) ≤ m + 1 - 512 by
          simp only [m, countLimit, small, if_true]
          omega))
      change (5 : ENNReal) * (LIFETIME : ENNReal) ≤
        4 * ((r.factorial : ENNReal) * ((m + 1 - 512 : Nat) : ENNReal))
      rw [← mul_assoc]
      exact_mod_cast h
    have rate : (LIFETIME : ENNReal) * b⁻¹ ≤ (4 : ENNReal) * 5⁻¹ :=
      rate_le (b := b) (d := 5) (by
        change (r.factorial : ENNReal) * ((m + 1 - 512 : Nat) : ENNReal) ≠ 0
        exact mul_ne_zero (by positivity) (by exact_mod_cast Nat.ne_of_gt hb))
        (by
          change (r.factorial : ENNReal) * ((m + 1 - 512 : Nat) : ENNReal) ≠ ⊤
          exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top r.factorial) (ENNReal.natCast_ne_top (m + 1 - 512)))
        (by norm_num) (by simp) scale
    refine (occupancy_tail n hn r m 512 hm).trans ((pow_le_pow_left' rate 512).trans ?_)
    rw [show (512 : Nat) = 4 * 128 by decide, pow_mul, ENNReal.inv_pow]
    apply pow_le_pow_left' _ 128
    rw [mul_pow, ← ENNReal.inv_pow]
    simpa only [one_mul] using rate_le (by positivity) (ENNReal.pow_ne_top (by simp)) (by norm_num) (by simp)
      (c := 1) (show (2 : ENNReal) * 4 ^ 4 ≤ 1 * 5 ^ 4 by norm_num)
  · have hm : 4 ≤ m := by simp [m, countLimit, small]
    let b := (r.factorial : ENNReal) * ((m + 1 - 4 : Nat) : ENNReal)
    have hb : 0 < m + 1 - 4 := by omega
    have scale : (2 : ENNReal) ^ 32 * (LIFETIME : ENNReal) ≤ b := by
      have hfac : 26 ≤ r := by omega
      have h : 2 ^ 32 * LIFETIME ≤ r.factorial * (m + 1 - 4) :=
        (show 2 ^ 32 * LIFETIME ≤ Nat.factorial 26 by decide).trans
          ((Nat.factorial_le hfac).trans (Nat.le_mul_of_pos_right _ hb))
      change (2 : ENNReal) ^ 32 * (LIFETIME : ENNReal) ≤
        (r.factorial : ENNReal) * ((m + 1 - 4 : Nat) : ENNReal)
      exact_mod_cast h
    have rate : (LIFETIME : ENNReal) * b⁻¹ ≤ ((2 : ENNReal) ^ 32)⁻¹ := by
      simpa only [one_mul] using rate_le (by dsimp [b]; positivity) (ENNReal.mul_ne_top (by simp) (by simp))
        (by positivity) (by simp) (c := 1) (by simpa only [one_mul] using scale)
    refine (occupancy_tail n hn r m 4 hm).trans ((pow_le_pow_left' rate 4).trans_eq ?_)
    rw [← ENNReal.inv_pow, ← pow_mul]

private theorem extreme_tail (n : Nat) (hn : n ≤ LIFETIME) :
    Pr[fun t => 0 < occupancyCount t 40 | SecCoverage.sampleFields n] ≤
      ((2 : ENNReal) ^ (119 : Nat))⁻¹ := by
  refine (occupancy_tail n hn 40 1 1 le_rfl).trans ?_
  simp only [pow_one, Nat.reduceAdd, Nat.reduceSub, Nat.cast_one, mul_one]
  have h : (2 : ENNReal)^119 * (LIFETIME : ENNReal) ≤ (Nat.factorial 40 : ENNReal) := by
    exact_mod_cast (show 2^119 * LIFETIME ≤ Nat.factorial 40 by decide)
  simpa only [one_mul] using rate_le (by positivity) (by simp) (by positivity) (by simp)
    (c := 1) (by simpa only [one_mul] using h)

private theorem prob_biUnion_le {α ι : Type} [DecidableEq ι]
    (p : ProbComp α) (s : Finset ι) (e : ι → α → Prop) :
    Pr[fun t => ∃ i ∈ s, e i t | p] ≤ ∑ i ∈ s, Pr[e i | p] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.mem_insert, exists_eq_or_imp, Finset.sum_insert hi]
    exact (probEvent_or_le _ _ _).trans (add_le_add le_rfl ih)

theorem irregular_fields (n : Nat) (hn : n ≤ LIFETIME) :
    Pr[fun t => ¬ Regular t | SecCoverage.sampleFields n] ≤ ((2 : ENNReal) ^ (118 : Nat))⁻¹ := by
  classical
  let exceeds (t : List SecCoverage.Fields) :=
    ∃ i ∈ Finset.range 39, countLimit (i + 1) < occupancyCount t (i + 1)
  have cut : Pr[fun t => ¬ Regular t | SecCoverage.sampleFields n] ≤
      Pr[fun t => 0 < occupancyCount t 40 ∨ exceeds t | SecCoverage.sampleFields n] := by
    apply probEvent_mono
    intro t _ bad
    by_cases hz : occupancyCount t 40 = 0
    · have hfreq : ¬ ∀ i < 39, occupancyCount t (i + 1) ≤ countLimit (i + 1) :=
        fun h => bad ⟨hz, h⟩
      push Not at hfreq
      obtain ⟨i, hi, bad⟩ := hfreq
      exact Or.inr ⟨i, Finset.mem_range.mpr hi, bad⟩
    · exact Or.inl (Nat.pos_of_ne_zero hz)
  have extra : Pr[exceeds | SecCoverage.sampleFields n] ≤
      (39 : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ := by
    refine (prob_biUnion_le (SecCoverage.sampleFields n) (Finset.range 39)
      (fun i t => countLimit (i + 1) < occupancyCount t (i + 1))).trans ?_
    exact (Finset.sum_le_sum fun i _ => limit_tail n hn (i + 1)).trans_eq (by simp [nsmul_eq_mul])
  refine (cut.trans ((probEvent_or_le _ _ _).trans (add_le_add (extreme_tail n hn) extra))).trans ?_
  ·
      have ht : (39 : ENNReal) * ((2 : ENNReal) ^ (128 : Nat))⁻¹ ≤ ((2 : ENNReal) ^ (119 : Nat))⁻¹ := by
        rw [show (2 : ENNReal) ^ 128 = 2 ^ 9 * 2 ^ 119 by rw [← pow_add]]
        rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inr (by positivity)), ← mul_assoc]
        refine (mul_le_mul' ?_ le_rfl).trans_eq (one_mul _)
        exact (rate_le (by positivity) (ENNReal.pow_ne_top (by simp)) (by simp) (by simp)
          (show (1 : ENNReal) * 39 ≤ 1 * 2 ^ 9 by norm_num)).trans_eq (by simp)
      refine (add_le_add (le_rfl : ((2 : ENNReal) ^ (119 : Nat))⁻¹ ≤ _) ht).trans_eq ?_
      rw [← two_mul, show (119 : Nat) = 118 + 1 by decide, pow_succ,
        ENNReal.mul_inv (Or.inl (by positivity)) (Or.inr (by positivity))]
      rw [mul_left_comm, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]

theorem irregular_tape (n : Nat) (hn : n ≤ LIFETIME) :
    Pr[fun t => ¬ Regular (SecCoverage.history t) | SecAdvance.sample n] ≤
      ((2 : ENNReal) ^ (118 : Nat))⁻¹ := by
  change Pr[(fun t => ¬ Regular t) ∘ SecCoverage.history | SecAdvance.sample n] ≤ _
  rw [← probEvent_map, probEvent_def, SecCoverage.history_law, ← probEvent_def]
  exact irregular_fields n hn

end ShrincsGolfCandidate.V1.SecReuseRisk
