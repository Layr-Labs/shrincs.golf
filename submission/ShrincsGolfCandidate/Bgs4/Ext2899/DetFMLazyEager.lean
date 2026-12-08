import ShrincsGolfCandidate.Bgs4.Ext2899.DetFMDigestElim
import ShrincsGolfCandidate.Bgs4.Ext2899.EarlyFresh2899

/-!
# EXT-14 · Lazy to eager: `R97.run` as the eager `GTree` game (`DetFMLazyEager.lean`)

EXT-10 §3.4, step 2. The detached R97 game samples lazily: `touch` draws `R₀(m)` and walks the honest
prefix of `m` at its first touch, `hqFresh` draws one acceptance bit at a never-drawn point, and every
digest is a fresh `dist` draw. EXT-2's game is eager: `ξ : Msg → (G → Ans 1) × G` drawn from the
product law `P0` up front. This file proves, for every adversary, that the law of the early-hit count
of `R97.run` (both streams empty) is the `P0`-average of EXT-2's `Kc` on the per-stream tree `toG`,
averaged over an iid digest stream `ρ` (`main_rep`).

**Proof.** One induction over the adversary. The lazy state `c` (plus a ghost `g m = R₀(m)` for every
touched message, which the lazy core forgets) determines the conditional law of `ξ`:

`wAll c g ξ = ∏_m wMsg c g m (ξ m)`,
* untouched `m`: the prior `|G|⁻¹ · ∏_y ν(a y)`;
* touched `m`: `[R = g m] · ∏_y wCell`, where `wCell` is the indicator of the cached acceptance bit,
  the indicator "accepted" at the honest point, and `ν` elsewhere.

Every lazy draw is at a never-drawn key, so the conditional weight is a **martingale, pointwise in
`ξ`**: `wAll c = p·wAll c_acc + (1−p)·wAll c_rej` for a fresh acceptance bit (`wAll_fresh`), and
`wAll c = E_{R₀, walk}[wAll (touchCore c w)]` for a first touch (`touch_ev`, via `walk_ev`). On the
support of the post-step weight, the eager `Kc` of the projected tree unfolds exactly as the lazy step
(`LzInv`: the ghost `R₀` and the cached prefix pin down `fA`, so `honOf ξ m` is the lazy honest point).
Digests are popped from `ρ` in the order the lazy game draws them, so the digest draws match the
stream average `sampleList`.
-/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.R97.DetFM

open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.AdaptivePoissonDom
  (GTree Kc qb hitL accA fA sigOut hitN Smp Ans)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortR (firstAccepted)
open ShrincsGolfCandidate.Bgs4.Security.WaveD.ShortRAdaptive (off)
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

/-! ### 0. Probability plumbing -/

theorem ev_bool (mx : ProbComp Bool) (f : Bool → ℝ≥0∞) :
    expectedValue mx f = Pr[= true | mx] * f true + (1 - Pr[= true | mx]) * f false := by
  have h1 : Pr[= true | mx] + Pr[= false | mx] = 1 := by
    have h := tsum_probOutput_eq_sub mx
    rw [tsum_fintype, Fintype.sum_bool] at h
    rw [h]; simp
  have h2 : Pr[= false | mx] = 1 - Pr[= true | mx] := by
    rw [← h1, ENNReal.add_sub_cancel_left probOutput_ne_top]
  rw [expectedValue_def, tsum_fintype, Fintype.sum_bool, h2]

theorem ev_unif [Fintype G] (mx : ProbComp G) (hmx : ∀ r, Pr[= r | mx] = (Fintype.card G : ℝ≥0∞)⁻¹)
    (f : G → ℝ≥0∞) : expectedValue mx f = ∑ r, (Fintype.card G : ℝ≥0∞)⁻¹ * f r := by
  rw [expectedValue_def, tsum_fintype]
  simp_rw [hmx]

theorem ev_sum {α ι : Type} [Fintype ι] (mx : ProbComp α) (f : α → ι → ℝ≥0∞) :
    expectedValue mx (fun x => ∑ i, f x i) = ∑ i, expectedValue mx (fun x => f x i) :=
  expectedValue_finsetSum mx Finset.univ (fun i x => f x i)

theorem ev_sampleList_succ (dist : ProbComp D) (n : ℕ) (H : List D → ℝ≥0∞) :
    expectedValue (sampleList dist (n + 1)) H =
      expectedValue dist (fun g => expectedValue (sampleList dist n) (fun ρ => H (g :: ρ))) := by
  simp only [sampleList, expectedValue_bind, expectedValue_pure]

theorem accProb_le_one {G : Type} (P : Prm G D) : P.accProb ≤ 1 := probOutput_le_one

/-! ### 1. The conditional weight -/

/-- One `H_msg` answer under the honest law: accepted with probability `p` (one label, `n = 1`). -/
noncomputable def wNu (p : ℝ≥0∞) (ω : Ans 1) : ℝ≥0∞ := if ω.1 = true then p else 1 - p

/-- A known acceptance bit. -/
noncomputable def wInd (b : Bool) (ω : Ans 1) : ℝ≥0∞ := if ω.1 = b then 1 else 0

theorem wNu_split (p : ℝ≥0∞) (ω : Ans 1) : wNu p ω = p * wInd true ω + (1 - p) * wInd false ω := by
  obtain ⟨b, i⟩ := ω
  cases b <;> simp [wNu, wInd]

/-- Conditional weight of the answer at point `y` of message `m`: known from the cache, known
    accepted at the honest point `h`, fresh (`ν`) otherwise. -/
noncomputable def wCell (p : ℝ≥0∞) (cache : G × Msg → Option (Option D)) (h : Option G) (m : Msg)
    (y : G) (ω : Ans 1) : ℝ≥0∞ :=
  match cache (y, m) with
  | some v => wInd v.isSome ω
  | none => if h = some y then wInd true ω else wNu p ω

theorem sum_wNu (p : ℝ≥0∞) (hp : p ≤ 1) : ∑ ω : Ans 1, wNu p ω = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [wNu, add_tsub_cancel_of_le hp]

theorem sum_wInd (b : Bool) : ∑ ω : Ans 1, wInd b ω = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases b <;> simp [wInd]

theorem sum_wCell (p : ℝ≥0∞) (hp : p ≤ 1) (cache : G × Msg → Option (Option D)) (h : Option G)
    (m : Msg) (y : G) : ∑ ω, wCell p cache h m y ω = 1 := by
  unfold wCell
  cases cache (y, m) with
  | some v => exact sum_wInd _
  | none =>
    by_cases hy : h = some y
    · simp only [hy, ↓reduceIte]; exact sum_wInd _
    · simp only [hy, ↓reduceIte]; exact sum_wNu p hp

theorem wCell_update_ne (p : ℝ≥0∞) (cache : G × Msg → Option (Option D)) (h : Option G) (m : Msg)
    (y : G) (ω : Ans 1) (z : G × Msg) (v : Option (Option D)) (hz : (y, m) ≠ z) :
    wCell p (Function.update cache z v) h m y ω = wCell p cache h m y ω := by
  unfold wCell; rw [Function.update_of_ne hz]

section Weights

variable [Fintype G]

/-- Conditional weight of message `m`'s sample: the prior if untouched; otherwise the ghost start
    `g m` and the per-point cells. -/
noncomputable def wMsg (p : ℝ≥0∞) (c : Core G Msg D) (g : Msg → G) (m : Msg) (s : Smp G (Ans 1)) :
    ℝ≥0∞ :=
  if (c.mst m).isU = true then (Fintype.card G : ℝ≥0∞)⁻¹ * ∏ y, wNu p (s.1 y)
  else (if s.2 = g m then 1 else 0) * ∏ y, wCell p c.cache (c.mst m).hon m y (s.1 y)

theorem wMsg_congr2 (p : ℝ≥0∞) (c c' : Core G Msg D) (g g' : Msg → G) (m : Msg) (s : Smp G (Ans 1))
    (hU : (c'.mst m).isU = (c.mst m).isU) (hhon : (c'.mst m).hon = (c.mst m).hon)
    (hcache : ∀ y, c'.cache (y, m) = c.cache (y, m)) (hg : g' m = g m) :
    wMsg p c' g' m s = wMsg p c g m s := by
  unfold wMsg wCell
  simp only [hU, hhon, hcache, hg]

theorem wMsg_congr (p : ℝ≥0∞) (c c' : Core G Msg D) (g g' : Msg → G) (m : Msg) (s : Smp G (Ans 1))
    (hmst : c'.mst m = c.mst m) (hcache : ∀ y, c'.cache (y, m) = c.cache (y, m)) (hg : g' m = g m) :
    wMsg p c' g' m s = wMsg p c g m s :=
  wMsg_congr2 p c c' g g' m s (by rw [hmst]) (by rw [hmst]) hcache hg

theorem sum_wMsg [Nonempty G] (p : ℝ≥0∞) (hp : p ≤ 1) (c : Core G Msg D) (g : Msg → G) (m : Msg) :
    ∑ s : Smp G (Ans 1), wMsg p c g m s = 1 := by
  rw [Fintype.sum_prod_type]
  unfold wMsg
  by_cases hU : (c.mst m).isU = true
  · simp only [hU, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hG : (Fintype.card G : ℝ≥0∞) * (Fintype.card G : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
    simp_rw [← mul_assoc, hG, one_mul]
    have h := Fintype.prod_sum (fun (_ : G) (ω : Ans 1) => wNu p ω)
    rw [← h]
    simp [sum_wNu p hp]
  · simp only [hU, Bool.false_eq_true, ↓reduceIte, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ]
    have h := Fintype.prod_sum (fun (y : G) (ω : Ans 1) => wCell p c.cache (c.mst m).hon m y ω)
    rw [← h]
    simp [sum_wCell p hp]

variable [Fintype Msg]

/-- The conditional law of the eager sample given the lazy core `c` and the ghost starts `g`. -/
noncomputable def wAll (p : ℝ≥0∞) (c : Core G Msg D) (g : Msg → G) (ξ : Msg → Smp G (Ans 1)) : ℝ≥0∞ :=
  ∏ m, wMsg p c g m (ξ m)

theorem sum_wAll [Nonempty G] (p : ℝ≥0∞) (hp : p ≤ 1) (c : Core G Msg D) (g : Msg → G) :
    ∑ ξ, wAll p c g ξ = 1 := by
  unfold wAll
  have h := Fintype.prod_sum (fun (m : Msg) (s : Smp G (Ans 1)) => wMsg p c g m s)
  rw [← h]
  simp [sum_wMsg p hp]

end Weights

/-! ### 2. Pointwise martingale identities -/

theorem prod_split_at {ι : Type} [Fintype ι] [DecidableEq ι] (i0 : ι) (f g h : ι → ℝ≥0∞) (p : ℝ≥0∞)
    (hoff : ∀ i, i ≠ i0 → g i = f i ∧ h i = f i) (h0 : f i0 = p * g i0 + (1 - p) * h i0) :
    ∏ i, f i = p * ∏ i, g i + (1 - p) * ∏ i, h i := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i0),
    ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i0),
    ← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i0)]
  have hg : ∏ i ∈ Finset.univ.erase i0, g i = ∏ i ∈ Finset.univ.erase i0, f i :=
    Finset.prod_congr rfl fun i hi => (hoff i (Finset.ne_of_mem_erase hi)).1
  have hh : ∏ i ∈ Finset.univ.erase i0, h i = ∏ i ∈ Finset.univ.erase i0, f i :=
    Finset.prod_congr rfl fun i hi => (hoff i (Finset.ne_of_mem_erase hi)).2
  rw [hg, hh, h0]; ring

theorem prod_congr_at {ι : Type} [Fintype ι] [DecidableEq ι] (i0 : ι) (f g : ι → ℝ≥0∞)
    (hoff : ∀ i, i ≠ i0 → g i = f i) : ∏ i, g i = g i0 * ∏ i ∈ Finset.univ.erase i0, f i := by
  rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i0)]
  congr 1
  exact Finset.prod_congr rfl fun i hi => hoff i (Finset.ne_of_mem_erase hi)

/-- One walk step: the fresh point `y` is accepted (it becomes the honest point) or rejected (cached). -/
theorem cells_walk_split [Fintype G] (p : ℝ≥0∞) (cache : G × Msg → Option (Option D)) (m : Msg) (y : G)
    (hc : cache (y, m) = none) (a : G → Ans 1) :
    ∏ y', wCell p cache none m y' (a y') =
      p * ∏ y', wCell p cache (some y) m y' (a y') +
        (1 - p) * ∏ y', wCell p (Function.update cache (y, m) (some none)) none m y' (a y') := by
  apply prod_split_at y
  · intro y' hy'
    constructor
    · unfold wCell
      cases cache (y', m) with
      | some v => rfl
      | none =>
        have : ¬ (some y = some y') := fun h => hy' (Option.some.inj h).symm
        simp [this]
    · exact wCell_update_ne _ _ _ _ _ _ _ _ (by intro h; exact hy' (Prod.mk.inj h).1)
  · unfold wCell
    rw [hc, Function.update_self]
    simp only [reduceCtorEq, ↓reduceIte, Option.isSome_none]
    exact wNu_split p (a y)

/-- **Walk martingale.** Sampling the honest prefix lazily preserves the conditional weight. -/
theorem walk_ev [Fintype G] (P : Prm G D) (m : Msg) (r0 : G) (a : G → Ans 1) :
    ∀ (n i : ℕ) (cache : G × Msg → Option (Option D)),
      expectedValue (walk P m r0 n i cache) (fun w => ∏ y, wCell P.accProb w.2 w.1 m y (a y)) =
        ∏ y, wCell P.accProb cache none m y (a y) := by
  intro n
  induction n with
  | zero => intro i cache; simp [walk]
  | succ n ih =>
    intro i cache
    simp only [walk]
    split
    · exact ih _ _
    · rename_i hc
      rw [expectedValue_bind, ev_bool]
      simp only [↓reduceIte, expectedValue_pure, Bool.false_eq_true]
      rw [ih, cells_walk_split P.accProb cache m (P.line r0 i) hc a]
      rfl

/-- Facts about the support of the walk. -/
theorem walk_support (P : Prm G D) (m : Msg) (r0 : G) :
    ∀ (n i : ℕ) (cache : G × Msg → Option (Option D)),
      (∀ y v, cache (y, m) = some v → v = none) →
      ∀ w ∈ support (walk P m r0 n i cache),
        (∀ z : G × Msg, z.2 ≠ m → w.2 z = cache z) ∧
        (∀ z v, cache z = some v → w.2 z = some v) ∧
        (∀ y v, w.2 (y, m) = some v → v = none) ∧
        (∀ x, w.1 = some x → w.2 (x, m) = none) ∧
        (∀ a : G → Bool, (∀ y, w.2 (y, m) = some none → a y = false) → (∀ x, w.1 = some x → a x = true) →
          ((List.range' i n).find? (fun j => a (P.line r0 j))).map (P.line r0) = w.1) := by
  intro n
  induction n with
  | zero =>
    intro i cache hpre w hw
    simp only [walk, support_pure, Set.mem_singleton_iff] at hw
    subst hw
    refine ⟨fun _ _ => rfl, fun _ _ h => h, hpre, (fun _ h => by simp at h), (fun a _ _ => ?_)⟩
    simp
  | succ n ih =>
    intro i cache hpre w hw
    simp only [walk] at hw
    split at hw
    · rename_i v hv
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (i + 1) cache hpre w hw
      refine ⟨h1, h2, h3, h4, fun a ha hx => ?_⟩
      have hv' : v = none := hpre _ _ hv
      subst hv'
      have hai : a (P.line r0 i) = false := ha _ (h2 _ _ hv)
      rw [List.range'_succ, List.find?_cons, hai]
      exact h5 a ha hx
    · rename_i hc
      rw [mem_support_bind_iff] at hw
      obtain ⟨b, -, hw⟩ := hw
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hw
        have hpre' : ∀ y v, Function.update cache (P.line r0 i, m) (some none) (y, m) = some v → v = none := by
          intro y v hv
          by_cases hy : (y, m) = (P.line r0 i, m)
          · rw [hy, Function.update_self] at hv; cases hv; rfl
          · rw [Function.update_of_ne hy] at hv; exact hpre y v hv
        obtain ⟨h1, h2, h3, h4, h5⟩ := ih (i + 1) _ hpre' w hw
        refine ⟨?_, ?_, h3, h4, ?_⟩
        · intro z hz
          rw [h1 z hz, Function.update_of_ne]
          intro hzeq; apply hz; rw [hzeq]
        · intro z v hv
          apply h2
          rw [Function.update_of_ne]
          · exact hv
          · intro hzeq; rw [hzeq, hc] at hv; cases hv
        · intro a ha hx
          have hai : a (P.line r0 i) = false := ha _ (h2 _ _ (Function.update_self _ _ _))
          rw [List.range'_succ, List.find?_cons, hai]
          exact h5 a ha hx
      | true =>
        simp only [↓reduceIte, support_pure, Set.mem_singleton_iff] at hw
        subst hw
        refine ⟨fun _ _ => rfl, fun _ _ h => h, hpre, ?_, ?_⟩
        · intro x hx; cases hx; exact hc
        · intro a _ hx
          have hai : a (P.line r0 i) = true := hx _ rfl
          rw [List.range'_succ, List.find?_cons, hai]
          rfl

/-! ### 3. The lazy invariant (with ghost starts) -/

section Inv

variable [AddCommGroup G]

/-- `a` agrees with what the lazy core knows about message `m`. -/
def Agree (c : Core G Msg D) (m : Msg) (a : G → Ans 1) : Prop :=
  (∀ y v, c.cache (y, m) = some v → (a y).1 = v.isSome) ∧
  (∀ x, (c.mst m).hon = some x → (a x).1 = true)

/-- The lazy invariant. `g m` is the ghost start `R₀(m)` of a touched message. -/
structure LzInv (d : G) (T : ℕ) (c : Core G Msg D) (g : Msg → G) : Prop where
  ucache : ∀ m, (c.mst m).isU = true → ∀ y, c.cache (y, m) = none
  honc : ∀ m x, (c.mst m).hon = some x → c.cache (x, m) = none
  cons : ∀ m, (c.mst m).isU = false → ∀ a : G → Ans 1, Agree c m a → fA accA d T a (g m) = (c.mst m).hon

theorem lzInv_empty (d : G) (T : ℕ) (g : Msg → G) : LzInv d T (emptyCore : Core G Msg D) g :=
  ⟨fun _ _ _ => rfl, fun _ _ h => by simp [emptyCore, MState.hon] at h,
    fun _ h => by simp [emptyCore, MState.isU] at h⟩

theorem fA_eq_find (P : Prm G D) (d : G) (hline : ∀ r i, P.line r i = r + i • d) (a : G → Ans 1)
    (r0 : G) :
    fA accA d P.T a r0 = ((List.range' 0 P.T).find? (fun j => (a (P.line r0 j)).1)).map (P.line r0) := by
  have h1 : (fun i => r0 + off d i) = P.line r0 := funext fun i => (hline r0 i).symm
  have h2 : (fun i => accA (a (r0 + off d i))) = (fun j => (a (P.line r0 j)).1) :=
    funext fun i => by show accA (a (r0 + i • d)) = _; rw [← hline]; rfl
  show ((List.range P.T).find? (fun i => accA (a (r0 + off d i)))).map (fun i => r0 + off d i) = _
  rw [h1, h2, List.range_eq_range']

variable [Fintype G] [Fintype Msg]

theorem supp_of_ne (p : ℝ≥0∞) (c : Core G Msg D) (g : Msg → G) (ξ : Msg → Smp G (Ans 1))
    (hhon : ∀ m x, (c.mst m).hon = some x → c.cache (x, m) = none) (hW : wAll p c g ξ ≠ 0) :
    ∀ m, (c.mst m).isU = false → (ξ m).2 = g m ∧ Agree c m (ξ m).1 := by
  intro m hT
  have hm : wMsg p c g m (ξ m) ≠ 0 := by
    intro h0; apply hW; unfold wAll; exact Finset.prod_eq_zero (Finset.mem_univ m) h0
  unfold wMsg at hm
  rw [hT] at hm
  simp only [Bool.false_eq_true, ↓reduceIte] at hm
  have h1 := left_ne_zero_of_mul hm
  have h2 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hm)
  refine ⟨by by_contra h; simp [h] at h1, ?_, ?_⟩
  · intro y v hv
    have := h2 y (Finset.mem_univ y)
    unfold wCell wInd at this; rw [hv] at this
    by_contra h; simp [h] at this
  · intro x hx
    have := h2 x (Finset.mem_univ x)
    unfold wCell at this; rw [hhon m x hx] at this
    simp only [hx, ↓reduceIte] at this
    unfold wInd at this
    by_contra h; simp [h] at this

theorem hon_of_supp (p : ℝ≥0∞) (d : G) (T : ℕ) (c : Core G Msg D) (g : Msg → G)
    (ξ : Msg → Smp G (Ans 1)) (hI : LzInv d T c g) (hW : wAll p c g ξ ≠ 0) (m : Msg)
    (hT : (c.mst m).isU = false) : honOf d T ξ m = (c.mst m).hon := by
  obtain ⟨h2, hA⟩ := supp_of_ne p c g ξ hI.honc hW m hT
  unfold honOf; rw [h2]; exact hI.cons m hT _ hA

theorem acc_of_supp (p : ℝ≥0∞) (d : G) (T : ℕ) (c : Core G Msg D) (g : Msg → G)
    (ξ : Msg → Smp G (Ans 1)) (hI : LzInv d T c g) (hW : wAll p c g ξ ≠ 0) (m : Msg)
    (hT : (c.mst m).isU = false) :
    (∀ y v, c.cache (y, m) = some v → ((ξ m).1 y).1 = v.isSome) ∧
    (∀ x, (c.mst m).hon = some x → ((ξ m).1 x).1 = true) :=
  (supp_of_ne p c g ξ hI.honc hW m hT).2

end Inv

/-! ### 4. The first touch -/

/-- The core after the first touch of `m` with walk outcome `w`. -/
def touchCore (c : Core G Msg D) (m : Msg) (w : Option G × (G × Msg → Option (Option D))) :
    Core G Msg D :=
  { c with cache := w.2,
           mst := Function.update c.mst m (match w.1 with | none => .noHon | some x => .hidden x) }

theorem touchCore_hon (c : Core G Msg D) (m : Msg) (w : Option G × (G × Msg → Option (Option D))) :
    ((touchCore c m w).mst m).hon = w.1 := by
  obtain ⟨h, cc⟩ := w
  cases h <;> simp [touchCore, MState.hon]

theorem touchCore_isU (c : Core G Msg D) (m : Msg) (w : Option G × (G × Msg → Option (Option D))) :
    ((touchCore c m w).mst m).isU = false := by
  obtain ⟨h, cc⟩ := w
  cases h <;> simp [touchCore, MState.isU]

theorem touchCore_isDone (c : Core G Msg D) (m : Msg) (w : Option G × (G × Msg → Option (Option D))) :
    ((touchCore c m w).mst m).isDone = false := by
  obtain ⟨h, cc⟩ := w
  cases h <;> simp [touchCore, MState.isDone]

theorem touchCore_dig (c : Core G Msg D) (m : Msg) (w : Option G × (G × Msg → Option (Option D))) :
    ((touchCore c m w).mst m).dig = none := by
  obtain ⟨h, cc⟩ := w
  cases h <;> simp [touchCore, MState.dig]

theorem mst_eq_untouched {c : Core G Msg D} {m : Msg} (hU : (c.mst m).isU = true) :
    c.mst m = .untouched := by
  cases h : c.mst m <;> simp_all [MState.isU]

theorem touch_untouched (P : Prm G D) (m : Msg) (c : Core G Msg D) (hU : (c.mst m).isU = true) :
    touch P m c = P.r0Dist >>= fun r0 => walk P m r0 P.T 0 c.cache >>= fun w => pure (touchCore c m w) := by
  unfold touch
  rw [mst_eq_untouched hU]
  rfl

theorem touch_touched (P : Prm G D) (m : Msg) (c : Core G Msg D) (hU : (c.mst m).isU = false) :
    touch P m c = pure c := by
  unfold touch
  cases h : c.mst m <;> simp_all [MState.isU]

section TouchInv

variable [AddCommGroup G]

theorem touch_inv (P : Prm G D) (d : G) (hline : ∀ r i, P.line r i = r + i • d) (m : Msg)
    (c : Core G Msg D) (g : Msg → G) (hI : LzInv d P.T c g) (hU : (c.mst m).isU = true) (r0 : G)
    (w : Option G × (G × Msg → Option (Option D))) (hw : w ∈ support (walk P m r0 P.T 0 c.cache)) :
    LzInv d P.T (touchCore c m w) (Function.update g m r0) := by
  obtain ⟨h1, _, h3, h4, h5⟩ := walk_support P m r0 P.T 0 c.cache
    (by intro y v hv; rw [hI.ucache m hU y] at hv; cases hv) w hw
  refine ⟨?_, ?_, ?_⟩
  · intro m' hU' y
    by_cases hm : m' = m
    · subst hm; rw [touchCore_isU] at hU'; cases hU'
    · have hmst : (touchCore c m w).mst m' = c.mst m' := Function.update_of_ne hm _ _
      rw [hmst] at hU'
      show w.2 (y, m') = none
      rw [h1 (y, m') hm]; exact hI.ucache m' hU' y
  · intro m' x hx
    by_cases hm : m' = m
    · subst hm; rw [touchCore_hon] at hx; exact h4 x hx
    · have hmst : (touchCore c m w).mst m' = c.mst m' := Function.update_of_ne hm _ _
      rw [hmst] at hx
      show w.2 (x, m') = none
      rw [h1 (x, m') hm]; exact hI.honc m' x hx
  · intro m' hT a hA
    by_cases hm : m' = m
    · subst hm
      rw [Function.update_self, touchCore_hon, fA_eq_find P d hline]
      apply h5 (fun z => (a z).1)
      · intro y hy
        have := hA.1 y none hy
        simpa using this
      · intro x hx
        apply hA.2 x
        rw [touchCore_hon]; exact hx
    · have hmst : (touchCore c m w).mst m' = c.mst m' := Function.update_of_ne hm _ _
      rw [hmst] at hT ⊢
      rw [Function.update_of_ne hm]
      apply hI.cons m' hT a
      refine ⟨fun y v hv => hA.1 y v ?_, fun x hx => hA.2 x ?_⟩
      · show w.2 (y, m') = some v
        rw [h1 (y, m') hm]; exact hv
      · rw [hmst]; exact hx

variable [Fintype G] [Fintype Msg]

/-- **Touch martingale** (pointwise in `ξ`): drawing `R₀(m)` uniformly and walking the honest prefix
    lazily, with the ghost start recorded, averages the conditional weight back to its prior. -/
theorem touch_ev (P : Prm G D) (hr0 : ∀ r, Pr[= r | P.r0Dist] = (Fintype.card G : ℝ≥0∞)⁻¹)
    (m : Msg) (c : Core G Msg D) (g : Msg → G) (hU : (c.mst m).isU = true)
    (hc : ∀ y, c.cache (y, m) = none) (ξ : Msg → Smp G (Ans 1)) :
    expectedValue P.r0Dist (fun r0 => expectedValue (walk P m r0 P.T 0 c.cache)
      (fun w => wAll P.accProb (touchCore c m w) (Function.update g m r0) ξ)) = wAll P.accProb c g ξ := by
  have hstep : ∀ r0, expectedValue (walk P m r0 P.T 0 c.cache)
      (fun w => wAll P.accProb (touchCore c m w) (Function.update g m r0) ξ) =
      ((if (ξ m).2 = r0 then 1 else 0) * ∏ y, wNu P.accProb ((ξ m).1 y)) *
        ∏ m' ∈ Finset.univ.erase m, wMsg P.accProb c g m' (ξ m') := by
    intro r0
    rw [expectedValue_congr_of_support
      (g := fun w => wAll P.accProb (touchCore c m w) (Function.update g m r0) ξ)
      (h := fun w => ((if (ξ m).2 = r0 then 1 else 0) * ∏ y, wCell P.accProb w.2 w.1 m y ((ξ m).1 y)) *
        ∏ m' ∈ Finset.univ.erase m, wMsg P.accProb c g m' (ξ m'))]
    · rw [expectedValue_mul_const, ev_const_mul, walk_ev]
      congr 2
      refine Finset.prod_congr rfl fun y _ => ?_
      unfold wCell; rw [hc y]; simp only [reduceCtorEq, ↓reduceIte]
    · intro w hw
      obtain ⟨h1, -⟩ := walk_support P m r0 P.T 0 c.cache
        (by intro y v hv; rw [hc y] at hv; cases hv) w hw
      unfold wAll
      rw [prod_congr_at m (fun m' => wMsg P.accProb c g m' (ξ m'))
        (fun m' => wMsg P.accProb (touchCore c m w) (Function.update g m r0) m' (ξ m'))]
      · congr 1
        unfold wMsg
        rw [touchCore_isU, touchCore_hon, Function.update_self]
        rfl
      · intro m' hm'
        apply wMsg_congr
        · exact Function.update_of_ne hm' _ _
        · intro y; exact h1 (y, m') hm'
        · exact Function.update_of_ne hm' _ _
  simp_rw [hstep]
  rw [ev_unif P.r0Dist hr0]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  unfold wAll
  rw [← Finset.mul_prod_erase Finset.univ (fun m' => wMsg P.accProb c g m' (ξ m')) (Finset.mem_univ m)]
  simp only [wMsg, hU, ↓reduceIte]
  ring

end TouchInv

/-! ### 5. The representation -/

section Rep

variable [AddCommGroup G] [Fintype G] [Fintype Msg]

/-- The eager value of a lazy state: average over the digest stream of `F` of the early hits so far
    plus EXT-2's count on the projected tree. -/
noncomputable def Psi (F : ℕ → ℝ≥0∞) (P : Prm G D) (d : G) (all : List Msg) (adv : Adv G Msg D)
    (rem srem : ℕ) (c : Core G Msg D) (n : ℕ) (ξ : Msg → Smp G (Ans 1)) : ℝ≥0∞ :=
  expectedValue (sampleList P.dist n) fun ρ =>
    F (c.early.length + KC d P.T (toG all adv rem srem (memOf c) ρ) (fun _ => ∅) (doneSet c) ξ)

theorem Psi_congr (F : ℕ → ℝ≥0∞) (P : Prm G D) (d : G) (all : List Msg) (adv : Adv G Msg D)
    (rem srem : ℕ) (c c' : Core G Msg D) (n : ℕ) (ξ : Msg → Smp G (Ans 1))
    (he : c'.early.length = c.early.length) (hd : doneSet c' = doneSet c) (hm : memOf c' = memOf c) :
    Psi F P d all adv rem srem c' n ξ = Psi F P d all adv rem srem c n ξ := by
  unfold Psi; rw [he, hd, hm]

/-- The statement proved by induction on the adversary. -/
def RepAt (F : ℕ → ℝ≥0∞) (P : Prm G D) (d : G) (all : List Msg) (adv : Adv G Msg D) (rem srem : ℕ) :
    Prop :=
  ∀ (c : Core G Msg D) (g : Msg → G) (n : ℕ), LzInv d P.T c g → rem ≤ n →
    expectedValue (run P adv rem srem ⟨c, [], []⟩) (fun s => F s.core.early.length) =
      ∑ ξ, wAll P.accProb c g ξ * Psi F P d all adv rem srem c n ξ

theorem sum_congr_supp (W Y Y' : (Msg → Smp G (Ans 1)) → ℝ≥0∞) (h : ∀ ξ, W ξ ≠ 0 → Y ξ = Y' ξ) :
    ∑ ξ, W ξ * Y ξ = ∑ ξ, W ξ * Y' ξ := by
  refine Finset.sum_congr rfl fun ξ _ => ?_
  by_cases hW : W ξ = 0
  · rw [hW, zero_mul, zero_mul]
  · rw [h ξ hW]

theorem rep_terminal (F : ℕ → ℝ≥0∞) (P : Prm G D) (d : G) (all : List Msg) (adv : Adv G Msg D)
    (rem srem : ℕ) (htoG : ∀ mem ρ, toG all adv rem srem mem ρ = signAll all)
    (hrun : ∀ s, run P adv rem srem s = pure s) : RepAt F P d all adv rem srem := by
  intro c g n _ _
  rw [hrun, expectedValue_pure]
  have hPsi : ∀ ξ, Psi F P d all adv rem srem c n ξ = F c.early.length := by
    intro ξ; unfold Psi
    simp only [htoG, Kc_signAll_empty, add_zero]
    exact ev_const _ _
  simp only [hPsi]
  rw [← Finset.sum_mul, sum_wAll _ (accProb_le_one P) c g, one_mul]

/-! #### Unfolding one step of `run` -/

/-- What follows the stream-free part of an `H_msg` query. -/
noncomputable def hqCont (P : Prm G D) (m : Msg) (k : Option D → Adv G Msg D) (rem srem : ℕ)
    (F : ℕ → ℝ≥0∞) : HqPre G Msg D → ℝ≥0∞
  | .fin a c => expectedValue (run P (k a) rem srem ⟨c, [], []⟩) (fun s => F s.core.early.length)
  | .early x c => expectedValue P.dist (fun g =>
      expectedValue (run P (k (some g)) rem srem ⟨earlyUpd m x g c, [], []⟩) (fun s => F s.core.early.length))

/-- What follows the stream-free part of a signing query. -/
noncomputable def sgCont (P : Prm G D) (m : Msg) (k : Option (G × D) → Adv G Msg D) (rem srem : ℕ)
    (F : ℕ → ℝ≥0∞) : SgPre G Msg D → ℝ≥0∞
  | .fin a c => expectedValue (run P (k a) rem srem ⟨c, [], []⟩) (fun s => F s.core.early.length)
  | .fresh x c => expectedValue P.dist (fun g =>
      expectedValue (run P (k (some (x, g))) rem srem ⟨freshUpd m x g c, [], []⟩)
        (fun s => F s.core.early.length))

theorem ev_run_hq (P : Prm G D) (r : G) (m : Msg) (k : Option D → Adv G Msg D) (rem srem : ℕ)
    (c : Core G Msg D) (F : ℕ → ℝ≥0∞) :
    expectedValue (run P (.hq r m k) (rem + 1) srem ⟨c, [], []⟩) (fun s => F s.core.early.length) =
      expectedValue (touch P m c) (fun c1 => expectedValue (hqLookup P r m c1) (hqCont P m k rem srem F)) := by
  simp only [run, hqStep, hqPre, expectedValue_bind]
  congr 1; funext c1; congr 1; funext pre
  cases pre with
  | fin a c' => simp only [expectedValue_pure, hqCont]
  | early x c' => simp only [popOr, expectedValue_bind, expectedValue_pure, hqCont]

theorem ev_run_sign (P : Prm G D) (m : Msg) (k : Option (G × D) → Adv G Msg D) (rem srem : ℕ)
    (c : Core G Msg D) (F : ℕ → ℝ≥0∞) :
    expectedValue (run P (.sign m k) (rem + 1) (srem + 1) ⟨c, [], []⟩) (fun s => F s.core.early.length) =
      expectedValue (touch P m c) (fun c1 => sgCont P m k rem srem F (signLookup m c1)) := by
  simp only [run, signStep, sgPre, expectedValue_bind, expectedValue_pure]
  congr 1; funext c1
  cases signLookup m c1 with
  | fin a c' => simp only [expectedValue_pure, sgCont]
  | fresh x c' => simp only [popOr, expectedValue_bind, expectedValue_pure, sgCont]

theorem ev_run_other (P : Prm G D) (k : Adv G Msg D) (rem srem : ℕ) (c : Core G Msg D) (F : ℕ → ℝ≥0∞) :
    expectedValue (run P (.other k) (rem + 1) srem ⟨c, [], []⟩) (fun s => F s.core.early.length) =
      expectedValue P.oth (fun b =>
        expectedValue (run P k rem srem ⟨{ c with otherBad := c.otherBad || b }, [], []⟩)
          (fun s => F s.core.early.length)) := by
  simp only [run, otherStep, expectedValue_bind, expectedValue_pure]

/-! #### Views after each lazy step -/

theorem memOf_fresh (c : Core G Msg D) (r : G) (m : Msg) (v : Option D) (hr : (c.mst m).hon ≠ some r) :
    memOf { c with cache := Function.update c.cache (r, m) (some v) } =
      Function.update (memOf c) (r, m) v := by
  funext z
  obtain ⟨z1, z2⟩ := z
  by_cases hz : (z1, z2) = (r, m)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    simp [memOf, hr]
  · rw [Function.update_of_ne hz]
    unfold memOf
    simp only [Function.update_of_ne hz]

omit [AddCommGroup G] [Fintype G] in
theorem mem_doneSet (c : Core G Msg D) (m : Msg) : m ∈ doneSet c ↔ (c.mst m).isDone = true := by
  simp [doneSet]

theorem doneSet_mst (c c' : Core G Msg D) (h : c'.mst = c.mst) : doneSet c' = doneSet c := by
  unfold doneSet; rw [h]

theorem memOf_honUpd (c : Core G Msg D) (m : Msg) (x : G) (g : D) (st : MState G D)
    (hx : (c.mst m).hon = some x) (hst : st.hon = some x) (hdig : st.dig = some g) (sd' : List D)
    (bp' : List D) (ea' : List (G × Msg × D)) :
    memOf { c with mst := Function.update c.mst m st, sd := sd', basePops := bp', early := ea' } =
      Function.update (memOf c) (x, m) (some g) := by
  funext z
  obtain ⟨z1, z2⟩ := z
  by_cases hm : z2 = m
  · subst hm
    by_cases hz : z1 = x
    · subst hz; simp [memOf, hst, hdig]
    · rw [Function.update_of_ne (by intro h; exact hz (Prod.mk.inj h).1)]
      have h1 : st.hon ≠ some z1 := by rw [hst]; intro h; exact hz (Option.some.inj h).symm
      have h2 : (c.mst z2).hon ≠ some z1 := by rw [hx]; intro h; exact hz (Option.some.inj h).symm
      simp [memOf, h1, h2]
  · rw [Function.update_of_ne (by intro h; exact hm (Prod.mk.inj h).2)]
    simp [memOf, Function.update_of_ne hm]

/-! #### The `H_msg` step -/

variable (F : ℕ → ℝ≥0∞) (P : Prm G D) (d : G) (all : List Msg) (hall : ∀ m, m ∈ all)

include hall in
/-- Early hit: the query hits the hidden honest point of an unsigned message. -/
theorem hq_early (r : G) (m : Msg) (k : Option D → Adv G Msg D) (rem srem : ℕ)
    (IH : ∀ a, RepAt F P d all (k a) rem srem) (c1 : Core G Msg D) (g1 : Msg → G) (n : ℕ)
    (hI : LzInv d P.T c1 g1) (hm : c1.mst m = .hidden r) (hn : rem + 1 ≤ n) :
    hqCont P m k rem srem F (.early r c1) =
      ∑ ξ, wAll P.accProb c1 g1 ξ * Psi F P d all (.hq r m k) (rem + 1) srem c1 n ξ := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hT : (c1.mst m).isU = false := by rw [hm]; rfl
  have hc2 : ∀ g, LzInv d P.T (earlyUpd m r g c1) g1 := by
    intro g
    have hmst : ∀ m', ((earlyUpd m r g c1).mst m').hon = (c1.mst m').hon ∧
        ((earlyUpd m r g c1).mst m').isU = (c1.mst m').isU := by
      intro m'
      by_cases h : m' = m
      · subst h; simp [earlyUpd, hm, MState.hon, MState.isU]
      · simp [earlyUpd, Function.update_of_ne h]
    refine ⟨fun m' hU y => hI.ucache m' ((hmst m').2 ▸ hU) y,
      fun m' x hx => hI.honc m' x ((hmst m').1 ▸ hx), fun m' hU a hA => ?_⟩
    rw [(hmst m').1]
    exact hI.cons m' ((hmst m').2 ▸ hU) a ⟨hA.1, fun x hx => hA.2 x ((hmst m').1 ▸ hx)⟩
  have hW : ∀ g ξ, wAll P.accProb (earlyUpd m r g c1) g1 ξ = wAll P.accProb c1 g1 ξ := by
    intro g ξ
    unfold wAll
    refine Finset.prod_congr rfl fun m' _ => ?_
    by_cases h : m' = m
    · subst h
      exact wMsg_congr2 _ _ _ _ _ _ _ (by simp [earlyUpd, hm, MState.isU])
        (by simp [earlyUpd, hm, MState.hon]) (fun _ => rfl) rfl
    · exact wMsg_congr _ _ _ _ _ _ _ (by simp [earlyUpd, Function.update_of_ne h]) (fun _ => rfl) rfl
  simp only [hqCont]
  simp_rw [fun g => IH (some g) (earlyUpd m r g c1) g1 n' (hc2 g) (by omega), hW]
  rw [ev_sum]
  simp_rw [ev_const_mul]
  apply sum_congr_supp
  intro ξ hW0
  have hhon : honOf d P.T ξ m = some r := by
    rw [hon_of_supp _ d P.T c1 g1 ξ hI hW0 m hT, hm]; rfl
  have hacc : ((ξ m).1 r).1 = true := (acc_of_supp _ d P.T c1 g1 ξ hI hW0 m hT).2 r (by rw [hm]; rfl)
  have hmem : memOf c1 (r, m) = none := by simp [memOf, hm, MState.hon, MState.dig]
  have hnd : m ∉ doneSet c1 := by rw [mem_doneSet, hm]; simp [MState.isDone]
  unfold Psi
  rw [ev_sampleList_succ]
  congr 1; funext g; congr 1; funext ρ
  rw [KC_toG_hq_pop d P.T all r m k rem srem (memOf c1) g ρ _ _ ξ hacc hmem,
    Kc_hit d P.T ξ m r hhon _ _ (fun _ => ∅) _ (SA_toG all hall _ _ _ _ _ _) hnd
      (by simp) (fun m' hm' => by simp [Function.update_of_ne hm'])]
  have he : (earlyUpd m r g c1).early.length = c1.early.length + 1 := by simp [earlyUpd]
  have hd : doneSet (earlyUpd m r g c1) = insert m (doneSet c1) := by
    ext m'
    rw [mem_doneSet, Finset.mem_insert, mem_doneSet]
    by_cases h : m' = m
    · subst h; simp [earlyUpd, MState.isDone]
    · simp only [earlyUpd, Function.update_of_ne h, h, false_or]
  have hmo : memOf (earlyUpd m r g c1) = Function.update (memOf c1) (r, m) (some g) :=
    memOf_honUpd c1 m r g _ (by rw [hm]; rfl) rfl rfl _ _ _
  rw [he, hd, hmo, Nat.add_assoc, Nat.add_comm 1]

/-- The query hits the honest point of a message whose digest is already revealed. -/
theorem hq_known (r : G) (m : Msg) (k : Option D → Adv G Msg D) (rem srem : ℕ)
    (IH : ∀ a, RepAt F P d all (k a) rem srem) (c1 : Core G Msg D) (g1 : Msg → G) (n : ℕ)
    (hI : LzInv d P.T c1 g1) (g : D) (hhon : (c1.mst m).hon = some r) (hdig : (c1.mst m).dig = some g)
    (hdone : (c1.mst m).isDone = true) (hT : (c1.mst m).isU = false) (hn : rem + 1 ≤ n) :
    hqCont P m k rem srem F (.fin (some g) c1) =
      ∑ ξ, wAll P.accProb c1 g1 ξ * Psi F P d all (.hq r m k) (rem + 1) srem c1 n ξ := by
  simp only [hqCont]
  rw [IH (some g) c1 g1 n hI (by omega)]
  apply sum_congr_supp
  intro ξ hW0
  have hacc : ((ξ m).1 r).1 = true := (acc_of_supp _ d P.T c1 g1 ξ hI hW0 m hT).2 r hhon
  have hmem : memOf c1 (r, m) = some g := by simp [memOf, hhon, hdig]
  have hd : m ∈ doneSet c1 := by simp [doneSet, hdone]
  unfold Psi
  congr 1; funext ρ
  rw [KC_toG_hq_mem d P.T all r m k rem srem (memOf c1) ρ _ _ ξ g hacc hmem,
    KC_ins_irrel d P.T ξ _ _ _ m r (Or.inr hd)]

/-- The core after a fresh accepted answer `g` at `(r, m)`. -/
def freshT (c : Core G Msg D) (r : G) (m : Msg) (g : D) : Core G Msg D :=
  { c with cache := Function.update c.cache (r, m) (some (some g)), tag3 := (r, m, g) :: c.tag3 }

/-- The core after a fresh rejected answer at `(r, m)`. -/
def freshF (c : Core G Msg D) (r : G) (m : Msg) : Core G Msg D :=
  { c with cache := Function.update c.cache (r, m) (some none) }

omit [AddCommGroup G] [Fintype G] [Fintype Msg] in
theorem hqFresh_none (c : Core G Msg D) (r : G) (m : Msg) (hc : c.cache (r, m) = none) :
    hqLookup.hqFresh P r m c = P.acc >>= fun b =>
      if b then P.dist >>= fun g => pure (.fin (some g) (freshT c r m g)) else pure (.fin none (freshF c r m)) := by
  unfold hqLookup.hqFresh; rw [hc]; rfl

omit [AddCommGroup G] [Fintype G] [Fintype Msg] in
theorem hqFresh_some (c : Core G Msg D) (r : G) (m : Msg) (a : Option D) (hc : c.cache (r, m) = some a) :
    hqLookup.hqFresh P r m c = pure (.fin a c) := by
  unfold hqLookup.hqFresh; rw [hc]

theorem memOf_cache (c c' : Core G Msg D) (r : G) (m : Msg) (v : Option D) (hr : (c.mst m).hon ≠ some r)
    (hcache : c'.cache = Function.update c.cache (r, m) (some v)) (hmst : c'.mst = c.mst) :
    memOf c' = Function.update (memOf c) (r, m) v := by
  funext z
  obtain ⟨z1, z2⟩ := z
  by_cases hz : (z1, z2) = (r, m)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz
    simp [memOf, hr, hcache, hmst]
  · rw [Function.update_of_ne hz]
    unfold memOf
    rw [hmst, hcache, Function.update_of_ne hz]

theorem lzInv_cache (c c' : Core G Msg D) (g1 : Msg → G) (r : G) (m : Msg) (v : Option D)
    (hI : LzInv d P.T c g1) (hT : (c.mst m).isU = false) (hr : (c.mst m).hon ≠ some r)
    (hc : c.cache (r, m) = none)
    (hcache : c'.cache = Function.update c.cache (r, m) (some v)) (hmst : c'.mst = c.mst) :
    LzInv d P.T c' g1 := by
  refine ⟨fun m' hU y => ?_, fun m' x hx => ?_, fun m' hU a hA => ?_⟩
  · rw [hmst] at hU
    have hne : (y, m') ≠ (r, m) := by
      intro h; obtain ⟨-, rfl⟩ := Prod.mk.inj h; rw [hT] at hU; cases hU
    rw [hcache, Function.update_of_ne hne]; exact hI.ucache m' hU y
  · rw [hmst] at hx
    have hne : (x, m') ≠ (r, m) := by
      intro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hr hx
    rw [hcache, Function.update_of_ne hne]; exact hI.honc m' x hx
  · rw [hmst] at hU ⊢
    apply hI.cons m' hU a
    refine ⟨fun y v' hv' => hA.1 y v' ?_, fun x hx => hA.2 x (by rw [hmst]; exact hx)⟩
    have hne : (y, m') ≠ (r, m) := by
      intro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [hc] at hv'; cases hv'
    rw [hcache, Function.update_of_ne hne]; exact hv'

/-- **Fresh-bit martingale** (pointwise in `ξ`). -/
theorem wAll_fresh (c c1 c2 : Core G Msg D) (g1 : Msg → G) (r : G) (m : Msg) (vT : D)
    (hT : (c.mst m).isU = false) (hr : (c.mst m).hon ≠ some r) (hc : c.cache (r, m) = none)
    (h1c : c1.cache = Function.update c.cache (r, m) (some (some vT))) (h1m : c1.mst = c.mst)
    (h2c : c2.cache = Function.update c.cache (r, m) (some none)) (h2m : c2.mst = c.mst)
    (ξ : Msg → Smp G (Ans 1)) :
    wAll P.accProb c g1 ξ = P.accProb * wAll P.accProb c1 g1 ξ + (1 - P.accProb) * wAll P.accProb c2 g1 ξ := by
  unfold wAll
  apply prod_split_at m
  · intro m' hm'
    have hcell : ∀ v y ω, wCell P.accProb (Function.update c.cache (r, m) v) (c.mst m').hon m' y ω =
        wCell P.accProb c.cache (c.mst m').hon m' y ω := fun v y ω =>
      wCell_update_ne _ _ _ _ _ _ _ _ (by intro h; exact hm' (Prod.mk.inj h).2)
    constructor
    · unfold wMsg; simp only [h1c, h1m, hcell]
    · unfold wMsg; simp only [h2c, h2m, hcell]
  · unfold wMsg
    simp only [h1c, h1m, h2c, h2m, hT, Bool.false_eq_true, ↓reduceIte]
    rw [prod_split_at r (fun y => wCell P.accProb c.cache (c.mst m).hon m y ((ξ m).1 y))
      (fun y => wCell P.accProb (Function.update c.cache (r, m) (some (some vT))) (c.mst m).hon m y ((ξ m).1 y))
      (fun y => wCell P.accProb (Function.update c.cache (r, m) (some none)) (c.mst m).hon m y ((ξ m).1 y))
      P.accProb]
    · ring
    · intro y hy
      exact ⟨wCell_update_ne _ _ _ _ _ _ _ _ (by intro h; exact hy (Prod.mk.inj h).1),
        wCell_update_ne _ _ _ _ _ _ _ _ (by intro h; exact hy (Prod.mk.inj h).1)⟩
    · unfold wCell
      rw [hc, Function.update_self, Function.update_self]
      simp only [hr, ↓reduceIte, Option.isSome_some, Option.isSome_none]
      exact wNu_split _ _

theorem wAll_freshT (c : Core G Msg D) (g1 : Msg → G) (r : G) (m : Msg) (g g' : D)
    (ξ : Msg → Smp G (Ans 1)) :
    wAll P.accProb (freshT c r m g) g1 ξ = wAll P.accProb (freshT c r m g') g1 ξ := by
  unfold wAll
  refine Finset.prod_congr rfl fun m' _ => ?_
  unfold wMsg freshT
  dsimp only
  congr 2
  refine Finset.prod_congr rfl fun y _ => ?_
  unfold wCell
  by_cases h : (y, m') = (r, m)
  · rw [h, Function.update_self, Function.update_self]; rfl
  · rw [Function.update_of_ne h, Function.update_of_ne h]

/-- A query that is not at the honest point: cached, or one fresh acceptance bit. -/
theorem hq_fresh (r : G) (m : Msg) (k : Option D → Adv G Msg D) (rem srem : ℕ)
    (IH : ∀ a, RepAt F P d all (k a) rem srem) (c1 : Core G Msg D) (g1 : Msg → G) (n : ℕ)
    (hI : LzInv d P.T c1 g1) (hT : (c1.mst m).isU = false) (hr : (c1.mst m).hon ≠ some r)
    (hn : rem + 1 ≤ n) :
    expectedValue (hqLookup.hqFresh P r m c1) (hqCont P m k rem srem F) =
      ∑ ξ, wAll P.accProb c1 g1 ξ * Psi F P d all (.hq r m k) (rem + 1) srem c1 n ξ := by
  cases hc : c1.cache (r, m) with
  | some a =>
    rw [hqFresh_some P c1 r m a hc, expectedValue_pure]
    simp only [hqCont]
    rw [IH a c1 g1 n hI (by omega)]
    apply sum_congr_supp
    intro ξ hW0
    have hhon : honOf d P.T ξ m ≠ some r := by rw [hon_of_supp _ d P.T c1 g1 ξ hI hW0 m hT]; exact hr
    have hacc : ((ξ m).1 r).1 = a.isSome := (acc_of_supp _ d P.T c1 g1 ξ hI hW0 m hT).1 r a hc
    have hmem : memOf c1 (r, m) = a := by simp [memOf, hr, hc]
    unfold Psi
    congr 1; funext ρ
    cases a with
    | none =>
      rw [KC_toG_hq_rej d P.T all r m k rem srem (memOf c1) ρ _ _ ξ hacc,
        KC_ins_irrel d P.T ξ _ _ _ m r (Or.inl hhon)]
    | some g =>
      rw [KC_toG_hq_mem d P.T all r m k rem srem (memOf c1) ρ _ _ ξ g hacc hmem,
        KC_ins_irrel d P.T ξ _ _ _ m r (Or.inl hhon)]
  | none =>
    classical
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hinvT : ∀ g, LzInv d P.T (freshT c1 r m g) g1 := fun g =>
      lzInv_cache P d c1 _ g1 r m (some g) hI hT hr hc rfl rfl
    have hinvF : LzInv d P.T (freshF c1 r m) g1 := lzInv_cache P d c1 _ g1 r m none hI hT hr hc rfl rfl
    -- the lazy side
    rw [hqFresh_none P c1 r m hc, expectedValue_bind, ev_bool]
    simp only [↓reduceIte, Bool.false_eq_true, expectedValue_bind, expectedValue_pure, hqCont]
    simp_rw [fun g => IH (some g) (freshT c1 r m g) g1 n' (hinvT g) (by omega)]
    rw [IH none (freshF c1 r m) g1 (n' + 1) hinvF (by omega)]
    -- the eager side
    have hPT : ∀ g ξ, wAll P.accProb (freshT c1 r m g) g1 ξ ≠ 0 →
        Psi F P d all (.hq r m k) (rem + 1) srem c1 (n' + 1) ξ =
          expectedValue P.dist (fun g' => Psi F P d all (k (some g')) rem srem (freshT c1 r m g') n' ξ) := by
      intro g ξ hW0
      have hT' : ((freshT c1 r m g).mst m).isU = false := hT
      have hhon : honOf d P.T ξ m ≠ some r := by
        rw [hon_of_supp _ d P.T (freshT c1 r m g) g1 ξ (hinvT g) hW0 m hT']; exact hr
      have hacc : ((ξ m).1 r).1 = true := by
        have := (acc_of_supp _ d P.T (freshT c1 r m g) g1 ξ (hinvT g) hW0 m hT').1 r (some g)
          (by simp [freshT])
        simpa using this
      have hmem : memOf c1 (r, m) = none := by simp [memOf, hr, hc]
      unfold Psi
      rw [ev_sampleList_succ]
      congr 1; funext g'; congr 1; funext ρ
      rw [KC_toG_hq_pop d P.T all r m k rem srem (memOf c1) g' ρ _ _ ξ hacc hmem,
        KC_ins_irrel d P.T ξ _ _ _ m r (Or.inl hhon),
        memOf_cache c1 (freshT c1 r m g') r m (some g') hr rfl rfl,
        doneSet_mst c1 (freshT c1 r m g') rfl]
      rfl
    have hPF : ∀ ξ, wAll P.accProb (freshF c1 r m) g1 ξ ≠ 0 →
        Psi F P d all (.hq r m k) (rem + 1) srem c1 (n' + 1) ξ =
          Psi F P d all (k none) rem srem (freshF c1 r m) (n' + 1) ξ := by
      intro ξ hW0
      have hT' : ((freshF c1 r m).mst m).isU = false := hT
      have hhon : honOf d P.T ξ m ≠ some r := by
        rw [hon_of_supp _ d P.T (freshF c1 r m) g1 ξ hinvF hW0 m hT']; exact hr
      have hacc : ((ξ m).1 r).1 = false := by
        have := (acc_of_supp _ d P.T (freshF c1 r m) g1 ξ hinvF hW0 m hT').1 r none (by simp [freshF])
        simpa using this
      have hmo : memOf (freshF c1 r m) = memOf c1 := by
        rw [memOf_cache c1 (freshF c1 r m) r m none hr rfl rfl]
        funext z
        by_cases hz : z = (r, m)
        · subst hz; simp [memOf, hr, hc]
        · rw [Function.update_of_ne hz]
      unfold Psi
      congr 1; funext ρ
      rw [KC_toG_hq_rej d P.T all r m k rem srem (memOf c1) ρ _ _ ξ hacc,
        KC_ins_irrel d P.T ξ _ _ _ m r (Or.inl hhon), hmo, doneSet_mst c1 (freshF c1 r m) rfl]
      rfl
    -- combine: the conditional weight splits on the fresh bit
    have hL : ∀ ξ, wAll P.accProb c1 g1 ξ =
        P.accProb * expectedValue P.dist (fun g => wAll P.accProb (freshT c1 r m g) g1 ξ) +
          (1 - P.accProb) * wAll P.accProb (freshF c1 r m) g1 ξ := by
      intro ξ
      have h : wAll P.accProb c1 g1 ξ = expectedValue P.dist (fun g =>
          P.accProb * wAll P.accProb (freshT c1 r m g) g1 ξ + (1 - P.accProb) * wAll P.accProb (freshF c1 r m) g1 ξ) := by
        rw [show (fun g => P.accProb * wAll P.accProb (freshT c1 r m g) g1 ξ +
            (1 - P.accProb) * wAll P.accProb (freshF c1 r m) g1 ξ) = fun _ => wAll P.accProb c1 g1 ξ from
          funext fun g => (wAll_fresh P c1 (freshT c1 r m g) (freshF c1 r m) g1 r m g hT hr hc rfl rfl rfl rfl ξ).symm,
          ev_const]
      rw [h, expectedValue_add, ev_const_mul, ev_const]
    simp_rw [hL, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    congr 2
    · rw [ev_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rcases Classical.em (∃ g0, wAll P.accProb (freshT c1 r m g0) g1 ξ ≠ 0) with hW0 | hW0
      · obtain ⟨g0, hg0⟩ := hW0
        have hconst : ∀ g, wAll P.accProb (freshT c1 r m g) g1 ξ = wAll P.accProb (freshT c1 r m g0) g1 ξ :=
          fun g => wAll_freshT P c1 g1 r m g g0 ξ
        simp_rw [hconst]
        rw [ev_const_mul, ev_const, hPT g0 ξ hg0]
      · push Not at hW0
        simp only [hW0, zero_mul, ev_const]
    · exact (sum_congr_supp _ _ _ hPF).symm

/-! #### Steps that only relabel a message state -/

/-- `c'` has the same lazy view as `c`: same cache, and per message the same untouched/honest/digest/
    done status. -/
def SameView (c c' : Core G Msg D) : Prop :=
  c'.cache = c.cache ∧ c'.early = c.early ∧ ∀ m', (c'.mst m').isU = (c.mst m').isU ∧
    (c'.mst m').hon = (c.mst m').hon ∧ (c'.mst m').dig = (c.mst m').dig ∧
    (c'.mst m').isDone = (c.mst m').isDone

omit [Fintype G] [Fintype Msg] in
theorem lzInv_of_view {c c' : Core G Msg D} {g1 : Msg → G} (h : SameView c c') (hI : LzInv d P.T c g1) :
    LzInv d P.T c' g1 := by
  obtain ⟨hc, -, hv⟩ := h
  refine ⟨fun m' hU y => ?_, fun m' x hx => ?_, fun m' hU a hA => ?_⟩
  · rw [hc]; exact hI.ucache m' ((hv m').1 ▸ hU) y
  · rw [hc]; exact hI.honc m' x ((hv m').2.1 ▸ hx)
  · rw [(hv m').2.1]
    exact hI.cons m' ((hv m').1 ▸ hU) a ⟨fun y v hy => hA.1 y v (by rw [hc]; exact hy),
      fun x hx => hA.2 x (by rw [(hv m').2.1]; exact hx)⟩

theorem wAll_of_view {c c' : Core G Msg D} (h : SameView c c') (p : ℝ≥0∞) (g1 : Msg → G)
    (ξ : Msg → Smp G (Ans 1)) : wAll p c' g1 ξ = wAll p c g1 ξ := by
  obtain ⟨hc, -, hv⟩ := h
  unfold wAll
  exact Finset.prod_congr rfl fun m' _ =>
    wMsg_congr2 _ _ _ _ _ _ _ (hv m').1 (hv m').2.1 (fun y => by rw [hc]) rfl

omit [AddCommGroup G] [Fintype G] in
theorem memOf_of_view {c c' : Core G Msg D} (h : SameView c c') : memOf c' = memOf c := by
  obtain ⟨hc, -, hv⟩ := h
  funext z
  unfold memOf
  rw [(hv z.2).2.1, (hv z.2).2.2.1, hc]

omit [AddCommGroup G] [Fintype G] in
theorem doneSet_of_view {c c' : Core G Msg D} (h : SameView c c') : doneSet c' = doneSet c := by
  obtain ⟨-, -, hv⟩ := h
  ext m'
  rw [mem_doneSet, mem_doneSet, (hv m').2.2.2]

theorem Psi_of_view {c c' : Core G Msg D} (h : SameView c c') (adv : Adv G Msg D) (rem srem n : ℕ)
    (ξ : Msg → Smp G (Ans 1)) : Psi F P d all adv rem srem c' n ξ = Psi F P d all adv rem srem c n ξ :=
  Psi_congr F P d all adv rem srem c c' n ξ (by rw [h.2.1]) (doneSet_of_view h) (memOf_of_view h)

/-! #### Dispatch of an `H_msg` query after the first touch -/

omit [AddCommGroup G] [Fintype G] [Fintype Msg] in
theorem hqLookup_eq_fresh (r : G) (m : Msg) (c : Core G Msg D) (h : (c.mst m).hon ≠ some r) :
    hqLookup P r m c = hqLookup.hqFresh P r m c := by
  unfold hqLookup
  cases hm : c.mst m with
  | untouched => rfl
  | noHon => rfl
  | hidden x =>
    have : r ≠ x := by intro e; apply h; rw [hm, e]; rfl
    simp only [this, ↓reduceIte]
  | earlyHit x g kk =>
    have : r ≠ x := by intro e; apply h; rw [hm, e]; rfl
    simp only [this, ↓reduceIte]
  | signedFresh x g =>
    have : r ≠ x := by intro e; apply h; rw [hm, e]; rfl
    simp only [this, ↓reduceIte]
  | signedEarly x g kk =>
    have : r ≠ x := by intro e; apply h; rw [hm, e]; rfl
    simp only [this, ↓reduceIte]

include hall in
theorem hq_post (r : G) (m : Msg) (k : Option D → Adv G Msg D) (rem srem : ℕ)
    (IH : ∀ a, RepAt F P d all (k a) rem srem) (c1 : Core G Msg D) (g1 : Msg → G) (n : ℕ)
    (hI : LzInv d P.T c1 g1) (hT : (c1.mst m).isU = false) (hn : rem + 1 ≤ n) :
    expectedValue (hqLookup P r m c1) (hqCont P m k rem srem F) =
      ∑ ξ, wAll P.accProb c1 g1 ξ * Psi F P d all (.hq r m k) (rem + 1) srem c1 n ξ := by
  by_cases hr : (c1.mst m).hon = some r
  · cases hm : c1.mst m with
    | untouched => rw [hm] at hT; cases hT
    | noHon => rw [hm] at hr; cases hr
    | hidden x =>
      rw [hm] at hr; obtain rfl : x = r := Option.some.inj hr
      have hl : hqLookup P x m c1 = pure (.early x c1) := by
        unfold hqLookup; rw [hm]; simp
      rw [hl, expectedValue_pure]
      exact hq_early F P d all hall x m k rem srem IH c1 g1 n hI hm hn
    | earlyHit x g kk =>
      rw [hm] at hr; obtain rfl : x = r := Option.some.inj hr
      have hl : hqLookup P x m c1 = pure (.fin (some g) c1) := by
        unfold hqLookup; rw [hm]; simp
      rw [hl, expectedValue_pure]
      exact hq_known F P d all x m k rem srem IH c1 g1 n hI g (by rw [hm]; rfl) (by rw [hm]; rfl)
        (by rw [hm]; rfl) hT hn
    | signedFresh x g =>
      rw [hm] at hr; obtain rfl : x = r := Option.some.inj hr
      have hl : hqLookup P x m c1 = pure (.fin (some g) c1) := by
        unfold hqLookup; rw [hm]; simp
      rw [hl, expectedValue_pure]
      exact hq_known F P d all x m k rem srem IH c1 g1 n hI g (by rw [hm]; rfl) (by rw [hm]; rfl)
        (by rw [hm]; rfl) hT hn
    | signedEarly x g kk =>
      rw [hm] at hr; obtain rfl : x = r := Option.some.inj hr
      have hl : hqLookup P x m c1 = pure (.fin (some g) c1) := by
        unfold hqLookup; rw [hm]; simp
      rw [hl, expectedValue_pure]
      exact hq_known F P d all x m k rem srem IH c1 g1 n hI g (by rw [hm]; rfl) (by rw [hm]; rfl)
        (by rw [hm]; rfl) hT hn
  · rw [hqLookup_eq_fresh P r m c1 hr]
    exact hq_fresh F P d all r m k rem srem IH c1 g1 n hI hT hr hn

/-! #### The signing step -/

include hall in
theorem sign_post (m : Msg) (k : Option (G × D) → Adv G Msg D) (rem srem : ℕ)
    (IH : ∀ a, RepAt F P d all (k a) rem srem) (c1 : Core G Msg D) (g1 : Msg → G) (n : ℕ)
    (hI : LzInv d P.T c1 g1) (hT : (c1.mst m).isU = false) (hn : rem + 1 ≤ n) :
    sgCont P m k rem srem F (signLookup m c1) =
      ∑ ξ, wAll P.accProb c1 g1 ξ * Psi F P d all (.sign m k) (rem + 1) (srem + 1) c1 n ξ := by
  -- the closed cases: the signature is already determined, no digest is drawn
  have hclosed : ∀ (x : G) (g : D) (c2 : Core G Msg D), SameView c1 c2 →
      (c1.mst m).hon = some x → (c1.mst m).dig = some g → (c1.mst m).isDone = true →
      sgCont P m k rem srem F (.fin (some (x, g)) c2) =
        ∑ ξ, wAll P.accProb c1 g1 ξ * Psi F P d all (.sign m k) (rem + 1) (srem + 1) c1 n ξ := by
    intro x g c2 hv hx hg hdn
    simp only [sgCont]
    rw [IH (some (x, g)) c2 g1 n (lzInv_of_view P d hv hI) (by omega)]
    simp_rw [wAll_of_view hv, Psi_of_view F P d all hv]
    apply sum_congr_supp
    intro ξ hW0
    have hhon : honOf d P.T ξ m = some x := by rw [hon_of_supp _ d P.T c1 g1 ξ hI hW0 m hT, hx]
    have hmem : memOf c1 (x, m) = some g := by simp [memOf, hx, hg]
    have hd : m ∈ doneSet c1 := by rw [mem_doneSet]; exact hdn
    unfold Psi
    congr 1; funext ρ
    rw [KC_toG_sign_mem d P.T all m k rem srem (memOf c1) ρ _ ξ x g hhon hmem,
      Finset.insert_eq_of_mem hd]
  have hview_refl : SameView c1 c1 := ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  cases hm : c1.mst m with
  | untouched => rw [hm] at hT; cases hT
  | noHon =>
    have hsl : signLookup m c1 = .fin none c1 := by unfold signLookup; rw [hm]
    rw [hsl]
    simp only [sgCont]
    rw [IH none c1 g1 n hI (by omega)]
    apply sum_congr_supp
    intro ξ hW0
    have hhon : honOf d P.T ξ m = none := by rw [hon_of_supp _ d P.T c1 g1 ξ hI hW0 m hT, hm]; rfl
    unfold Psi
    congr 1; funext ρ
    rw [KC_toG_sign_none d P.T all m k rem srem (memOf c1) ρ _ ξ hhon, KC_ins_dead d P.T ξ _ _ _ m hhon]
  | hidden x =>
    have hsl : signLookup m c1 = .fresh x c1 := by unfold signLookup; rw [hm]
    rw [hsl]
    simp only [sgCont]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hc2 : ∀ g, LzInv d P.T (freshUpd m x g c1) g1 := by
      intro g
      refine ⟨fun m' hU y => ?_, fun m' x' hx' => ?_, fun m' hU a hA => ?_⟩
      · by_cases h : m' = m
        · subst h; simp [freshUpd, MState.isU] at hU
        · exact hI.ucache m' (by simpa [freshUpd, Function.update_of_ne h] using hU) y
      · by_cases h : m' = m
        · subst h
          have : x' = x := by simpa [freshUpd, MState.hon] using hx'.symm
          subst this
          exact hI.honc m' x' (by rw [hm]; rfl)
        · exact hI.honc m' x' (by simpa [freshUpd, Function.update_of_ne h] using hx')
      · by_cases h : m' = m
        · subst h
          have hh : ((freshUpd m' x g c1).mst m').hon = (c1.mst m').hon := by
            simp [freshUpd, hm, MState.hon]
          rw [hh]
          exact hI.cons m' hT a ⟨hA.1, fun x' hx' => hA.2 x' (by rw [hh]; exact hx')⟩
        · have hh : (freshUpd m x g c1).mst m' = c1.mst m' := by simp [freshUpd, Function.update_of_ne h]
          rw [hh] at hU ⊢
          exact hI.cons m' hU a ⟨hA.1, fun x' hx' => hA.2 x' (by rw [hh]; exact hx')⟩
    have hW : ∀ g ξ, wAll P.accProb (freshUpd m x g c1) g1 ξ = wAll P.accProb c1 g1 ξ := by
      intro g ξ
      unfold wAll
      refine Finset.prod_congr rfl fun m' _ => ?_
      by_cases h : m' = m
      · subst h
        exact wMsg_congr2 _ _ _ _ _ _ _ (by simp [freshUpd, hm, MState.isU])
          (by simp [freshUpd, hm, MState.hon]) (fun _ => rfl) rfl
      · exact wMsg_congr _ _ _ _ _ _ _ (by simp [freshUpd, Function.update_of_ne h]) (fun _ => rfl) rfl
    simp_rw [fun g => IH (some (x, g)) (freshUpd m x g c1) g1 n' (hc2 g) (by omega), hW]
    rw [ev_sum]
    simp_rw [ev_const_mul]
    apply sum_congr_supp
    intro ξ hW0
    have hhon : honOf d P.T ξ m = some x := by rw [hon_of_supp _ d P.T c1 g1 ξ hI hW0 m hT, hm]; rfl
    have hmem : memOf c1 (x, m) = none := by simp [memOf, hm, MState.hon, MState.dig]
    unfold Psi
    rw [ev_sampleList_succ]
    congr 1; funext g; congr 1; funext ρ
    rw [KC_toG_sign_pop d P.T all m k rem srem (memOf c1) g ρ _ ξ x hhon hmem]
    have hd : doneSet (freshUpd m x g c1) = insert m (doneSet c1) := by
      ext m'
      rw [mem_doneSet, Finset.mem_insert, mem_doneSet]
      by_cases h : m' = m
      · subst h; simp [freshUpd, MState.isDone]
      · simp only [freshUpd, Function.update_of_ne h, h, false_or]
    have hmo : memOf (freshUpd m x g c1) = Function.update (memOf c1) (x, m) (some g) :=
      memOf_honUpd c1 m x g _ (by rw [hm]; rfl) rfl rfl _ _ _
    rw [hd, hmo]
    rfl
  | earlyHit x g kk =>
    have hsl : signLookup m c1 = .fin (some (x, g))
        { c1 with mst := Function.update c1.mst m (.signedEarly x g kk), sd := g :: c1.sd } := by
      unfold signLookup; rw [hm]
    rw [hsl]
    apply hclosed x g _ _ (by rw [hm]; rfl) (by rw [hm]; rfl) (by rw [hm]; rfl)
    refine ⟨rfl, rfl, fun m' => ?_⟩
    by_cases h : m' = m
    · subst h; simp [hm, MState.isU, MState.hon, MState.dig, MState.isDone]
    · simp [Function.update_of_ne h]
  | signedFresh x g =>
    have hsl : signLookup m c1 = .fin (some (x, g)) c1 := by unfold signLookup; rw [hm]
    rw [hsl]
    exact hclosed x g c1 hview_refl (by rw [hm]; rfl) (by rw [hm]; rfl) (by rw [hm]; rfl)
  | signedEarly x g kk =>
    have hsl : signLookup m c1 = .fin (some (x, g)) c1 := by unfold signLookup; rw [hm]
    rw [hsl]
    exact hclosed x g c1 hview_refl (by rw [hm]; rfl) (by rw [hm]; rfl) (by rw [hm]; rfl)

/-! #### The touch step and the main induction -/

theorem touch_view (m : Msg) (c : Core G Msg D) (g : Msg → G) (hI : LzInv d P.T c g)
    (c1 : Core G Msg D) (hc1 : c1 ∈ support (touch P m c)) :
    c1.early = c.early ∧ doneSet c1 = doneSet c ∧ memOf c1 = memOf c ∧ (c1.mst m).isU = false := by
  cases hU : (c.mst m).isU
  · rw [touch_touched P m c hU] at hc1
    simp only [support_pure, Set.mem_singleton_iff] at hc1
    subst hc1; exact ⟨rfl, rfl, rfl, hU⟩
  · rw [touch_untouched P m c hU] at hc1
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hc1
    obtain ⟨r0, -, w, hw, rfl⟩ := hc1
    obtain ⟨h1, -, h3, -, -⟩ := walk_support P m r0 P.T 0 c.cache
      (by intro y v hv; rw [hI.ucache m hU y] at hv; cases hv) w hw
    have hum := mst_eq_untouched hU
    refine ⟨rfl, ?_, ?_, touchCore_isU c m w⟩
    · ext m'
      rw [mem_doneSet, mem_doneSet]
      by_cases h : m' = m
      · subst h; rw [touchCore_isDone, hum]; rfl
      · simp only [touchCore, Function.update_of_ne h]
    · funext z
      obtain ⟨z1, z2⟩ := z
      by_cases h : z2 = m
      · subst h
        have hcz : memOf c (z1, z2) = none := by
          simp [memOf, hum, MState.hon, hI.ucache z2 hU z1]
        rw [hcz]
        unfold memOf
        simp only [touchCore_hon, touchCore_dig]
        split_ifs
        · rfl
        · show (w.2 (z1, z2)).join = none
          cases hw2 : w.2 (z1, z2) with
          | none => rfl
          | some v => rw [h3 z1 v hw2]; rfl
      · have hmst : (touchCore c m w).mst z2 = c.mst z2 := Function.update_of_ne h _ _
        unfold memOf
        dsimp only
        rw [hmst]
        show (if (c.mst z2).hon = some z1 then (c.mst z2).dig else (w.2 (z1, z2)).join) = _
        rw [h1 (z1, z2) h]

theorem touch_rep (hline : ∀ r i, P.line r i = r + i • d)
    (hr0 : ∀ r, Pr[= r | P.r0Dist] = (Fintype.card G : ℝ≥0∞)⁻¹) (m : Msg) (c : Core G Msg D)
    (g : Msg → G) (hI : LzInv d P.T c g) (X : Core G Msg D → ℝ≥0∞) (Y : (Msg → Smp G (Ans 1)) → ℝ≥0∞)
    (hX : ∀ c1 ∈ support (touch P m c), ∀ g1, LzInv d P.T c1 g1 →
      X c1 = ∑ ξ, wAll P.accProb c1 g1 ξ * Y ξ) :
    expectedValue (touch P m c) X = ∑ ξ, wAll P.accProb c g ξ * Y ξ := by
  cases hU : (c.mst m).isU
  · rw [touch_touched P m c hU, expectedValue_pure]
    exact hX c (by rw [touch_touched P m c hU]; simp) g hI
  · have hmem : ∀ r0, r0 ∈ support P.r0Dist → ∀ w ∈ support (walk P m r0 P.T 0 c.cache),
        touchCore c m w ∈ support (touch P m c) := by
      intro r0 hr w hw
      rw [touch_untouched P m c hU, mem_support_bind_iff]
      refine ⟨r0, hr, ?_⟩
      rw [mem_support_bind_iff]
      exact ⟨w, hw, by simp⟩
    rw [touch_untouched P m c hU, expectedValue_bind]
    rw [expectedValue_congr_of_support (h := fun r0 => ∑ ξ, expectedValue (walk P m r0 P.T 0 c.cache)
      (fun w => wAll P.accProb (touchCore c m w) (Function.update g m r0) ξ) * Y ξ)]
    · rw [ev_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [expectedValue_mul_const, touch_ev P hr0 m c g hU (hI.ucache m hU) ξ]
    · intro r0 hr
      rw [expectedValue_bind]
      simp only [expectedValue_pure]
      rw [expectedValue_congr_of_support
        (h := fun w => ∑ ξ, wAll P.accProb (touchCore c m w) (Function.update g m r0) ξ * Y ξ)]
      · rw [ev_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [expectedValue_mul_const]
      · intro w hw
        exact hX _ (hmem r0 hr w hw) _ (touch_inv P d hline m c g hI hU r0 w hw)

theorem rep_other (k : Adv G Msg D) (rem srem : ℕ) (IH : RepAt F P d all k rem srem) :
    RepAt F P d all (.other k) (rem + 1) srem := by
  intro c g n hI hn
  rw [ev_run_other]
  have h : ∀ b, expectedValue (run P k rem srem ⟨{ c with otherBad := c.otherBad || b }, [], []⟩)
      (fun s => F s.core.early.length) = ∑ ξ, wAll P.accProb c g ξ * Psi F P d all k rem srem c n ξ :=
    fun b => IH { c with otherBad := c.otherBad || b } g n ⟨hI.1, hI.2, hI.3⟩ (by omega)
  simp_rw [h]
  rw [ev_const]
  rfl

include hall in
/-- **Lazy = eager** (EXT-10 §3.4 steps 1–3): for every adversary and every lazy state with a ghost
    start map satisfying `LzInv`, the law of the early-hit count of `R97.run` (both streams empty) is
    the stream average of the conditional-weight average of `c.early.length + Kc(toG …)`. -/
theorem main_rep (hline : ∀ r i, P.line r i = r + i • d)
    (hr0 : ∀ r, Pr[= r | P.r0Dist] = (Fintype.card G : ℝ≥0∞)⁻¹) :
    ∀ (adv : Adv G Msg D) (rem srem : ℕ), RepAt F P d all adv rem srem := by
  intro adv
  induction adv with
  | done =>
    intro rem srem
    exact rep_terminal F P d all _ rem srem (fun _ _ => toG_done _ _ _ _ _) (fun _ => rfl)
  | hq r m k ih =>
    intro rem srem
    cases rem with
    | zero => exact rep_terminal F P d all _ 0 srem (fun _ _ => toG_hq_zero _ _ _ _ _ _ _) (fun _ => rfl)
    | succ rem =>
      intro c g n hI hn
      rw [ev_run_hq]
      apply touch_rep P d hline hr0 m c g hI
      intro c1 hc1 g1 hI1
      obtain ⟨he, hd, hmo, hT⟩ := touch_view P d m c g hI c1 hc1
      rw [hq_post F P d all hall r m k rem srem (fun a => ih a rem srem) c1 g1 n hI1 hT hn]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [Psi_congr F P d all _ _ _ c c1 n ξ (by rw [he]) hd hmo]
  | sign m k ih =>
    intro rem srem
    cases rem with
    | zero =>
      exact rep_terminal F P d all _ 0 srem (fun _ _ => toG_sign_zero _ _ _ _ _ _ _ (Or.inl rfl))
        (fun _ => rfl)
    | succ rem =>
      cases srem with
      | zero =>
        exact rep_terminal F P d all _ (rem + 1) 0 (fun _ _ => toG_sign_zero _ _ _ _ _ _ _ (Or.inr rfl))
          (fun _ => rfl)
      | succ srem =>
        intro c g n hI hn
        rw [ev_run_sign]
        apply touch_rep P d hline hr0 m c g hI
        intro c1 hc1 g1 hI1
        obtain ⟨he, hd, hmo, hT⟩ := touch_view P d m c g hI c1 hc1
        rw [sign_post F P d all hall m k rem srem (fun a => ih a rem srem) c1 g1 n hI1 hT hn]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [Psi_congr F P d all _ _ _ c c1 n ξ (by rw [he]) hd hmo]
  | other k ih =>
    intro rem srem
    cases rem with
    | zero => exact rep_terminal F P d all _ 0 srem (fun _ _ => toG_other_zero _ _ _ _ _) (fun _ => rfl)
    | succ rem => exact rep_other F P d all k rem srem (ih rem srem)

end Rep

end ShrincsGolfCandidate.Bgs4.Ext2899.R97.DetFM
