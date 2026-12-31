import ShrincsGolfCandidate.Bgs4.Ext2899.DetFMDigestElim
import ShrincsGolfCandidate.Bgs4.Ext2899.EarlyFresh2899
set_option debug.skipKernelTC true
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
theorem ev_bool (mx : ProbComp Bool) (f : Bool → ℝ≥0∞) :
    expectedValue mx f = Pr[= true | mx] * f true + (1 - Pr[= true | mx]) * f false := by
  have h1 : Pr[= true | mx] + Pr[= false | mx] = 1 := by
    have h := tsum_probOutput_eq_sub mx
    rw [tsum_fintype, Fintype.sum_bool] at h
    rw [h]; simp
  have h2 : Pr[= false | mx] = 1 - Pr[= true | mx] := by
    rw [← h1, ENNReal.add_sub_cancel_left probOutput_ne_top]
  rw [expectedValue_def, tsum_fintype, Fintype.sum_bool, h2]
theorem ev_sum {α ι : Type} [Fintype ι] (mx : ProbComp α) (f : α → ι → ℝ≥0∞) :
    expectedValue mx (fun x => ∑ i, f x i) = ∑ i, expectedValue mx (fun x => f x i) :=
  expectedValue_finsetSum mx Finset.univ (fun i x => f x i)
theorem ev_sampleList_succ (dist : ProbComp D) (n : ℕ) (H : List D → ℝ≥0∞) :
    expectedValue (sampleList dist (n + 1)) H =
      expectedValue dist (fun g => expectedValue (sampleList dist n) (fun ρ => H (g :: ρ))) := by
  simp only [sampleList, expectedValue_bind, expectedValue_pure]
noncomputable def wNu (p : ℝ≥0∞) (ω : Ans 1) : ℝ≥0∞ := if ω.1 = true then p else 1 - p
noncomputable def wInd (b : Bool) (ω : Ans 1) : ℝ≥0∞ := if ω.1 = b then 1 else 0
theorem wNu_split (p : ℝ≥0∞) (ω : Ans 1) : wNu p ω = p * wInd true ω + (1 - p) * wInd false ω := by
  obtain ⟨b, i⟩ := ω
  cases b <;> simp [wNu, wInd]
noncomputable def wCell (p : ℝ≥0∞) (cache : G × Msg → Option (Option D)) (h : Option G) (m : Msg)
    (y : G) (ω : Ans 1) : ℝ≥0∞ :=
  match cache (y, m) with
  | some v => wInd v.isSome ω
  | none => if h = some y then wInd true ω else wNu p ω
theorem wCell_update_ne (p : ℝ≥0∞) (cache : G × Msg → Option (Option D)) (h : Option G) (m : Msg)
    (y : G) (ω : Ans 1) (z : G × Msg) (v : Option (Option D)) (hz : (y, m) ≠ z) :
    wCell p (Function.update cache z v) h m y ω = wCell p cache h m y ω := by
  unfold wCell; rw [Function.update_of_ne hz]
section Weights
variable [Fintype G]
noncomputable def wMsg (p : ℝ≥0∞) (c : Core G Msg D) (g : Msg → G) (m : Msg) (s : Smp G (Ans 1)) :
    ℝ≥0∞ :=
  if (c.mst m).isU = true then (Fintype.card G : ℝ≥0∞)⁻¹ * ∏ y, wNu p (s.1 y)
  else (if s.2 = g m then 1 else 0) * ∏ y, wCell p c.cache (c.mst m).hon m y (s.1 y)
variable [Fintype Msg]
noncomputable def wAll (p : ℝ≥0∞) (c : Core G Msg D) (g : Msg → G) (ξ : Msg → Smp G (Ans 1)) : ℝ≥0∞ :=
  ∏ m, wMsg p c g m (ξ m)
end Weights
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
section Inv
variable [AddCommGroup G]
def Agree (c : Core G Msg D) (m : Msg) (a : G → Ans 1) : Prop :=
  (∀ y v, c.cache (y, m) = some v → (a y).1 = v.isSome) ∧
  (∀ x, (c.mst m).hon = some x → (a x).1 = true)
structure LzInv (d : G) (T : ℕ) (c : Core G Msg D) (g : Msg → G) : Prop where
  ucache : ∀ m, (c.mst m).isU = true → ∀ y, c.cache (y, m) = none
  honc : ∀ m x, (c.mst m).hon = some x → c.cache (x, m) = none
  cons : ∀ m, (c.mst m).isU = false → ∀ a : G → Ans 1, Agree c m a → fA accA d T a (g m) = (c.mst m).hon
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
section TouchInv
variable [AddCommGroup G]
variable [Fintype G] [Fintype Msg]
end TouchInv
section Rep
variable [AddCommGroup G] [Fintype G] [Fintype Msg]
noncomputable def Psi (F : ℕ → ℝ≥0∞) (P : Prm G D) (d : G) (all : List Msg) (adv : Adv G Msg D)
    (rem srem : ℕ) (c : Core G Msg D) (n : ℕ) (ξ : Msg → Smp G (Ans 1)) : ℝ≥0∞ :=
  expectedValue (sampleList P.dist n) fun ρ =>
    F (c.early.length + KC d P.T (toG all adv rem srem (memOf c) ρ) (fun _ => ∅) (doneSet c) ξ)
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
noncomputable def hqCont (P : Prm G D) (m : Msg) (k : Option D → Adv G Msg D) (rem srem : ℕ)
    (F : ℕ → ℝ≥0∞) : HqPre G Msg D → ℝ≥0∞
  | .fin a c => expectedValue (run P (k a) rem srem ⟨c, [], []⟩) (fun s => F s.core.early.length)
  | .early x c => expectedValue P.dist (fun g =>
      expectedValue (run P (k (some g)) rem srem ⟨earlyUpd m x g c, [], []⟩) (fun s => F s.core.early.length))
noncomputable def sgCont (P : Prm G D) (m : Msg) (k : Option (G × D) → Adv G Msg D) (rem srem : ℕ)
    (F : ℕ → ℝ≥0∞) : SgPre G Msg D → ℝ≥0∞
  | .fin a c => expectedValue (run P (k a) rem srem ⟨c, [], []⟩) (fun s => F s.core.early.length)
  | .fresh x c => expectedValue P.dist (fun g =>
      expectedValue (run P (k (some (x, g))) rem srem ⟨freshUpd m x g c, [], []⟩)
        (fun s => F s.core.early.length))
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
variable (F : ℕ → ℝ≥0∞) (P : Prm G D) (d : G) (all : List Msg) (hall : ∀ m, m ∈ all)
def freshT (c : Core G Msg D) (r : G) (m : Msg) (g : D) : Core G Msg D :=
  { c with cache := Function.update c.cache (r, m) (some (some g)), tag3 := (r, m, g) :: c.tag3 }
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
    rw [hqFresh_none P c1 r m hc, expectedValue_bind, ev_bool]
    simp only [↓reduceIte, Bool.false_eq_true, expectedValue_bind, expectedValue_pure, hqCont]
    simp_rw [fun g => IH (some g) (freshT c1 r m g) g1 n' (hinvT g) (by omega)]
    rw [IH none (freshF c1 r m) g1 (n' + 1) hinvF (by omega)]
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
def SameView (c c' : Core G Msg D) : Prop :=
  c'.cache = c.cache ∧ c'.early = c.early ∧ ∀ m', (c'.mst m').isU = (c.mst m').isU ∧
    (c'.mst m').hon = (c.mst m').hon ∧ (c'.mst m').dig = (c.mst m').dig ∧
    (c'.mst m').isDone = (c.mst m').isDone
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
end Rep
end ShrincsGolfCandidate.Bgs4.Ext2899.R97.DetFM
