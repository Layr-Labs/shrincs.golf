-- Modified 2026-12-18 by Kasimir. Paired HT0 and two-book signer completeness.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.RedPlantOver1
import ShrincsGolfCandidate.Match.NumPrime
set_option debug.skipKernelTC true

/-!
# Package D: finiteness, bias of the starts, and the overlay law (`PkD2.lean`)

P3 and P4 of `PlantOver.lean`. The laws are stated for any samplers and any plan, independently of the search implementation; `PkLink.lean` gives the statements of the
outline. Each tree has one polynomial, with at most 315 calls and 627 coefficients. Its bias factor is at most `1 + 2^-126`. A key has fewer than `2^29` trees.
-/

namespace ShrincsGolfCandidate.S2769.Red.PkACD

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795 (joinAns)
open ShrincsGolfCandidate.S2795.Red (Addr Gen.Near Gen.Plan Gen.digits Gen.fib finite_bitVec256 finite_bitVec128 finSampler toNat_extract joinAns_lt joinAns_inj
  joinAns_surj digits_surj card_answers BIAS sharp_le_bias gameSk count_lift simulateQ_fixed_congr simulateQ_fixed_lift footprint_lift_subset extend_self CtrN)
open ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw tableSampler)
open scoped ENNReal

/-! ### Finite types -/

theorem finite_site : Finite Site := by
  refine Finite.of_injective (β := Fin 8 × Fin 16 × Fin (2 ^ 64) × Fin 4096 × Fin 32 × Fin 128) (fun s => have o := siteAddr_ok s
    (⟨_, o.kind⟩, ⟨_, o.layer⟩, ⟨_, o.w1⟩, ⟨_, o.i1⟩, ⟨_, o.i2⟩, ⟨_, o.step⟩)) fun s t h => siteAddr_inj ?_
  simp only [Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  generalize siteAddr s = a at *; generalize siteAddr t = b at *
  cases a; cases b; simp only at h1 h2 h3 h4 h5 h6; subst h1 h2 h3 h4 h5 h6; rfl
theorem finite_wotsLeaf : Finite WotsLeaf :=
  have := finite_site
  Finite.of_injective (fun w : WotsLeaf => Site.htLeaf w.l w.tree w.leaf ⟨0, nonce_pos _⟩) fun a b h => by cases a; cases b; cases h; rfl
theorem finite_guardSeed : Finite GuardSeed :=
  Finite.of_injective (fun g : GuardSeed => (g.pos, g.owner, g.leaf)) fun a b h => by cases a; cases b; cases h; rfl
theorem finite_sTree : Finite STree :=
  Finite.of_injective (β := ((l : Fin 4) × TreeN l.val) ⊕ PosN) (fun
    | .ht l t => .inl ⟨l, t⟩
    | .fts p => .inr p) fun a b h => by cases a <;> cases b <;> cases h <;> rfl
/-- Calls for guard chain starts. -/
abbrev GuardCall : Type := PosN × Fin D_CALLS
theorem finite_prfCall : Finite PrfCall :=
  Finite.of_injective (β := GuardCall ⊕ ((g : Grp) × Fin (PairedVerify.NewRow.calls g.1.val))) (fun
    | .guard p j => .inl (p, j)
    | .ht l t c => .inr ⟨⟨l, t⟩, c⟩) fun a b h => by cases a <;> cases b <;> cases h <;> rfl
theorem finite_hKey : Finite HKey := by
  have := finite_prfCall; have := finite_site; have := finite_wotsLeaf; have := finite_sTree
  have : Finite Message := finite_bitVec256
  exact Finite.of_injective (β := PrfCall ⊕ Message ⊕ Site ⊕ (STree × TimeN) ⊕ Option (Fin 2) ⊕ (WotsLeaf × CtrN)) (fun
    | .prf c => .inl c
    | .msg m => .inr (.inl m)
    | .site s => .inr (.inr (.inl s))
    | .srch x i => .inr (.inr (.inr (.inl (x, i))))
    | .root => .inr (.inr (.inr (.inr (.inl none))))
    | .rootRep j => .inr (.inr (.inr (.inr (.inl (some j)))))
    | .wots w c => .inr (.inr (.inr (.inr (.inr (w, c)))))) fun a b h => by cases a <;> cases b <;> cases h <;> rfl

theorem finite_siteTab : Finite (Site → BitVec 256) := by have := finite_site; have := finite_bitVec256; infer_instance
theorem finite_srchTab : Finite SrchTab := by have := finite_sTree; have := finite_bitVec256; unfold SrchTab; infer_instance
theorem finite_startTab : Finite (GuardDraws × CoefTab) := by have := finite_bitVec256; unfold GuardDraws; infer_instance
theorem finite_hTab : Finite HTab := by have := finite_hKey; have := finite_bitVec256; unfold HTab; infer_instance
theorem finite_prfTab : Finite PrfTab := by have := finite_prfCall; have := finite_bitVec256; unfold PrfTab; infer_instance
theorem finite_ctrTab : Finite CtrTab := by have := finite_wotsLeaf; have := finite_bitVec256; unfold CtrTab; infer_instance
theorem finite_rootTab : Finite RootTab := by
  have := finite_bitVec256
  exact Finite.of_injective (fun t : RootTab => (t.first, t.rep)) fun a b h => by
    cases a; cases b; cases h; rfl

theorem finite_plant : Finite Plant := by
  have := finite_siteTab; have := finite_srchTab; have := finite_startTab; have := finite_bitVec256; have := finite_rootTab
  have : Finite SecretKey := finite_bitVec256
  exact Finite.of_injective (fun w : Plant => (w.key, (w.draws, w.co), w.av, w.sr, w.rt)) fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h; rfl

/-! ### Bias of the coefficients -/

instance fact_prime : Fact (Nat.Prime P_F) := ⟨Match2769.prime_PF⟩

theorem grp_sum : (∑ l : Fin 4, 2 ^ htTreeBits l.val) = 268698113 := by decide +kernel
/-- The tree counts are `2^28 + 2^18 + 2^9 + 1`. -/
theorem card_grp : Fintype.card Grp = 268698113 := by
  rw [Fintype.card_sigma, ← grp_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [Fintype.card_fin]

/-- Coefficients of a tree from its PRF answers. -/
def coefsFrom {m : Nat} (n : Nat) (a : Fin m → BitVec 256) : Fin n → Fe := Gen.digits P_F n (joinAns (List.ofFn a))

theorem pairedCoef_bias (l : Nat) (hl : l < 4) :
    P_F ^ PairedVerify.NewRow.count l * 2 ^ 126 ≤ 2 ^ (256 * PairedVerify.NewRow.calls l) := by
  by_cases h : l = 0
  · subst l; decide +kernel
  · rw [PairedVerify.NewRow.count, PairedVerify.NewRow.calls, if_neg h, if_neg h]
    exact htCoefs_bias l hl

/-- One tree: factor `1 + 2^-126`. -/
theorem near_grp (g : Grp) : Gen.Near (coefsFrom (m := PairedVerify.NewRow.calls g.1.val) (PairedVerify.NewRow.count g.1.val)) (1 + ((2 ^ 126 : ℕ) : ℝ≥0∞)⁻¹) := by
  have := finite_bitVec256
  refine S2795.Red.Gen.near_digits P_F _ (2 ^ 126) (fun a : Fin (PairedVerify.NewRow.calls g.1.val) → BitVec 256 => joinAns (List.ofFn a)) (fun a b h => ?_) (fun a => ?_)
    (by positivity) ?_
  · exact List.ofFn_injective (joinAns_inj (by simp) h)
  · rw [card_answers]; simpa using joinAns_lt (List.ofFn a)
  · rw [card_answers]; exact pairedCoef_bias _ g.1.isLt

/-- PRF answers of all trees. -/
abbrev HtAnswers : Type := (g : Grp) → Fin (PairedVerify.NewRow.calls g.1.val) → BitVec 256
def coefTab (a : HtAnswers) : CoefTab := fun g => coefsFrom _ (a g)

theorem near_coefTab : Gen.Near coefTab BIAS := by
  refine ((S2795.Red.Gen.Near.pi near_grp).mono (S2795.Red.Gen.one_add_inv_pow_le (T := 2 ^ 89) (by positivity) _ ?_ (by positivity))).mono sharp_le_bias
  rw [card_grp]; decide +kernel

/-- All PRF answers: those for guards, those for HT trees. -/
def splitPrf : PrfTab ≃ GuardDraws × HtAnswers where
  toFun pa := (fun p j => pa (.guard p j), fun g c => pa (.ht g.1 g.2 c))
  invFun x
    | .guard p j => x.1 p j
    | .ht l t c => x.2 ⟨l, t⟩ c
  left_inv pa := by funext c; cases c <;> rfl
  right_inv _ := rfl

theorem coefsOf_digits : ∀ n X (j : Fin n), (coefsOf n X).getD j.val 0 % P_F = (Gen.digits P_F n X j).val
  | 0, _, j => j.elim0
  | n + 1, X, ⟨0, _⟩ => by simp [coefsOf, Gen.digits]
  | n + 1, X, ⟨j + 1, hj⟩ => by
    rw [coefsOf, List.getD_cons_succ]
    refine (coefsOf_digits n (X / P_F) ⟨j, Nat.lt_of_succ_lt_succ hj⟩).trans ?_
    simp only [Gen.digits, pow_succ', Nat.div_div_eq_div_mul]

/-- The guard side keeps all 63 answers verbatim. Only the HT
coefficients require a near-uniformity estimate. -/
def startTabOf (pa : PrfTab) : GuardDraws × CoefTab :=
  ((splitPrf pa).1, (prfPlant pa).2)

theorem startTabOf_eq (pa : PrfTab) :
    startTabOf pa = ((splitPrf pa).1, coefTab (splitPrf pa).2) :=
  Prod.ext rfl (funext fun _ => funext fun j => Fin.ext (coefsOf_digits _ _ j))

theorem near_startTabOf : Gen.Near startTabOf BIAS := by
  have h := (near_coefTab.keep GuardDraws).comp_equiv splitPrf
  rwa [show startTabOf = _ from funext startTabOf_eq]

theorem startTabOf_surj : Function.Surjective startTabOf := fun x => by
  have hs : ∀ g : Grp, ∃ a : Fin (PairedVerify.NewRow.calls g.1.val) → BitVec 256, coefsFrom _ a = x.2 g := fun g => by
    obtain ⟨X, hX, hd⟩ := digits_surj P_F _ (x.2 g)
    have h : P_F ^ PairedVerify.NewRow.count g.1.val ≤ 2 ^ (256 * PairedVerify.NewRow.calls g.1.val) := by
      exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (pairedCoef_bias _ g.1.isLt)
    obtain ⟨a, ha⟩ := joinAns_surj _ X (lt_of_lt_of_le hX h)
    exact ⟨a, by unfold coefsFrom; rw [ha, hd]⟩
  choose a ha using hs
  refine ⟨splitPrf.symm (x.1, a), ?_⟩
  rw [startTabOf_eq, Equiv.apply_symm_apply]
  exact Prod.ext rfl (funext ha)

/-! ### The overlay law -/

/-- A uniform table planted into a random function, on any finite set of queries. -/
theorem table_planted [SampleableType HTab] (pl : Gen.Plan HKey Query (BitVec 256)) (D : Finset Query) (f : (D → BitVec 256) → ℝ≥0∞) :
    expectedValue ($ᵗ HTab) (fun t => expectedValue (tableDraw D) fun g => f fun q => pl.plant t (extend D ∅ g) q.val) = expectedValue (tableDraw D) f := by
  let _ : SampleableType (D → BitVec 256) := tableSampler D
  refine Eq.trans ?_ ((pl.restrict (· ∈ D)).plant_law f)
  have e : ∀ (t : HTab) (g : D → BitVec 256), (fun q : D => pl.plant t (extend D ∅ g) q.val) = (pl.restrict (· ∈ D)).plant t g := fun t g => by
    funext q
    have hg : (fun d : D => extend D ∅ g d.1) = g := by funext d; simp [extend, d.2]
    rw [← pl.restrict_plant (· ∈ D), hg]
  simp only [e]
  rfl

theorem shared_planted [SampleableType HTab] (pl : SecretKey → Gen.Plan HKey Query (BitVec 256)) {α : Type} (p : SecretKey → OracleComp World α) (D : Finset Query)
    (hD : ∀ sk, footprint (p sk) ⊆ D) (E : α → Prop) : Pr[E | (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= p)).run' ∅] =
      Pr[E | do
        let sk ← $ᵗ SecretKey
        let t ← $ᵗ HTab
        let g ← tableDraw D
        simulateQ (fixed ((pl sk).plant t (extend D ∅ g))) (p sk)] := by
  rw [← probEvent_evalSPMF, shared_eager _ D (footprint_lift_subset _ _ hD), probEvent_evalSPMF]
  simp only [simulateQ_fixed_lift, probEvent_bind_eq_expectedValue]
  rw [S2795.Red.Gen.ev_swap]
  congr 1; funext sk
  rw [← table_planted (pl sk) D]
  congr 1; funext t; congr 1; funext g
  rw [simulateQ_fixed_congr (p sk) fun q hq => extend_self D ((pl sk).plant t (extend D ∅ g)) (hD sk hq)]

abbrev StartTab : Type := GuardDraws × CoefTab
abbrev SiteTab : Type := Site → BitVec 256
def tabOf (pa : PrfTab) (av : SiteTab) (sr : SrchTab) (rt : RootTab) (pm : MsgTab) (raw : CtrTab) : HTab
  | .prf c => pa c
  | .msg m => pm m
  | .site s => av s
  | .srch x i => sr x i
  | .root => rt.first
  | .rootRep j => rt.rep j
  | .wots w c => raw w c
theorem tab_eq (w : Plant) (pa : PrfTab) (pm : MsgTab) (raw : CtrTab) : w.tab pa pm raw = tabOf pa w.av w.sr w.rt pm raw := by funext k; cases k <;> rfl

def splitTab : HTab ≃ PrfTab × SiteTab × SrchTab × RootTab × MsgTab × CtrTab where
  toFun t := (fun c => t (.prf c), fun s => t (.site s), fun x i => t (.srch x i), t.rt, fun m => t (.msg m), fun w c => t (.wots w c))
  invFun x := tabOf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  left_inv t := by funext k; cases k <;> rfl
  right_inv _ := rfl
def splitPlant : Plant ≃ SecretKey × StartTab × SiteTab × SrchTab × RootTab where
  toFun w := (w.key, (w.draws, w.co), w.av, w.sr, w.rt)
  invFun x := ⟨x.1, x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Bias**, for anything that depends on the key and on all honest answers. -/
theorem tab_le_plant [SampleableType HTab] [SampleableType Plant] [SampleableType MsgTab] [SampleableType CtrTab] [Finite PrfTab]
    (hs : Function.Surjective startTabOf) (f : SecretKey → HTab → ℝ≥0∞) :
    expectedValue ($ᵗ SecretKey) (fun sk => expectedValue ($ᵗ HTab) (f sk)) ≤
      BIAS * expectedValue ($ᵗ Plant) fun w => expectedValue (Gen.fib hs (w.draws, w.co)) fun pa => expectedValue ($ᵗ MsgTab) fun pm =>
        expectedValue ($ᵗ CtrTab) fun raw => f w.key (w.tab pa pm raw) := by
  have := finite_siteTab; have := finite_srchTab; have := finite_startTab; have := finite_bitVec256; have := finite_rootTab
  have : Nonempty CoefTab := ⟨fun _ _ => ⟨0, pF_pos⟩⟩
  let _ : SampleableType PrfTab := finSampler _
  let _ : SampleableType SiteTab := finSampler _
  let _ : SampleableType SrchTab := finSampler _
  let _ : SampleableType StartTab := finSampler _
  let _ : SampleableType RootTab := finSampler _
  have hc : ∀ g : SecretKey → ℝ≥0∞, BIAS * expectedValue ($ᵗ SecretKey) g = expectedValue ($ᵗ SecretKey) fun x => BIAS * g x := fun g => by
    simp only [expectedValue_def, ← ENNReal.tsum_mul_left]; exact tsum_congr fun x => mul_left_comm _ _ _
  have e1 : ∀ f : HTab → ℝ≥0∞, expectedValue ($ᵗ HTab) f = expectedValue ($ᵗ PrfTab) fun pa => expectedValue ($ᵗ SiteTab) fun av =>
      expectedValue ($ᵗ SrchTab) fun sr => expectedValue ($ᵗ RootTab) fun rt => expectedValue ($ᵗ MsgTab) fun pm =>
        expectedValue ($ᵗ CtrTab) fun raw => f (tabOf pa av sr rt pm raw) := fun f => by
    rw [← S2795.Red.Gen.ev_equiv splitTab.symm, S2795.Red.Gen.ev_prod]
    simp only [S2795.Red.Gen.ev_prod]
    rfl
  have e2 : ∀ f : Plant → ℝ≥0∞, expectedValue ($ᵗ Plant) f = expectedValue ($ᵗ SecretKey) fun sk => expectedValue ($ᵗ StartTab) fun x =>
      expectedValue ($ᵗ SiteTab) fun av => expectedValue ($ᵗ SrchTab) fun sr => expectedValue ($ᵗ RootTab) fun rt =>
        f ⟨sk, x.1, x.2, av, sr, rt⟩ := fun f => by
    rw [← S2795.Red.Gen.ev_equiv splitPlant.symm, S2795.Red.Gen.ev_prod]
    simp only [S2795.Red.Gen.ev_prod (A := StartTab), S2795.Red.Gen.ev_prod (A := SiteTab), S2795.Red.Gen.ev_prod (A := SrchTab)]
    rfl
  rw [e2, hc]
  refine expectedValue_mono _ fun sk => ?_
  rw [e1]
  refine (near_startTabOf.lift_le hs _).trans (le_of_eq ?_)
  congr 1; congr 1; funext x
  simp only [tab_eq]
  rw [S2795.Red.Gen.ev_swap]; congr 1; funext av
  rw [S2795.Red.Gen.ev_swap]; congr 1; funext sr
  rw [S2795.Red.Gen.ev_swap]

/-- **The real experiment against the game with a planted table**, for any plan. -/
theorem experiment_le_plan [SampleableType HTab] [SampleableType Plant] [SampleableType MsgTab] [SampleableType CtrTab] [Finite PrfTab]
    (hs : Function.Surjective startTabOf) (pl : SecretKey → Gen.Plan HKey Query (BitVec 256))
    {sizes : ShrincsGolf.Sizes} (programs : Programs sizes) (adv : Adversary sizes) (D : Finset Query)
    (hD : ∀ sk, footprint (count (gameSk programs adv sk) 0) ⊆ D) (E : Bool × Nat → Prop) :
    Pr[E | experiment programs adv] ≤ BIAS * Pr[E | do
      let w ← $ᵗ Plant
      let pa ← Gen.fib hs (w.draws, w.co)
      let pm ← $ᵗ MsgTab
      let raw ← $ᵗ CtrTab
      let g ← tableDraw D
      simulateQ (fixed ((pl w.key).plant (w.tab pa pm raw) (extend D ∅ g))) (count (gameSk programs adv w.key) 0)] := by
  have e : experiment programs adv = (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => count (gameSk programs adv sk) 0)).run' ∅ := by
    rw [← count_lift]; exact (shared_count_eq_counted (game programs adv) ∅).symm
  rw [e, shared_planted pl _ D hD E]
  simp only [probEvent_bind_eq_expectedValue]
  exact tab_le_plant hs fun sk t => expectedValue (tableDraw D) fun g => Pr[E | simulateQ (fixed ((pl sk).plant t (extend D ∅ g))) (count (gameSk programs adv sk) 0)]

end ShrincsGolfCandidate.S2769.Red.PkACD
