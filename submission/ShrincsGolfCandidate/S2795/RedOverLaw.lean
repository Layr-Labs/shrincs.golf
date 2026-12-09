import ShrincsGolfCandidate.S2795.RedOver
import ShrincsGolfCandidate.S2795.RedBillLaw
import ShrincsGolfCandidate.S2795.Transfer

/-!
# Overlay law (`RedOverLaw.lean`)

`shared_planted`: a game with a key and a random hash has exactly the law of: draw the key and the honest answers `t`, then answer every other
query at random (`planted`).

`real_le_planted`: draw uniform secrets `w : Plant` instead (key, guard starts, field coefficients, site answers), the salts, the counter
tables, and PRF answers that fit `w` (`prfGiven`). Every event is then at most `BIAS` times as likely as before; nothing is added. The forger
may call the PRF with the true key and gets the fitting answers. `planted_key_free`: without a call under one of the two halves of the key,
the planted hash does not depend on the key or on the PRF answers.
-/

namespace ShrincsGolfCandidate.S2795.Red

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Transfer
open ShrincsGolfCandidate.S2795.Budgets (extend tableDraw tableSampler)
open scoped ENNReal

/-! ### Samplers -/

theorem finite_hKey : Finite HKey := by
  have := finite_prfCall; have := finite_site; have := finite_wotsLeaf
  have : Finite Message := finite_bitVec256
  exact Finite.of_injective (β := PrfCall ⊕ Message ⊕ Site ⊕ Site ⊕ (WotsLeaf × CtrN)) (fun
    | .prf c => .inl c
    | .msg m => .inr (.inl m)
    | .mid s => .inr (.inr (.inl s))
    | .last s => .inr (.inr (.inr (.inl s)))
    | .wots w c => .inr (.inr (.inr (.inr (w, c))))) fun a b h => by cases a <;> cases b <;> cases h <;> rfl

/-- Uniform sampling for any finite type. -/
@[reducible] noncomputable def finSampler (α : Type) [Finite α] [Nonempty α] : SampleableType α :=
  have := Fintype.ofFinite α
  SampleableType.ofFintype α

abbrev PrfTab : Type := PrfCall → BitVec 256
abbrev SiteTab : Type := Site → BitVec 256
abbrev MsgTab : Type := Message → BitVec 256
abbrev CtrTab : Type := WotsLeaf → CtrN → BitVec 256
/-- Guard starts and coefficients. -/
abbrev StartTab : Type := (GuardSeed → BitVec 128) × CoefTab

theorem finite_bitVec128 : Finite (BitVec 128) := Finite.of_injective BitVec.toFin fun _ _ h => BitVec.eq_of_toFin_eq h

noncomputable instance : SampleableType HTab := have := finite_hKey; have := finite_bitVec256; finSampler _
noncomputable instance : SampleableType PrfTab := have := finite_prfCall; have := finite_bitVec256; finSampler _
noncomputable instance : SampleableType SiteTab := have := finite_site; have := finite_bitVec256; finSampler _
noncomputable instance : SampleableType MsgTab := have : Finite Message := finite_bitVec256; have := finite_bitVec256; finSampler _
noncomputable instance : SampleableType CtrTab := have := finite_wotsLeaf; have := finite_bitVec256; finSampler _
noncomputable instance : SampleableType StartTab := have := finite_guardSeed; have := finite_bitVec128; finSampler _
instance : Nonempty Plant := ⟨⟨0, fun _ => 0, fun _ _ => ⟨0, by decide⟩, fun _ => 0, fun _ => 0⟩⟩
noncomputable instance : SampleableType Plant := finSampler _

/-! ### The exact law -/

/-- **A uniform table of honest answers planted into a random function**, on any finite set of queries. -/
theorem table_planted (D : Finset Query) (sk : SecretKey) (f : (D → BitVec 256) → ℝ≥0∞) :
    expectedValue ($ᵗ HTab) (fun t => expectedValue (tableDraw D) fun g => f fun q => planted sk t (extend D ∅ g) q.val) =
      expectedValue (tableDraw D) f := by
  let _ : SampleableType (D → BitVec 256) := tableSampler D
  refine Eq.trans ?_ (((plan sk).restrict (· ∈ D)).plant_law f)
  have e : ∀ (t : HTab) (g : D → BitVec 256), (fun q : D => planted sk t (extend D ∅ g) q.val) = ((plan sk).restrict (· ∈ D)).plant t g := fun t g => by
    funext q
    have hg : (fun d : D => extend D ∅ g d.1) = g := by funext d; simp [extend, d.2]
    rw [planted, ← (plan sk).restrict_plant (· ∈ D), hg]
  simp only [e]
  rfl

section
attribute [local irreducible] footprint

theorem simulateQ_fixed_congr {α : Type} {h1 h2 : Hash} (p : OracleComp World α) (hag : ∀ q ∈ footprint p, h1 q = h2 q) :
    simulateQ (fixed h1) p = simulateQ (fixed h2) p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    rw [simulateQ_bind, simulateQ_bind, simulateQ_spec_query, simulateQ_spec_query]
    cases q with
    | inl coin =>
      change (query (spec := unifSpec) coin >>= fun v => simulateQ (fixed h1) (k v)) = (query (spec := unifSpec) coin >>= fun v => simulateQ (fixed h2) (k v))
      congr 1; funext v
      exact ih v fun r hr => hag r ((mem_footprint_query_inl coin k r).2 ⟨v, hr⟩)
    | inr hq =>
      have heq : h1 hq = h2 hq := hag hq ((mem_footprint_query_inr hq k hq).2 (Or.inl rfl))
      change (pure (h1 hq) >>= fun v => simulateQ (fixed h1) (k v)) = (pure (h2 hq) >>= fun v => simulateQ (fixed h2) (k v))
      simp only [pure_bind, ← heq]
      exact ih (h1 hq) fun r hr => hag r ((mem_footprint_query_inr hq k r).2 (Or.inr ⟨h1 hq, hr⟩))

theorem simulateQ_fixed_lift {α β : Type} (h : Hash) (p : ProbComp α) (k : α → OracleComp World β) :
    simulateQ (fixed h) ((liftM p : OracleComp World α) >>= k) = p >>= fun x => simulateQ (fixed h) (k x) := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind coin f ih =>
    change (query (spec := unifSpec) coin >>= fun x => simulateQ (fixed h) ((liftM (f x) : OracleComp World α) >>= k)) =
      query (spec := unifSpec) coin >>= fun x => f x >>= fun x => simulateQ (fixed h) (k x)
    simp only [ih]

theorem footprint_lift_subset {α β : Type} (p : ProbComp α) (k : α → OracleComp World β) {D : Finset Query} (hD : ∀ x, footprint (k x) ⊆ D) :
    footprint ((liftM p : OracleComp World α) >>= k) ⊆ D := by
  induction p using OracleComp.inductionOn with
  | pure a => simpa using hD a
  | query_bind coin f ih =>
    intro r hr
    obtain ⟨x, hx⟩ := (mem_footprint_query_inl coin (fun x => (liftM (f x) : OracleComp World α) >>= k) r).1 hr
    exact ih x hx

theorem extend_self (D : Finset Query) (h : Hash) {q : Query} (hq : q ∈ D) : extend D ∅ (fun q : D => h q.val) q = h q := by simp [extend, hq]

end

/-- **Overlay law, exact.** Draw the key, then all honest answers, then answer every other query at random. -/
theorem shared_planted {α : Type} (p : SecretKey → OracleComp World α) (D : Finset Query) (hD : ∀ sk, footprint (p sk) ⊆ D) (E : α → Prop) :
    Pr[E | (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= p)).run' ∅] =
      Pr[E | do
        let sk ← $ᵗ SecretKey
        let t ← $ᵗ HTab
        let g ← tableDraw D
        simulateQ (fixed (planted sk t (extend D ∅ g))) (p sk)] := by
  rw [← probEvent_evalSPMF, shared_eager _ D (footprint_lift_subset _ _ hD), probEvent_evalSPMF]
  simp only [simulateQ_fixed_lift, probEvent_bind_eq_expectedValue]
  rw [Gen.ev_swap]
  congr 1; funext sk
  rw [← table_planted D sk]
  congr 1; funext t; congr 1; funext g
  rw [simulateQ_fixed_congr (p sk) fun q hq => extend_self D (planted sk t (extend D ∅ g)) (hD sk hq)]

/-! ### Guard starts and coefficients from PRF answers -/

/-- Both halves of every guard answer. -/
def guardHalves : (GuardCall → BitVec 256) ≃ (GuardSeed → BitVec 128) where
  toFun a g := (a (g.pos, g.owner, ⟨g.leaf.val / 2, by omega⟩)).extractLsb' (128 * (g.leaf.val % 2)) 128
  invFun s c := BitVec.ofNat 256 ((s ⟨c.1, c.2.1, ⟨2 * c.2.2.val + 1, by omega⟩⟩).toNat * 2 ^ 128 + (s ⟨c.1, c.2.1, ⟨2 * c.2.2.val, by omega⟩⟩).toNat)
  left_inv a := by
    funext ⟨p, o, x⟩
    have e1 : (⟨(2 * x.val + 1) / 2, by omega⟩ : Fin 2) = x := Fin.ext (by simp only; omega)
    have e2 : (⟨2 * x.val / 2, by omega⟩ : Fin 2) = x := Fin.ext (by simp only; omega)
    have e3 : (2 * x.val + 1) % 2 = 1 := by omega
    have e4 : 2 * x.val % 2 = 0 := by omega
    have h := (a (p, o, x)).isLt
    refine BitVec.eq_of_toNat_eq ?_
    simp only [e1, e2, e3, e4, BitVec.toNat_ofNat, toNat_extract]
    generalize (a (p, o, x)).toNat = n at *
    omega
  right_inv s := by
    funext ⟨p, o, x⟩
    refine BitVec.eq_of_toNat_eq ?_
    have h0 := (s ⟨p, o, ⟨2 * (x.val / 2), by omega⟩⟩).isLt
    have h1 := (s ⟨p, o, ⟨2 * (x.val / 2) + 1, by omega⟩⟩).isLt
    simp only [BitVec.toNat_ofNat, toNat_extract]
    rcases Nat.mod_two_eq_zero_or_one x.val with hx | hx
    · have e : (⟨2 * (x.val / 2), by omega⟩ : Fin 4) = x := Fin.ext (by simp only; omega)
      rw [hx]; rw [e] at h0 ⊢
      generalize BitVec.toNat (s ⟨p, o, x⟩) = n at *
      omega
    · have e : (⟨2 * (x.val / 2) + 1, by omega⟩ : Fin 4) = x := Fin.ext (by simp only; omega)
      rw [hx]; rw [e] at h1 ⊢
      generalize BitVec.toNat (s ⟨p, o, x⟩) = n at *
      omega

theorem prfPlant_eq (pa : PrfTab) : prfPlant pa = (guardHalves.prodCongr (Equiv.refl CoefTab)) (prfCoefs pa) := rfl

/-- **Bias of guard starts and coefficients together.** -/
theorem near_prfPlant : Gen.Near prfPlant BIAS := near_prfCoefs.map_equiv (guardHalves.prodCongr (Equiv.refl CoefTab))

theorem joinAns_surj (m X : Nat) (hX : X < 2 ^ (256 * m)) : ∃ a : Fin m → BitVec 256, joinAns (List.ofFn a) = X := by
  have := finite_bitVec256
  have hf : Function.Injective fun a : Fin m → BitVec 256 => (⟨joinAns (List.ofFn a), by simpa using joinAns_lt (List.ofFn a)⟩ : Fin (2 ^ (256 * m))) :=
    fun a b h => List.ofFn_injective (joinAns_inj (by simp) (congrArg Fin.val h))
  obtain ⟨a, ha⟩ := (hf.bijective_of_nat_card_le (by rw [card_answers, Nat.card_fin])).2 ⟨X, hX⟩
  exact ⟨a, congrArg Fin.val ha⟩

theorem digits_surj (p n : Nat) [hp : Fact p.Prime] (c : Fin n → Fin p) : ∃ X < p ^ n, Gen.digits p n X = c := by
  have hf : Function.Injective fun X : Fin (p ^ n) => Gen.digits p n X.val := fun X Y h => Fin.ext (by
    have := Gen.mod_pow_eq_of_digits h
    rwa [Nat.mod_eq_of_lt X.isLt, Nat.mod_eq_of_lt Y.isLt] at this)
  obtain ⟨X, hX⟩ := (hf.bijective_of_nat_card_le (by simp)).2 c
  exact ⟨X.val, X.isLt, hX⟩

theorem coefsFrom_surj (g : Grp) : Function.Surjective (coefsFrom (m := g.calls) g.coefs) := fun c => by
  obtain ⟨X, hX, rfl⟩ := digits_surj P_F g.coefs c
  have h : P_F ^ g.coefs ≤ 2 ^ (256 * g.calls) := by
    rcases grp_sizes g with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · rw [h1, h2]; exact (Nat.le_mul_of_pos_right _ (by positivity)).trans pow_nine_le
    · rw [h1, h2]; exact (Nat.le_mul_of_pos_right _ (by positivity)).trans pow_seven_le
  obtain ⟨a, ha⟩ := joinAns_surj g.calls X (lt_of_lt_of_le hX h)
  exact ⟨a, by unfold coefsFrom; rw [ha]⟩

/-- Every choice of guard starts and coefficients comes from some PRF answers. -/
theorem prfPlant_surj : Function.Surjective prfPlant := fun x => by
  choose a ha using fun g => coefsFrom_surj g (x.2 g)
  refine ⟨splitPrf.symm (guardHalves.symm x.1, a), ?_⟩
  rw [prfPlant_eq, prfCoefs, Equiv.apply_symm_apply]
  exact Prod.ext (guardHalves.apply_symm_apply x.1) (funext ha)

/-! ### The law with uniform coefficients -/

/-- PRF answers that fit the secrets `w`, uniformly. -/
noncomputable def prfGiven (w : Plant) : ProbComp PrfTab :=
  have := finite_prfCall; have := finite_bitVec256
  Gen.fib prfPlant_surj (w.gs, w.co)

theorem prfGiven_spec {w : Plant} {pa : PrfTab} (h : pa ∈ support (prfGiven w)) : prfPlant pa = (w.gs, w.co) :=
  have := finite_prfCall; have := finite_bitVec256
  Gen.fib_spec prfPlant_surj h

/-- Table of honest answers from its parts. -/
def tabOf (pa : PrfTab) (av mv : SiteTab) (pm : MsgTab) (raw : CtrTab) : HTab
  | .prf c => pa c
  | .msg m => pm m
  | .mid s => mv s
  | .last s => av s
  | .wots w c => raw w c
abbrev Plant.tab (w : Plant) (pa : PrfTab) (pm : MsgTab) (raw : CtrTab) : HTab := tabOf pa w.av w.mv pm raw

/-- **The planted circuit is `w.vals`**, the form of the site bill. -/
theorem Plant.tab_vals {w : Plant} {pa : PrfTab} (h : pa ∈ support (prfGiven w)) (pm : MsgTab) (raw : CtrTab) : (w.tab pa pm raw).vals = w.vals := by
  change valsOf (prfPlant pa) w.av w.mv = _
  rw [prfGiven_spec h]; rfl

def splitTab : HTab ≃ PrfTab × SiteTab × SiteTab × MsgTab × CtrTab where
  toFun t := (fun c => t (.prf c), fun s => t (.last s), fun s => t (.mid s), fun m => t (.msg m), fun w c => t (.wots w c))
  invFun x := tabOf x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  left_inv t := by funext k; cases k <;> rfl
  right_inv _ := rfl

def splitPlant : Plant ≃ SecretKey × StartTab × SiteTab × SiteTab where
  toFun w := (w.key, (w.gs, w.co), w.av, w.mv)
  invFun x := ⟨x.1, x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem ev_tab (f : HTab → ℝ≥0∞) : expectedValue ($ᵗ HTab) f = expectedValue ($ᵗ PrfTab) fun pa => expectedValue ($ᵗ SiteTab) fun av =>
    expectedValue ($ᵗ SiteTab) fun mv => expectedValue ($ᵗ MsgTab) fun pm => expectedValue ($ᵗ CtrTab) fun raw => f (tabOf pa av mv pm raw) := by
  rw [← Gen.ev_equiv splitTab.symm, Gen.ev_prod]
  simp only [Gen.ev_prod]
  rfl

theorem ev_plant (f : Plant → ℝ≥0∞) : expectedValue ($ᵗ Plant) f = expectedValue ($ᵗ SecretKey) fun sk => expectedValue ($ᵗ StartTab) fun x =>
    expectedValue ($ᵗ SiteTab) fun av => expectedValue ($ᵗ SiteTab) fun mv => f ⟨sk, x.1, x.2, av, mv⟩ := by
  rw [← Gen.ev_equiv splitPlant.symm, Gen.ev_prod]
  simp only [Gen.ev_prod (A := StartTab), Gen.ev_prod (A := SiteTab)]
  rfl

/-- **Bias**, for anything that depends on the key and on all honest answers. -/
theorem tab_le_plant (f : SecretKey → HTab → ℝ≥0∞) :
    expectedValue ($ᵗ SecretKey) (fun sk => expectedValue ($ᵗ HTab) (f sk)) ≤
      BIAS * expectedValue ($ᵗ Plant) fun w => expectedValue (prfGiven w) fun pa => expectedValue ($ᵗ MsgTab) fun pm =>
        expectedValue ($ᵗ CtrTab) fun raw => f w.key (w.tab pa pm raw) := by
  have := finite_prfCall; have := finite_bitVec256
  have hc : ∀ g : SecretKey → ℝ≥0∞, BIAS * expectedValue ($ᵗ SecretKey) g = expectedValue ($ᵗ SecretKey) fun x => BIAS * g x := fun g => by
    simp only [expectedValue_def, ← ENNReal.tsum_mul_left]; exact tsum_congr fun x => mul_left_comm _ _ _
  rw [ev_plant, hc]
  refine expectedValue_mono _ fun sk => ?_
  rw [ev_tab]
  refine (near_prfPlant.lift_le prfPlant_surj _).trans (le_of_eq ?_)
  congr 1; congr 1; funext x
  rw [Gen.ev_swap]; congr 1; funext av
  rw [Gen.ev_swap]; rfl

/-- **Overlay law with uniform coefficients.** The real game with a random hash against: draw the secrets `w` uniformly, the salts and counter
tables, PRF answers that fit `w`, and answer every other query at random. Factor `BIAS = 1 + 2^-80`, no other loss. -/
theorem real_le_planted {α : Type} (p : SecretKey → OracleComp World α) (D : Finset Query) (hD : ∀ sk, footprint (p sk) ⊆ D) (E : α → Prop) :
    Pr[E | (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= p)).run' ∅] ≤
      BIAS * Pr[E | do
        let w ← $ᵗ Plant
        let pa ← prfGiven w
        let pm ← $ᵗ MsgTab
        let raw ← $ᵗ CtrTab
        let g ← tableDraw D
        simulateQ (fixed (planted w.key (w.tab pa pm raw) (extend D ∅ g))) (p w.key)] := by
  rw [shared_planted p D hD E]
  simp only [probEvent_bind_eq_expectedValue]
  exact tab_le_plant fun sk t => expectedValue (tableDraw D) fun g => Pr[E | simulateQ (fixed (planted sk t (extend D ∅ g))) (p sk)]

/-! ### The security experiment -/

/-- The game after the key is drawn. -/
def gameSk {sizes : Sizes} (programs : Programs sizes) (adv : Adversary sizes) (sk : SecretKey) : OracleComp World Bool := do
  let some pk ← liftM (programs .keygen sk) | return false
  let (final, log) ← interact programs sk adv pk
  let some forgery := final | return false
  let forged ← liftM (checkForgery programs pk log forgery)
  return decide log.WithinLifetime && forged

theorem count_lift {α β : Type} (p : ProbComp α) (k : α → OracleComp World β) (n : Nat) :
    count ((liftM p : OracleComp World α) >>= k) n = (liftM p : OracleComp World α) >>= fun x => count (k x) n := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind coin f ih =>
    change ((liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x => count ((liftM (f x) : OracleComp World α) >>= k) (n + 0)) =
      (liftM (World.query (.inl coin)) : OracleComp World _) >>= fun x => (liftM (f x) : OracleComp World α) >>= fun x => count (k x) n
    simp only [Nat.add_zero, ih]

/-- **The real experiment against the planted game**, with its call count. -/
theorem experiment_le_planted {sizes : Sizes} (programs : Programs sizes) (adv : Adversary sizes) (D : Finset Query)
    (hD : ∀ sk, footprint (count (gameSk programs adv sk) 0) ⊆ D) (E : Bool × Nat → Prop) :
    Pr[E | experiment programs adv] ≤ BIAS * Pr[E | do
      let w ← $ᵗ Plant
      let pa ← prfGiven w
      let pm ← $ᵗ MsgTab
      let raw ← $ᵗ CtrTab
      let g ← tableDraw D
      simulateQ (fixed (planted w.key (w.tab pa pm raw) (extend D ∅ g))) (count (gameSk programs adv w.key) 0)] := by
  have e : experiment programs adv = (simulateQ shared (liftM ($ᵗ SecretKey : ProbComp SecretKey) >>= fun sk => count (gameSk programs adv sk) 0)).run' ∅ := by
    rw [← count_lift]; exact (shared_count_eq_counted (game programs adv) ∅).symm
  rw [e]
  exact real_le_planted (fun sk => count (gameSk programs adv sk) 0) D hD E

/-! ### The key, and what is hidden -/

/-- **Off the key.** For a query that is no PRF call under `skSeedOf` and no salt call under `skPrfOf`, the planted hash depends only on the
circuit values and the counter table, not on the key, the PRF answers or the salts. A call under one of the halves costs `2^-128`
(`seed_price`, `prf_price`). -/
theorem planted_key_free {sk sk' : SecretKey} {t t' : HTab} (base : Hash) (hv : t.vals = t'.vals) (hr : t.raw = t'.raw) {q : Query}
    (h1 : ∀ c, q ≠ prfQuery (skSeedOf sk) c ∧ q ≠ prfQuery (skSeedOf sk') c)
    (h2 : ∀ m, q ≠ wirePrfMsg (skPrfOf sk) m ∧ q ≠ wirePrfMsg (skPrfOf sk') m) : planted sk t base q = planted sk' t' base q := by
  have ha : ∀ s, t (.last s) = t' (.last s) := fun s => congrFun (congrArg CircuitVals.av hv) s
  have hm : ∀ s, t (.mid s) = t' (.mid s) := fun s => congrFun (congrArg CircuitVals.mv hv) (s, 0)
  have hw : ∀ w c, t (.wots w c) = t' (.wots w c) := fun w c => by
    have := congrFun (congrFun hr w) c.val
    have e : ctrN c.val = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)
    unfold HTab.raw at this; rwa [e] at this
  have hl : ∀ k, keyLoc sk t k = some q ↔ keyLoc sk' t' k = some q := fun k => by
    cases k with
    | prf c => exact ⟨fun h => absurd (Option.some.inj h).symm (h1 c).1, fun h => absurd (Option.some.inj h).symm (h1 c).2⟩
    | msg m => exact ⟨fun h => absurd (Option.some.inj h).symm (h2 m).1, fun h => absurd (Option.some.inj h).symm (h2 m).2⟩
    | mid s => dsimp only [keyLoc]; rw [hv]
    | last s => dsimp only [keyLoc]; rw [hv, hm]
    | wots w c => dsimp only [keyLoc]; rw [hv, hr]
  by_cases hx : ∃ k, keyLoc sk t k = some q
  · obtain ⟨k, hk⟩ := hx
    rw [planted_key sk t base hk, planted_key sk' t' base ((hl k).1 hk)]
    cases k with
    | prf c => exact absurd (Option.some.inj hk).symm (h1 c).1
    | msg m => exact absurd (Option.some.inj hk).symm (h2 m).1
    | mid s => exact hm s
    | last s => exact ha s
    | wots w c => dsimp only [keyEnc]; rw [hv, hw]
  · rw [planted_other sk t base fun k hk => hx ⟨k, hk⟩, planted_other sk' t' base fun k hk => hx ⟨k, (hl k).2 hk⟩]

/-- **Start of the site bill**: show `w0` only as far as `sd`, `sw` disclose it, and draw the rest again with `rem`. At the start of the game
`sd` and `sw` are empty, and only the public root and its children are shown. -/
theorem plant_rem (sd : List GoodDigest) (sw : Words) (f : Plant → Plant → ℝ≥0∞) (hf : ∀ a b, Seen sd sw a b → f a = f b) :
    expectedValue ($ᵗ Plant) (fun w0 => expectedValue (rem sd sw w0) (f w0)) = expectedValue ($ᵗ Plant) fun w => f w w := by
  obtain ⟨a⟩ : Nonempty Plant := inferInstance
  rw [← Gen.ev_unif_true ⟨a, trivial⟩, ← Gen.ev_unif_true ⟨a, trivial⟩]
  exact Gen.unif_tower _ _ (Seen sd sw) Seen.refl (fun a b h => funext fun c => propext ⟨h.trans, h.symm.trans⟩) (fun _ _ _ _ => trivial) f hf

end ShrincsGolfCandidate.S2795.Red
