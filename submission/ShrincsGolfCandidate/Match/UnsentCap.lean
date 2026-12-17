import ShrincsGolfCandidate.Match.UnsentCapSign
import ShrincsGolfCandidate.Match.UnsentLeak5
import ShrincsGolfCandidate.Match.UnsentBudCost
import ShrincsGolfCandidate.Match.CostSearch
import ShrincsGolfCandidate.S2795.BudF

/-! Give each leaf an independent bank of folded outputs and a first-read
stream. The fixed circuit retains the chain ends. The simulation must
relate these banks to the cached signer under one hash for all messages. -/

namespace ShrincsGolfCandidate.S2769.CapU
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2795.Red (finite_bitVec256)
open ShrincsGolfCandidate.S2795.BudF (pr pr_mono pr_or_le pr_equiv pr_prod sum_div_card_le)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_add qE_mono)
open scoped BigOperators ENNReal

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeLeaf

/-- A part of a uniform object is uniform. -/
theorem pr_part {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty C] (e : A ≃ B × C) (P : B → Prop) : pr (fun a => P (e a).1) = pr P := by
  rw [pr_equiv e fun x => P x.1, pr_prod]
  have h : ∀ b, pr (fun _ : C => P b) = if P b then 1 else 0 := fun b => by
    unfold pr
    by_cases hb : P b
    · simp only [hb, Finset.filter_true, if_true, Finset.card_univ]
      exact ENNReal.div_self (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
    · simp only [hb, Finset.filter_false, if_false, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
  simp only [h]
  unfold pr
  rw [Finset.sum_boole]

theorem pr_unif {A : Type} [Fintype A] [SampleableType A] (P : A → Prop) : Pr[P | $ᵗ A] = pr P := probEvent_uniformSample _ P

/-- A part of a uniform table is uniform. -/
theorem pr_comp {A B : Type} [Finite A] [Fintype (A → BitVec 256)] [Fintype (B → BitVec 256)] (e : B → A) (he : Function.Injective e) (P : (B → BitVec 256) → Prop) :
    pr (fun g : A → BitVec 256 => P fun b => g (e b)) = pr P := by
  have := finite_bitVec256
  let _ : Fintype ({x : A // ¬ x ∈ Set.range e} → BitVec 256) := Fintype.ofFinite _
  exact pr_part ((Equiv.piEquivPiSubtypeProd (fun x => x ∈ Set.range e) fun _ => BitVec 256).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective e he).symm (Equiv.refl (BitVec 256))) (Equiv.refl _))) P


/-- Digest trial coordinates are separate from all private search banks. -/
abbrev Bank := Site ⊕ TimeN
abbrev Hi := (WotsLeaf × Bank) ⊕ (Message × Fin (2 ^ 26))

def ownH (w : WotsLeaf) : Hi → Prop
  | .inl x => x.1 = w
  | .inr _ => False

def fails (v : CircuitVals) (w : WotsLeaf) (b : Bank → BitVec 256) : Prop :=
  pairU (skipOK w.l.val) (Leak.refresh v fun s => b (.inl s)) (stream fun i => b (.inr i)) w = none

def failH (v : CircuitVals) (g : Hi → BitVec 256) (w : WotsLeaf) : Prop :=
  fails v w fun i => g (.inl (w,i))

section
variable [Fintype Site]

theorem fail_H (v : CircuitVals) (w : WotsLeaf) (hl : Leak.ListLaw v w) :
    pr (fun g => failH v g w) ≤ pF w.l.val := by
  let e := Equiv.sumArrowEquivProdArrow Site TimeN (BitVec 256)
  let P := fun x : Leak.LeafDraw × (TimeN → BitVec 256) =>
    pairU (skipOK w.l.val) (Leak.refresh v x.1) (stream x.2) w = none
  have he : pr (fails v w) = pr P := pr_equiv e P
  unfold failH
  rw [pr_comp (fun i : Bank => Sum.inl (w,i) : Bank → Hi)
    (fun i j h => (Prod.ext_iff.1 (Sum.inl.inj h)).2) (fails v w), he, pr_prod]
  have h := Leak.unsent_le_all v w hl
  rw [probEvent_bind_eq_expectedValue, S2795.Red.Gen.ev_uniform, mul_comm, ← div_eq_mul_inv] at h
  refine le_trans (le_of_eq ?_) h
  refine congrArg (· / _) (Finset.sum_congr rfl fun b _ => ?_)
  rw [← pr_unif]
  let f := fun a : TimeN → BitVec 256 => pairU (skipOK w.l.val) (Leak.refresh v b) (stream a) w
  have hm := probEvent_map ($ᵗ (TimeN → BitVec 256)) f (fun x => x = none)
  rw [map_eq_bind_pure_comp] at hm
  exact hm.symm

def ListLaws : Prop := ∀ v w, Leak.ListLaw v w

omit [Fintype Site] in
theorem listLaws_of (e : EmptyOffers) : ListLaws := by
  intro v w
  have hc : 0 < htCarryT w.l.val := by unfold htCarryT; split <;> decide
  unfold Leak.ListLaw ctxU WotsLeaf.sub
  generalize w.tree.val = parent, w.leaf.val = lf
  split_ifs with h0
  · simp only [ctxOf, STree.shape, STree.height]
    rw [h0]
    exact e.fts w.below _ (Nat.le_add_right _ _) (Nat.lt_succ_of_le (posULog_le _))
      _ [] (fun d => by simp) _ _ _ (by decide)
  · have hl := w.l.isLt
    have ht : w.below < 2 ^ 64 := w.below_lt.trans_le (by
      have hh : ∀ i < 4, 2 ^ (htTreeBits i + htHeight i) ≤ (2 : Nat)^64 := by decide
      exact hh _ hl)
    simp only [ctxOf, STree.shape, STree.height]
    generalize leafVals v _ _ = ends
    generalize he : w.l.val - 1 = i
    have hi : w.l.val = i+1 := by omega
    rw [hi] at hc ⊢
    exact e.ht i w.below (by omega) ht _ _ _ 0 hc

omit [Fintype Site] in
theorem listLaws : ListLaws := listLaws_of emptyOffers

noncomputable def placesOf (v : CircuitVals) (t : Nat → Nat) (ht : ∀ x, t x < HMSG_T)
    (laws : ListLaws) : Places Hi where
  own := ownH
  Fail := failH v
  pm m i := .inr (m, Fin.ofNat _ i)
  t3 := t
  own_inj {w w' x} h h' := by
    cases x with
    | inl x => exact Eq.trans (Eq.symm h) h'
    | inr _ => exact absurd h id
  reads {w g g'} h := by
    have e : (fun i : Bank => g (.inl (w,i))) = fun i => g' (.inl (w,i)) :=
      funext fun i => h _ rfl
    unfold failH; rw [e]
  fail_le w := fail_H v w (laws v w)
  pm_inj {m i j} hi hj e := by
    have he := congrArg Fin.val (Prod.ext_iff.1 (Sum.inr.inj e)).2
    change i % 2^26 = j % 2^26 at he
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at he
  ne _ _ _ h := h
  t3_lt := ht

noncomputable def allSigns (sk : SecretKey) : OracleComp HashSpec Bool :=
  (Finset.univ : Finset Message).toList.foldrM (fun msg ok => (fun s => s.isSome && ok) <$> signIdeal sk msg) true

omit [Fintype Site] in
theorem eval_allSigns (h : Hash) (sk : SecretKey) :
    evalWithAnswerFn h (allSigns sk) = true ↔ ∀ msg : Message, (evalWithAnswerFn h (signIdeal sk msg)).isSome = true := by
  have key : ∀ ms : List Message,
      evalWithAnswerFn h (ms.foldrM (fun msg ok => (fun s => s.isSome && ok) <$> signIdeal sk msg) true) = true ↔
        ∀ msg ∈ ms, (evalWithAnswerFn h (signIdeal sk msg)).isSome = true := by
    intro ms
    induction ms with
    | nil => simp
    | cons m ms ih => rw [List.foldrM_cons, evalWithAnswerFn_bind, evalWithAnswerFn_map, Bool.and_eq_true, ih, List.forall_mem_cons]
  unfold allSigns; rw [key]; simp


open ShrincsGolfCandidate.S2795.Budgets (roRun roRun_bind roRun_pure roRun_preserves_fresh)
open ShrincsGolfCandidate.S2769.BudU (pl_leaves not_plain_TQ tq_ask)

omit [Fintype Site] in
private theorem record_top {C : Type} (p : ProbComp (Option (VT × VT) × C)) :
    Pr[fun x : TreeOut × C => x.1.top = none | p >>= fun x => pure (⟨x.1⟩, x.2)] =
    Pr[fun x => x.1 = none | p] := by
  let f := fun x : Option (VT × VT) × C => (TreeOut.mk x.1, x.2)
  have e := probEvent_map p f (fun x => x.1.top = none)
  rw [map_eq_bind_pure_comp] at e
  exact e

omit [Fintype Site] in
/-- The top tree starts with an empty cache. Generating chain ends leaves
all search addresses fresh, including those of the second phase. -/
theorem top_fail (sk : SecretKey) :
    Pr[fun t => t.top = none | withRandomOracle (htTreeM (skSeedOf sk) 3 0)] ≤ qE (14699749183737299253 / 2 ^ 200) := by
  rw [withRandomOracle, StateT.run'_eq, probEvent_map]
  change Pr[fun x => x.1.top = none | roRun (htTreeM (skSeedOf sk) 3 0) ∅] ≤ _
  rw [htTreeM, roRun_bind]
  refine probEvent_bind_le_of_forall_le fun y hy => ?_
  have fr : Signer.Fresh (htCtx 3 0 y.1.1) (htShape 3) (htHeight 3) y.2 :=
    Signer.fresh_of (fun k i n a b => roRun_preserves_fresh (pl_leaves _ _ _ _)
      (not_plain_TQ (by decide) (tq_ask (by decide) (by decide) _ _ _ _ _ _)) ∅ rfl y hy) _ _
  rw [roRun_bind]
  simp only [roRun_pure]
  rw [record_top]
  obtain ⟨inj, fits⟩ := Signer.ask_ht 3 0 (by decide) (by decide) y.1.1
  obtain ⟨_, wf, bits, _⟩ := Signer.okb_sound (Signer.ok_ht 3 (by decide)).1
  refine (Signer.search2_fail _ (fun _ _ _ => rfl) (Signer.ok_ht 3 (by decide)).2
    inj fits wf bits fr).trans ?_
  unfold qE
  push_cast
  exact ENNReal.ofReal_le_ofReal Signer.err_ht3_exact

/-- The outer randomness includes the key-dependent circuit, top search,
and any unused oracle randomness. The inner draw is a uniform table. -/
structure Projection (sk : SecretKey) (laws : ListLaws) (X : Type) [Fintype X] where
  oracle : X → (Hi → BitVec 256) → Hash
  values : X → CircuitVals
  target : X → Nat → Nat
  lt : ∀ x i, target x i < HMSG_T
  good : X → Prop
  top : pr (fun x => ¬ good x) = Pr[fun t => t.top = none | withRandomOracle (htTreeM (skSeedOf sk) 3 0)]
  law : ∀ B : Bool → Prop, Pr[B | withRandomOracle (allSigns sk)] =
    pr (fun y : X × (Hi → BitVec 256) => B (evalWithAnswerFn (oracle y.1 y.2) (allSigns sk)))
  path : ∀ x g, good x → (placesOf (values x) (target x) (lt x) laws).Path g (oracle x g) sk

def Simulates (laws : ListLaws) : Prop :=
  ∀ sk : SecretKey, ∃ (X : Type) (_ : Fintype X), Nonempty (Projection sk laws X)

variable {sk : SecretKey} {laws : ListLaws} {X : Type} [Fintype X] (π : Projection sk laws X)

theorem caps_le : pr (fun y : X × (Hi → BitVec 256) => π.good y.1 ∧
    evalWithAnswerFn (π.oracle y.1 y.2) (allSigns sk) = false) ≤ (2 ^ 146)⁻¹ := by
  rw [pr_prod]
  refine sum_div_card_le _ _ fun x => ?_
  let L := placesOf (π.values x) (π.target x) (π.lt x) laws
  refine le_trans ?_ (table_le L)
  refine pr_mono fun g ⟨hg, hf⟩ => ?_
  by_contra hn
  have e := (eval_allSigns (π.oracle x g) sk).2 fun m => Option.isSome_iff_ne_none.2
    fun h => hn ⟨m, L.bad_of g _ sk (π.path x g hg) m h⟩
  exact Bool.false_ne_true (hf.symm.trans e)

omit [Fintype Site] in
theorem total_le : qE (14699749183737299253 / 2 ^ 200) + (2 ^ 146)⁻¹ ≤
    qE (14717763582246781237 / 2 ^ 200) := by
  have h : ∀ n : Nat, ((2 : ℝ≥0∞) ^ n)⁻¹ = qE (1 / 2 ^ n) := fun n => by
    unfold qE; push_cast
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [h, ← qE_add (by positivity) (by positivity)]
  exact qE_mono (by norm_num)

/-- Combined top and retry witness in the shorter-fuel row. -/
theorem signerCap_exact (sim : Simulates laws) (sk : SecretKey) :
    Pr[= false | withRandomOracle (allSigns sk)] ≤ qE (14717763582246781237 / 2 ^ 200) := by
  obtain ⟨X, inst, ⟨p⟩⟩ := sim sk
  rw [← probEvent_eq_eq_probOutput, p.law]
  have e1 : pr (fun y : X × (Hi → BitVec 256) => ¬ p.good y.1) ≤ qE (14699749183737299253 / 2 ^ 200) :=
    (pr_part (Equiv.refl (X × (Hi → BitVec 256))) fun x => ¬ p.good x).le.trans (p.top.le.trans (top_fail sk))
  refine le_trans ?_ total_le
  refine le_trans ?_ ((pr_or_le _ _).trans (add_le_add e1 (caps_le p)))
  exact pr_mono fun y hy => (Classical.em (p.good y.1)).symm.imp_right fun hg => ⟨hg, hy⟩

theorem signerCap_of (sim : Simulates laws) (sk : SecretKey) :
    Pr[= false | withRandomOracle (allSigns sk)] ≤ ((2 : ℝ≥0∞) ^ 128)⁻¹ := by
  refine (signerCap_exact sim sk).trans ?_
  have h : ∀ n : Nat, ((2 : ℝ≥0∞) ^ n)⁻¹ = qE (1 / 2 ^ n) := fun n => by
    unfold qE; push_cast
    rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [h]
  exact (qE_mono (by norm_num : (14717763582246781237 : ℚ) / 2 ^ 200 ≤ 1 / 2 ^ 136)).trans
    (qE_mono (by norm_num))

end
end ShrincsGolfCandidate.S2769.CapU
