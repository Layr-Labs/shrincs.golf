import ShrincsGolfCandidate.M167_2832.OccLocalCert
import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccFirewall
import ShrincsGolfCandidate.M167_2832.BgsWOrder

/-!
# `M167_2832` Backward Markov DP Soundness Bridge on Rank Tapes (`OccDPBridge.lean`)

Connects the guardless local-table bound (`GLLocal`, one per shape, supplied by the weighted
local-table certificate), the weighted terminal bound `OccLocalCert.lgtLocalBoundW`, and DP step soundness
(`OccDP.stepMat_sound`, `OccDP.rootProj_sound`) to exact `umean` bounds on recursive round tapes.

**Rank tapes.** All tape entries (rounds `0`, `1..10`, and `11`) are the HMsg ranks themselves
(`BgsRank0`, `BgsRankM`, `BgsRankL`, the `BgsChoice` rank-field types), and every coverage predicate
reads its codeword through the rank-to-codeword maps `rkWord0` / `rkWordM` / `rkWordL` (built from the
BgsCode digit maps `r0Digit` / `rMDigit` / `rLDigit`). Under the weighted codeword law (`0ML`) these
maps are not bijections (zero-weight words have empty fibers), so no step uses an inverse.

- `stepGL_round_bound`: one guardless round over any rank population, given `GLLocal`.
- `passSuf_bound`: `k ≤ 10` guardless `shapeM` rounds + round-11 Mode 3 `L = 2` guarded + `lgt`.
- `passPre_bound`: `k` guardless `shapeM` rounds from trivial terminal `1`.
- `passFull_bound`: full 12-round direct tape `≤ diagVal q 0 / UNIT`.
- `passSufRoot_bound`: suffix `r0..11` starting from `Owner.initial` `≤ diagVal q r0 / UNIT`.
- `passPreRoot_bound`: prefix `0..k` starting from `Owner.initial` `≤ prefVal q k / UNIT`.
- `umean_forgeDirectFrom_0_le`: `umean (Fin q → BgsChoice) (umean BgsChoice (ind (ForgeDirectFrom H t 0))) ≤ diagVal q 0 / UNIT`.
- `glLocal0` / `glLocalM` (section 6): the per-shape local-table bounds, the only place where the
  local-table certificate enters.
-/

namespace ShrincsGolfCandidate.M167_2832.OccDPBridge

open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.BgsCode
open ShrincsGolfCandidate.M167_2832.OccOwner
open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalData0 (UNIT ZC)
open ShrincsGolfCandidate.M167_2832.OccLocalDataL (tvL160 locGL160)
open ShrincsGolfCandidate.M167_2832.OccLocalCert
open ShrincsGolfCandidate.M167_2832.OccDP
open ShrincsGolfCandidate.M167_2832.OccFirewall
open scoped BigOperators

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false

/-! ### 1. `umean` Coordinate-Splitting & Binomial-Fiber Helpers -/

def funProdEquiv (I A B : Type*) : (I → A × B) ≃ (I → A) × (I → B) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem umean_comm {A B : Type*} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    umean A (fun a => umean B (fun b => f a b)) = umean B (fun b => umean A (fun a => f a b)) := by
  rw [← umean_prod (f := fun p : A × B => f p.1 p.2),
      ← umean_prod (f := fun p : B × A => f p.2 p.1),
      ← umean_equiv (Equiv.prodComm B A)]
  rfl

theorem umean_fintype_congr {A : Type*} (i1 i2 : Fintype A) (f : A → ℚ) :
    @umean A i1 f = @umean A i2 f := by
  have : i1 = i2 := Subsingleton.elim i1 i2
  subst this; rfl

def funSplitEquiv {α A : Type*} [DecidableEq α] (S : Finset α) :
    (α → A) ≃ (S → A) × ({i : α // i ∉ S} → A) where
  toFun f := (fun i => f i.val, fun i => f i.val)
  invFun p i := if hi : i ∈ S then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  left_inv f := by funext i; by_cases hi : i ∈ S <;> simp [hi]
  right_inv p := by
    apply Prod.ext
    · funext ⟨i, hi⟩; simp [hi]
    · funext ⟨i, hi⟩; simp [hi]

theorem umean_split_finset {α A : Type*} [Fintype α] [DecidableEq α] [Fintype A]
    (S : Finset α) (f : (α → A) → ℚ) :
    umean (α → A) f =
      umean (S → A) fun g1 =>
        umean ({i : α // i ∉ S} → A) fun g2 =>
          f (fun i => if hi : i ∈ S then g1 ⟨i, hi⟩ else g2 ⟨i, hi⟩) := by
  rw [← umean_equiv (funSplitEquiv S).symm, umean_prod]
  rfl

theorem umean_restrict_finset {α A : Type*} [Fintype α] [DecidableEq α] [Fintype A] [Nonempty A]
    (S : Finset α) (f : (S → A) → ℚ) :
    umean (α → A) (fun g => f (fun i => g i.val)) = umean (S → A) f := by
  rw [umean_split_finset S]
  apply umean_congr; intro g1
  have hconst : ∀ g2 : {i : α // i ∉ S} → A,
      f (fun i => if hi : i.val ∈ S then g1 ⟨i.val, hi⟩ else g2 ⟨i.val, hi⟩) = f g1 := by
    intro g2; congr 1; funext ⟨i, hi⟩; simp [hi]
  rw [umean_congr hconst, umean_const]

theorem umean_hit_fiber16 {α : Type*} [Fintype α] [DecidableEq α]
    (e : Nibble) (f : (α → Nibble) → ℚ) :
    umean (α → Nibble) f =
      ∑ H ∈ (Finset.univ : Finset α).powerset,
        ((15 : ℚ) ^ (Fintype.card α - H.card) / (16 : ℚ) ^ Fintype.card α) *
          umean ({i : α // i ∉ H} → {x : Nibble // x ≠ e}) fun g =>
            f (fun i => if hi : i ∈ H then e else (g ⟨i, hi⟩).val) := by
  classical
  let hit (r : α → Nibble) : Finset α := Finset.univ.filter fun i => r i = e
  have hsum_part : (∑ r : α → Nibble, f r) =
      ∑ H ∈ (Finset.univ : Finset α).powerset,
        ∑ r ∈ Finset.univ.filter (fun r : α → Nibble => hit r = H), f r := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext r; simp [hit]
    · intro H₁ _ H₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro r h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  unfold umean
  rw [hsum_part, Finset.sum_div]
  apply Finset.sum_congr rfl; intro H _
  have hcard_other : Fintype.card {x : Nibble // x ≠ e} = 15 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcard_compl : Fintype.card {i : α // i ∉ H} = Fintype.card α - H.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have hfib_sum : (∑ r ∈ Finset.univ.filter (fun r : α → Nibble => hit r = H), f r) =
      ∑ g : ({i : α // i ∉ H} → {x : Nibble // x ≠ e}),
        f (fun i => if hi : i ∈ H then e else (g ⟨i, hi⟩).val) := by
    refine Finset.sum_bij (fun r hr => fun i : {i : α // i ∉ H} => ⟨r i.val, by
        intro heq
        have hm : i.val ∈ hit r := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
        exact i.property ((Finset.mem_filter.mp hr).2 ▸ hm)⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r₁ h1 r₂ h2 hfun
      funext i
      by_cases hi : i ∈ H
      · have h1m : i ∈ hit r₁ := (Finset.mem_filter.mp h1).2.symm ▸ hi
        have h2m : i ∈ hit r₂ := (Finset.mem_filter.mp h2).2.symm ▸ hi
        exact (Finset.mem_filter.mp h1m).2.trans (Finset.mem_filter.mp h2m).2.symm
      · exact congrArg Subtype.val (congrFun hfun ⟨i, hi⟩)
    · intro g _
      refine ⟨fun i => if hi : i ∈ H then e else (g ⟨i, hi⟩).val, ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        ext i; simp only [hit, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ H
        · simp [hi]
        · simp [hi, (g ⟨i, hi⟩).property]
      · funext ⟨i, hi⟩; apply Subtype.ext; simp [hi]
    · intro r hr; congr 1; funext i
      by_cases hi : i ∈ H
      · simp only [hi, ↓reduceDIte]
        have hm : i ∈ hit r := (Finset.mem_filter.mp hr).2.symm ▸ hi
        exact (Finset.mem_filter.mp hm).2
      · simp [hi]
  rw [hfib_sum]
  simp only [Fintype.card_fun, Fintype.card_fin, hcard_other, hcard_compl, Nat.cast_pow, Nat.cast_ofNat]
  have h15ne : (15 : ℚ) ^ (Fintype.card α - H.card) ≠ 0 := by positivity
  have h16ne : (16 : ℚ) ^ Fintype.card α ≠ 0 := by positivity
  field_simp [h15ne, h16ne]

theorem umean_hit_count16 {α : Type*} [Fintype α] [DecidableEq α]
    (e : Nibble) (G : Nat → ℚ) :
    umean (α → Nibble) (fun r => G (Finset.univ.filter fun i => r i = e).card) =
      ∑ v ∈ Finset.range (Fintype.card α + 1), binom16Q (Fintype.card α) v * G v := by
  have hne : Nonempty {x : Nibble // x ≠ e} := by
    refine ⟨⟨⟨if e.val = 0 then 1 else 0, by split_ifs <;> omega⟩, ?_⟩⟩
    intro h; have := congrArg Fin.val h; dsimp at this; split_ifs at this <;> omega
  rw [umean_hit_fiber16 e]
  have hterm (H : Finset α) :
      umean ({i : α // i ∉ H} → {x : Nibble // x ≠ e}) (fun g =>
        G (Finset.univ.filter fun i => (if hi : i ∈ H then e else (g ⟨i, hi⟩).val) = e).card) = G H.card := by
    have hconst : ∀ g : {i : α // i ∉ H} → {x : Nibble // x ≠ e},
        G (Finset.univ.filter fun i => (if hi : i ∈ H then e else (g ⟨i, hi⟩).val) = e).card = G H.card := by
      intro g; congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ H
      · simp [hi]
      · simp [hi, (g ⟨i, hi⟩).property]
    rw [umean_congr hconst, umean_const]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card α + 1))
    (fun H _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ H)))]
  apply Finset.sum_congr rfl; intro v _
  have hconst : ∑ H ∈ (Finset.univ : Finset α).powerset.filter (fun H => H.card = v),
      ((15 : ℚ) ^ (Fintype.card α - H.card) / (16 : ℚ) ^ Fintype.card α) * G H.card =
      ((Finset.univ : Finset α).powersetCard v).card •
        (((15 : ℚ) ^ (Fintype.card α - v) / (16 : ℚ) ^ Fintype.card α) * G v) := by
    rw [Finset.powersetCard_eq_filter]
    rw [Finset.sum_congr rfl (fun H hH => by rw [(Finset.mem_filter.mp hH).2]), Finset.sum_const]
  rw [hconst, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul, binom16Q]
  push_cast; ring

/-! ### 2. Round Coverage Predicates & Local `umean` Bounds -/

section ClassicalBridge
attribute [local instance] Classical.propDecidable

theorem shape0_m : shape0.m = 4 := rfl
theorem shapeM_m : shapeM.m = 4 := rfl

/-- Round-11 Mode 3 `L = 2` guarded + `lgt` local round predicate. -/
def covL {I : Type*} (p : I → Owner) (t : Owner)
    (l : Fin 4) (r : I → Fin 4) (w : ValidCW shapeL) (wi : I → ValidCW shapeL) : Prop :=
  ∀ j : Fin 3, ∃ i : I, p i = t ∧
    priorMeetsLGT l (fun k => (w.val k).val) (r i) (fun k => ((wi i).val k).val) j

/-- Guardless `L = 4` Model E direct round predicate (`shape0` or `shapeM`). -/
def covGL {I : Type*} {sh : BgsShape} (hm : sh.m = 4) (p : I → Owner) (t : Owner)
    (l : Nibble) (r : I → Nibble) (w : ValidCW sh) (wi : I → ValidCW sh) : Prop :=
  ∀ d : Fin 4,
    (∃ i : I, p i = t ∧
      priorMeetsGL l (fun k => (w.val ⟨k.val, by omega⟩).val)
        (r i) (fun k => ((wi i).val ⟨k.val, by omega⟩).val) d) ∨
    (∀ x : Nibble, inSibBlock d l x →
      ∃ i : I, (p i).recent = t.recent ∧ p i ≠ t ∧ r i = x)

/-- Dropping `p i ≠ t` from the cross-owner disjunct gives an equivalent predicate
    (since `p i = t` with `inSibBlock d l (r i)` already satisfies `priorMeetsGL`). -/
theorem covGL_iff_full {I : Type*} {sh : BgsShape} (hm : sh.m = 4) (p : I → Owner) (t : Owner)
    (l : Nibble) (r : I → Nibble) (w : ValidCW sh) (wi : I → ValidCW sh) :
    covGL hm p t l r w wi ↔
      ∀ d : Fin 4,
        (∃ i : I, p i = t ∧
          priorMeetsGL l (fun k => (w.val ⟨k.val, by omega⟩).val)
            (r i) (fun k => ((wi i).val ⟨k.val, by omega⟩).val) d) ∨
        (∀ x : Nibble, inSibBlock d l x →
          ∃ i : I, (p i).shift (r i) = t.shift x) := by
  apply forall_congr'; intro d
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right; intro x hx; obtain ⟨i, hrec, _, hri⟩ := h x hx
      exact ⟨i, Owner.shift_eq.mpr ⟨hrec, hri⟩⟩
  · rintro (h | h)
    · exact Or.inl h
    · by_cases hhit : ∃ x : Nibble, inSibBlock d l x ∧ ∃ i : I, p i = t ∧ r i = x
      · obtain ⟨x, hx, i, hpi, hri⟩ := hhit
        exact Or.inl ⟨i, hpi, Or.inl (hri.symm ▸ hx)⟩
      · right; intro x hx
        obtain ⟨i, hi⟩ := h x hx
        rw [Owner.shift_eq] at hi
        refine ⟨i, hi.1, ?_, hi.2⟩
        intro hpi; exact hhit ⟨x, hx, i, hpi, hi.2⟩

/-- A digit of a 3-digit vector is at most the digit sum. -/
private theorem digit3_le_digitSum (f : Fin 3 → Nat) (j : Fin 3) : f j ≤ ∑ i, f i :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) (Finset.mem_univ j)

/-- Round-11 codeword of a rank, read through the BgsCode digit map `rLDigit`. -/
noncomputable def rkWordL (rk : BgsRankL) : ValidCW shapeL :=
  ⟨fun j => ⟨rLDigit rk j,
      Nat.lt_succ_of_le ((digit3_le_digitSum (rLDigit rk) j).trans (rLDigit_sum rk).le)⟩,
    fun j => rLDigit_le rk j, rLDigit_sum rk⟩

instance : Nonempty BgsRankL := ⟨⟨0, by decide⟩⟩

theorem rkWordL_eq_rLWord (rk : BgsRankL) : rkWordL rk = rLWord rk :=
  Subtype.ext (funext fun _ => Fin.ext rfl)

/-- Rank fiber of a round-11 codeword on the rank tape = its row multiplicity. -/
theorem card_rkWordL_fiber (w : ValidCW shapeL) :
    (Finset.univ.filter (fun rk : BgsRankL => rkWordL rk = w)).card = bgsWL w := by
  simp only [rkWordL_eq_rLWord]; exact card_rLWord_fiber w

/-- Round-11 terminal bound: averaging `covL` over `(Fin 4 × BgsRankL)` and
    `(I → Fin 4 × BgsRankL)` (codewords read through `rkWordL`) is bounded by `scoreOf (initLMat |I|) z m`. -/
theorem termL_round_bound {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → Owner) (t : Owner) :
    let q := Fintype.card I
    let z := (sameRecent p t).card
    let m := (sameOwner p t).card
    umean (Fin 4 × BgsRankL) (fun x =>
      umean (I → Fin 4 × BgsRankL) fun h =>
        if covL p t x.1 (fun i => (h i).1) (rkWordL x.2) (fun i => rkWordL (h i).2) then (1 : ℚ) else 0) ≤
      scoreOf (initLMat q) z m := by
  intro q z m
  let M := sameOwner p t
  have hM_card : Fintype.card M = m := Fintype.card_coe M
  rw [umean_prod]
  have hper : ∀ l : Fin 4,
      umean BgsRankL (fun w =>
        umean (I → Fin 4 × BgsRankL) fun h =>
          if covL p t l (fun i => (h i).1) (rkWordL w) (fun i => rkWordL (h i).2) then (1 : ℚ) else 0) ≤
      (tvL160 m : ℚ) / (UNIT : ℚ) := by
    intro l
    have hrest : ∀ w : BgsRankL,
        umean (I → Fin 4 × BgsRankL) (fun h =>
          if covL p t l (fun i => (h i).1) (rkWordL w) (fun i => rkWordL (h i).2) then (1 : ℚ) else 0) =
        umean (M → Fin 4 × BgsRankL) (fun hM =>
          if (∀ j : Fin 3, ∃ i : M,
            priorMeetsLGT l (fun k => ((rkWordL w).val k).val) (hM i).1 (fun k => ((rkWordL (hM i).2).val k).val) j)
          then (1 : ℚ) else 0) := by
      intro w
      rw [← umean_restrict_finset M (A := Fin 4 × BgsRankL)]
      refine umean_congr fun h => ?_
      have hiff : covL p t l (fun i => (h i).1) (rkWordL w) (fun i => rkWordL (h i).2) ↔
          ∀ j : Fin 3, ∃ i : M,
            priorMeetsLGT l (fun k => ((rkWordL w).val k).val) (h i.val).1 (fun k => ((rkWordL (h i.val).2).val k).val) j := by
        apply forall_congr'; intro j; constructor
        · rintro ⟨i, hi, hm⟩; exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, hm⟩
        · rintro ⟨⟨i, hi⟩, hm⟩; exact ⟨i, (Finset.mem_filter.mp hi).2, hm⟩
      exact if_congr hiff rfl rfl
    simp_rw [hrest]
    have heq : umean BgsRankL (fun w =>
          umean (M → Fin 4 × BgsRankL) fun hM =>
            if (∀ j : Fin 3, ∃ i : M,
              priorMeetsLGT l (fun k => ((rkWordL w).val k).val) (hM i).1 (fun k => ((rkWordL (hM i).2).val k).val) j)
            then (1 : ℚ) else 0) =
        ((∑ w : BgsRankL,
            (Finset.univ.filter (fun hM : M → Fin 4 × BgsRankL =>
              ∀ j : Fin 3, ∃ i : M,
                priorMeetsLGT l (fun k => ((rkWordL w).val k).val) (hM i).1 (fun k => ((rkWordL (hM i).2).val k).val) j)).card : ℚ) /
          ((4 * Fintype.card BgsRankL : ℚ) ^ Fintype.card M * (Fintype.card BgsRankL : ℚ))) := by
      unfold umean
      simp only [Finset.sum_boole, ← Finset.sum_div, div_div, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_fin]
      congr 1
      push_cast; ring
    rw [heq]
    have hb := OccLocalCert.lgtLocalBoundW bgsWL BgsWOrder.bgsWL_hW l rkWordL
      (fun a => by unfold OccLocalCert.mult; convert card_rkWordL_fiber a) M
    have hU : OccLocalDataL.UNIT = UNIT := by unfold OccLocalDataL.UNIT UNIT; rfl
    rw [hM_card, hU] at hb
    rw [hM_card]
    refine le_trans (le_of_eq ?_) hb
    refine congrArg (· / ((4 * Fintype.card BgsRankL : ℚ) ^ m * (Fintype.card BgsRankL : ℚ))) ?_
    refine Finset.sum_congr (by ext w; simp) fun w _ => ?_
    exact congrArg Nat.cast (congrArg Finset.card (by ext p; simp))
  exact ((umean_mono hper).trans_eq (umean_const _ _)).trans (tvL160_le_scoreOf_initL q z m)

/-! #### Guardless local-table bound over a rank population (`GLLocal`) -/

theorem hmOf (is0 : Bool) : (if is0 then shape0 else shapeM).m = 4 := by cases is0 <;> rfl

/-- **Guardless local-table bound, `umean` form, over a codeword population `R` read through `word`**
    (what the DP step consumes). For every cell, the averaged Model E coverage indicator over the
    target rank, `H` prior ranks, `O` other-leaf (leaf, rank) pairs and `U` cross leaves is at most
    `locGL160 is0 |H| |O| |U| / UNIT`. The rank tapes use `R = BgsRank0` / `BgsRankM` with
    `word = rkWord0` / `rkWordM`; the bound is supplied once per shape in section 6. -/
def GLLocal.{u} (is0 : Bool) {R : Type} [Fintype R]
    (word : R → ValidCW (if is0 then shape0 else shapeM)) : Prop :=
  ∀ (l : Nibble) (H O U : Type u) [Fintype H] [Fintype O] [Fintype U],
    umean (R × (((H → R) × (O → {x : Nibble // x ≠ l} × R)) × (U → {x : Nibble // x ≠ l})))
      (fun p =>
        if (∀ d : Fin 4,
          (∃ h : H, hitMeetsGL (hmOf is0) (word p.1) (word (p.2.1.1 h)) d) ∨
          (∃ o : O, otherMeetsGL (hmOf is0) l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
          crossCoversBlock l p.2.2 d)
        then (1 : ℚ) else 0) ≤
      (locGL160 is0 (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ)

/-- `GLLocal` transfers along a population equivalence that commutes with the codeword maps
    (e.g. a rank cast, or the uniform `Fin N ≃ ValidCW sh` at `W ≡ 1`). -/
theorem glLocal_equiv.{u} (is0 : Bool) {R R' : Type} [Fintype R] [Fintype R'] (e : R ≃ R')
    {word : R → ValidCW (if is0 then shape0 else shapeM)}
    {word' : R' → ValidCW (if is0 then shape0 else shapeM)}
    (he : ∀ r, word' (e r) = word r) (h : GLLocal.{u} is0 word') : GLLocal.{u} is0 word := by
  intro l H O U _ _ _
  refine le_trans (le_of_eq ?_) (h l H O U)
  let E : (R × (((H → R) × (O → {x : Nibble // x ≠ l} × R)) × (U → {x : Nibble // x ≠ l}))) ≃
      (R' × (((H → R') × (O → {x : Nibble // x ≠ l} × R')) × (U → {x : Nibble // x ≠ l}))) :=
    Equiv.prodCongr e (Equiv.prodCongr (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl H) e)
      (Equiv.arrowCongr (Equiv.refl O) (Equiv.prodCongr (Equiv.refl _) e))) (Equiv.refl _))
  rw [← umean_equiv E]
  refine umean_congr fun p => if_congr ?_ rfl rfl
  simp only [E, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.arrowCongr_apply,
    Equiv.refl_symm, Equiv.coe_refl, Function.comp_apply, id_eq, he]

/-- **Card form → `GLLocal`** (the `umean` step of the WLAW gate's `guardless_local_umeanR`): the
    `umean` of the coverage indicator is the rank-form numerator over
    `card R ^ (v+o+1) · 15^(o+u)`, so a card-form local-table bound for every cell gives `GLLocal`.
    This is how the weighted local-table certificate (rank form) is consumed. -/
theorem glLocal_of_card.{u} (is0 : Bool) {R : Type} [Fintype R]
    (word : R → ValidCW (if is0 then shape0 else shapeM))
    (h : ∀ (l : Nibble) (H O U : Type u) [Fintype H] [Fintype O] [Fintype U],
      ((∑ r : R, (jointGames3 H O U R ({x : Nibble // x ≠ l} × R) {x : Nibble // x ≠ l}
          (fun a d => hitMeetsGL (hmOf is0) (word r) (word a) d)
          (fun p d => otherMeetsGL (hmOf is0) l (word r) (p.1, word p.2) d)
          (crossCoversBlock l)).card : ℚ) /
        ((Fintype.card R : ℚ) ^ (Fintype.card H + Fintype.card O + 1) *
          (15 : ℚ) ^ (Fintype.card O + Fintype.card U))) ≤
      (locGL160 is0 (Fintype.card H) (Fintype.card O) (Fintype.card U) : ℚ) / (UNIT : ℚ)) :
    GLLocal.{u} is0 word := by
  intro l H O U _ _ _
  refine le_trans (le_of_eq ?_) (h l H O U)
  have hcard_other : Fintype.card {x : Nibble // x ≠ l} = 15 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  unfold umean
  rw [Fintype.sum_prod_type]
  congr 1
  · apply Finset.sum_congr rfl; intro r _
    rw [Finset.sum_boole]; congr 1; congr 1
    unfold jointGames3; ext q; simp
  · simp only [Fintype.card_prod, Fintype.card_fun, hcard_other, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [mul_pow, pow_add]; ring

/-- Single guardless round backward DP step bound over a rank population `R` read through `word`
    (`r = 0` with `is0 = true`, `r = 1..10` with `is0 = false`). The only fact used about `word` is
    `GLLocal is0 word`; `word` need not be injective or surjective. -/
theorem stepGL_round_bound.{u} {I : Type u} [Fintype I] [DecidableEq I]
    (is0 : Bool) {R : Type} [Fintype R] [Nonempty R]
    (word : R → ValidCW (if is0 then shape0 else shapeM)) (hloc : GLLocal.{u} is0 word)
    (p : I → Owner) (t : Owner) (old : List Row8)
    (hlen : old.length = min (Fintype.card I) ZC + 1)
    (hunit : ∀ r ∈ old, r.leUnit)
    (F : (I → Owner) → Owner → ℚ)
    (hF : ∀ p' t', F p' t' ≤ scoreOf old (sameRecent p' t').card (sameOwner p' t').card) :
    let sh := if is0 then shape0 else shapeM
    let hm : sh.m = 4 := by cases is0 <;> rfl
    let q := Fintype.card I
    let z := (sameRecent p t).card
    let m := (sameOwner p t).card
    umean Nibble (fun l => umean (I → Nibble) fun r =>
      umean R fun w => umean (I → R) fun wi =>
        (if covGL hm p t l r (word w) (fun i => word (wi i)) then (1 : ℚ) else 0) * F (fun i => (p i).shift (r i)) (t.shift l)) ≤
      scoreOf (stepMatDef is0 q old) z m := by
  intro sh hm q z m
  have hm0 : (if is0 then shape0 else shapeM).m = 4 := hmOf is0
  let M := sameOwner p t
  let Z := sameRecent p t
  let ZM := Z \ M
  let IZ := Finset.univ \ Z
  have hMsubZ : M ⊆ Z := sameOwner_subset p t
  have hZM_card : Fintype.card ZM = z - m := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset hMsubZ]
  have hIZ_card : Fintype.card IZ = q - z := by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ Z), Finset.card_univ]
  have hM_card : Fintype.card M = m := Fintype.card_coe M
  let eq3 : (I → Nibble) ≃ (M → Nibble) × (ZM → Nibble) × (IZ → Nibble) :=
    { toFun := fun r => (fun i => r i.val, fun i => r i.val, fun i => r i.val)
      invFun := fun ⟨rM, rZM, rIZ⟩ i =>
        if hM : i ∈ M then rM ⟨i, hM⟩
        else if hZ : i ∈ Z then rZM ⟨i, Finset.mem_sdiff.mpr ⟨hZ, hM⟩⟩
        else rIZ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hZ⟩⟩
      left_inv := fun r => by
        funext i; by_cases hM : i ∈ M
        · simp [hM]
        · by_cases hZ : i ∈ Z <;> simp [hM, hZ]
      right_inv := fun ⟨rM, rZM, rIZ⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · funext ⟨i, hi⟩; simp [hi]
        · funext ⟨i, hi⟩; have h1 := Finset.mem_sdiff.mp hi; simp [h1.1, h1.2]
        · funext ⟨i, hi⟩; have h1 := Finset.mem_sdiff.mp hi
          have hM : i ∉ M := fun hm => h1.2 (hMsubZ hm); simp [hM, h1.2] }
  have hstep : ∀ l : Nibble,
      umean (I → Nibble) (fun r => umean R fun w =>
        umean (I → R) fun wi =>
          (if covGL hm p t l r (word w) (fun i => word (wi i)) then (1 : ℚ) else 0) * F (fun i => (p i).shift (r i)) (t.shift l)) ≤
      ∑ v ∈ Finset.range (m + 1),
        ∑ a ∈ Finset.range (z - m + 1),
          ∑ b ∈ Finset.range (q - z + 1),
            (binom16Q m v * binom16Q (z - m) a * binom16Q (q - z) b) *
            ((locGL160 is0 v (m - v) ((z - m) - a) : ℚ) / (UNIT : ℚ)) *
            scoreOf old (v + a + b) (v + a) := by
    intro l
    have hF_bound (r : I → Nibble) :
        umean R (fun w => umean (I → R) fun wi =>
          (if covGL hm p t l r (word w) (fun i => word (wi i)) then (1 : ℚ) else 0) * F (fun i => (p i).shift (r i)) (t.shift l)) ≤
        umean R (fun w => umean (M → R) fun wi =>
          if (∀ d : Fin 4,
            (∃ i : M, priorMeetsGL l (fun k => ((word w).val ⟨k.val, by omega⟩).val)
              (r i.val) (fun k => ((word (wi i)).val ⟨k.val, by omega⟩).val) d) ∨
            (∀ x : Nibble, inSibBlock d l x → ∃ i : ZM, r i.val = x))
          then (1 : ℚ) else 0) *
        scoreOf old
          ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card + (IZ ∩ hitSet r l).card)
          ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card) := by
      simp_rw [umean_mul_right]
      have htrans := owner_transition p t r l
      have hF' : F (fun i => (p i).shift (r i)) (t.shift l) ≤
          scoreOf old
            ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card + (IZ ∩ hitSet r l).card)
            ((M ∩ hitSet r l).card + (ZM ∩ hitSet r l).card) := by
        have := hF (fun i => (p i).shift (r i)) (t.shift l)
        rwa [htrans.1, htrans.2] at this
      have hcov_eq : umean R (fun w => umean (I → R) fun wi =>
            if covGL hm p t l r (word w) (fun i => word (wi i)) then (1 : ℚ) else 0) =
          umean R (fun w => umean (M → R) fun wi =>
            if (∀ d : Fin 4,
              (∃ i : M, priorMeetsGL l (fun k => ((word w).val ⟨k.val, by omega⟩).val)
                (r i.val) (fun k => ((word (wi i)).val ⟨k.val, by omega⟩).val) d) ∨
              (∀ x : Nibble, inSibBlock d l x → ∃ i : ZM, r i.val = x))
            then (1 : ℚ) else 0) := by
        apply umean_congr; intro w; rw [← umean_restrict_finset M]; apply umean_congr; intro wi
        have hiff : covGL hm p t l r (word w) (fun i => word (wi i)) ↔
            ∀ d : Fin 4,
              (∃ i : M, priorMeetsGL l (fun k => ((word w).val ⟨k.val, by omega⟩).val)
                (r i.val) (fun k => ((word (wi i.val)).val ⟨k.val, by omega⟩).val) d) ∨
              (∀ x : Nibble, inSibBlock d l x → ∃ i : ZM, r i.val = x) := by
          apply forall_congr'; intro d; apply or_congr
          · constructor
            · rintro ⟨i, hi, hme⟩; exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, hme⟩
            · rintro ⟨⟨i, hi⟩, hme⟩; exact ⟨i, (Finset.mem_filter.mp hi).2, hme⟩
          · apply forall_congr'; intro x; apply imp_congr_right; intro _
            constructor
            · rintro ⟨i, hrec, hne, hlf⟩
              refine ⟨⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrec⟩, ?_⟩⟩, hlf⟩
              intro hmem; exact hne (Finset.mem_filter.mp hmem).2
            · rintro ⟨⟨i, hi⟩, hlf⟩
              have hsd := Finset.mem_sdiff.mp hi
              refine ⟨i, (Finset.mem_filter.mp hsd.1).2, ?_, hlf⟩
              intro heq; exact hsd.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        exact if_congr hiff rfl rfl
      rw [hcov_eq]
      exact mul_le_mul_of_nonneg_left hF' (umean_nonneg fun _ => umean_nonneg fun _ => ite_nonneg zero_le_one le_rfl)
    refine (umean_mono hF_bound).trans ?_
    rw [← umean_equiv eq3.symm, umean_prod]
    simp_rw [umean_prod]
    have hcM (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (M ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l).card = (Finset.univ.filter fun i : M => rM i = l).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_inter.mp hi; have h2 := (Finset.mem_filter.mp h1.2).2
        simp only [eq3, Equiv.coe_fn_symm_mk, h1.1, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h; have h2 := (Finset.mem_filter.mp h).2
        refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        simp only [eq3, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte]; exact h2
    have hcZM (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (ZM ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l).card = (Finset.univ.filter fun i : ZM => rZM i = l).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_inter.mp hi; have hsd := Finset.mem_sdiff.mp h1.1
        have h2 := (Finset.mem_filter.mp h1.2).2
        simp only [eq3, Equiv.coe_fn_symm_mk, hsd.2, hsd.1, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h; have hsd := Finset.mem_sdiff.mp hi; have h2 := (Finset.mem_filter.mp h).2
        refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        simp only [eq3, Equiv.coe_fn_symm_mk, hsd.2, hsd.1, ↓reduceDIte]; exact h2
    have hcIZ (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (IZ ∩ hitSet (eq3.symm (rM, rZM, rIZ)) l).card = (Finset.univ.filter fun i : IZ => rIZ i = l).card := by
      refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_inter.mp hi).1⟩) ?_ ?_ ?_
      · intro i hi
        have h1 := Finset.mem_inter.mp hi; have hsd := Finset.mem_sdiff.mp h1.1
        have hM : i ∉ M := fun hmem => hsd.2 (hMsubZ hmem)
        have h2 := (Finset.mem_filter.mp h1.2).2
        simp only [eq3, Equiv.coe_fn_symm_mk, hM, hsd.2, ↓reduceDIte] at h2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ h; have hsd := Finset.mem_sdiff.mp hi
        have hM : i ∉ M := fun hmem => hsd.2 (hMsubZ hmem); have h2 := (Finset.mem_filter.mp h).2
        refine ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        simp only [eq3, Equiv.coe_fn_symm_mk, hM, hsd.2, ↓reduceDIte]; exact h2
    have hinner (rM : M → Nibble) (rZM : ZM → Nibble) (rIZ : IZ → Nibble) :
        (umean R fun w => umean (M → R) fun wi =>
          if (∀ d : Fin 4,
            (∃ i : M, priorMeetsGL l (fun k => ((word w).val ⟨k.val, by omega⟩).val)
              (eq3.symm (rM, rZM, rIZ) i.val) (fun k => ((word (wi i)).val ⟨k.val, by omega⟩).val) d) ∨
            (∀ x : Nibble, inSibBlock d l x → ∃ i : ZM, eq3.symm (rM, rZM, rIZ) i.val = x))
          then (1 : ℚ) else 0) =
        (umean R fun w => umean (M → R) fun wi =>
          if (∀ d : Fin 4,
            (∃ i : M, priorMeetsGL l (fun k => ((word w).val ⟨k.val, by omega⟩).val)
              (rM i) (fun k => ((word (wi i)).val ⟨k.val, by omega⟩).val) d) ∨
            (∀ x : Nibble, inSibBlock d l x → ∃ i : ZM, rZM i = x))
          then (1 : ℚ) else 0) := by
      apply umean_congr; intro w; apply umean_congr; intro wi
      have hargM (i : M) : eq3.symm (rM, rZM, rIZ) i.val = rM i := by simp [eq3, i.property]
      have hargZM (i : ZM) : eq3.symm (rM, rZM, rIZ) i.val = rZM i := by
        have hsd := Finset.mem_sdiff.mp i.property; simp [eq3, hsd.1, hsd.2]
      simp_rw [hargM, hargZM]
    simp_rw [hcM, hcZM, hcIZ, hinner, umean_mul_left]
    have hIZ_ev (rM : M → Nibble) (rZM : ZM → Nibble) :
        umean (IZ → Nibble) (fun rIZ =>
          scoreOf old
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card +
             (Finset.univ.filter fun i : IZ => rIZ i = l).card)
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card)) =
        ∑ b ∈ Finset.range (q - z + 1), binom16Q (q - z) b *
          scoreOf old
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card + b)
            ((Finset.univ.filter fun i : M => rM i = l).card +
             (Finset.univ.filter fun i : ZM => rZM i = l).card) := by
      simpa only [hIZ_card] using umean_hit_count16 (α := IZ) l
        (fun b => scoreOf old
          ((Finset.univ.filter fun i : M => rM i = l).card +
           (Finset.univ.filter fun i : ZM => rZM i = l).card + b)
          ((Finset.univ.filter fun i : M => rM i = l).card +
           (Finset.univ.filter fun i : ZM => rZM i = l).card))
    simp_rw [hIZ_ev]
    rw [umean_hit_fiber16 (α := M) l]
    simp_rw [umean_hit_fiber16 (α := ZM) l, umean_sum, umean_mul_left]
    have hHA_le (H : Finset M) (A : Finset ZM) :
        umean ({i : M // i ∉ H} → {x : Nibble // x ≠ l}) (fun gO =>
          umean ({i : ZM // i ∉ A} → {x : Nibble // x ≠ l}) fun gU =>
            (umean R fun w => umean (M → R) fun wi =>
              if (∀ d : Fin 4,
                (∃ i : M, priorMeetsGL l (fun k => ((word w).val ⟨k.val, by omega⟩).val)
                  (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val)
                  (fun k => ((word (wi i)).val ⟨k.val, by omega⟩).val) d) ∨
                (∀ x : Nibble, inSibBlock d l x →
                  ∃ i : ZM, (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = x))
              then (1 : ℚ) else 0) *
            (∑ b ∈ Finset.range (q - z + 1), binom16Q (q - z) b *
              scoreOf old
                ((Finset.univ.filter fun i : M => (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val) = l).card +
                 (Finset.univ.filter fun i : ZM => (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = l).card + b)
                ((Finset.univ.filter fun i : M => (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val) = l).card +
                 (Finset.univ.filter fun i : ZM => (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = l).card))) ≤
        ((locGL160 is0 H.card (m - H.card) (z - m - A.card) : ℚ) / (UNIT : ℚ)) *
          (∑ b ∈ Finset.range (q - z + 1), binom16Q (q - z) b *
            scoreOf old (H.card + A.card + b) (H.card + A.card)) := by
      have hfH (gO : {i : M // i ∉ H} → {x : Nibble // x ≠ l}) :
          (Finset.univ.filter fun i : M => (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val) = l) = H := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ H
        · simp [hi]
        · simp [hi, (gO ⟨i, hi⟩).property]
      have hfA (gU : {i : ZM // i ∉ A} → {x : Nibble // x ≠ l}) :
          (Finset.univ.filter fun i : ZM => (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = l) = A := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ A
        · simp [hi]
        · simp [hi, (gU ⟨i, hi⟩).property]
      simp_rw [hfH, hfA, umean_mul_right]
      have htail_nn : 0 ≤ ∑ b ∈ Finset.range (q - z + 1), binom16Q (q - z) b *
          scoreOf old (H.card + A.card + b) (H.card + A.card) :=
        Finset.sum_nonneg fun b _ => mul_nonneg (binom16Q_nonneg _ _) (scoreOf_nonneg _ _ _)
      refine mul_le_mul_of_nonneg_right ?_ htail_nn
      let O := {i : M // i ∉ H}
      let U := {i : ZM // i ∉ A}
      have hHcard : Fintype.card H = H.card := Fintype.card_coe H
      have hOcard : Fintype.card O = m - H.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe]
      have hUcard : Fintype.card U = z - m - A.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
          Finset.card_sdiff_of_subset hMsubZ]
      let eO : (O → {x : Nibble // x ≠ l}) × (O → R) ≃ (O → {x : Nibble // x ≠ l} × R) :=
        (funProdEquiv O {x : Nibble // x ≠ l} R).symm
      let eAll : ((O → {x : Nibble // x ≠ l}) × (U → {x : Nibble // x ≠ l}) ×
            R × (H → R) × (O → R)) ≃
          (R × (((H → R) × (O → {x : Nibble // x ≠ l} × R)) ×
            (U → {x : Nibble // x ≠ l}))) :=
        { toFun := fun ⟨gO, gU, w, wH, wO⟩ => (w, ((wH, eO (gO, wO)), gU))
          invFun := fun ⟨w, ((wH, go), gU)⟩ => ((eO.symm go).1, gU, w, wH, (eO.symm go).2)
          left_inv := fun ⟨gO, gU, w, wH, wO⟩ => by simp [eO]
          right_inv := fun ⟨w, ((wH, go), gU)⟩ => by simp [eO] }
      have hreord :
          umean (O → {x : Nibble // x ≠ l}) (fun gO =>
            umean (U → {x : Nibble // x ≠ l}) fun gU =>
              umean R fun w => umean (M → R) fun wi =>
                if (∀ d : Fin 4,
                  (∃ i : M, priorMeetsGL l (fun k => ((word w).val ⟨k.val, by omega⟩).val)
                    (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val)
                    (fun k => ((word (wi i)).val ⟨k.val, by omega⟩).val) d) ∨
                  (∀ x : Nibble, inSibBlock d l x →
                    ∃ i : ZM, (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = x))
                then (1 : ℚ) else 0) =
          umean (R × (((H → R) × (O → {x : Nibble // x ≠ l} × R)) ×
            (U → {x : Nibble // x ≠ l}))) (fun p =>
            if (∀ d : Fin 4,
              (∃ h : H, hitMeetsGL hm (word p.1) (word (p.2.1.1 h)) d) ∨
              (∃ o : O, otherMeetsGL hm l (word p.1) ((p.2.1.2 o).1, word (p.2.1.2 o).2) d) ∨
              crossCoversBlock l p.2.2 d)
            then (1 : ℚ) else 0) := by
        rw [← umean_equiv eAll]
        simp_rw [umean_split_finset H (A := R), umean_prod]
        apply umean_congr; intro gO; apply umean_congr; intro gU
        apply umean_congr; intro w; apply umean_congr; intro wH; apply umean_congr; intro wO
        have hiff : (∀ d : Fin 4,
              (∃ i : M, priorMeetsGL l (fun k => ((word w).val ⟨k.val, by omega⟩).val)
                (if hi : i ∈ H then l else (gO ⟨i, hi⟩).val)
                (fun k => ((word (if hi : i ∈ H then wH ⟨i, hi⟩ else wO ⟨i, hi⟩)).val ⟨k.val, by omega⟩).val) d) ∨
              (∀ x : Nibble, inSibBlock d l x →
                ∃ i : ZM, (if hi : i ∈ A then l else (gU ⟨i, hi⟩).val) = x)) ↔
            (∀ d : Fin 4,
              (∃ h : H, hitMeetsGL hm (word w) (word (wH h)) d) ∨
              (∃ o : O, otherMeetsGL hm l (word w) (gO o, word (wO o)) d) ∨
              crossCoversBlock l gU d) := by
          apply forall_congr'; intro d
          constructor
          · rintro (⟨i, hi⟩ | hcr)
            · by_cases him : i ∈ H
              · left; refine ⟨⟨i, him⟩, ?_⟩
                simp only [him, ↓reduceDIte, priorMeetsGL] at hi
                rcases hi with hbad | ⟨_, hle⟩
                · exact absurd rfl (ne_of_inSibBlock d l l hbad)
                · exact hle
              · right; left; refine ⟨⟨i, him⟩, ?_⟩
                simpa only [him, ↓reduceDIte, otherMeetsGL] using hi
            · right; right; intro x hx
              obtain ⟨i, hi⟩ := hcr x hx
              by_cases hia : i ∈ A
              · simp only [hia, ↓reduceDIte] at hi
                exact absurd hi.symm (ne_of_inSibBlock d l x hx)
              · simp only [hia, ↓reduceDIte] at hi
                exact ⟨⟨i, hia⟩, hi⟩
          · rintro (⟨⟨i, him⟩, hh⟩ | ⟨⟨i, him⟩, ho⟩ | hcr)
            · left; refine ⟨i, ?_⟩
              simp only [him, ↓reduceDIte, priorMeetsGL]
              exact Or.inr ⟨rfl, hh⟩
            · left; refine ⟨i, ?_⟩
              unfold otherMeetsGL at ho
              simpa only [him, ↓reduceDIte] using ho
            · right; intro x hx
              obtain ⟨⟨i, hia⟩, hi⟩ := hcr x hx
              exact ⟨i, by simp [hia, hi]⟩
        simp only [eAll, eO, funProdEquiv, Equiv.coe_fn_mk]
        exact if_congr hiff rfl rfl
      rw [hreord]
      have hloc' := hloc l H O U
      rw [hHcard, hOcard, hUcard] at hloc'
      exact (umean_fintype_congr _ _ _).trans_le hloc'
    calc _ ≤ ∑ H ∈ (Finset.univ : Finset M).powerset,
            ((15 : ℚ) ^ (Fintype.card M - H.card) / (16 : ℚ) ^ Fintype.card M) *
            ∑ A ∈ (Finset.univ : Finset ZM).powerset,
              ((15 : ℚ) ^ (Fintype.card ZM - A.card) / (16 : ℚ) ^ Fintype.card ZM) *
              (((locGL160 is0 H.card (m - H.card) (z - m - A.card) : ℚ) / (UNIT : ℚ)) *
                ∑ b ∈ Finset.range (q - z + 1), binom16Q (q - z) b *
                  scoreOf old (H.card + A.card + b) (H.card + A.card)) := by
          apply Finset.sum_le_sum; intro H _
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun A _ => ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left (hHA_le H A) (by positivity)
      _ = ∑ v ∈ Finset.range (m + 1),
            ∑ a ∈ Finset.range (z - m + 1),
              ∑ b ∈ Finset.range (q - z + 1),
                (binom16Q m v * binom16Q (z - m) a * binom16Q (q - z) b) *
                ((locGL160 is0 v (m - v) ((z - m) - a) : ℚ) / (UNIT : ℚ)) *
                scoreOf old (v + a + b) (v + a) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card M + 1))
            (fun H _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ H)))]
          rw [hM_card]
          apply Finset.sum_congr rfl; intro v _
          have hA_fib (v' : Nat) :
              ∑ A ∈ (Finset.univ : Finset ZM).powerset,
                ((15 : ℚ) ^ (Fintype.card ZM - A.card) / (16 : ℚ) ^ Fintype.card ZM) *
                (((locGL160 is0 v' (m - v') (z - m - A.card) : ℚ) / (UNIT : ℚ)) *
                  ∑ b ∈ Finset.range (q - z + 1), binom16Q (q - z) b *
                    scoreOf old (v' + A.card + b) (v' + A.card)) =
              ∑ a ∈ Finset.range (z - m + 1),
                binom16Q (z - m) a *
                (((locGL160 is0 v' (m - v') (z - m - a) : ℚ) / (UNIT : ℚ)) *
                  ∑ b ∈ Finset.range (q - z + 1), binom16Q (q - z) b *
                    scoreOf old (v' + a + b) (v' + a)) := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card ZM + 1))
              (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ A)))]
            rw [hZM_card]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.powersetCard_eq_filter.symm]
            have hca : ∑ A ∈ (Finset.univ : Finset ZM).powersetCard a,
                ((15 : ℚ) ^ (z - m - A.card) / (16 : ℚ) ^ (z - m)) *
                (((locGL160 is0 v' (m - v') (z - m - A.card) : ℚ) / (UNIT : ℚ)) *
                  ∑ b ∈ Finset.range (q - z + 1), binom16Q (q - z) b *
                    scoreOf old (v' + A.card + b) (v' + A.card)) =
                ((Finset.univ : Finset ZM).powersetCard a).card •
                  (((15 : ℚ) ^ (z - m - a) / (16 : ℚ) ^ (z - m)) *
                    (((locGL160 is0 v' (m - v') (z - m - a) : ℚ) / (UNIT : ℚ)) *
                      ∑ b ∈ Finset.range (q - z + 1), binom16Q (q - z) b *
                        scoreOf old (v' + a + b) (v' + a))) := by
              rw [Finset.sum_congr rfl (fun A hA => by rw [(Finset.mem_powersetCard.mp hA).2]), Finset.sum_const]
            rw [hca, Finset.card_powersetCard, Finset.card_univ, hZM_card, nsmul_eq_mul, binom16Q]
            push_cast; ring
          have hH_const : ∑ H ∈ (Finset.univ : Finset M).powerset.filter (fun H => H.card = v),
              ((15 : ℚ) ^ (m - H.card) / (16 : ℚ) ^ m) *
              ∑ A ∈ (Finset.univ : Finset ZM).powerset,
                ((15 : ℚ) ^ (Fintype.card ZM - A.card) / (16 : ℚ) ^ Fintype.card ZM) *
                (((locGL160 is0 H.card (m - H.card) (z - m - A.card) : ℚ) / (UNIT : ℚ)) *
                  ∑ b ∈ Finset.range (q - z + 1), binom16Q (q - z) b *
                    scoreOf old (H.card + A.card + b) (H.card + A.card)) =
              ((Finset.univ : Finset M).powersetCard v).card •
                (((15 : ℚ) ^ (m - v) / (16 : ℚ) ^ m) *
                  ∑ a ∈ Finset.range (z - m + 1),
                    binom16Q (z - m) a *
                    (((locGL160 is0 v (m - v) (z - m - a) : ℚ) / (UNIT : ℚ)) *
                      ∑ b ∈ Finset.range (q - z + 1), binom16Q (q - z) b *
                        scoreOf old (v + a + b) (v + a))) := by
            rw [Finset.powersetCard_eq_filter]
            rw [Finset.sum_congr rfl (fun H hH => by rw [(Finset.mem_filter.mp hH).2, hA_fib v]), Finset.sum_const]
          rw [hH_const, Finset.card_powersetCard, Finset.card_univ, hM_card, nsmul_eq_mul]
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← mul_assoc, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          unfold binom16Q; push_cast; ring
  have h1 := (umean_mono hstep).trans_eq (umean_const _ _)
  have hz : z ≤ q := Finset.card_le_univ _
  have hm_le : m ≤ z := Finset.card_le_card hMsubZ
  exact h1.trans (stepMat_sound is0 hz hm_le hlen hunit)

/-- Root projection bound starting from `Owner.initial (u : Nibble)`. -/
theorem rootProj_round_bound {I : Type*} [Fintype I] [DecidableEq I]
    (mat : List Row8)
    (hlen : mat.length = min (Fintype.card I) ZC + 1)
    (hunit : ∀ r ∈ mat, r.leUnit)
    (F : (I → Owner) → Owner → ℚ)
    (hF : ∀ p t, F p t ≤ scoreOf mat (sameRecent p t).card (sameOwner p t).card) :
    umean Nibble (fun ut => umean (I → Nibble) fun ui =>
      F (fun i => Owner.initial (ui i)) (Owner.initial ut)) ≤
      (rootProjDef (Fintype.card I) mat : ℚ) / (UNIT : ℚ) := by
  have hper : ∀ ut : Nibble,
      umean (I → Nibble) (fun ui => F (fun i => Owner.initial (ui i)) (Owner.initial ut)) ≤
      ∑ z ∈ Finset.range (Fintype.card I + 1), binom16Q (Fintype.card I) z * scoreOf mat z z := by
    intro ut
    have hpt (ui : I → Nibble) :
        F (fun i => Owner.initial (ui i)) (Owner.initial ut) ≤
        scoreOf mat (Finset.univ.filter fun i : I => ui i = ut).card
                    (Finset.univ.filter fun i : I => ui i = ut).card := by
      have hsr : sameRecent (fun i => Owner.initial (ui i)) (Owner.initial ut) =
          Finset.univ.filter fun i : I => ui i = ut := rfl
      have hso : sameOwner (fun i => Owner.initial (ui i)) (Owner.initial ut) =
          Finset.univ.filter fun i : I => ui i = ut := by
        ext i; simp [sameOwner, Owner.initial]
      have h := hF (fun i => Owner.initial (ui i)) (Owner.initial ut)
      rwa [hsr, hso] at h
    exact (umean_mono hpt).trans_eq (umean_hit_count16 ut (fun z => scoreOf mat z z))
  exact ((umean_mono hper).trans_eq (umean_const _ _)).trans (rootProj_sound (Fintype.card I) hlen hunit)

/-! ### 3. Rank-to-Codeword Maps, Recursive Suffix & Prefix Rank Tapes + DP Bounds -/

/-- A digit of a 4-digit vector is at most the digit sum. -/
private theorem digit_le_digitSum (f : Fin 4 → Nat) (j : Fin 4) : f j ≤ ∑ i, f i :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) (Finset.mem_univ j)

/-- Round-0 codeword of a rank, read through the BgsCode digit map `r0Digit` (whatever the codeword
    law: uniform unranking, or the weighted cumulative-table lookup `wordOfRank`). -/
noncomputable def rkWord0 (rk : BgsRank0) : ValidCW shape0 :=
  ⟨fun j => ⟨r0Digit rk j,
      Nat.lt_succ_of_le ((digit_le_digitSum (r0Digit rk) j).trans (r0Digit_sum rk).le)⟩,
    fun j => r0Digit_le rk j, r0Digit_sum rk⟩

/-- Middle-round codeword of a rank, read through the BgsCode digit map `rMDigit`. -/
noncomputable def rkWordM (rk : BgsRankM) : ValidCW shapeM :=
  ⟨fun j => ⟨rMDigit rk j,
      Nat.lt_succ_of_le ((digit_le_digitSum (rMDigit rk) j).trans (rMDigit_sum rk).le)⟩,
    fun j => rMDigit_le rk j, rMDigit_sum rk⟩

instance : Nonempty BgsRank0 := ⟨⟨0, by decide⟩⟩
instance : Nonempty BgsRankM := ⟨⟨0, by decide⟩⟩

/-- Suffix rank tape of `k` guardless `shapeM` rounds (entries `Nibble × BgsRankM`) followed by
    round-11 `(Fin 4 × BgsRankL)`. -/
abbrev SufTape : Nat → Type
  | 0 => Fin 4 × BgsRankL
  | k + 1 => (Nibble × BgsRankM) × SufTape k

noncomputable instance (priority := low) instFintypeSufTape : ∀ k, Fintype (SufTape k)
  | 0 => inferInstance
  | k + 1 => @instFintypeProd _ _ inferInstance (instFintypeSufTape k)

/-- Recursive direct coverage on `SufTape k` (codewords read through `rkWordM` / `rkWordL`). -/
def passSuf {I : Type*} : (k : Nat) → (I → Owner) → Owner → SufTape k → (I → SufTape k) → Prop
  | 0, p, t, x, h => covL p t x.1 (fun i => (h i).1) (rkWordL x.2) (fun i => rkWordL (h i).2)
  | k + 1, p, t, x, h =>
    covGL (sh := shapeM) shapeM_m p t x.1.1 (fun i => (h i).1.1) (rkWordM x.1.2) (fun i => rkWordM (h i).1.2) ∧
      passSuf k (fun i => (p i).shift (h i).1.1) (t.shift x.1.1) x.2 (fun i => (h i).2)

/-- Suffix DP induction: `passSuf k` (`k ≤ 10`) is bounded by `scoreOf (diagMat q (11 - k)) z m`. -/
theorem passSuf_bound.{u} {I : Type u} [Fintype I] [DecidableEq I] (hlocM : GLLocal.{u} false rkWordM) :
    ∀ (k : Nat), k ≤ 10 → ∀ (p : I → Owner) (t : Owner),
      umean (SufTape k) (fun x => umean (I → SufTape k) fun h =>
        if passSuf k p t x h then (1 : ℚ) else 0) ≤
        scoreOf (diagMat (Fintype.card I) (11 - k)) (sameRecent p t).card (sameOwner p t).card
  | 0, _, p, t => by
    have h := termL_round_bound p t
    exact (umean_fintype_congr _ _ _).trans_le h
  | k + 1, hk, p, t => by
    have hmat : diagMat (Fintype.card I) (11 - (k + 1)) =
        stepMatDef false (Fintype.card I) (diagMat (Fintype.card I) (11 - k)) := by
      have hmid := diagMat_mid (Fintype.card I) (11 - (k + 1)) (by omega) (by omega)
      have heq : 11 - (k + 1) + 1 = 11 - k := by omega
      rwa [heq] at hmid
    rw [hmat]
    let eH1 : (I → SufTape (k + 1)) ≃ (I → Nibble × BgsRankM) × (I → SufTape k) :=
      funProdEquiv I (Nibble × BgsRankM) (SufTape k)
    let eH0 : (I → Nibble × BgsRankM) ≃ (I → Nibble) × (I → BgsRankM) :=
      funProdEquiv I Nibble BgsRankM
    have hrew : umean (SufTape (k + 1)) (fun x => umean (I → SufTape (k + 1)) fun h =>
          if passSuf (k + 1) p t x h then (1 : ℚ) else 0) =
        umean Nibble (fun l => umean (I → Nibble) fun r =>
          umean BgsRankM fun w => umean (I → BgsRankM) fun wi =>
            (if covGL (sh := shapeM) shapeM_m p t l r (rkWordM w) (fun i => rkWordM (wi i)) then (1 : ℚ) else 0) *
            umean (SufTape k) (fun x' => umean (I → SufTape k) fun h' =>
              if passSuf k (fun i => (p i).shift (r i)) (t.shift l) x' h' then (1 : ℚ) else 0)) := by
      rw [umean_prod, umean_prod]
      apply umean_congr; intro l
      have h1 : ∀ w : BgsRankM,
          umean (SufTape k) (fun x' => umean (I → SufTape (k + 1)) fun h =>
            if passSuf (k + 1) p t ((l, w), x') h then (1 : ℚ) else 0) =
          umean (I → Nibble) (fun r => umean (I → BgsRankM) fun wi =>
            (if covGL (sh := shapeM) shapeM_m p t l r (rkWordM w) (fun i => rkWordM (wi i)) then (1 : ℚ) else 0) *
            umean (SufTape k) (fun x' => umean (I → SufTape k) fun h' =>
              if passSuf k (fun i => (p i).shift (r i)) (t.shift l) x' h' then (1 : ℚ) else 0)) := by
        intro w
        simp_rw [← umean_equiv eH1.symm, umean_prod, ← umean_equiv eH0.symm, umean_prod]
        rw [umean_comm]
        apply umean_congr; intro r
        rw [umean_comm]
        apply umean_congr; intro wi
        rw [← umean_mul_left]
        apply umean_congr; intro x'
        rw [← umean_mul_left]
        apply umean_congr; intro h'
        by_cases hc : covGL (sh := shapeM) shapeM_m p t l r (rkWordM w) (fun i => rkWordM (wi i))
        · simp only [passSuf, eH1, eH0, funProdEquiv, Equiv.coe_fn_symm_mk, hc, ↓reduceIte, true_and, one_mul]
        · simp only [passSuf, eH1, eH0, funProdEquiv, Equiv.coe_fn_symm_mk, hc, ↓reduceIte, false_and, zero_mul]
      simp_rw [h1]
      exact umean_comm _
    rw [hrew]
    exact stepGL_round_bound false rkWordM hlocM p t (diagMat (Fintype.card I) (11 - k))
      (diagMat_length _ (11 - k) (by omega)) (diagMat_leUnit _ (11 - k) (by omega))
      (fun p' t' => umean (SufTape k) fun x' => umean (I → SufTape k) fun h' =>
        if passSuf k p' t' x' h' then (1 : ℚ) else 0)
      (fun p' t' => passSuf_bound hlocM k (by omega) p' t')

/-- Prefix rank tape of `k` guardless `shapeM` rounds (entries `Nibble × BgsRankM`). -/
abbrev PreTape : Nat → Type
  | 0 => Unit
  | k + 1 => (Nibble × BgsRankM) × PreTape k

noncomputable instance (priority := low) instFintypePreTape : ∀ k, Fintype (PreTape k)
  | 0 => inferInstance
  | k + 1 => @instFintypeProd _ _ inferInstance (instFintypePreTape k)

/-- Recursive direct coverage on `PreTape k` (codewords read through `rkWordM`). -/
def passPre {I : Type*} : (k : Nat) → (I → Owner) → Owner → PreTape k → (I → PreTape k) → Prop
  | 0, _, _, _, _ => True
  | k + 1, p, t, x, h =>
    covGL (sh := shapeM) shapeM_m p t x.1.1 (fun i => (h i).1.1) (rkWordM x.1.2) (fun i => rkWordM (h i).1.2) ∧
      passPre k (fun i => (p i).shift (h i).1.1) (t.shift x.1.1) x.2 (fun i => (h i).2)

/-- Prefix DP induction: `passPre k` is bounded by `scoreOf (prefMat q k) z m`. -/
theorem passPre_bound.{u} {I : Type u} [Fintype I] [DecidableEq I] (hlocM : GLLocal.{u} false rkWordM) :
    ∀ (k : Nat) (p : I → Owner) (t : Owner),
      umean (PreTape k) (fun x => umean (I → PreTape k) fun h =>
        if passPre k p t x h then (1 : ℚ) else 0) ≤
        scoreOf (prefMat (Fintype.card I) k) (sameRecent p t).card (sameOwner p t).card
  | 0, p, t => by
    simp only [passPre, ↓reduceIte, umean_const]
    exact one_le_scoreOf_initUnit (Fintype.card I) _ _
  | k + 1, p, t => by
    let eH1 : (I → PreTape (k + 1)) ≃ (I → Nibble × BgsRankM) × (I → PreTape k) :=
      funProdEquiv I (Nibble × BgsRankM) (PreTape k)
    let eH0 : (I → Nibble × BgsRankM) ≃ (I → Nibble) × (I → BgsRankM) :=
      funProdEquiv I Nibble BgsRankM
    have hrew : umean (PreTape (k + 1)) (fun x => umean (I → PreTape (k + 1)) fun h =>
          if passPre (k + 1) p t x h then (1 : ℚ) else 0) =
        umean Nibble (fun l => umean (I → Nibble) fun r =>
          umean BgsRankM fun w => umean (I → BgsRankM) fun wi =>
            (if covGL (sh := shapeM) shapeM_m p t l r (rkWordM w) (fun i => rkWordM (wi i)) then (1 : ℚ) else 0) *
            umean (PreTape k) (fun x' => umean (I → PreTape k) fun h' =>
              if passPre k (fun i => (p i).shift (r i)) (t.shift l) x' h' then (1 : ℚ) else 0)) := by
      rw [umean_prod, umean_prod]
      apply umean_congr; intro l
      have h1 : ∀ w : BgsRankM,
          umean (PreTape k) (fun x' => umean (I → PreTape (k + 1)) fun h =>
            if passPre (k + 1) p t ((l, w), x') h then (1 : ℚ) else 0) =
          umean (I → Nibble) (fun r => umean (I → BgsRankM) fun wi =>
            (if covGL (sh := shapeM) shapeM_m p t l r (rkWordM w) (fun i => rkWordM (wi i)) then (1 : ℚ) else 0) *
            umean (PreTape k) (fun x' => umean (I → PreTape k) fun h' =>
              if passPre k (fun i => (p i).shift (r i)) (t.shift l) x' h' then (1 : ℚ) else 0)) := by
        intro w
        simp_rw [← umean_equiv eH1.symm, umean_prod, ← umean_equiv eH0.symm, umean_prod]
        rw [umean_comm]
        apply umean_congr; intro r
        rw [umean_comm]
        apply umean_congr; intro wi
        rw [← umean_mul_left]
        apply umean_congr; intro x'
        rw [← umean_mul_left]
        apply umean_congr; intro h'
        by_cases hc : covGL (sh := shapeM) shapeM_m p t l r (rkWordM w) (fun i => rkWordM (wi i))
        · simp only [passPre, eH1, eH0, funProdEquiv, Equiv.coe_fn_symm_mk, hc, ↓reduceIte, true_and, one_mul]
        · simp only [passPre, eH1, eH0, funProdEquiv, Equiv.coe_fn_symm_mk, hc, ↓reduceIte, false_and, zero_mul]
      simp_rw [h1]
      exact umean_comm _
    rw [hrew]
    exact stepGL_round_bound false rkWordM hlocM p t (prefMat (Fintype.card I) k)
      (prefMat_length _ k) (prefMat_leUnit _ k)
      (fun p' t' => umean (PreTape k) fun x' => umean (I → PreTape k) fun h' =>
        if passPre k p' t' x' h' then (1 : ℚ) else 0)
      (fun p' t' => passPre_bound hlocM k p' t')

/-! ### 4. Root-Projected Full, Suffix, and Prefix Tape Bounds -/

/-- Round-0 (`shape0`, rank entry `BgsRank0`) + any continuation tape `Rest` starting from `Owner.initial u`. -/
theorem step0_root_bound.{u} {I : Type u} [Fintype I] [DecidableEq I]
    (hloc0 : GLLocal.{u} true rkWord0) {Rest : Type*} [Fintype Rest]
    (old : List Row8) (hlen : old.length = min (Fintype.card I) ZC + 1) (hunit : ∀ r ∈ old, r.leUnit)
    (P : (I → Owner) → Owner → Rest → (I → Rest) → Prop)
    (hP : ∀ p t, umean Rest (fun x => umean (I → Rest) fun h => if P p t x h then (1 : ℚ) else 0) ≤
      scoreOf old (sameRecent p t).card (sameOwner p t).card) :
    umean (Nibble × (Nibble × BgsRank0) × Rest) (fun x =>
      umean (I → Nibble × (Nibble × BgsRank0) × Rest) fun h =>
        if covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial x.1)
             x.2.1.1 (fun i => (h i).2.1.1) (rkWord0 x.2.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
           P (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
             ((Owner.initial x.1).shift x.2.1.1) x.2.2 (fun i => (h i).2.2)
        then (1 : ℚ) else 0) ≤
      (rootProjDef (Fintype.card I) (stepMatDef true (Fintype.card I) old) : ℚ) / (UNIT : ℚ) := by
  let eU : (I → Nibble × (Nibble × BgsRank0) × Rest) ≃
      (I → Nibble) × (I → (Nibble × BgsRank0) × Rest) :=
    funProdEquiv I Nibble ((Nibble × BgsRank0) × Rest)
  let e1 : (I → (Nibble × BgsRank0) × Rest) ≃ (I → Nibble × BgsRank0) × (I → Rest) :=
    funProdEquiv I (Nibble × BgsRank0) Rest
  let e0 : (I → Nibble × BgsRank0) ≃ (I → Nibble) × (I → BgsRank0) :=
    funProdEquiv I Nibble BgsRank0
  let F : (I → Owner) → Owner → ℚ := fun p t =>
    umean ((Nibble × BgsRank0) × Rest) fun y =>
      umean (I → (Nibble × BgsRank0) × Rest) fun hy =>
        if covGL (sh := shape0) shape0_m p t y.1.1 (fun i => (hy i).1.1) (rkWord0 y.1.2) (fun i => rkWord0 (hy i).1.2) ∧
           P (fun i => (p i).shift (hy i).1.1) (t.shift y.1.1) y.2 (fun i => (hy i).2)
        then (1 : ℚ) else 0
  have hrew : umean (Nibble × (Nibble × BgsRank0) × Rest) (fun x =>
        umean (I → Nibble × (Nibble × BgsRank0) × Rest) fun h =>
          if covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial x.1)
               x.2.1.1 (fun i => (h i).2.1.1) (rkWord0 x.2.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
             P (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
               ((Owner.initial x.1).shift x.2.1.1) x.2.2 (fun i => (h i).2.2)
          then (1 : ℚ) else 0) =
      umean Nibble (fun ut => umean (I → Nibble) fun ui =>
        F (fun i => Owner.initial (ui i)) (Owner.initial ut)) := by
    rw [umean_prod]
    apply umean_congr; intro ut
    have hsplit : ∀ y : (Nibble × BgsRank0) × Rest,
        umean (I → Nibble × (Nibble × BgsRank0) × Rest) (fun h =>
          if covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial ut)
               y.1.1 (fun i => (h i).2.1.1) (rkWord0 y.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
             P (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
               ((Owner.initial ut).shift y.1.1) y.2 (fun i => (h i).2.2)
          then (1 : ℚ) else 0) =
        umean (I → Nibble) (fun ui => umean (I → (Nibble × BgsRank0) × Rest) fun hy =>
          if covGL (sh := shape0) shape0_m (fun i => Owner.initial (ui i)) (Owner.initial ut)
               y.1.1 (fun i => (hy i).1.1) (rkWord0 y.1.2) (fun i => rkWord0 (hy i).1.2) ∧
             P (fun i => (Owner.initial (ui i)).shift (hy i).1.1)
               ((Owner.initial ut).shift y.1.1) y.2 (fun i => (hy i).2)
          then (1 : ℚ) else 0) := fun y => by
      rw [← umean_equiv eU.symm, umean_prod]; rfl
    simp_rw [hsplit]
    exact umean_comm _
  rw [hrew]
  refine rootProj_round_bound (stepMatDef true (Fintype.card I) old)
    (stepMatDef_length true _ _) (stepMatDef_leUnit true _ _) F (fun p t => ?_)
  have hFrew : F p t =
      umean Nibble (fun l => umean (I → Nibble) fun r =>
        umean BgsRank0 fun w => umean (I → BgsRank0) fun wi =>
          (if covGL (sh := shape0) shape0_m p t l r (rkWord0 w) (fun i => rkWord0 (wi i)) then (1 : ℚ) else 0) *
          umean Rest (fun x' => umean (I → Rest) fun h' =>
            if P (fun i => (p i).shift (r i)) (t.shift l) x' h' then (1 : ℚ) else 0)) := by
    dsimp only [F]
    rw [umean_prod, umean_prod]
    apply umean_congr; intro l
    have h1 : ∀ w : BgsRank0,
        umean Rest (fun x' => umean (I → (Nibble × BgsRank0) × Rest) fun hy =>
          if covGL (sh := shape0) shape0_m p t l (fun i => (hy i).1.1) (rkWord0 w) (fun i => rkWord0 (hy i).1.2) ∧
             P (fun i => (p i).shift (hy i).1.1) (t.shift l) x' (fun i => (hy i).2)
          then (1 : ℚ) else 0) =
        umean (I → Nibble) (fun r => umean (I → BgsRank0) fun wi =>
          (if covGL (sh := shape0) shape0_m p t l r (rkWord0 w) (fun i => rkWord0 (wi i)) then (1 : ℚ) else 0) *
          umean Rest (fun x' => umean (I → Rest) fun h' =>
            if P (fun i => (p i).shift (r i)) (t.shift l) x' h' then (1 : ℚ) else 0)) := by
      intro w
      simp_rw [← umean_equiv e1.symm, umean_prod, ← umean_equiv e0.symm, umean_prod]
      rw [umean_comm]
      apply umean_congr; intro r
      rw [umean_comm]
      apply umean_congr; intro wi
      rw [← umean_mul_left]
      apply umean_congr; intro x'
      rw [← umean_mul_left]
      apply umean_congr; intro h'
      by_cases hc : covGL (sh := shape0) shape0_m p t l r (rkWord0 w) (fun i => rkWord0 (wi i))
      · simp only [e1, e0, funProdEquiv, Equiv.coe_fn_symm_mk, hc, ↓reduceIte, true_and, one_mul]
      · simp only [e1, e0, funProdEquiv, Equiv.coe_fn_symm_mk, hc, ↓reduceIte, false_and, zero_mul]
    simp_rw [h1]
    exact umean_comm _
  rw [hFrew]
  exact stepGL_round_bound true rkWord0 hloc0 p t old hlen hunit
    (fun p' t' => umean Rest fun x' => umean (I → Rest) fun h' => if P p' t' x' h' then (1 : ℚ) else 0)
    hP

/-- Full 12-round tape bound `≤ diagVal |I| 0 / UNIT`. -/
theorem passFull_bound.{u} {I : Type u} [Fintype I] [DecidableEq I]
    (hloc0 : GLLocal.{u} true rkWord0) (hlocM : GLLocal.{u} false rkWordM) :
    umean (Nibble × (Nibble × BgsRank0) × SufTape 10) (fun x =>
      umean (I → Nibble × (Nibble × BgsRank0) × SufTape 10) fun h =>
        if covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial x.1)
             x.2.1.1 (fun i => (h i).2.1.1) (rkWord0 x.2.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
           passSuf 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
             ((Owner.initial x.1).shift x.2.1.1) x.2.2 (fun i => (h i).2.2)
        then (1 : ℚ) else 0) ≤
      (diagVal (Fintype.card I) 0 : ℚ) / (UNIT : ℚ) := by
  have h := step0_root_bound (I := I) hloc0 (Rest := SufTape 10)
    (diagMat (Fintype.card I) 1) (diagMat_length _ 1 (by decide)) (diagMat_leUnit _ 1 (by decide))
    (passSuf 10) (passSuf_bound hlocM 10 le_rfl)
  simpa only [diagVal, diagMat_0] using h

/-- Suffix `r0..11` (`1 ≤ r0 ≤ 10`) starting from `Owner.initial u` is bounded by `diagVal |I| r0 / UNIT`. -/
theorem passSufRoot_bound.{u} {I : Type u} [Fintype I] [DecidableEq I]
    (hlocM : GLLocal.{u} false rkWordM) {r0 : Nat} (h1 : 1 ≤ r0) (h10 : r0 ≤ 10) :
    umean (Nibble × SufTape (11 - r0)) (fun x =>
      umean (I → Nibble × SufTape (11 - r0)) fun h =>
        if passSuf (11 - r0) (fun i => Owner.initial (h i).1) (Owner.initial x.1)
             x.2 (fun i => (h i).2)
        then (1 : ℚ) else 0) ≤
      (diagVal (Fintype.card I) r0 : ℚ) / (UNIT : ℚ) := by
  let eU : (I → Nibble × SufTape (11 - r0)) ≃ (I → Nibble) × (I → SufTape (11 - r0)) :=
    funProdEquiv I Nibble (SufTape (11 - r0))
  have hrew : umean (Nibble × SufTape (11 - r0)) (fun x =>
        umean (I → Nibble × SufTape (11 - r0)) fun h =>
          if passSuf (11 - r0) (fun i => Owner.initial (h i).1) (Owner.initial x.1)
               x.2 (fun i => (h i).2)
          then (1 : ℚ) else 0) =
      umean Nibble (fun ut => umean (I → Nibble) fun ui =>
        umean (SufTape (11 - r0)) fun x' => umean (I → SufTape (11 - r0)) fun h' =>
          if passSuf (11 - r0) (fun i => Owner.initial (ui i)) (Owner.initial ut) x' h'
          then (1 : ℚ) else 0) := by
    rw [umean_prod]
    apply umean_congr; intro ut
    simp_rw [← umean_equiv eU.symm, umean_prod]
    rw [umean_comm]
    rfl
  rw [hrew]
  have hsub : 11 - (11 - r0) = r0 := by omega
  have hb := rootProj_round_bound (I := I) (diagMat (Fintype.card I) r0)
    (diagMat_length _ r0 (by omega)) (diagMat_leUnit _ r0 (by omega))
    (fun p t => umean (SufTape (11 - r0)) fun x' => umean (I → SufTape (11 - r0)) fun h' =>
      if passSuf (11 - r0) p t x' h' then (1 : ℚ) else 0)
    (fun p t => by
      have h := passSuf_bound hlocM (11 - r0) (by omega) p t
      rwa [hsub] at h)
  exact hb

/-- Prefix `0..k` starting from `Owner.initial u` is bounded by `prefVal |I| k / UNIT`. -/
theorem passPreRoot_bound.{u} {I : Type u} [Fintype I] [DecidableEq I]
    (hloc0 : GLLocal.{u} true rkWord0) (hlocM : GLLocal.{u} false rkWordM) (k : Nat) :
    umean (Nibble × (Nibble × BgsRank0) × PreTape k) (fun x =>
      umean (I → Nibble × (Nibble × BgsRank0) × PreTape k) fun h =>
        if covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial x.1)
             x.2.1.1 (fun i => (h i).2.1.1) (rkWord0 x.2.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
           passPre k (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
             ((Owner.initial x.1).shift x.2.1.1) x.2.2 (fun i => (h i).2.2)
        then (1 : ℚ) else 0) ≤
      (prefVal (Fintype.card I) k : ℚ) / (UNIT : ℚ) :=
  step0_root_bound (I := I) hloc0 (Rest := PreTape k)
    (prefMat (Fintype.card I) k) (prefMat_length _ k) (prefMat_leUnit _ k)
    (passPre k) (passPre_bound hlocM k)

/-! ### 5. Exact Equivalence `BgsChoice ≃ FullTape` (Rank Rearrangement) & `ForgeDirectFrom H t 0` Bound

With full `0ML` rank tapes, `bgsFullEquiv` is purely a rearrangement of the `BgsChoice` fields. -/

abbrev FullTape : Type := Nibble × (Nibble × BgsRank0) × SufTape 10

noncomputable def bgsToFullTape (b : BgsChoice) : FullTape :=
  (b.uInit,
   (b.leaves0 ⟨0, by decide⟩, b.rk0),
   ((b.leaves0 ⟨1, by decide⟩, b.rkM ⟨0, by decide⟩),
    ((b.leaves0 ⟨2, by decide⟩, b.rkM ⟨1, by decide⟩),
     ((b.leaves0 ⟨3, by decide⟩, b.rkM ⟨2, by decide⟩),
      ((b.leaves0 ⟨4, by decide⟩, b.rkM ⟨3, by decide⟩),
       ((b.leaves0 ⟨5, by decide⟩, b.rkM ⟨4, by decide⟩),
        ((b.leaves0 ⟨6, by decide⟩, b.rkM ⟨5, by decide⟩),
         ((b.leaves0 ⟨7, by decide⟩, b.rkM ⟨6, by decide⟩),
          ((b.leaves0 ⟨8, by decide⟩, b.rkM ⟨7, by decide⟩),
           ((b.leaves0 ⟨9, by decide⟩, b.rkM ⟨8, by decide⟩),
            ((b.leaves0 ⟨10, by decide⟩, b.rkM ⟨9, by decide⟩),
             (b.leaf11, b.rk11))))))))))))

noncomputable def fullTapeToBgs (x : FullTape) : BgsChoice :=
  let (u, (l0, w0),
       ((l1, w1), ((l2, w2), ((l3, w3), ((l4, w4), ((l5, w5),
        ((l6, w6), ((l7, w7), ((l8, w8), ((l9, w9), ((l10, w10), (l11, w11)))))))))))) := x
  { uInit := u
    leaves0 := fun k =>
      match k.val with
      | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3 | 4 => l4 | 5 => l5
      | 6 => l6 | 7 => l7 | 8 => l8 | 9 => l9 | _ => l10
    leaf11 := l11
    rk0 := w0
    rkM := fun k =>
      match k.val with
      | 0 => w1 | 1 => w2 | 2 => w3 | 3 => w4 | 4 => w5 | 5 => w6
      | 6 => w7 | 7 => w8 | 8 => w9 | _ => w10
    rk11 := w11 }

noncomputable def bgsFullEquiv : BgsChoice ≃ FullTape where
  toFun := bgsToFullTape
  invFun := fullTapeToBgs
  left_inv b := by
    cases b with
    | mk u l0 l11 r0 rM r11 =>
      simp only [bgsToFullTape, fullTapeToBgs, BgsChoice.mk.injEq, true_and, and_true]
      constructor
      · funext k; fin_cases k <;> rfl
      · funext k; fin_cases k <;> rfl
  right_inv x := by
    rcases x with ⟨u, ⟨l0, w0⟩, ⟨⟨l1, w1⟩, ⟨⟨l2, w2⟩, ⟨⟨l3, w3⟩, ⟨⟨l4, w4⟩, ⟨⟨l5, w5⟩,
      ⟨⟨l6, w6⟩, ⟨⟨l7, w7⟩, ⟨⟨l8, w8⟩, ⟨⟨l9, w9⟩, ⟨⟨l10, w10⟩, ⟨l11, w11⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    rfl

theorem r0Digit_eq_word (rk : BgsRank0) (k : Fin 4) :
    r0Digit rk k = ((rkWord0 rk).val k).val := rfl

theorem rMDigit_eq_word (rk : BgsRankM) (k : Fin 4) :
    rMDigit rk k = ((rkWordM rk).val k).val := rfl

theorem rLDigit_eq_word (rk : BgsRankL) (k : Fin 3) :
    rLDigit rk k = ((rkWordL rk).val k).val := rfl

/-- Helper: `coveredGLDirect H t r` implies `covGL` at round `r` with `bgsOwner`. -/
theorem coveredGLDirect_implies_covGL0 {I : Type*} (H : I → BgsChoice) (t : BgsChoice)
    (h : coveredGLDirect H t ⟨0, by decide⟩) :
    covGL (sh := shape0) shape0_m (fun i => bgsOwner (H i) ⟨0, by decide⟩) (bgsOwner t ⟨0, by decide⟩)
      (t.leaves0 ⟨0, by decide⟩) (fun i => (H i).leaves0 ⟨0, by decide⟩)
      (rkWord0 t.rk0) (fun i => rkWord0 (H i).rk0) := by
  rw [covGL_iff_full]
  intro d
  rcases h d with ⟨i, ho, hm⟩ | hcr
  · exact Or.inl ⟨i, ho, hm⟩
  · right; intro x hx
    obtain ⟨i, hi⟩ := hcr x hx
    exact ⟨i, (bgsOwner_succ (H i) ⟨0, by decide⟩).symm.trans hi⟩

theorem coveredGLDirect_implies_covGLM {I : Type*} (H : I → BgsChoice) (t : BgsChoice)
    (r : Fin 10) (h : coveredGLDirect H t ⟨r.val + 1, by omega⟩) :
    covGL (sh := shapeM) shapeM_m
      (fun i => bgsOwner (H i) ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩)
      (bgsOwner t ⟨r.val + 1, by unfold BGS_ROUNDS; omega⟩)
      (t.leaves0 ⟨r.val + 1, by omega⟩) (fun i => (H i).leaves0 ⟨r.val + 1, by omega⟩)
      (rkWordM (t.rkM r)) (fun i => rkWordM ((H i).rkM r)) := by
  rw [covGL_iff_full]
  intro d
  rcases h d with ⟨i, ho, hm⟩ | hcr
  · exact Or.inl ⟨i, ho, by
      have h1 : (fun k : Fin 4 => ((rkWordM (t.rkM r)).val ⟨k.val, by rw [shapeM_m]; exact k.isLt⟩).val) = rMDigit (t.rkM r) :=
        funext fun k => rfl
      have h2 : (fun k : Fin 4 => ((rkWordM ((H i).rkM r)).val ⟨k.val, by rw [shapeM_m]; exact k.isLt⟩).val) = rMDigit ((H i).rkM r) :=
        funext fun k => rfl
      rw [h1, h2]
      simpa [bgsWordGL, bgsWordM] using hm⟩
  · right; intro x hx
    obtain ⟨i, hi⟩ := hcr x hx
    exact ⟨i, (bgsOwner_succ (H i) ⟨r.val + 1, by omega⟩).symm.trans hi⟩

/-- Helper: relaxing `bgsOwner _ r` (`r ≥ 1`) to `Owner.initial (leaves0 (r - 1))` weakens `covGL`. -/
theorem covGL_relax_initial {I : Type*} {sh : BgsShape} (hm : sh.m = 4)
    (p : I → Owner) (t : Owner) (l : Nibble) (r : I → Nibble)
    (w : ValidCW sh) (wi : I → ValidCW sh)
    (h : covGL hm p t l r w wi) :
    covGL hm (fun i => Owner.initial (p i).recent) (Owner.initial t.recent) l r w wi := by
  rw [covGL_iff_full] at h ⊢
  intro d
  rcases h d with ⟨i, ho, hme⟩ | hcr
  · exact Or.inl ⟨i, by rw [ho], hme⟩
  · right; intro x hx
    obtain ⟨i, hi⟩ := hcr x hx
    refine ⟨i, ?_⟩
    rw [Owner.shift_eq] at hi ⊢
    exact hi

/-- Direct 12-round coverage on `BgsChoice` is bounded by `diagVal q 0 / UNIT` (rank tapes;
    `BgsChoice` is uniform on its rank fields). -/
theorem umean_forgeDirectFrom_0_le (hloc0 : GLLocal.{0} true rkWord0)
    (hlocM : GLLocal.{0} false rkWordM) (q : Nat) :
    umean (Fin q → BgsChoice) (fun H =>
      umean BgsChoice (fun t => if ForgeDirectFrom H t 0 then (1 : ℚ) else 0)) ≤
      (diagVal q 0 : ℚ) / (UNIT : ℚ) := by
  have himp : ∀ (H : Fin q → BgsChoice) (t : BgsChoice),
      ForgeDirectFrom H t 0 →
      covGL (sh := shape0) shape0_m (fun i => Owner.initial (bgsToFullTape (H i)).1)
        (Owner.initial (bgsToFullTape t).1)
        (bgsToFullTape t).2.1.1 (fun i => (bgsToFullTape (H i)).2.1.1)
        (rkWord0 (bgsToFullTape t).2.1.2) (fun i => rkWord0 (bgsToFullTape (H i)).2.1.2) ∧
      passSuf 10
        (fun i => (Owner.initial (bgsToFullTape (H i)).1).shift (bgsToFullTape (H i)).2.1.1)
        ((Owner.initial (bgsToFullTape t).1).shift (bgsToFullTape t).2.1.1)
        (bgsToFullTape t).2.2 (fun i => (bgsToFullTape (H i)).2.2) := by
    intro H t ⟨hgl, h11⟩
    have hr0 := coveredGLDirect_implies_covGL0 H t (hgl ⟨0, by decide⟩ (Nat.zero_le _))
    have hrm (k : Fin 10) := coveredGLDirect_implies_covGLM H t k (hgl ⟨k.val + 1, by omega⟩ (Nat.zero_le _))
    exact ⟨hr0, hrm 0, hrm 1, hrm 2, hrm 3, hrm 4, hrm 5, hrm 6, hrm 7, hrm 8, hrm 9, h11⟩
  let eH : (Fin q → BgsChoice) ≃ (Fin q → FullTape) :=
    Equiv.arrowCongr (Equiv.refl (Fin q)) bgsFullEquiv
  calc umean (Fin q → BgsChoice) (fun H =>
          umean BgsChoice (fun t => if ForgeDirectFrom H t 0 then (1 : ℚ) else 0))
      ≤ umean (Fin q → BgsChoice) (fun H =>
          umean BgsChoice (fun t =>
            if covGL (sh := shape0) shape0_m (fun i => Owner.initial (bgsToFullTape (H i)).1)
                 (Owner.initial (bgsToFullTape t).1)
                 (bgsToFullTape t).2.1.1 (fun i => (bgsToFullTape (H i)).2.1.1)
                 (rkWord0 (bgsToFullTape t).2.1.2) (fun i => rkWord0 (bgsToFullTape (H i)).2.1.2) ∧
               passSuf 10
                 (fun i => (Owner.initial (bgsToFullTape (H i)).1).shift (bgsToFullTape (H i)).2.1.1)
                 ((Owner.initial (bgsToFullTape t).1).shift (bgsToFullTape t).2.1.1)
                 (bgsToFullTape t).2.2 (fun i => (bgsToFullTape (H i)).2.2)
            then (1 : ℚ) else 0)) := by
        refine umean_mono fun H => umean_mono fun t => ?_
        by_cases hf : ForgeDirectFrom H t 0
        · rw [if_pos hf, if_pos (himp H t hf)]
        · rw [if_neg hf]; split_ifs <;> norm_num
    _ = umean FullTape (fun x => umean (Fin q → FullTape) fun h =>
          if covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial x.1)
               x.2.1.1 (fun i => (h i).2.1.1) (rkWord0 x.2.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
             passSuf 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
               ((Owner.initial x.1).shift x.2.1.1) x.2.2 (fun i => (h i).2.2)
          then (1 : ℚ) else 0) := by
        let G : FullTape → (Fin q → FullTape) → ℚ := fun x h =>
          if covGL (sh := shape0) shape0_m (fun i => Owner.initial (h i).1) (Owner.initial x.1)
               x.2.1.1 (fun i => (h i).2.1.1) (rkWord0 x.2.1.2) (fun i => rkWord0 (h i).2.1.2) ∧
             passSuf 10 (fun i => (Owner.initial (h i).1).shift (h i).2.1.1)
               ((Owner.initial x.1).shift x.2.1.1) x.2.2 (fun i => (h i).2.2)
          then (1 : ℚ) else 0
        rw [umean_comm]
        change umean BgsChoice (fun t => umean (Fin q → BgsChoice) (fun H => G (bgsFullEquiv t) (eH H))) =
          umean FullTape (fun x => umean (Fin q → FullTape) (G x))
        rw [umean_equiv bgsFullEquiv (fun x => umean (Fin q → BgsChoice) (fun H => G x (eH H)))]
        exact umean_congr fun x => umean_equiv eH (G x)
    _ ≤ (diagVal q 0 : ℚ) / (UNIT : ℚ) := by
        simpa only [Fintype.card_fin] using passFull_bound (I := Fin q) hloc0 hlocM

/-! ### 6. Local-Table Bound Plug-In (`glLocal0`, `glLocalM`)

`glLocal0` / `glLocalM` are the only place where the guardless local-table certificate enters the
Occ chain; everything above is generic in the codeword law.

The weighted local-table bounds `OccLocalCert.guardlessLocalBoundW0` / `WM` (rank form,
over any rank map whose fibers carry the row multiplicities `bgsW0` / `bgsWM`, listed by
`OccLocalWCut0.wt0` / `OccLocalWCutM.wtM` through `BgsWOrder.bgsW0_hW` / `bgsWM_hW`), instantiated at the
rank-tape maps `rkWord0` / `rkWordM` (`= r0Word` / `rMWord`, fibers `card_r0Word_fiber` /
`card_rMWord_fiber`) and converted to `umean` form by `glLocal_of_card`. -/

theorem rkWord0_eq_r0Word (rk : BgsRank0) : rkWord0 rk = r0Word rk :=
  Subtype.ext (funext fun _ => Fin.ext rfl)

theorem rkWordM_eq_rMWord (rk : BgsRankM) : rkWordM rk = rMWord rk :=
  Subtype.ext (funext fun _ => Fin.ext rfl)

/-- Rank fiber of a round-0 codeword on the rank tape = its row multiplicity. -/
theorem card_rkWord0_fiber (w : ValidCW shape0) :
    (Finset.univ.filter (fun rk : BgsRank0 => rkWord0 rk = w)).card = bgsW0 w := by
  simp only [rkWord0_eq_r0Word]; exact card_r0Word_fiber w

/-- Rank fiber of a middle-round codeword on the rank tape = its row multiplicity. -/
theorem card_rkWordM_fiber (w : ValidCW shapeM) :
    (Finset.univ.filter (fun rk : BgsRankM => rkWordM rk = w)).card = bgsWM w := by
  simp only [rkWordM_eq_rMWord]; exact card_rMWord_fiber w

private theorem unit_dataL_eq : OccLocalDataL.UNIT = UNIT := by
  unfold OccLocalDataL.UNIT UNIT; rfl

theorem glLocal0.{u} : GLLocal.{u} true rkWord0 :=
  glLocal_of_card true rkWord0 fun l H O U _ _ _ => by
    have h := OccLocalCert.guardlessLocalBoundW0 bgsW0 BgsWOrder.bgsW0_hW l rkWord0
      (fun a => by unfold OccLocalCert.mult; convert card_rkWord0_fiber a) H O U
    unfold OccLocalCert.locNumR at h
    rw [unit_dataL_eq] at h
    push_cast at h
    exact h

theorem glLocalM.{u} : GLLocal.{u} false rkWordM :=
  glLocal_of_card false rkWordM fun l H O U _ _ _ => by
    have h := OccLocalCert.guardlessLocalBoundWM bgsWM BgsWOrder.bgsWM_hW l rkWordM
      (fun a => by unfold OccLocalCert.mult; convert card_rkWordM_fiber a) H O U
    unfold OccLocalCert.locNumR at h
    rw [unit_dataL_eq] at h
    push_cast at h
    exact h

end ClassicalBridge

end ShrincsGolfCandidate.M167_2832.OccDPBridge
