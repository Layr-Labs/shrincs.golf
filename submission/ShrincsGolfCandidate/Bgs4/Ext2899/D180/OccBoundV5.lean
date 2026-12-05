import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccConditionV5
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccLocalWeighted
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccMono_D180
import ShrincsGolfCandidate.Bgs4.Ext2899.D180.OccEndpointsV5

/-! Single-target occupancy dominance for the De Bruijn recurrence. -/

namespace ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ

open ShrincsGolfCandidate.RhoB2.DeBruijn
open TransitionAverage
open scoped BigOperators
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

private abbrev KeptRanks := Fin BGS_NK ≃ {k : Fin BGS_N // k ∈ BgsLocal.keptRanks}

private def keptDigits (kept : KeptRanks) (k : Fin BGS_NK) : Codebook.BgsDigits :=
  Codebook.bgsUnrank (kept k).val

private def layerCovered {ι : Type*} (kept : KeptRanks) (t : LeafRank) (xs : ι → LeafRank) : Prop :=
  ∀ i : Fin 6, ∃ a : ι, BgsLocal.priorCoversReq
    (t.1, keptDigits kept t.2) ((xs a).1, keptDigits kept (xs a).2) i

private instance {ι : Type*} [Fintype ι] (kept : KeptRanks) (t : LeafRank) (xs : ι → LeafRank) :
    Decidable (layerCovered kept t xs) := by
  unfold layerCovered
  infer_instance

private instance : Nonempty LeafRank := ⟨(0, ⟨0, by decide⟩)⟩

private noncomputable def transitionMass {q : ℕ} {target : Owner} (law : OwnerLaw q target) (a : Fin q)
    (x : Owner × LeafRank) : ℚ := law.mass a x.1 * uniformMass LeafRank x.2

private theorem transitionMass_nonneg {q : ℕ} {target : Owner} (law : OwnerLaw q target) (a : Fin q)
    (x : Owner × LeafRank) : 0 ≤ transitionMass law a x :=
  mul_nonneg (law.mass_nonneg _ _) (uniformLeafRank_nonneg _)

private theorem transitionMass_sum {q : ℕ} {target : Owner} (law : OwnerLaw q target) (a : Fin q) :
    ∑ x, transitionMass law a x = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [transitionMass, ← Finset.mul_sum, uniformMass_total, mul_one]
  exact law.mass_sum a

private def hitsNext (target : Owner) (leaf : Fin 32) (z : Owner × LeafRank) : Bool :=
  decide (nextOwner z.1 z.2.1 = nextOwner target leaf)

private noncomputable def stepValue {q : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (target : Owner) (t : LeafRank) (G : ℕ → ℚ) (z : Fin q → Owner × LeafRank) : ℚ := by
  classical
  exact if coversOne digits (fun a => (z a).1) target t (fun a => (z a).2)
    then G (∑ a, if hitsNext target t.1 (z a) then 1 else 0) else 0

private theorem oneLayer_sat {q r : ℕ} {target : Owner} (law : OwnerLaw q target)
    (digits : Fin BGS_NK → Codebook.BgsDigits) (t : LeafRank)
    (hj : 11 ≤ law.active.card) (hMono : Monotone (continuation q r)) :
    productMean (transitionMass law) (stepValue digits target t (continuation q r)) ≤
      continuation q (r + 1) law.active.card := by
  refine (productMean_mono (transitionMass_nonneg law) (fun zs => ?_)).trans
    ((independent_hits_le (transitionMass law) (fun _ => hitsNext target t.1) (1 / 32)
      (transitionMass_nonneg law) (transitionMass_sum law)
      (fun a => by simpa [hitsNext, transitionMass] using law.anyHit_le t.1 a)
      (by norm_num) (by norm_num) (continuation q r) hMono 0).trans ?_)
  · unfold stepValue
    split_ifs
    · simp
    · exact continuation_nonneg _ _ _
  · simp only [Fintype.card_fin, zero_add]
    exact step_saturated q r _ hj (by simpa using Finset.card_le_univ law.active)

private theorem oneLayer_empty {q r : ℕ} {target : Owner} (law : OwnerLaw q target)
    (digits : Fin BGS_NK → Codebook.BgsDigits) (t : LeafRank) (h : law.active = ∅) :
    productMean (transitionMass law) (stepValue digits target t (continuation q r)) ≤
      continuation q (r + 1) law.active.card := by
  rw [h, Finset.card_empty, continuation_zero]
  have hzero : productMean (transitionMass law) (stepValue digits target t (continuation q r)) =
      productMean (transitionMass law) (fun _ => 0) := by
    apply productMean_eq_on_support (transitionMass_nonneg law)
    intro zs hz
    unfold stepValue
    apply if_neg
    intro hc
    obtain ⟨a, ha, _⟩ := hc 0
    have hm : 0 < law.mass a (zs a).1 :=
      pos_of_mul_pos_left (hz a) (uniformLeafRank_nonneg _)
    have hmem := (law.support a _ hm).mp ha
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  rw [hzero, productMean_const _ (transitionMass_sum law)]
 
private theorem localMeasure {q : ℕ} (kept : KeptRanks) (A : Finset (Fin q))
    (leaf : Fin 32) (F : ℕ → ℚ) :
    productMean (fun _ : {a // a ∈ A} => uniformMass LeafRank) (fun xs =>
      ∑ rank : Fin BGS_NK, uniformMass (Fin BGS_NK) rank *
        (if layerCovered kept (leaf,rank) xs then
          F (∑ i : {a // a ∈ A}, if (xs i).1 = leaf then 1 else 0) else 0)) =
    ((32 : ℚ) ^ A.card)⁻¹ * ∑ lA : {a // a ∈ A} → Fin 32,
      (((BGS_NK : ℚ) ^ (A.card + 1))⁻¹ *
        ∑ tgtRk : Fin BGS_NK, ∑ rA : {a // a ∈ A} → Fin BGS_NK,
          if ∀ i : Fin 6, ∃ a : {a // a ∈ A},
              BgsLocal.priorCoversReq (leaf, keptDigits kept tgtRk) (lA a, keptDigits kept (rA a)) i
          then (1 : ℚ) else 0) *
        F (Finset.univ.filter fun a => lA a = leaf).card := by
  classical
  have hprod : ∀ x : LeafRank,
      uniformMass LeafRank x = uniformMass (Fin 32) x.1 * uniformMass (Fin BGS_NK) x.2 := by
    intro x
    simp [uniformMass, Fintype.card_prod, Nat.cast_mul, mul_comm]
  let I := {a // a ∈ A}
  let Y (xs : I → LeafRank) := ∑ rank : Fin BGS_NK, uniformMass (Fin BGS_NK) rank *
        (if layerCovered kept (leaf,rank) xs then
          F (∑ i : I, if (xs i).1 = leaf then (1 : ℕ) else 0) else 0)
  change productMean (fun _ : I => uniformMass LeafRank) Y = _
  rw [show (fun _ : I => uniformMass LeafRank) =
      (fun _ (x : LeafRank) => uniformMass (Fin 32) x.1 * uniformMass (Fin BGS_NK) x.2)
    from funext fun _ => funext hprod,
    ← productMean_product (fun _ : I => uniformMass (Fin 32)) (fun _ => uniformMass (Fin BGS_NK)) Y]
  have hn : Fintype.card {a // a ∈ A} = A.card := Fintype.card_coe _
  have hI : Fintype.card I = A.card := hn
  simp only [productMean, uniformMass, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hI, Nat.cast_ofNat, inv_pow]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun lA _ => ?_
  apply congrArg (((32 : ℚ) ^ A.card)⁻¹ * ·)
  unfold Y
  simp only [uniformMass, Fintype.card_fin]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun tgtRank _ => Finset.sum_congr rfl fun rA _ => ?_
  rw [show (∑ i : I, if lA i = leaf then (1 : ℕ) else 0) =
      (Finset.univ.filter fun a => lA a = leaf).card by rw [Finset.sum_boole]; rfl]
  let P := ∀ i : Fin 6, ∃ a : I,
    BgsLocal.priorCoversReq (leaf, keptDigits kept tgtRank) (lA a, keptDigits kept (rA a)) i
  have hP : layerCovered kept (leaf, tgtRank) (fun a => (lA a, rA a)) ↔ P := Iff.rfl
  by_cases hp : P
  · rw [if_pos (hP.mpr hp), if_pos hp]
    ring
  · rw [if_neg (fun h => hp (hP.mp h)), if_neg hp]
    ring

/-- In a nonsaturated layer, only inactive priors are charged the cold
    binomial transition. The contribution from active priors is exact. -/
private theorem outside_bound {q : ℕ} {target : Owner} (law : OwnerLaw q target) (kept : KeptRanks)
    (t : LeafRank) (G : ℕ → ℚ) (hm : Monotone G) :
    productMean (transitionMass law) (stepValue (keptDigits kept) target t G) ≤
      productMean (fun _ : {a // a ∈ law.active} => uniformMass LeafRank) (fun xs =>
        if layerCovered kept t xs then
          average (1 / 128) (q - law.active.card) (fun v =>
            G ((∑ i : {a // a ∈ law.active}, if (xs i).1 = t.1 then 1 else 0) + v))
        else 0) := by
  classical
  let A := {a // a ∈ law.active}
  let C := {a : Fin q // a ∉ law.active}
  let α := Owner × LeafRank
  let p := transitionMass law
  let join (act : A → α) (cold : C → α) (a : Fin q) : α :=
    if h : a ∈ law.active then act ⟨a, h⟩ else cold ⟨a, h⟩
  let L (xs : A → LeafRank) := if layerCovered kept t xs then
      average (1 / 128) (q - law.active.card) (fun v =>
        G ((∑ i : A, if (xs i).1 = t.1 then 1 else 0) + v))
    else 0
  have hcard : Fintype.card C = q - law.active.card := by
    have e : C ≃ {a // a ∈ (Finset.univ : Finset (Fin q)) \ law.active} :=
      Equiv.subtypeEquivRight (fun _ => by simp)
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hproj (a : A) (lr : LeafRank) :
      observationMass (p a.val) (fun x : α => x.2) lr = uniformMass LeafRank lr := by
    unfold observationMass
    rw [Fintype.sum_prod_type]
    simp only [p, transitionMass, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul,
      law.mass_sum, one_mul]
  let J (act : A → α) := productMean (fun a : C => p a.val) (fun cold =>
    stepValue (keptDigits kept) target t G (join act cold))
  let M (act : A → α) := L (fun a => (act a).2)
  have hSplit : productMean p (stepValue (keptDigits kept) target t G) =
      productMean (fun a : A => p a.val) J :=
    productMean_split (fun a : Fin q => a ∈ law.active) p (stepValue (keptDigits kept) target t G)
  rw [hSplit]
  change _ ≤ productMean (fun _ : A => uniformMass LeafRank) L
  have hL : productMean (fun a : A => p a.val) M =
      productMean (fun _ : A => uniformMass LeafRank) L := by
    unfold M
    rw [productMean_map_on (fun a : A => p a.val) (fun a => transitionMass_nonneg law a.val) (fun _ (x : α) => x.2) L]
    exact congrArg (fun w => productMean w L) (funext fun a => funext (hproj a))
  rw [← hL]
  refine productMean_le_on_support (p := fun a : A => p a.val) (f := J) (g := M)
    (fun a x => transitionMass_nonneg law a.val x) ?_
  intro act hact
  let loc (a : A) := (act a).2
  let full := join act
  let n₀ := ∑ i : A, if (loc i).1 = t.1 then (1 : ℕ) else 0
  let coldHit (z : α) := hitsNext target t.1 z
  have howner (a : A) : (act a).1 = target := by
    have hmass : 0 < law.mass a.val (act a).1 * uniformMass LeafRank (act a).2 := hact a
    exact (law.support a.val _ (pos_of_mul_pos_left hmass (uniformLeafRank_nonneg _))).mpr a.2
  have hpoint : productMean (fun a : C => p a.val) (fun cold => stepValue (keptDigits kept) target t G (full cold)) =
      productMean (fun a : C => p a.val) (fun cold =>
        if layerCovered kept t loc then G (n₀ + ∑ a : C, if coldHit (cold a) then 1 else 0) else 0) := by
    apply productMean_eq_on_support (p := fun a : C => p a.val)
      (fun a x => transitionMass_nonneg law a.val x)
    intro cold hc
    have hnever (a : C) : (cold a).1 ≠ target := fun he =>
      a.2 ((law.support a.val _ (pos_of_mul_pos_left (hc a) (uniformLeafRank_nonneg _))).mp he)
    have hcov : coversOne (keptDigits kept) (fun a => (full cold a).1) target t (fun a => (full cold a).2) ↔
        layerCovered kept t loc := by
      apply forall_congr' fun i => ?_
      constructor
      · rintro ⟨a, ha, hr⟩
        by_cases hm : a ∈ law.active
        · exact ⟨⟨a, hm⟩, by simpa [full, join, hm, loc] using hr⟩
        · exact (hnever ⟨a, hm⟩ (by simpa [full, join, hm] using ha)).elim
      · rintro ⟨a, ha⟩
        exact ⟨a.val, by simp [full, join, a.2, howner], by simpa [full, join, loc, a.2] using ha⟩
    have hcount : (∑ a : Fin q, if hitsNext target t.1 (full cold a) then (1 : ℕ) else 0) =
        n₀ + ∑ a : C, if coldHit (cold a) then 1 else 0 := by
      have hA : (∑ i : A, if hitsNext target t.1 (full cold i.val) then (1 : ℕ) else 0) = n₀ := by
        unfold n₀
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [full, join, i.2, hitsNext, howner, nextOwner, OwnerTransition.next_eq_iff, loc]
      have hC : (∑ i : C, if hitsNext target t.1 (full cold i.val) then (1 : ℕ) else 0) =
          ∑ i : C, if coldHit (cold i) then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [full, join, i.2, coldHit]
      exact (sum_split (fun a : Fin q => a ∈ law.active)
        (fun a => if hitsNext target t.1 (full cold a) then (1 : ℕ) else 0)).trans (congrArg₂ Nat.add hA hC)
    simp only [stepValue, hcov, hcount]
  change productMean (fun a : C => p a.val) (fun cold => stepValue (keptDigits kept) target t G (full cold)) ≤ L loc
  rw [hpoint]
  by_cases hcov : layerCovered kept t loc
  · simp only [L, hcov, ↓reduceIte]
    rw [← hcard]
    exact independent_hits_le (fun a : C => p a.val) (fun _ => coldHit) (1 / 128)
      (fun a => transitionMass_nonneg law a.val) (fun a => transitionMass_sum law a.val)
      (fun a => by simpa [p, transitionMass, coldHit, hitsNext] using law.coldHit_le t.1 a.2)
      (by norm_num) (by norm_num) G hm n₀
  · simp [L, hcov, productMean]

private theorem run_one_succ {q r : ℕ} (digits : Fin BGS_NK → Codebook.BgsDigits)
    (owners : Fin q → Owner) (target : Owner) :
    run digits (r + 1) (fun a => (owners a).val) (fun _ : Fin 1 => target.val) =
      ∑ t : LeafRank, uniformMass LeafRank t *
        productMean (fun _ : Fin q => uniformMass LeafRank)
          (fun xs => if coversLayer digits (fun a => (owners a).val) (fun _ : Fin 1 => target.val) xs (fun _ => t)
            then run digits r (fun a => child (owners a).val (xs a)) (fun _ : Fin 1 => child target.val t) else 0) := by
  classical
  rw [run, productMean_succ]
  apply Finset.sum_congr rfl
  intro t _
  rw [productMean_zero]
  have h : (Fin.cons t Fin.elim0 : Fin 1 → LeafRank) = fun _ => t := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  rw [h]

private theorem lawRun_succ_le {q r : ℕ} {target : Owner} (kept : KeptRanks) (law : OwnerLaw q target)
    (h : ∀ (target' : Owner) (law' : OwnerLaw q target'),
      law'.active.Nonempty → lawRun (keptDigits kept) r law' ≤ continuation q r law'.active.card) :
    lawRun (keptDigits kept) (r + 1) law ≤
      ∑ t : LeafRank, uniformMass LeafRank t *
        productMean (transitionMass law) (stepValue (keptDigits kept) target t (continuation q r)) := by
  classical
  unfold lawRun
  simp_rw [run_one_succ, productMean_sum, productMean_mul]
  apply Finset.sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (uniformLeafRank_nonneg _)
  let F (z : Fin q → Owner × LeafRank) := stepValue (keptDigits kept) target t (continuation q r) z
  change _ ≤ productMean (fun i z => law.mass i z.1 * uniformMass LeafRank z.2) F
  rw [← productMean_product]
  apply productMean_mono law.mass_nonneg
  intro curr
  have hh := conditional_step_le (r := r) (keptDigits kept) (continuation q r) h curr target t
  apply le_trans hh
  apply productMean_mono (fun _ => uniformLeafRank_nonneg)
  intro xs
  have hcount :
      (∑ a : Fin q, if hitsNext target t.1 (curr a, xs a) then (1 : ℕ) else 0) =
        (Finset.univ.filter fun a => nextOwner (curr a) (xs a).1 = nextOwner target t.1).card := by
    simp only [hitsNext, decide_eq_true_eq, Finset.sum_boole] <;> rfl
  simp only [F, stepValue, hcount, coversLayer_one]
  exact le_rfl

private theorem lawRun_succ_clamped {q r : ℕ} {target : Owner} (kept : KeptRanks) (law : OwnerLaw q target)
    (hMono : Monotone (continuation q r))
    (h : ∀ (target' : Owner) (law' : OwnerLaw q target'),
      law'.active.Nonempty → lawRun (keptDigits kept) r law' ≤ continuation q r law'.active.card) :
    lawRun (keptDigits kept) (r + 1) law ≤ continuation q (r + 1) law.active.card := by
  classical
  refine (lawRun_succ_le kept law h).trans ?_
  by_cases hsat : 11 ≤ law.active.card
  · have hb := Finset.sum_le_sum (s := Finset.univ) fun t (_ : t ∈ (Finset.univ : Finset LeafRank)) =>
      mul_le_mul_of_nonneg_left (oneLayer_sat law (keptDigits kept) t hsat hMono) (uniformLeafRank_nonneg t)
    rwa [← Finset.sum_mul, uniformMass_total, one_mul] at hb
  by_cases hno : law.active = ∅
  · exact (Finset.sum_le_sum (s := Finset.univ) fun t (_ : t ∈ (Finset.univ : Finset LeafRank)) =>
      mul_le_mul_of_nonneg_left (oneLayer_empty law (keptDigits kept) t hno) (uniformLeafRank_nonneg t)).trans_eq
        (by rw [← Finset.sum_mul, uniformMass_total, one_mul])
  let A := {a // a ∈ law.active}
  let f (v : ℕ) := average (1 / 128) (q - law.active.card) (fun u => continuation q r (v + u))
  have hf : ∀ v, 0 ≤ f v :=
    fun _ => average_nonneg (by norm_num) (by norm_num) _ (fun _ => continuation_nonneg q r _)
  have hcap : law.active.card ≤ 10 := by omega
  have hpos : 1 ≤ law.active.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hno)
  have hj : law.active.card ≤ q := by simpa using Finset.card_le_univ law.active
  let Q (t : LeafRank) := productMean (fun _ : A => uniformMass LeafRank) (fun xs =>
    if layerCovered kept t xs then f (∑ i : A, if (xs i).1 = t.1 then 1 else 0) else 0)
  have hmid :
      (∑ t : LeafRank, uniformMass LeafRank t *
        productMean (transitionMass law) (stepValue (keptDigits kept) target t (continuation q r))) ≤
      ∑ t : LeafRank, uniformMass LeafRank t * Q t :=
    Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
      (outside_bound law kept t (continuation q r) hMono) (uniformLeafRank_nonneg t)
  refine hmid.trans ?_
  rw [Fintype.sum_prod_type]
  have hprod (leaf : Fin 32) (rk : Fin BGS_NK) :
      uniformMass LeafRank (leaf,rk) = uniformMass (Fin 32) leaf * uniformMass (Fin BGS_NK) rk := by
    simp [uniformMass, Fintype.card_prod, Nat.cast_mul, mul_comm]
  simp_rw [hprod, mul_assoc, ← Finset.mul_sum]
  have hLeaf (leaf : Fin 32) :
      (∑ rk : Fin BGS_NK, uniformMass _ rk * Q (leaf,rk)) ≤ continuation q (r + 1) law.active.card := by
    unfold Q
    simp_rw [← productMean_mul _ _ (uniformMass _ _), ← productMean_sum]
    rw [localMeasure]
    exact (local_weighted_bound kept law.active leaf f hf hpos hcap).trans (step_normal q r _ hpos hcap hj)
  refine (Finset.sum_le_sum fun leaf _ =>
    mul_le_mul_of_nonneg_left (hLeaf leaf) (by unfold uniformMass; positivity)).trans_eq ?_
  rw [← Finset.sum_mul, uniformMass_total, one_mul]

theorem continuation_mono (q r : ℕ) (hq0 : 1 ≤ q) (hq : q ≤ Q_MAX) (hr : r ≤ BGS_R) :
    Monotone (continuation q r) := by
  apply monotone_nat_of_le_succ
  intro n
  by_cases hn : n < min q 11
  · simp only [continuation, Nat.min_eq_left hn.le, Nat.min_eq_left (Nat.succ_le_of_lt hn)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast clampedVec_get_succ_le q r n hq0 hq hr hn)
      (by positivity)
  · have hs : min q 11 ≤ n := by omega
    simp [continuation, Nat.min_eq_right hs, Nat.min_eq_right (hs.trans (Nat.le_succ n))]

theorem lawRun_clamped {q r : ℕ} {target : Owner} (kept : KeptRanks) (law : OwnerLaw q target)
    (hq0 : 1 ≤ q) (hq : q ≤ Q_MAX) (hr : r ≤ BGS_R) (ha : law.active.Nonempty) :
    lawRun (keptDigits kept) r law ≤ continuation q r law.active.card := by
  induction r generalizing target with
  | zero =>
    rw [lawRun_zero, continuation_base _ _ hq0 (Finset.card_pos.mpr ha)]
  | succ r ih =>
    exact lawRun_succ_clamped kept law (continuation_mono q r hq0 hq (by omega))
      (fun target' law' hn => ih law' (by omega) hn)

private def liftOwner (u : Fin 16) : Owner := ⟨u.val, by have := u.isLt; omega⟩

private def initialHit (target owner : Fin 16) : Bool := decide (owner = target)

private theorem initialHitMass (target : Fin 16) (b : Bool) :
    observationMass (uniformMass (Fin 16)) (initialHit target) b = if b then 1 / 16 else 15 / 16 := by
  cases b with
  | false =>
    rw [observationMass, uniformMass_event]
    have h : (Finset.univ.filter fun x => initialHit target x = false) =
        OwnerTransition.initialMiss target := by
      ext x
      simp [initialHit, OwnerTransition.initialMiss]
    rw [h, OwnerTransition.card_initialMiss]
    simp
  | true =>
    rw [observationMass, uniformMass_event]
    have h : (Finset.univ.filter fun x => initialHit target x = true) = {target} := by
      ext x
      simp [initialHit]
    simp [h]

private theorem initialCond_miss (target owner : Fin 16) :
    conditionalMass (uniformMass (Fin 16)) (initialHit target) false owner =
      if owner ∈ OwnerTransition.initialMiss target then 1 / 15 else 0 := by
  unfold conditionalMass
  rw [initialHitMass]
  by_cases h : owner = target <;> norm_num [OwnerTransition.initialMiss, h, uniformMass, initialHit]

private noncomputable def initialLaw {q : ℕ} (target : Fin 16) (hits : Fin q → Bool) :
    OwnerLaw q (liftOwner target) where
  active := Finset.univ.filter (fun a => hits a = true)
  mass a := observationMass (conditionalMass (uniformMass (Fin 16)) (initialHit target) (hits a)) liftOwner
  mass_nonneg a :=
    observationMass_nonneg (conditionalMass_nonneg (fun _ => by unfold uniformMass; positivity) _ _) _
  mass_sum a := by
    rw [observationMass_sum]
    apply conditionalMass_sum (fun _ => by unfold uniformMass; positivity)
    rw [initialHitMass]
    split_ifs <;> norm_num
  support a x hx := by
    by_contra hn
    have hz : observationMass (conditionalMass (uniformMass (Fin 16)) (initialHit target) (hits a))
        liftOwner x = 0 := by
      unfold observationMass
      apply Finset.sum_eq_zero
      intro u _
      unfold conditionalMass
      split_ifs with hu hv
      · exfalso
        apply hn
        rw [← hu]
        simpa [initialHit, liftOwner, Fin.ext_iff] using congrArg (· = true) hv
      · rfl
      · rfl
    rw [hz] at hx
    exact lt_irrefl _ hx
  tag_bound a ha := by
    have hfalse : hits a = false := by simpa using ha
    rw [observationMass_event]
    simp only [hfalse, initialCond_miss]
    have hs :
        (∑ x : Fin 16, if OwnerTransition.tag (liftOwner x).val = OwnerTransition.tag (liftOwner target).val
          then (if x ∈ OwnerTransition.initialMiss target then (1 : ℚ) / 15 else 0) else 0) =
        (((OwnerTransition.initialMiss target).filter
          (fun x => OwnerTransition.tag x.val = OwnerTransition.tag target.val)).card : ℚ) / 15 := by
      let S := (OwnerTransition.initialMiss target).filter (fun x => OwnerTransition.tag x.val = OwnerTransition.tag target.val)
      calc
        _ = ∑ x : Fin 16, if x ∈ S then (1 : ℚ) / 15 else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases h₁ : x ∈ OwnerTransition.initialMiss target <;>
            by_cases h₂ : OwnerTransition.tag x.val = OwnerTransition.tag target.val <;>
            simp [S, h₁, h₂, liftOwner]
        _ = _ := by
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_mul]
          have hset : Finset.univ.filter (fun x => x ∈ S) = S := by ext x; simp
          rw [hset]
    rw [hs, OwnerTransition.card_initialMiss_tag]
    norm_num

theorem initialRun_clamped {q : ℕ} (kept : KeptRanks) (hq0 : 1 ≤ q) (hq : q ≤ Q_MAX) :
    initialRun q 1 (keptDigits kept) ≤ (clampedC160 q : ℚ) / SCALE_160 := by
  classical
  rw [initialRun, productMean_succ]
  have htarget (target : Fin 16) :
      productMean (fun _ : Fin q => uniformMass (Fin 16)) (fun priors =>
        run (keptDigits kept) 9 (fun a => (priors a).val) (fun _ : Fin 1 => target.val)) ≤
      (clampedC160 q : ℚ) / SCALE_160 := by
    rw [productMean_condition _ (fun _ _ => by unfold uniformMass; positivity) (fun _ => initialHit target)]
    let w (_ : Fin q) := observationMass (uniformMass (Fin 16)) (initialHit target)
    have hb :
        productMean w (fun hits => productMean
          (fun a => conditionalMass (uniformMass (Fin 16)) (initialHit target) (hits a))
          (fun priors => run (keptDigits kept) 9 (fun a => (priors a).val) (fun _ : Fin 1 => target.val))) ≤
        productMean w (fun hits => continuation q BGS_R (∑ a, if hits a then (1 : ℕ) else 0)) := by
      apply productMean_mono (fun _ => observationMass_nonneg (fun _ => by unfold uniformMass; positivity) _)
      intro hits
      let law := initialLaw target hits
      let R (priors : Fin q → Owner) := run (keptDigits kept) 9 (fun a => (priors a).val)
        (fun _ : Fin 1 => target.val)
      let c (a : Fin q) := conditionalMass (uniformMass (Fin 16)) (initialHit target) (hits a)
      change productMean c (fun priors => R (fun a => liftOwner (priors a))) ≤ _
      rw [productMean_map_on c (fun a => conditionalMass_nonneg (fun _ => by unfold uniformMass; positivity) _ _)
        (fun _ => liftOwner) R]
      change lawRun (keptDigits kept) 9 law ≤ continuation q BGS_R (∑ a, if hits a then (1 : ℕ) else 0)
      have he : (∑ a, if hits a then (1 : ℕ) else 0) = law.active.card := by
        simp only [law, initialLaw, Finset.sum_boole] <;> rfl
      rw [he]
      have h := lawRun_succ_clamped (r := 8) kept law (continuation_mono q 8 hq0 hq (by decide))
        (fun _ law' hn => lawRun_clamped kept law' hq0 hq (by decide) hn)
      exact h
    refine hb.trans ?_
    rw [show w = (fun _ b => if b then (1 : ℚ) / 16 else 1 - 1 / 16) from by
      funext a b
      change observationMass (uniformMass (Fin 16)) (initialHit target) b = _
      rw [initialHitMass, show (15 : ℚ) / 16 = 1 - 1 / 16 by norm_num]]
    have ha := independent_count_le q (fun _ => (1 : ℚ) / 16) (1 / 16)
      (fun _ => by norm_num) (by norm_num) (by norm_num) (continuation q BGS_R)
      (continuation_mono q BGS_R hq0 hq le_rfl) 0
    simp only [zero_add] at ha
    exact ha.trans (average_initial_le q)
  simp_rw [productMean_zero]
  have hconst (t : Fin 16) : (Fin.cons t Fin.elim0 : Fin 1 → Fin 16) = fun _ => t := by
    funext j
    rw [Fin.eq_zero j]
    rfl
  simp_rw [hconst]
  calc
    _ ≤ ∑ t : Fin 16, uniformMass (Fin 16) t * ((clampedC160 q : ℚ) / SCALE_160) := by
      apply Finset.sum_le_sum
      intro t _
      exact mul_le_mul_of_nonneg_left (htarget t) (by unfold uniformMass; positivity)
    _ = _ := by rw [← Finset.sum_mul, uniformMass_total, one_mul]

end ShrincsGolfCandidate.Bgs4.Ext2899.D180.Occ
