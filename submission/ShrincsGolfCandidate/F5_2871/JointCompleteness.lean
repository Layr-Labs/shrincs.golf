import ShrincsGolfCandidate.F5_2871.CompletenessBase
import ShrincsGolfCandidate.F5_2871.JointCover

/-!
# S 2843 joint completeness: probability core

(a) `coords_all_bad`: for one injective list of table coordinates with one predicate per
    coordinate, the probability that every coordinate is bad is the product of the
    per-coordinate probabilities (generalises `uniform_all_bad`).
(b) `joint_prefix_le`: for four searches, one per hypertree layer, the probability that the
    first `n l` trials of every layer `l` all fail is at most `∏ l, badRate_l ^ n l`
    (the coordinates of different layers are disjoint by `wots_disjoint`).
(c) `joint_failure_le`: over the trial part `g` of the table, the probability that some position
    `t` has a failed search or four counters outside the joint set is at most `2^-128 - 2^-179`
    (cover lemma, union over `minList` and the `2^(37 - shift)` positions, `U_le_exp`,
    `joint_union_bound`).

Nothing here unfolds `Target`, `htP` or `denseT`.
-/

namespace ShrincsGolfCandidate.F5_2871.Completeness

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.F5_2871
open Requests Digits OccOwner BgsCode Spec Rates
open scoped ENNReal BigOperators

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-! ### (a) Independent coordinates -/

theorem uniform_coords {N : Nat} (c : Fin N → BoundedQuery) (hc : Function.Injective c) :
    𝒮[(fun f => f ∘ c) <$> drawTable] = 𝒮[$ᵗ (Fin N → BitVec 256)] := by
  classical
  rw [map_eq_bind_pure_comp]
  unfold drawTable
  exact @evalSPMF_uniformSample_map_comp_injective (Fin N) BoundedQuery (BitVec 256)
    _ _ _ _ _ _ tableSampler _ hc

theorem uniform_prod_bad {N : Nat} (bad : Fin N → BitVec 256 → Prop) :
    Pr[fun g : Fin N → BitVec 256 => ∀ i, bad i (g i) | ($ᵗ (Fin N → BitVec 256))] =
      ∏ i, Pr[bad i | ($ᵗ BitVec 256)] := by
  classical
  let e : {g : Fin N → BitVec 256 // ∀ i, bad i (g i)} ≃
      ((i : Fin N) → {a : BitVec 256 // bad i a}) :=
    ⟨fun g i => ⟨g.val i, g.property i⟩, fun h => ⟨fun i => (h i).val, fun i => (h i).property⟩,
      by intro _; rfl, by intro _; rfl⟩
  simp only [probEvent_uniformSample, ← Fintype.card_subtype]
  rw [Fintype.card_congr e, Fintype.card_pi, Fintype.card_pi_const]
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_prod, Nat.cast_pow, ENNReal.inv_pow]

/-- (a) One injective coordinate list, one predicate per coordinate. -/
theorem coords_all_bad {ι : Type} [Fintype ι] (c : ι → BoundedQuery) (hc : Function.Injective c)
    (bad : ι → BitVec 256 → Prop) :
    Pr[fun f : FinHash => ∀ i, bad i (f (c i)) | drawTable] = ∏ i, Pr[bad i | ($ᵗ BitVec 256)] := by
  classical
  let e := Fintype.equivFin ι
  have hev : (fun f : FinHash => ∀ i, bad i (f (c i))) =
      (fun f : FinHash => ∀ j, bad (e.symm j) (f (c (e.symm j)))) := by
    funext f
    apply propext
    exact ⟨fun hf j => hf _, fun hf i => by simpa only [Equiv.symm_apply_apply] using hf (e i)⟩
  rw [hev]
  change Pr[(fun g : Fin (Fintype.card ι) → BitVec 256 => ∀ j, bad (e.symm j) (g j)) ∘
    (fun f => f ∘ (c ∘ e.symm)) | drawTable] = _
  rw [← probEvent_map, event_eq_of_law (uniform_coords _ (hc.comp e.symm.injective)),
    uniform_prod_bad]
  exact Equiv.prod_comp e.symm (fun i => Pr[bad i | ($ᵗ BitVec 256)])

theorem coords_all_bad_le {ι : Type} [Fintype ι] (c : ι → BoundedQuery)
    (hc : Function.Injective c) (bad : ι → BitVec 256 → Prop) (b : ι → ENNReal)
    (hb : ∀ i, Pr[bad i | ($ᵗ BitVec 256)] ≤ b i) :
    Pr[fun f : FinHash => ∀ i, bad i (f (c i)) | drawTable] ≤ ∏ i, b i := by
  rw [coords_all_bad c hc bad]
  exact Finset.prod_le_prod' fun i _ => hb i

/-! ### (b) Joint product law for the four layers of one path -/

/-- The first `n l` trial coordinates of the layer-`l` search, all four layers in one list. -/
def jointCoord (S : (l : Fin 4) → Search (some l)) (n : Fin 4 → Nat)
    (hn : ∀ l, n l ≤ trialCount (some l)) (x : (l : Fin 4) × Fin (n l)) : BoundedQuery :=
  (S x.1).coord ⟨x.2.val, lt_of_lt_of_le x.2.isLt (hn x.1)⟩

theorem jointCoord_injective (S : (l : Fin 4) → Search (some l)) (n : Fin 4 → Nat)
    (hn : ∀ l, n l ≤ trialCount (some l)) : Function.Injective (jointCoord S n hn) := by
  rintro ⟨l, i⟩ ⟨l', i'⟩ he
  have hq : (S l).query i.val = (S l').query i'.val := congrArg asQuery he
  have hl : l = l' := by
    by_contra hne
    have h1 : wotsDomain l ((S l).query i.val) := (S l).domain i.val
    have h2 : wotsDomain l' ((S l).query i.val) := by
      rw [hq]
      exact (S l').domain i'.val
    exact wots_disjoint hne h1 h2
  subst hl
  have he' : (S l).coord ⟨i.val, lt_of_lt_of_le i.isLt (hn l)⟩ =
      (S l).coord ⟨i'.val, lt_of_lt_of_le i'.isLt (hn l)⟩ := he
  have hc := (S l).coord_injective he'
  have hv : i.val = i'.val := congrArg (fun x : Fin (trialCount (some l)) => x.val) hc
  have hii : i = i' := Fin.ext hv
  subst hii
  rfl

/-- (b) The first `n l` trials of every layer `l` all fail: probability at most
`∏ l, badRate_l ^ n l`. -/
theorem joint_prefix_le (S : (l : Fin 4) → Search (some l)) (n : Fin 4 → Nat)
    (hn : ∀ l, n l ≤ trialCount (some l)) :
    Pr[fun g : FinHash => ∀ l, ∀ i : Fin (trialCount (some l)), i.val < n l →
        accepts (some l) (S l).target (g ((S l).coord i)) ≠ true | drawTable] ≤
      ∏ l, ENNReal.ofReal (badRate (some l)) ^ n l := by
  have hmono := probEvent_mono'' (mx := drawTable)
    (p := fun g : FinHash => ∀ l, ∀ i : Fin (trialCount (some l)), i.val < n l →
        accepts (some l) (S l).target (g ((S l).coord i)) ≠ true)
    (q := fun g => ∀ x : (l : Fin 4) × Fin (n l),
        (fun (x : (l : Fin 4) × Fin (n l)) a => accepts (some x.1) (S x.1).target a ≠ true) x
          (g (jointCoord S n hn x)))
    (fun g hg x => hg x.1 ⟨x.2.val, lt_of_lt_of_le x.2.isLt (hn x.1)⟩ x.2.isLt)
  refine hmono.trans ?_
  refine (coords_all_bad_le (jointCoord S n hn) (jointCoord_injective S n hn)
    (fun x a => accepts (some x.1) (S x.1).target a ≠ true)
    (fun x => ENNReal.ofReal (badRate (some x.1))) (fun x => badProbability_le _ _)).trans ?_
  rw [Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, le_refl]

/-! ### (c) Union over `minList` and positions -/

/-- Same body as `Spec.JointOK` of the S 2843 tree (`JOINT_LOW_BITS = 18`, `JOINT_THETA = 460124`). -/
def jointOKc (c0 c1 c2 c3 : Nat) : Bool := Spec.JointOK c0 c1 c2 c3

/-- Joint failure at position `t`: some search fails, or the four found counters are not jointly OK. -/
def JointFail (w : (l : Fin 4) → Fin (layerPositions l) → Search (some l)) (g : Hash)
    (t : Position) : Prop :=
  ¬ ∃ c : Fin 4 → Nat, (∀ l, (w l (layerIndex l t)).ctr g = some (c l)) ∧
      jointOKc (c 0) (c 1) (c 2) (c 3) = true

/-- `k = ctr >>> 18`; a failed search counts as `32` (outside every joint box). -/
def jointK : Option Nat → Nat
  | some c => c / 2 ^ 18
  | none => 32

def jointKv (w : (l : Fin 4) → Fin (layerPositions l) → Search (some l)) (g : Hash) (t : Position)
    (l : Fin 4) : Nat :=
  jointK ((w l (layerIndex l t)).ctr g)

def jointC (w : (l : Fin 4) → Fin (layerPositions l) → Search (some l)) (g : Hash) (t : Position)
    (l : Fin 4) : Nat :=
  ((w l (layerIndex l t)).ctr g).getD 0

/-- The minimal point `m` as a per-layer vector. -/
def jointM (m : Nat × Nat × Nat × Nat) : Fin 4 → Nat := ![m.1, m.2.1, m.2.2.1, m.2.2.2]

/-- `htShift` of the first layer with `m_l > 0` (all of `minList` is nonzero). -/
def jointShift (m : Nat × Nat × Nat × Nat) : Nat :=
  if 0 < m.1 then 0 else if 0 < m.2.1 then 10 else if 0 < m.2.2.1 then 20 else 29

theorem jointShift_le37 (m : Nat × Nat × Nat × Nat) : jointShift m ≤ 37 := by
  unfold jointShift; split_ifs <;> omega

def jointRep (m : Nat × Nat × Nat × Nat) (u : Fin (2 ^ (37 - jointShift m))) : Position :=
  ⟨u.val * 2 ^ jointShift m, by
    have hu := u.isLt
    have hp : 0 < 2 ^ jointShift m := by positivity
    have he : 2 ^ (37 - jointShift m) * 2 ^ jointShift m = 2 ^ 37 := by
      rw [← pow_add, Nat.sub_add_cancel (jointShift_le37 m)]
    calc u.val * 2 ^ jointShift m < 2 ^ (37 - jointShift m) * 2 ^ jointShift m :=
          Nat.mul_lt_mul_of_pos_right hu hp
      _ = 2 ^ 37 := he⟩

def jointU (m : Nat × Nat × Nat × Nat) (t : Position) : Fin (2 ^ (37 - jointShift m)) :=
  ⟨t.val / 2 ^ jointShift m, by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel (jointShift_le37 m)]
    exact t.isLt⟩

/-- The trial event for `m` at representative position `u`: the first `m_l * 2^18` trials of every
layer fail. -/
def jointEvent (w : (l : Fin 4) → Fin (layerPositions l) → Search (some l))
    (m : Nat × Nat × Nat × Nat) (u : Fin (2 ^ (37 - jointShift m))) (g : FinHash) : Prop :=
  ∀ l, ∀ i : Fin (trialCount (some l)), i.val < jointM m l * 2 ^ 18 →
    accepts (some l) (w l (layerIndex l (jointRep m u))).target
      (g ((w l (layerIndex l (jointRep m u))).coord i)) ≠ true

theorem jointShift_le (m : Nat × Nat × Nat × Nat) (l : Fin 4) (h : 0 < jointM m l) :
    jointShift m ≤ htShift l := by
  unfold jointShift
  split_ifs <;> fin_cases l <;> simp [jointM, htShift] at h ⊢ <;> omega

theorem layerIndex_rep (m : Nat × Nat × Nat × Nat) (t : Position) (l : Fin 4)
    (h : jointShift m ≤ htShift l) : layerIndex l (jointRep m (jointU m t)) = layerIndex l t := by
  apply Fin.ext
  show t.val / 2 ^ jointShift m * 2 ^ jointShift m / 2 ^ htShift l = t.val / 2 ^ htShift l
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  rw [hd, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel _ (by positivity)]

theorem prefix_fail_of_le {k : Option (Fin 4)} (s : Search k) (g : FinHash) (m : Nat)
    (h : m ≤ jointK (s.ctr (extend ∅ g))) :
    ∀ i : Fin (trialCount k), i.val < m * 2 ^ 18 → accepts k s.target (g (s.coord i)) ≠ true := by
  intro i hi
  cases hc : s.ctr (extend ∅ g) with
  | none => exact (s.ctr_none g).mp hc i
  | some c =>
    rw [hc] at h
    have hmc : m * 2 ^ 18 ≤ c := (Nat.le_div_iff_mul_le (by positivity)).mp h
    have hlt : i.val < c := lt_of_lt_of_le hi hmc
    obtain ⟨-, -, -, hfalse⟩ := findCtrAux_spec (s.pred (extend ∅ g)) (trialCount k) 0 c hc
    have hp := hfalse i.val (Nat.zero_le _) hlt
    rw [Search.pred, s.answer_eq g i] at hp
    rw [hp]
    exact Bool.false_ne_true

theorem jointK_lt {o : Option Nat} (h : jointK o < 32) : ∃ c, o = some c ∧ jointK o = c / 2 ^ 18 := by
  cases o with
  | none => exact absurd h (by simp [jointK])
  | some c => exact ⟨c, rfl, rfl⟩

theorem jointFail_cover (w : (l : Fin 4) → Fin (layerPositions l) → Search (some l)) (g : FinHash)
    (t : Position) (hf : JointFail w (extend ∅ g) t) :
    ∃ m ∈ JointNumerics.minList, jointEvent w m (jointU m t) g := by
  have hnot : ¬ JointCover.JointOK (jointKv w (extend ∅ g) t 0, jointKv w (extend ∅ g) t 1,
      jointKv w (extend ∅ g) t 2, jointKv w (extend ∅ g) t 3) := by
    intro hok
    unfold JointCover.JointOK at hok
    obtain ⟨h0, h1, h2, h3, hw⟩ := hok
    have hlt : ∀ l, jointKv w (extend ∅ g) t l < 32 := by
      intro l
      fin_cases l
      · exact h0
      · exact h1
      · exact h2
      · exact lt_of_lt_of_le h3 (by norm_num)
    have hk : ∀ l, jointKv w (extend ∅ g) t l = jointC w (extend ∅ g) t l / 2 ^ 18 := by
      intro l
      obtain ⟨c, hc, hkc⟩ := jointK_lt (hlt l)
      unfold jointKv jointC
      rw [hkc, hc, Option.getD_some]
    apply hf
    refine ⟨jointC w (extend ∅ g) t, fun l => ?_, ?_⟩
    · obtain ⟨c, hc, -⟩ := jointK_lt (hlt l)
      unfold jointC
      rw [hc, Option.getD_some]
    · unfold jointOKc JointOK JOINT_LOW_BITS JOINT_THETA
      apply decide_eq_true
      rw [← hk 0, ← hk 1, ← hk 2, ← hk 3]
      exact hw
  obtain ⟨m, hm, hm0, hm1, hm2, hm3⟩ := JointCover.cover _ hnot
  have hle : ∀ l, jointM m l ≤ jointKv w (extend ∅ g) t l := by
    intro l
    fin_cases l
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
  refine ⟨m, hm, ?_⟩
  unfold jointEvent
  intro l i hi
  have hpos : 0 < jointM m l := by
    rcases Nat.eq_zero_or_pos (jointM m l) with h0 | h0
    · rw [h0, zero_mul] at hi
      exact absurd hi (Nat.not_lt_zero _)
    · exact h0
  rw [layerIndex_rep m t l (jointShift_le m l hpos)]
  exact prefix_fail_of_le (w l (layerIndex l t)) g (jointM m l) (hle l) i hi

theorem minList_E (m : Nat × Nat × Nat × Nat) (hm : m ∈ JointNumerics.minList) :
    m.1 ≤ 25 ∧ m.2.1 ≤ 23 ∧ m.2.2.1 ≤ 25 ∧ m.2.2.2 ≤ 16 :=
  of_decide_eq_true (List.all_eq_true.mp JointNumerics.minList_le_E m hm)

theorem jointM_le_trial (m : Nat × Nat × Nat × Nat) (hm : m ∈ JointNumerics.minList) (l : Fin 4) :
    jointM m l * 2 ^ 18 ≤ trialCount (some l) := by
  obtain ⟨ha, hb, hc, hd⟩ := minList_E m hm
  fin_cases l <;> simp [jointM, trialCount, htGm, htCtrCap] <;> omega

theorem pow_le_inv_of_exp (p U : ℝ) (n : ℕ) (h0 : 0 ≤ 1 - p) (hU0 : 0 < U)
    (hU : U ≤ Real.exp (n * p)) : (1 - p) ^ n ≤ 1 / U := by
  have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  calc (1 - p) ^ n ≤ Real.exp (-p) ^ n := pow_le_pow_left₀ h0 h1 n
    _ = (Real.exp (n * p))⁻¹ := by rw [← Real.exp_nat_mul, ← Real.exp_neg, mul_neg]
    _ ≤ 1 / U := by rw [one_div]; exact inv_anti₀ hU0 hU

/-- Per layer: `2^18` failed trials have probability at most `1 / U_l`. -/
theorem layer_rate_le (l : Fin 4) :
    ENNReal.ofReal (badRate (some l)) ^ (2 ^ 18) ≤
      1 / ((![145, 209, 143, 430] l : ℕ) : ENNReal) := by
  have hp : badRate (some l) = 1 - ((![18996, 20424, 18956, 23135] l : ℕ) : ℝ) / 10 ^ 9 := by
    fin_cases l <;> norm_num [badRate, minAccept]
  have hUpos : (0 : ℝ) < ((![145, 209, 143, 430] l : ℕ) : ℝ) := by
    fin_cases l <;> norm_num
  have hU := JointCover.U_le_exp l
  have hU' : ((![145, 209, 143, 430] l : ℕ) : ℝ) ≤
      Real.exp (((2 ^ 18 : ℕ) : ℝ) * (((![18996, 20424, 18956, 23135] l : ℕ) : ℝ) / 10 ^ 9)) := by
    refine hU.trans (le_of_eq ?_)
    congr 1
    push_cast
    ring
  have h0 : 0 ≤ 1 - ((![18996, 20424, 18956, 23135] l : ℕ) : ℝ) / 10 ^ 9 := by
    rw [← hp]; exact badRate_nonneg _
  have hreal := pow_le_inv_of_exp _ _ (2 ^ 18) h0 hUpos hU'
  rw [← hp] at hreal
  rw [← ENNReal.ofReal_pow (badRate_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_div_of_pos hUpos, ENNReal.ofReal_one, ENNReal.ofReal_natCast]

theorem term_bound (P a b c d : Nat) (ha : a ≤ 25) (hb : b ≤ 23) (hc : c ≤ 25) (hd : d ≤ 16) :
    (2 : ENNReal) ^ P * ((1 / (145 : ENNReal)) ^ a * (1 / (209 : ENNReal)) ^ b *
        (1 / (143 : ENNReal)) ^ c * (1 / (430 : ENNReal)) ^ d) ≤
      ((2 ^ P * (145 ^ (25 - a) * 209 ^ (23 - b) * 143 ^ (25 - c) * 430 ^ (16 - d)) : ℕ) : ENNReal) /
        ((145 ^ 25 * 209 ^ 23 * 143 ^ 25 * 430 ^ 16 : ℕ) : ENNReal) := by
  have k : ∀ (U : ENNReal) (E e : ℕ), U ≠ 0 → U ≠ ⊤ → e ≤ E → (1 / U) ^ e * U ^ E = U ^ (E - e) := by
    intro U E e h0 ht he
    rw [← pow_sub_mul_pow U he, one_div, mul_comm (U ^ (E - e)), ← mul_assoc, ← mul_pow,
      ENNReal.inv_mul_cancel h0 ht, one_pow, one_mul]
  rw [ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by simp))]
  push_cast
  apply le_of_eq
  calc _ = 2 ^ P * (((1 / (145 : ENNReal)) ^ a * 145 ^ 25) * ((1 / (209 : ENNReal)) ^ b * 209 ^ 23) *
        ((1 / (143 : ENNReal)) ^ c * 143 ^ 25) * ((1 / (430 : ENNReal)) ^ d * 430 ^ 16)) := by ring
    _ = _ := by
      rw [k _ _ _ (by norm_num) (by simp) ha, k _ _ _ (by norm_num) (by simp) hb,
        k _ _ _ (by norm_num) (by simp) hc, k _ _ _ (by norm_num) (by simp) hd]

theorem jointPos (a b c d : Nat) :
    37 - jointShift (a, b, c, d) =
      (if 0 < a then 37 else if 0 < b then 27 else if 0 < c then 17 else 8) := by
  simp only [jointShift]
  split_ifs <;> rfl

theorem jointTerm_le (m : Nat × Nat × Nat × Nat) (hm : m ∈ JointNumerics.minList) :
    (2 : ENNReal) ^ (37 - jointShift m) *
        ∏ l, ENNReal.ofReal (badRate (some l)) ^ (jointM m l * 2 ^ 18) ≤
      (JointNumerics.term m : ENNReal) /
        ((145 ^ 25 * 209 ^ 23 * 143 ^ 25 * 430 ^ 16 : ℕ) : ENNReal) := by
  have hprod : ∏ l, ENNReal.ofReal (badRate (some l)) ^ (jointM m l * 2 ^ 18) ≤
      ∏ l, (1 / ((![145, 209, 143, 430] l : ℕ) : ENNReal)) ^ jointM m l := by
    apply Finset.prod_le_prod'
    intro l _
    rw [pow_mul']
    exact pow_le_pow_left' (layer_rate_le l) _
  refine (mul_le_mul' le_rfl hprod).trans ?_
  obtain ⟨a, b, c, d⟩ := m
  obtain ⟨ha, hb, hc, hd⟩ := minList_E _ hm
  have e : ∏ l, (1 / ((![145, 209, 143, 430] l : ℕ) : ENNReal)) ^ jointM (a, b, c, d) l =
      (1 / (145 : ENNReal)) ^ a * (1 / (209 : ENNReal)) ^ b * (1 / (143 : ENNReal)) ^ c *
        (1 / (430 : ENNReal)) ^ d := by
    simp [Fin.prod_univ_four, jointM]
  rw [e, jointPos]
  exact term_bound _ a b c d ha hb hc hd

theorem jointExists_le (w : (l : Fin 4) → Fin (layerPositions l) → Search (some l))
    (m : Nat × Nat × Nat × Nat) (hm : m ∈ JointNumerics.minList) :
    Pr[fun g => ∃ u : Fin (2 ^ (37 - jointShift m)), jointEvent w m u g | drawTable] ≤
      (JointNumerics.term m : ENNReal) /
        ((145 ^ 25 * 209 ^ 23 * 143 ^ 25 * 430 ^ 16 : ℕ) : ENNReal) := by
  classical
  have h1 : Pr[fun g => ∃ u : Fin (2 ^ (37 - jointShift m)), jointEvent w m u g | drawTable] ≤
      ∑ u : Fin (2 ^ (37 - jointShift m)), Pr[jointEvent w m u | drawTable] := by
    refine (probEvent_mono'' ?_).trans
      (probEvent_exists_finset_le_sum Finset.univ drawTable (jointEvent w m))
    rintro g ⟨u, hu⟩
    exact ⟨u, Finset.mem_univ _, hu⟩
  have h2 : ∀ u : Fin (2 ^ (37 - jointShift m)), Pr[jointEvent w m u | drawTable] ≤
      ∏ l, ENNReal.ofReal (badRate (some l)) ^ (jointM m l * 2 ^ 18) := fun u =>
    joint_prefix_le (fun l => w l (layerIndex l (jointRep m u))) (fun l => jointM m l * 2 ^ 18)
      (jointM_le_trial m hm)
  refine h1.trans ((Finset.sum_le_sum fun u _ => h2 u).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using jointTerm_le m hm

theorem joint_list_union {α : Type} (L : List α) (E : α → FinHash → Prop) (b : α → ENNReal)
    (h : ∀ m ∈ L, Pr[E m | drawTable] ≤ b m) :
    Pr[fun g => ∃ m ∈ L, E m g | drawTable] ≤ (L.map b).sum := by
  induction L with
  | nil =>
    refine (probEvent_mono'' (q := fun _ => False) ?_).trans ?_
    · rintro g ⟨m, hm, -⟩
      simp at hm
    · rw [probEvent_False]
      simp
  | cons a L ih =>
    refine (probEvent_mono'' (q := fun g => E a g ∨ ∃ m ∈ L, E m g) ?_).trans ?_
    · rintro g ⟨m, hm, he⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact Or.inl he
      · exact Or.inr ⟨m, hm', he⟩
    · rw [List.map_cons, List.sum_cons]
      exact (probEvent_or_le drawTable _ _).trans
        (add_le_add (h a (by simp)) (ih fun m hm => h m (by simp [hm])))

theorem foldl_add_eq {α : Type} (L : List α) (f : α → ℕ) (a : ℕ) :
    L.foldl (fun acc m => acc + f m) a = a + (L.map f).sum := by
  induction L generalizing a with
  | nil => simp
  | cons x L ih => simp [List.foldl, ih, Nat.add_assoc]

theorem map_div_sum {α : Type} (L : List α) (f : α → ℕ) (D : ENNReal) :
    (L.map (fun m => (f m : ENNReal) / D)).sum = (((L.map f).sum : ℕ) : ENNReal) / D := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih, ENNReal.add_div]

theorem joint_budget :
    ((2 ^ 51 - 1 : ℕ) : ENNReal) / ((2 ^ 179 : ℕ) : ENNReal) ≤
      1 / (2 : ENNReal) ^ (128 : Nat) - 1 / (2 : ENNReal) ^ (179 : Nat) := by
  apply ENNReal.le_sub_of_add_le_right (by simp)
  have e1 : (1 : ENNReal) / 2 ^ (179 : Nat) = ((1 : ℕ) : ENNReal) / ((2 ^ 179 : ℕ) : ENNReal) := by
    norm_num
  have e2 : (1 : ENNReal) / 2 ^ (128 : Nat) = ((1 : ℕ) : ENNReal) / ((2 ^ 128 : ℕ) : ENNReal) := by
    norm_num
  rw [e1, e2, ENNReal.div_add_div_same, ← Nat.cast_add]
  exact fraction_le _ _ _ _ (by positivity) (by positivity) (by norm_num)

/-- (c) Generic form: any four-layer search family. -/
theorem joint_failure_le_of (w : (l : Fin 4) → Fin (layerPositions l) → Search (some l)) :
    Pr[fun g => ∃ t : Position, JointFail w (extend ∅ g) t | drawTable] ≤
      1 / (2 : ENNReal) ^ (128 : Nat) - 1 / (2 : ENNReal) ^ (179 : Nat) := by
  refine (probEvent_mono'' (q := fun g => ∃ m ∈ JointNumerics.minList,
      ∃ u : Fin (2 ^ (37 - jointShift m)), jointEvent w m u g) ?_).trans ?_
  · rintro g ⟨t, ht⟩
    obtain ⟨m, hm, hE⟩ := jointFail_cover w g t ht
    exact ⟨m, hm, jointU m t, hE⟩
  refine (joint_list_union JointNumerics.minList
    (fun m g => ∃ u : Fin (2 ^ (37 - jointShift m)), jointEvent w m u g)
    (fun m => (JointNumerics.term m : ENNReal) /
      ((145 ^ 25 * 209 ^ 23 * 143 ^ 25 * 430 ^ 16 : ℕ) : ENNReal))
    (fun m hm => jointExists_le w m hm)).trans ?_
  rw [map_div_sum]
  have hsum : (JointNumerics.minList.map JointNumerics.term).sum = JointNumerics.termSum := by
    rw [JointNumerics.termSum, foldl_add_eq, Nat.zero_add]
  rw [hsum]
  exact (fraction_le _ _ _ _ (by positivity) (by positivity) JointNumerics.joint_union_bound).trans
    joint_budget

/-- (c) The seam statement for `conditional_failure`. -/
theorem joint_failure_le (sk : SecretKey) (f : FinHash) :
    Pr[fun g => ∃ t : Position, JointFail (wotsFor (extend ∅ f) sk) (extend ∅ g) t | drawTable] ≤
      1 / (2 : ENNReal) ^ (128 : Nat) - 1 / (2 : ENNReal) ^ (179 : Nat) :=
  joint_failure_le_of (wotsFor (extend ∅ f) sk)

end ShrincsGolfCandidate.F5_2871.Completeness
