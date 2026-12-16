-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.RedPkFPrice
import ShrincsGolfCandidate.Match.SearchProb

/-! Count single-coordinate resets and price the first Cartesian
hit of two hidden guards. The union keeps every private eighth choice at
the quarter, half and owner sites for every owner slot. -/

namespace ShrincsGolfCandidate.S2769.Red.Gate38

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.Bgs4.Security.WaveD.Kernel
open ShrincsGolfCandidate.S2795.Red (Gen.unif Gen.prob_unif)
open scoped ENNReal
noncomputable section

open ShrincsGolfCandidate.S2795.Red
  (card_range_mul_filter card_low_eq_le card_true frac_red_fields)

abbrev Raw := BitVec 256
def total : ℕ := 2^256
def atoms : ℕ := 2^7 * ((2^64 / HI_A + 1) * 2^64)
def p : ℝ≥0∞ := fr atoms total
def bound : ℝ≥0∞ := fr atoms (total - 24 * atoms)

theorem p_eq : p = fr 136642548694144827 (2^185) :=
  le_antisymm (fr_le_fr (by decide) (by decide) (by decide))
    (fr_le_fr (by decide) (by decide) (by decide))

theorem bound_eq : bound = p / (1 - 24 * p) := by
  have ht : (total : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show total ≠ 0 by decide)
  have he : 1 - 24 * p = ((total - 24 * atoms : ℕ) : ℝ≥0∞) / total := by
    rw [ENNReal.natCast_sub, Nat.cast_mul, ENNReal.sub_div (fun _ _ => ht),
      ENNReal.div_self ht (ENNReal.natCast_ne_top _), Nat.cast_ofNat, mul_div_assoc]
    rfl
  rw [he, p, bound, fr, fr, div_eq_mul_inv _ (total : ℝ≥0∞),
    div_eq_mul_inv _ (total : ℝ≥0∞), ENNReal.mul_div_mul_right _ _
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) (ENNReal.inv_ne_top.mpr ht)]

theorem bound_le : bound ≤ PkE.nC := by
  rw [PkE.nC, fr_add (by decide) (by decide)]
  exact fr_le_fr (by decide) (by decide) (by decide)

/-- Count the actual two fields. The rounded upper bound in mass_chain
    would consume the headroom needed to absorb the exclusions. -/
theorem atom_count (x : Node) :
    (Finset.univ.filter fun r : Raw => chainNodeOf r = x).card ≤ atoms := by
  let P := fun n : ℕ => n % 2^121 = x.toNat % 2^121
  let Q := fun n : ℕ => n % 2^64 % HI_A = x.toNat / 2^121
  have h1 : ((Finset.range (2^128)).filter P).card ≤ 2^7 := by
    simpa only [P, and_true] using card_low_eq_le 121 7 (x.toNat % 2^121)
  have h2 : ((Finset.range (2^128)).filter Q).card ≤ (2^64 / HI_A + 1) * 2^64 := by
    have e := card_range_mul_filter (2^64) (fun n => n % HI_A = x.toNat / 2^121)
      (fun _ => True) (2^64)
    rw [← pow_add, card_true] at e
    simp only [and_true] at e
    unfold Q
    rw [e]
    exact Nat.mul_le_mul_right _ (card_fiber_mod_le _ _ _)
  refine le_trans ?_ (Nat.mul_le_mul h1 h2)
  rw [← card_range_mul_filter]
  apply Finset.card_le_card_of_injOn BitVec.toNat
  · intro r hr
    have e := (Finset.mem_filter.mp hr).2
    have f := frac_red_fields HI_A 121 r x (by
      rw [← e]; exact PkE.red_toNat HI_A 121 (by decide) (by decide) r)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr r.isLt, ?_, f.2⟩
    unfold P
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 121 ≤ 128))]
    exact f.1
  · exact fun _ _ _ _ h => BitVec.eq_of_toNat_eq h

def allowed (D : Finset Node) : Finset Raw :=
  Finset.univ.filter fun r => chainNodeOf r ∉ D

theorem allowed_card {D : Finset Node} {k : ℕ} (hD : D.card ≤ k) :
    total - k * atoms ≤ (allowed D).card := by
  have h : (Finset.univ.filter fun r : Raw => chainNodeOf r ∈ D).card ≤ k * atoms := by
    let B := fun x => Finset.univ.filter fun r : Raw => chainNodeOf r = x
    have hs : (Finset.univ.filter fun r : Raw => chainNodeOf r ∈ D) ⊆ D.biUnion B :=
      fun r hr => Finset.mem_biUnion.mpr ⟨_, (Finset.mem_filter.mp hr).2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans ?_)
    exact (Finset.sum_le_card_nsmul _ _ atoms (fun x _ => atom_count x)).trans
      (Nat.mul_le_mul_right _ hD)
  have e := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun r : Raw => chainNodeOf r ∈ D)
  rw [Finset.card_univ, Fintype.card_bitVec] at e
  change _ + (allowed D).card = total at e
  omega

/-- Inject (hit, allowed replacement) into (seen world, original raw answer).
    The inverse finds the old winner from the replay. D can vary with the
    world and the winner need not be fixed on the whole class. -/
theorem reset_bound_wide {Ω : Type} [Finite Ω] (S : Ω → Prop) (h : ∃ w, S w)
    (hit : Ω → Prop) (x : Node) (k : ℕ) (hk : k ≤ 80) (D : Ω → Finset Node)
    (get : Ω → Raw) (put : Ω → Raw → Ω)
    (spec : ∀ w, S w → hit w → chainNodeOf (get w) = x ∧ (D w).card ≤ k ∧
      ∀ r, chainNodeOf r ∉ D w → S (put w r) ∧ get (put w r) = r ∧
        put (put w r) (get w) = w) :
    Pr[hit | Gen.unif S h] ≤ fr atoms (total - k * atoms) := by
  classical
  let A := {w // S w ∧ hit w}
  let := Fintype.ofFinite A
  let B := Finset.univ.filter fun r : Raw => chainNodeOf r = x
  let C := Σ w : A, ↥(allowed (D w.val))
  have ok (c : C) := (spec _ c.1.2.1 c.1.2.2).2.2 c.2.1 (Finset.mem_filter.mp c.2.2).2
  let f : C → {w // S w} × ↥B := fun c =>
    (⟨put c.1.val c.2.val, (ok c).1⟩, ⟨get c.1.val, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (spec _ c.1.2.1 c.1.2.2).1⟩⟩)
  have inj : Function.Injective f := by
    intro a b hab
    have eq1 : a.1 = b.1 := Subtype.ext ((ok a).2.2.symm.trans
      ((congrArg (fun y : {w // S w} × ↥B => put y.1.val y.2.val) hab).trans (ok b).2.2))
    have eq2 : a.2.val = b.2.val := (ok a).2.1.symm.trans
      ((congrArg (fun y : {w // S w} × ↥B => get y.1.val) hab).trans (ok b).2.1)
    rcases a with ⟨a, u⟩
    rcases b with ⟨b, v⟩
    change a = b at eq1
    subst b
    exact congrArg (Sigma.mk a) (Subtype.ext eq2)
  have card (d : Finset Raw) : Nat.card ↥d = d.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have low : Nat.card A * (total - k * atoms) ≤ Nat.card C := by
    unfold C
    rw [Nat.card_sigma, Nat.card_eq_fintype_card, ← Finset.card_univ, ← smul_eq_mul,
      ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro w _
    rw [card]
    exact allowed_card (spec _ w.2.1 w.2.2).2.1
  have hi := low.trans (Nat.card_le_card_of_injective f inj)
  rw [Nat.card_prod, card] at hi
  have : Nonempty {w // S w} := ⟨⟨h.choose, h.choose_spec⟩⟩
  rw [Gen.prob_unif]
  have hk' := Nat.mul_le_mul_right atoms hk
  have ht : 80 * atoms < total := by decide
  exact fr_le_fr Nat.card_pos.ne' (by omega)
    ((hi.trans (Nat.mul_le_mul_left _ (atom_count x))).trans_eq (Nat.mul_comm _ _))

theorem reset_bound {Ω : Type} [Finite Ω] (S : Ω → Prop) (h : ∃ w, S w)
    (hit : Ω → Prop) (x : Node) (k : ℕ) (hk : k ≤ 24) (D : Ω → Finset Node)
    (get : Ω → Raw) (put : Ω → Raw → Ω)
    (spec : ∀ w, S w → hit w → chainNodeOf (get w) = x ∧ (D w).card ≤ k ∧
      ∀ r, chainNodeOf r ∉ D w → S (put w r) ∧ get (put w r) = r ∧
        put (put w r) (get w) = w) :
    Pr[hit | Gen.unif S h] ≤ fr atoms (total - k * atoms) :=
  reset_bound_wide S h hit x k (hk.trans (by decide)) D get put spec

/-- Two eighth draws describe a quarter and two quarters describe a half.
Allow the full product even if the search ends before filling its lists. -/
abbrev QuarterIndex := Fin 3 × Fin 3
abbrev HalfIndex := QuarterIndex × QuarterIndex

theorem rivals_le (f : HalfIndex → Node) {x : Node} (hx : x ∈ Finset.univ.image f) :
    ((Finset.univ.image f).erase x).card ≤ 80 := by
  rw [Finset.card_erase_of_mem hx]
  have h := Finset.card_image_le (s := Finset.univ) (f := f)
  rw [Finset.card_univ, show Fintype.card HalfIndex = 81 by decide] at h
  exact Nat.sub_le_sub_right h 1

/-- The extra alternatives at depth three still fit in the chain price. -/
theorem wide_le : fr atoms (total - 80 * atoms) ≤ PkE.nC := by
  rw [PkE.nC, fr_add (by decide) (by decide)]
  exact fr_le_fr (by decide) (by decide) (by decide)

theorem reset_guard {Ω : Type} [Finite Ω] (S : Ω → Prop) (h : ∃ w, S w)
    (hit : Ω → Prop) (x : Node) (menu : Ω → HalfIndex → Node)
    (get : Ω → Raw) (put : Ω → Raw → Ω)
    (spec : ∀ w, S w → hit w → chainNodeOf (get w) = x ∧ x ∈ Finset.univ.image (menu w) ∧
      ∀ r, chainNodeOf r ∉ (Finset.univ.image (menu w)).erase x →
        S (put w r) ∧ get (put w r) = r ∧ put (put w r) (get w) = w) :
    Pr[hit | Gen.unif S h] ≤ PkE.nC := by
  refine (reset_bound_wide S h hit x 80 le_rfl
    (fun w => (Finset.univ.image (menu w)).erase x) get put ?_).trans wide_le
  intro w hs hw
  obtain ⟨hg,hx,hr⟩ := spec w hs hw
  exact ⟨hg, rivals_le _ hx, hr⟩

abbrev V := HalfIndex
abbrev Pair := Node × Node

end
end ShrincsGolfCandidate.S2769.Red.Gate38

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint

open ShrincsGolf ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
set_option maxHeartbeats 800000

/-! The finite product law. Each physical address has a table of 256-bit
    replies. Only chain inputs in range are relevant to preimages. -/

abbrev X := Fin CHAIN_RADIX
abbrev Digit := Fin 3
abbrev Starts := Digit → Raw
abbrev Deck (n : ℕ) := Fin n → X → Raw

def red (r : Raw) : X := ⟨(chainNodeOf r).toNat, Corr.inChain_chainNodeOf r⟩
def node (x : X) : Node := BitVec.ofNat 129 x.val

theorem node_red (r : Raw) : node (red r) = chainNodeOf r := by
  simp [node, red]

theorem node_inj : Function.Injective node := by
  intro x y he
  have h := congrArg BitVec.toNat he
  have u : CHAIN_RADIX ≤ 2^129 := by decide
  exact Fin.ext
    (by simpa only [node, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (x.isLt.trans_le u),
      Nat.mod_eq_of_lt (y.isLt.trans_le u)] using h)

def rate : ℝ := 136642548694144827 / 2^185

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem single (x : X) : pr (fun r : Raw => red r = x) ≤ rate := by
  refine (pr_mono (Q := fun r => chainNodeOf r = node x)
    (fun r h => by rw [← node_red, h])).trans ?_
  rw [pr_card, Fintype.card_bitVec]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (atom_count (node x)))
    (by positivity)).trans ?_
  norm_num [atoms, HI_A, rate]

theorem in_set (S : Finset X) : pr (fun r => red r ∈ S) ≤ S.card * rate :=
  (pr_mono fun _ h => ⟨_, h, rfl⟩).trans
    (pr_exists S (fun x r => red r = x) rate (fun x _ => single x))

variable {A B D I : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype I]

theorem restrict_table [DecidableEq D] [DecidableEq I] (e : I → D)
    (he : Function.Injective e) (F : (I → Raw) → ℝ) :
    𝔼 t : D → Raw, F (fun i => t (e i)) = 𝔼 t, F t :=
  ex_pull (V := Raw) id (fun a => by simp [filter_eq']) e he F

theorem coord [DecidableEq D] (d : D) (P : Raw → Prop) :
    pr (fun t : D → Raw => P (t d)) = pr P := by
  classical
  unfold pr
  rw [← ex_equiv (Equiv.funSplitAt d Raw).symm, ex_prod]
  simp [Equiv.funSplitAt, Equiv.piSplitAt]

theorem collide [DecidableEq D] {x y : D} (ne : x ≠ y) :
    pr (fun t : D → Raw => red (t x) = red (t y)) ≤ rate := by
  classical
  have he : Function.Injective ![x, y] := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [ne, Ne.symm ne]
  unfold pr
  refine le_trans (le_of_eq ?_) (le_trans (le_of_eq (restrict_table _ he
    (fun f => if red (f 0) = red (f 1) then (1 : ℝ) else 0))) ?_)
  · exact expect_congr rfl fun t _ => by simp
  rw [← ex_equiv (finTwoArrowEquiv Raw).symm, ex_prod]
  apply ex_le_const
  intro a
  simpa [pr, finTwoArrowEquiv, eq_comm] using single (red a)

def pre (f : X → X) (S : Finset X) := univ.filter (fun x => f x ∈ S)
def H (s : ℝ) := Real.exp (CHAIN_RADIX * rate * (s - 1))

theorem H_one {s : ℝ} (hs : 1 ≤ s) : 1 ≤ H s :=
  Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) rate_pos.le) (sub_nonneg.mpr hs))

/-- The probability generating function at a fresh inverse step. -/
theorem one_step (S : Finset X) {s : ℝ} (hs : 1 ≤ s) :
    𝔼 t : X → Raw, s ^ (pre (red ∘ t) S).card ≤ H s ^ S.card := by
  classical
  let v := fun r => if red r ∈ S then s else 1
  have h (t : X → Raw) : s ^ (pre (red ∘ t) S).card = ∏ x, v (t x) := by
    simp [v, prod_ite, pre]
  have e : (𝔼 t : X → Raw, s ^ (pre (red ∘ t) S).card) = (𝔼 r, v r) ^ CHAIN_RADIX := by
    simp_rw [h]
    rw [Fintype.expect_eq_sum_div_card, ← Fintype.prod_sum (fun (_ : X) r => v r),
      Fintype.card_fun, Fintype.expect_eq_sum_div_card, div_pow]
    rw [prod_const, card_univ, Nat.cast_pow, show Fintype.card X = CHAIN_RADIX from Fintype.card_fin _]
  have eq : (𝔼 r, v r) = pr (fun r => red r ∈ S) * (s - 1) + 1 := by
    unfold pr
    rw [expect_mul]
    conv_rhs => rhs; rw [← Fintype.expect_const (ι := Raw) (1 : ℝ)]
    rw [← expect_add_distrib]
    apply expect_congr rfl
    intro r _
    unfold v
    split_ifs <;> ring
  rw [e]
  calc
    _ ≤ Real.exp (S.card * rate * (s - 1)) ^ CHAIN_RADIX := by
      apply pow_le_pow_left₀
      · exact expect_nonneg fun r _ => by unfold v; split_ifs <;> linarith
      rw [eq]
      exact (add_le_add_left (mul_le_mul_of_nonneg_right (in_set S)
        (sub_nonneg.mpr hs)) _).trans (Real.add_one_le_exp _)
    _ = _ := by rw [H, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring

/-- Two marginal properties suffice. Different paths can share tables. -/
structure Law (f : A → X → X) (g : ℕ) : Prop where
  gf : ∀ (S : Finset X) (s : ℝ), 1 ≤ s →
    𝔼 a, s ^ (pre (f a) S).card ≤ H^[g] s ^ S.card
  merge : ∀ x y, x ≠ y → pr (fun a => f a x = f a y) ≤ g * rate

theorem fresh [DecidableEq D] (e : X → D) (he : Function.Injective e) :
    Law (fun (t : D → Raw) x => red (t (e x))) 1 := by
  constructor
  · intro S s hs
    exact (restrict_table e he (fun t => s ^ (pre (red ∘ t) S).card)).le.trans (one_step S hs)
  · intro x y h
    simpa using collide (he.ne h)

theorem iter_one {s : ℝ} (m : ℕ) (hs : 1 ≤ s) : 1 ≤ H^[m] s := by
  induction m with
  | zero => exact hs
  | succ m ih => rw [Function.iterate_succ_apply']; exact H_one ih

theorem Law.comp [Nonempty A] [Nonempty B] {f : A → X → X} {g : B → X → X} {m n : ℕ}
    (hf : Law f m) (hg : Law g n) :
    Law (fun t : A × B => g t.2 ∘ f t.1) (m + n) := by
  constructor
  · intro S s hs
    have e (a : A) (b : B) : pre (g b ∘ f a) S = pre (f a) (pre (g b) S) := by
      ext; simp [pre]
    rw [ex_prod, expect_comm, add_comm m n, Function.iterate_add_apply]
    simp only [e]
    exact (ex_le_ex fun b => hf.gf _ _ hs).trans
      (hg.gf _ _ (iter_one m hs))
  · intro x y ne
    refine (pr_mono (Q := fun t : A × B => f t.1 x = f t.1 y ∨
      (f t.1 x ≠ f t.1 y ∧ g t.2 (f t.1 x) = g t.2 (f t.1 y)))
      (fun t h => or_iff_not_imp_left.mpr fun hn => ⟨hn, h⟩)).trans ((pr_or _ _).trans ?_)
    rw [pr_fst (Ω' := B) (fun a => f a x = f a y), Nat.cast_add, add_mul]
    refine add_le_add (hf.merge x y ne) (pr_prod_le _ _ fun a => ?_)
    by_cases h : f a x = f a y
    · simp [pr, h]; exact mul_nonneg (Nat.cast_nonneg _) rate_pos.le
    · exact (pr_mono fun _ u => u.2).trans (hg.merge _ _ h)

theorem Law.transport (e : A ≃ B) {f : B → X → X} {g : ℕ}
    (h : Law (fun a => f (e a)) g) : Law f g := by
  constructor
  · intro S s hs
    rw [← ex_equiv e]
    exact h.gf S s hs
  · intro x y ne
    rw [← pr_equiv e]
    exact h.merge x y ne

def walk : (n : ℕ) → Deck n → X → X
  | 0, _ => id
  | n+1, t => walk n (Fin.tail t) ∘ red ∘ t 0

theorem walk_law (n : ℕ) : Law (walk n) n := by
  induction n with
  | zero =>
    constructor
    · intro S s _
      have h : pre id S = S := by ext; simp [pre]
      simp [walk, h]
    · intro x y ne
      simp [pr, walk, ne]
  | succ n ih =>
    apply Law.transport (Fin.consEquiv (fun _ => X → Raw))
    have h := (fresh id Function.injective_id).comp ih
    simpa only [Fin.consEquiv, Equiv.coe_fn_mk, show 1+n = n+1 by omega, walk,
      Fin.tail_cons, Fin.cons_zero, id_eq, Function.comp_def] using h

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint

open ShrincsGolf ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096

/-! A side has three private raw starts. For a half endpoint only one
    eighth needs to be private. Its sibling and all downstream tables
    are included in T and can be inspected even before the first attempt. -/

variable {A B I K T : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype K] [Fintype T]

theorem union_all (P : I → A → Prop) (b : ℝ) (h : ∀ i, pr (P i) ≤ b) :
    pr (fun a => ∃ i, P i a) ≤ Fintype.card I * b := by
  simpa only [mem_univ, true_and, card_univ] using
    pr_exists univ P b (fun i _ => h i)

def tail (g M : ℕ) (s : ℝ) := (CHAIN_RADIX : ℝ) * (H^[g] s / s^M)
def Heavy (f : X → X) (M : ℕ) := ∃ y, M ≤ (pre f {y}).card

theorem Law.tail_bound {f : A → X → X} {g : ℕ} (h : Law f g) (M : ℕ) {s : ℝ}
    (hs : 1 ≤ s) : pr (fun a => Heavy (f a) M) ≤ tail g M s := by
  classical
  rw [tail, ← show Fintype.card X = CHAIN_RADIX from Fintype.card_fin _]
  apply union_all (fun y a => M ≤ (pre (f a) {y}).card)
  intro y
  have hp : 0 < s := lt_of_lt_of_le zero_lt_one hs
  rw [le_div_iff₀ (by positivity), pr, expect_mul]
  have e := h.gf {y} s hs
  rw [card_singleton, pow_one] at e
  refine (ex_le_ex fun a => ?_).trans e
  split_ifs with ha
  · rw [one_mul]; exact pow_le_pow_right₀ hs ha
  · rw [zero_mul]; positivity

/-- Count a collision twice among ordered pairs, allowing other twins. -/
theorem twins (f : A → I → X) (b : ℝ) (h : ∀ i j, i ≠ j →
    pr (fun a => f a i = f a j) ≤ b) :
    pr (fun a => ¬ Function.Injective (f a)) ≤
      ((Fintype.card I * Fintype.card I - Fintype.card I : ℕ) : ℝ) * b / 2 := by
  classical
  let L := (univ : Finset I).offDiag
  let z := fun a (p : I × I) => if f a p.1 = f a p.2 then (1 : ℝ) else 0
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), pr, expect_mul]
  calc
    _ ≤ 𝔼 a, ∑ p ∈ L, z a p := by
      apply ex_le_ex
      intro a
      have hz (p) (_ : p ∈ L) : 0 ≤ z a p := by unfold z; split_ifs <;> norm_num
      by_cases hn : ¬ Function.Injective (f a)
      · rw [if_pos hn]
        unfold Function.Injective at hn
        push Not at hn
        obtain ⟨i, j, he, ne⟩ := hn
        have hsub : {(i,j), (j,i)} ⊆ L := by
          intro p hp
          simp only [mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl <;> simp [L, ne, Ne.symm ne]
        refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => hz p hp)
        rw [sum_pair (by simp [ne] : (i,j) ≠ (j,i))]
        norm_num [z, he]
      · rw [if_neg hn, zero_mul]; exact sum_nonneg hz
    _ ≤ L.card * b := by
      rw [expect_sum_comm, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p hp => ?_
      refine le_trans (le_of_eq ?_) (h p.1 p.2 (mem_offDiag.mp hp).2.2)
      exact expect_congr rfl fun a _ => by unfold z; congr
    _ = _ := by rw [show L.card = _ from offDiag_card univ, card_univ]

structure Side (T I K : Type) where
  path : T → K → X → X
  digit : I → Digit
  col : I → K
  extra : T → Starts → Prop

namespace Side
variable (c : Side T I K)

def ends (w : T × Starts) (i : I) := c.path w.1 (c.col i) (red (w.2 (c.digit i)))
def Dirty (w : T × Starts) := c.extra w.1 w.2 ∨ ¬ Function.Injective (c.ends w)
def Over (M : ℕ) (w : T × Starts) := ∃ k, Heavy (c.path w.1 k) M

omit [Fintype I] in
theorem over_le {g : ℕ} (h : ∀ k, Law (fun t => c.path t k) g) (M : ℕ)
    {s : ℝ} (hs : 1 ≤ s) : pr (c.Over M) ≤ Fintype.card K * tail g M s := by
  unfold Over
  rw [pr_fst (fun t => ∃ k, Heavy (c.path t k) M)]
  exact union_all _ _ fun k => (h k).tail_bound M hs

/- No restriction on the seed law from conditioning on absence of twins. -/
omit [Fintype K] [Fintype T] in
theorem fixed_mass (M : ℕ) (t : T) (y : X) :
    pr (fun r => ¬ c.Over M (t,r) ∧ ∃ i, c.ends (t,r) i = y) ≤
      Fintype.card I * (M * rate) := by
  refine (pr_mono (Q := fun r => ∃ i, ¬ c.Over M (t,r) ∧ c.ends (t,r) i = y)
    (fun r h => h.2.imp fun i hi => ⟨h.1, hi⟩)).trans (union_all _ _ ?_)
  intro i
  let S := pre (c.path t (c.col i)) {y}
  by_cases ho : M ≤ S.card
  · have hh (r : Starts) : c.Over M (t,r) := ⟨_, y, ho⟩
    simp [pr, hh]; exact mul_nonneg (Nat.cast_nonneg _) rate_pos.le
  · refine (pr_mono (Q := fun r : Starts => red (r (c.digit i)) ∈ S)
      (fun r h => mem_filter.mpr ⟨mem_univ _, mem_singleton.mpr h.2⟩)).trans ?_
    rw [coord (c.digit i) (fun u => red u ∈ S)]
    exact (in_set S).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (le_of_not_ge ho)) rate_pos.le)

end Side

abbrev Join (n : ℕ) := (X × X → Raw) × Deck n
abbrev Fork (T : Type) (n : ℕ) := (T × Starts) × T × Join n

def eighth : Side (Deck 8) Digit Unit :=
  ⟨fun t _ => walk 8 t, id, fun _ => (), fun _ _ => False⟩

def order (b : Bool) (x y : X) : X × X := if b then (y,x) else (x,y)

theorem order_inj (b : Bool) : Function.Injective (fun p : X × X => order b p.1 p.2) := by
  cases b <;> simp [Function.Injective, order]

def combine {n : ℕ} (j : Join n) (p : X × X) := walk n j.2 (red (j.1 p))

/-- Follow one private branch, exposing the entire sibling and retaining its
index as a column. This construction is used twice along a half path. -/
def fork (n : ℕ) (b : Bool) (l r : Side T I K) : Side (Fork T n) (I × I) (K × I) where
  path t k x := combine t.2.2 (order b (l.path t.2.1 k.1 x) (r.ends t.1 k.2))
  digit i := l.digit i.1
  col i := (l.col i.1,i.2)
  extra t a := r.Dirty t.1 ∨ l.Dirty (t.2.1,a)

abbrev Eighth := Deck 8 × Starts
abbrev QuarterTables := Fork (Deck 8) 6
abbrev Quarter := QuarterTables × Starts
abbrev HalfTables := Fork QuarterTables 4
abbrev Direction := Bool × Bool

def quarter (b : Bool) := fork 6 b eighth eighth
def half (b : Direction) := fork 4 b.1 (quarter b.2) (quarter false)

theorem eighth_path (k : Unit) : Law (fun t => eighth.path t k) 8 := walk_law 8

theorem Law.ignore [Nonempty A] {f : A × B → X → X} {g : ℕ}
    (h : ∀ a, Law (fun b => f (a,b)) g) : Law f g := by
  constructor
  · intro S s hs
    rw [ex_prod]; exact ex_le_const fun q => (h q).gf S s hs
  · intro x y he
    exact pr_prod_le _ _ fun q => (h q).merge x y he

theorem join_law (n : ℕ) (b : Bool) (x : X) :
    Law (fun t : Join n => fun y => combine t (order b y x)) (1+n) := by
  let e := fun y => order b y x
  have he : Function.Injective e := by
    intro i j h
    have hh : (i,x) = (j,x) := @order_inj b (i,x) (j,x) h
    exact congrArg Prod.fst hh
  exact (fresh e he).comp (walk_law n)

omit [Fintype I] [Fintype K] in
theorem fork_path [Nonempty T] (n : ℕ) (b : Bool) (l r : Side T I K) {g : ℕ}
    (h : ∀ k, Law (fun t => l.path t k) g) (k : K × I) :
    Law (fun t => (fork n b l r).path t k) (g+(1+n)) := by
  refine Law.ignore (A := T × Starts) (B := T × Join n) fun q => ?_
  exact (h k.1).comp (join_law n b (r.ends q k.2))

theorem quarter_path (b : Bool) (k : Unit × Digit) :
    Law (fun t => (quarter b).path t k) 15 :=
  fork_path 6 b eighth eighth eighth_path k

theorem half_path (b : Direction) (k : (Unit × Digit) × QuarterIndex) :
    Law (fun t => (half b).path t k) 20 :=
  fork_path 4 b.1 (quarter b.2) (quarter false) (quarter_path b.2) k

theorem eighth_dirty : pr eighth.Dirty ≤ 27 * rate := by
  have h (i j : Digit) (ne : i ≠ j) :
      pr (fun q => eighth.ends q i = eighth.ends q j) ≤ 9 * rate := by
    rw [← pr_equiv (Equiv.prodComm Starts (Deck 8))]
    refine (pr_mono (Q := fun a : Starts × Deck 8 => red (a.1 i) = red (a.1 j) ∨
      (red (a.1 i) ≠ red (a.1 j) ∧ walk 8 a.2 (red (a.1 i)) = walk 8 a.2 (red (a.1 j))))
      (fun a h => or_iff_not_imp_left.mpr fun hn => ⟨hn,h⟩)).trans ((pr_or _ _).trans ?_)
    rw [pr_fst (fun a : Starts => red (a i) = red (a j))]
    refine (add_le_add (collide ne) (show pr _ ≤ (8 : ℕ) * rate from
      pr_prod_le _ _ fun a => ?_)).trans (by push_cast; linarith)
    by_cases h : red (a i) = red (a j)
    · simp [pr, h]; unfold rate; positivity
    · exact (pr_mono fun _ u => u.2).trans ((walk_law 8).merge _ _ h)
  refine (pr_mono (fun q h => h.resolve_left (by simp [eighth]))).trans
    ((twins eighth.ends _ h).trans ?_)
  norm_num [Digit]; linarith

omit [Fintype K] [Fintype T] in
theorem join_clean (n : ℕ) (b : Bool) (l r : Side T I K) (q u : T × Starts)
    (hq : ¬ r.Dirty q) (hu : ¬ l.Dirty u) :
    pr (fun j : Join n => ¬ Function.Injective ((fork n b l r).ends ((q,u.1,j),u.2))) ≤
      ((Fintype.card (I × I) * Fintype.card (I × I) - Fintype.card (I × I) : ℕ) : ℝ) *
        ((1+n : ℝ) * rate) / 2 := by
  let e (i : I × I) := order b (l.ends u i.1) (r.ends q i.2)
  have he : Function.Injective e := by
    intro i k h
    have h' : (l.ends u i.1,r.ends q i.2) = (l.ends u k.1,r.ends q k.2) := order_inj b h
    exact Prod.ext (not_not.mp (not_or.mp hu).2 (congrArg Prod.fst h'))
      (not_not.mp (not_or.mp hq).2 (congrArg Prod.snd h'))
  refine twins (fun j : Join n => fun i => combine j (e i)) _ ?_
  intro i k ne
  have ne' := he.ne ne
  refine (pr_mono (Q := fun j : Join n => red (j.1 (e i)) = red (j.1 (e k)) ∨
    (red (j.1 (e i)) ≠ red (j.1 (e k)) ∧ combine j (e i) = combine j (e k)))
    (fun a h => or_iff_not_imp_left.mpr fun hn => ⟨hn,h⟩)).trans ((pr_or _ _).trans ?_)
  rw [pr_fst (fun a : X × X → Raw => red (a (e i)) = red (a (e k))),add_mul,one_mul]
  refine add_le_add (collide ne') (pr_prod_le _ _ fun a => ?_)
  by_cases h : red (a (e i)) = red (a (e k))
  · simp [pr,h]; exact mul_nonneg (Nat.cast_nonneg _) rate_pos.le
  · exact (pr_mono fun _ u => u.2).trans ((walk_law n).merge _ _ h)

def splitFork (T : Type) (n : ℕ) :
    ((T × Starts) × (T × Starts)) × Join n ≃ Fork T n × Starts where
  toFun w := ((w.1.1,w.1.2.1,w.2),w.1.2.2)
  invFun w := ((w.1.1,(w.1.2.1,w.2)),w.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem graft [Nonempty A] [Nonempty B] (P : A → Prop) (Q : A → B → Prop) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ a, ¬ P a → pr (Q a) ≤ b) :
    pr (fun w : A × B => P w.1 ∨ Q w.1 w.2) ≤ pr P + b := by
  refine (pr_mono (Q := fun w : A × B => P w.1 ∨ (¬ P w.1 ∧ Q w.1 w.2))
    (fun w he => or_iff_not_imp_left.mpr fun hn => ⟨hn, he.resolve_left hn⟩)).trans
      ((pr_or _ _).trans ?_)
  rw [pr_fst P]
  refine add_le_add le_rfl (pr_prod_le _ _ fun a => ?_)
  by_cases hn : P a
  · simpa [pr, hn] using hb
  · exact (pr_mono fun _ u => u.2).trans (h a hn)

omit [Fintype K] in
theorem fork_dirty [Nonempty T] (n : ℕ) (b : Bool) (l r : Side T I K)
    {d : ℝ} (hl : pr l.Dirty ≤ d * rate) (hr : pr r.Dirty ≤ d * rate) :
    pr (fork n b l r).Dirty ≤ d * rate + d * rate +
      ((Fintype.card (I × I) * Fintype.card (I × I) - Fintype.card (I × I) : ℕ) : ℝ) *
        ((1+n : ℝ) * rate) / 2 := by
  rw [← pr_equiv (splitFork T n)]
  let P (p : (T × Starts) × (T × Starts)) := r.Dirty p.1 ∨ l.Dirty p.2
  have hp : pr P ≤ d * rate + d * rate := by
    unfold P
    refine (pr_or _ _).trans ?_
    rw [pr_fst r.Dirty, pr_snd l.Dirty]
    exact add_le_add hr hl
  let Q (p : (T × Starts) × (T × Starts)) (j : Join n) :=
    ¬ Function.Injective ((fork n b l r).ends ((p.1,p.2.1,j),p.2.2))
  refine (graft P Q ?_ (fun p hn => join_clean n b l r p.1 p.2
    (not_or.mp hn).1 (not_or.mp hn).2)).trans (add_le_add hp le_rfl)
  have := rate_pos
  positivity

theorem quarter_dirty (b : Bool) : pr (quarter b).Dirty ≤ 306 * rate := by
  refine (fork_dirty 6 b eighth eighth eighth_dirty eighth_dirty).trans ?_
  norm_num [Digit]; linarith only

theorem half_dirty (b : Direction) : pr (half b).Dirty ≤ 16812 * rate := by
  refine (fork_dirty 4 b.1 (quarter b.2) (quarter false)
    (quarter_dirty b.2) (quarter_dirty false)).trans ?_
  norm_num [Digit]; linarith only

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint

open ShrincsGolf ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
set_option maxHeartbeats 800000

/-! A query can depend on both projected views. Optimizing a guess on
    each fibre *without normalizing* avoids any cleanliness denominator. -/

variable {A B U W' : Type} [Fintype A] [Fintype B] [Fintype U] [Fintype W']

theorem partition_pr (v : A → U) (P : A → Prop) :
    pr P = ∑ u, pr (fun a => v a = u ∧ P a) := by
  classical
  unfold pr
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro a _
  rw [sum_eq_single (v a)]
  · simp
  · intro b _ hb
    exact if_neg fun e => hb e.1.symm
  · simp

theorem best (v : A → U) (P : A → Node → Prop) :
    ∃ f : U → Node, ∀ (g : U → Node) (R : U → Prop),
      pr (fun a => P a (g (v a)) ∧ R (v a)) ≤ pr (fun a => P a (f (v a)) ∧ R (v a)) := by
  classical
  choose f _ hf using fun u : U => exists_max_image univ
    (fun x => pr (fun a => v a = u ∧ P a x)) univ_nonempty
  refine ⟨f, fun g R => ?_⟩
  rw [partition_pr v, partition_pr v (fun a => P a (f (v a)) ∧ R (v a))]
  apply sum_le_sum
  intro u _
  by_cases hu : R u
  · refine (pr_mono (Q := fun a => v a = u ∧ P a (g u))
      (fun a h => ⟨h.1, by rw [← h.1]; exact h.2.1⟩)).trans
        ((hf u (g u) (mem_univ _)).trans (pr_mono fun a h => ?_))
    exact ⟨h.1, by rw [h.1]; exact ⟨h.2, hu⟩⟩
  · exact pr_mono fun a h => (hu (h.1 ▸ h.2.2)).elim

omit [Fintype W'] in
theorem product_guess (v : A → U) (u : B → W') (P : A → Node → Prop)
    (R : B → Node → Prop) {p q : ℝ}
    (hp : ∀ f : U → Node, pr (fun a => P a (f (v a))) ≤ p)
    (hq : ∀ f : W' → Node, pr (fun b => R b (f (u b))) ≤ q)
    (ask : U → W' → Pair) :
    pr (fun w : A × B => P w.1 (ask (v w.1) (u w.2)).1 ∧
        R w.2 (ask (v w.1) (u w.2)).2) ≤ p * q := by
  classical
  obtain ⟨f, hf⟩ := best v P
  have hh (a : A) :
      pr (fun b => P a (f (v a)) ∧ R b (ask (v a) (u b)).2) ≤
        (if P a (f (v a)) then (1 : ℝ) else 0) * q := by
    by_cases h : P a (f (v a))
    · rw [if_pos h, one_mul]
      exact (pr_mono fun _ e => e.2).trans (hq (fun w => (ask (v a) w).2))
    · simp [pr, h]
  refine le_trans (b := pr (fun w : A × B =>
    P w.1 (f (v w.1)) ∧ R w.2 (ask (v w.1) (u w.2)).2)) ?_ ?_
  · rw [pr, pr, ex_prod, ex_prod, expect_comm]
    conv_rhs => rw [expect_comm]
    exact ex_le_ex fun b => hf (fun t => (ask t (u b)).1) (fun t => R b (ask t (u b)).2)
  · have hqn := (pr_nonneg _).trans (hq (fun _ => 0))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hp f) hqn)
    rw [pr, ex_prod, pr, expect_mul]
    exact ex_le_ex hh

abbrev Peek (T : Type) := T × Option Starts
abbrev Sample (T : Type) := T × Starts
abbrev Both (T : Type) := Sample T × Sample T

variable {T I K : Type} (l r : Side T I K)

open Classical in
def Side.peek (c : Side T I K) (w : Sample T) : Peek T :=
  (w.1, if c.Dirty w then some w.2 else none)

def Side.Hit (c : Side T I K) (w : Sample T) (x : Node) := ∃ i, node (c.ends w i) = x

def Side.Small (c : Side T I K) (M : ℕ) (w : Sample T) (x : Node) :=
  ¬ c.Over M w ∧ c.Hit w x

def ProductAt (w : Both T) (a : Pair) : Prop := l.Hit w.1 a.1 ∧ r.Hit w.2 a.2

variable [Fintype T] [Nonempty T] [Fintype I]

theorem Side.small_price (c : Side T I K) (M : ℕ) {d : ℝ} (hd : pr c.Dirty ≤ d * rate)
    (f : Peek T → Node) :
    pr (fun w => c.Small M w (f (c.peek w))) ≤ (Fintype.card I * M + d) * rate := by
  classical
  let y (t : T) := f (t,none)
  refine (pr_mono (Q := fun w => c.Small M w (y w.1) ∨ c.Dirty w) ?_).trans
    ((pr_or _ _).trans ?_)
  · intro w h
    by_cases e : c.Dirty w
    · exact .inr e
    · exact .inl (by simpa only [Side.peek, if_neg e, y] using h)
  rw [add_mul, mul_assoc]
  refine add_le_add (pr_prod_le _ _ fun t => ?_) hd
  by_cases hy : ∃ x, node x = y t
  · obtain ⟨x,hx⟩ := hy
    refine (pr_mono ?_).trans (c.fixed_mass M t x)
    exact fun a h => ⟨h.1, h.2.imp fun i hi => node_inj (hi.trans hx.symm)⟩
  · have hn (a : Starts) : ¬ c.Small M (t,a) (y t) := fun h =>
      hy (by obtain ⟨i,hi⟩ := h.2; exact ⟨_,hi⟩)
    simp only [pr, hn, if_false, Fintype.expect_const]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) rate_pos.le)

/-- A clean side may depend on all its maps. A dirty side may reveal
    everything. The two guesses can use both views in either case. -/
theorem joint_small (M : ℕ) {d : ℝ} (hl : pr l.Dirty ≤ d * rate)
    (hr : pr r.Dirty ≤ d * rate) (ask : Peek T → Peek T → Pair) :
    pr (fun w : Both T => ¬ l.Over M w.1 ∧ ¬ r.Over M w.2 ∧
      ProductAt l r w (ask (l.peek w.1) (r.peek w.2))) ≤
      ((Fintype.card I * M + d) * rate)^2 := by
  rw [sq]
  exact (pr_mono fun _ h => ⟨⟨h.1,h.2.2.1⟩, h.2.1,h.2.2.2⟩).trans
    (product_guess l.peek r.peek (l.Small M) (r.Small M)
      (l.small_price M hl) (r.small_price M hr) ask)

variable [Fintype K]

theorem joint_price (M g : ℕ) {s d : ℝ} (hs : 1 ≤ s)
    (hl : pr l.Dirty ≤ d * rate) (hr : pr r.Dirty ≤ d * rate)
    (fl : ∀ k, Law (fun t => l.path t k) g) (fr : ∀ k, Law (fun t => r.path t k) g)
    (ask : Peek T → Peek T → Pair) :
    pr (fun w : Both T => ProductAt l r w (ask (l.peek w.1) (r.peek w.2))) ≤
      ((Fintype.card I * M + d) * rate)^2 + 2 * Fintype.card K * tail g M s := by
  classical
  let L (w : Both T) := l.Over M w.1
  let R (w : Both T) := r.Over M w.2
  let ok (w : Both T) := ¬ L w ∧ ¬ R w ∧ ProductAt l r w (ask (l.peek w.1) (r.peek w.2))
  refine le_trans (pr_mono (Q := fun w => ok w ∨ (L w ∨ R w)) ?_) ?_
  · intro w h
    by_cases hn : l.Over M w.1 ∨ r.Over M w.2
    · exact .inr hn
    · exact .inl ⟨(not_or.mp hn).1, (not_or.mp hn).2, h⟩
  apply (pr_or ok (fun w => L w ∨ R w)).trans
  apply add_le_add (joint_small l r M hl hr ask)
  apply (pr_or L R).trans
  unfold L R
  rw [pr_fst (l.Over M), pr_snd (r.Over M), mul_assoc, two_mul]
  exact add_le_add (l.over_le fl M hs) (r.over_le fr M hs)

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint

open ShrincsGolf ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
set_option maxHeartbeats 800000

/-! The auxiliary matrix is an analysis device. Exchange with the
    physical table once per fibre. Even on twin paths this is a permutation.
    Never use a predicate on the unevaluated paths for the actual mask. -/

variable {J T I K : Type}

abbrev Vault (J : Type) := (Pair → Raw) × (J → Raw)

variable [Nonempty J]

def rep (k : J → Pair) (x : Pair) : J := Classical.epsilon (fun j => k j = x)

theorem rep_spec (k : J → Pair) {x : Pair} (h : ∃ j, k j = x) : k (rep k x) = x :=
  Classical.epsilon_spec h

open Classical in
def exchange (k : J → Pair) (t : Vault J) : Vault J :=
  (fun x => if ∃ j, k j = x then t.2 (rep k x) else t.1 x,
   fun j => @ite Raw (rep k (k j) = j) (Classical.propDecidable _) (t.1 (k j)) (t.2 j))

theorem exchange_read (k : J → Pair) (t : Vault J) (j : J) :
    (exchange k t).1 (k j) = t.2 (rep k (k j)) :=
  if_pos ⟨j,rfl⟩

theorem exchange_off (k : J → Pair) (t : Vault J) (x : Pair) (h : ¬ ∃ j, k j = x) :
    (exchange k t).1 x = t.1 x := if_neg h

theorem double_exchange (k : J → Pair) : Function.Involutive (exchange k) := by
  intro t
  apply Prod.ext
  · funext x
    by_cases h : ∃ j, k j = x
    · have he := rep_spec k h
      have hh : (exchange k (exchange k t)).1 x = (exchange k t).2 (rep k x) := if_pos h
      rw [hh]
      simp only [exchange, he, if_true]
    · rw [exchange_off k _ _ h, exchange_off k _ _ h]
  · funext j
    rcases Classical.em (rep k (k j) = j) with h | h
    · have he : (exchange k (exchange k t)).2 j = (exchange k t).1 (k j) := if_pos h
      rw [he, exchange_read, h]
    · simp only [exchange, h, if_false]

variable (l r : Side T I K)

/-- Each clean endpoint is identified only by its index. Dirty endpoints
    may be revealed verbatim, but aliases must still get the same reply. -/
def token (c : Side T I K) (p : Peek T) (i : I) : I ⊕ X :=
  match p.2 with
  | none => .inl i
  | some a => .inr (c.ends (p.1,a) i)

theorem token_eq (c : Side T I K) (w : Sample T) (i j : I) :
    token c (c.peek w) i = token c (c.peek w) j ↔
      node (c.ends w i) = node (c.ends w j) := by
  classical
  rw [node_inj.eq_iff]
  by_cases h : c.Dirty w
  · simp [token, Side.peek, h]
  · have hi : Function.Injective (c.ends w) := not_not.mp (not_or.mp h).2
    simp [token, Side.peek, h, hi.eq_iff]

def keys (w : Both T) (i : I × I) : Pair :=
  (node (l.ends w.1 i.1),node (r.ends w.2 i.2))

theorem keys_iff (w : Both T) (x : Pair) :
    (∃ i, keys l r w i = x) ↔ ProductAt l r w x := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i.1,rfl⟩,⟨i.2,rfl⟩⟩
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    exact ⟨(i,j),Prod.ext hi hj⟩

variable [Nonempty I]
abbrev Cell (I : Type) := Vault (I × I)
abbrev WorldAt (T I : Type) := Cell I × Both T

def coinSwap (w : WorldAt T I) : WorldAt T I :=
  (exchange (keys l r w.2) w.1,w.2)

theorem coinSwap_twice : Function.Involutive (coinSwap l r) := fun w =>
  Prod.ext (double_exchange (keys l r w.2) w.1) rfl

def moved : Equiv.Perm (WorldAt T I) :=
  ⟨coinSwap l r, coinSwap l r, coinSwap_twice l r, coinSwap_twice l r⟩

def matrix (p q : Peek T) (v : I × I → Raw) (i : I × I) : Raw :=
  v (Classical.epsilon fun j =>
    token l p j.1 = token l p i.1 ∧ token r q j.2 = token r q i.2)

theorem honest_matrix (w : WorldAt T I) :
    (fun i => (moved l r w).1.1 (keys l r w.2 i)) =
      matrix l r (l.peek w.2.1) (r.peek w.2.2) w.1.2 := by
  funext i
  rw [show (moved l r w).1 = exchange (keys l r w.2) w.1 from rfl, exchange_read]
  simp only [matrix, token_eq, rep, keys, Prod.mk.injEq]

theorem real_off (w : WorldAt T I) {x : Pair} (h : ¬ ProductAt l r w.2 x) :
    (moved l r w).1.1 x = w.1.1 x :=
  exchange_off _ _ _ (mt (keys_iff l r w.2 x).mp h)

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint

open ShrincsGolf ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
set_option maxHeartbeats 800000

/-! Rational, outward bounds for the iterated generating function.
    One base covers all path lengths through 20. -/

set_option maxRecDepth 10000
set_option exponentiation.threshold 5000

def lam : ℚ := 135 * 2^121 * (136642548694144827 / 2^185)
def stepOK (x y : ℚ) : Bool :=
  let a := 1 - lam * (x-1) / 64
  decide (0 < a ∧ 1 ≤ y * a^64)

theorem exp64 {x y : ℝ} (ha : 0 < 1 - x / 64) (hb : 1 ≤ y * (1 - x / 64)^64) :
    Real.exp x ≤ y := by
  have he : (1 - x / 64)^64 ≤ Real.exp (-x) := by
    have hu : 1 - x / 64 ≤ Real.exp (-(x/64)) := by
      convert Real.add_one_le_exp (-(x/64)) using 1
      ring
    have h := pow_le_pow_left₀ ha.le hu 64
    rw [← Real.exp_nat_mul, show ((64 : ℕ) : ℝ) * -(x / 64) = -x by push_cast; ring] at h
    exact h
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_left (zero_le_one.trans hb) (by positivity)
  have he' := hb.trans (mul_le_mul_of_nonneg_left he hy)
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at he'
  exact he'

theorem stepOK_sound {x y : ℚ} (h : stepOK x y) : H (x : ℝ) ≤ (y : ℝ) := by
  simp only [stepOK, decide_eq_true_eq] at h
  have he : (CHAIN_RADIX : ℝ) * rate = (lam : ℝ) := by
    norm_num [CHAIN_RADIX, HI_A, rate, lam]
  rw [H, he]
  exact exp64 (by exact_mod_cast h.1) (by exact_mod_cast h.2)

def ladder (x bound : ℚ) : List ℚ → Bool
  | [] => decide (x ≤ bound)
  | y :: ys => stepOK x y && ladder y bound ys

theorem ladder_sound {b : ℚ} (L : List ℚ) {x : ℚ} (h : ladder x b L) :
    H^[L.length] (x : ℝ) ≤ (b : ℝ) := by
  induction L generalizing x with
  | nil =>
    simp only [ladder, decide_eq_true_eq] at h
    exact (show (x : ℝ) ≤ b by exact_mod_cast h)
  | cons y ys ih =>
    simp only [ladder, Bool.and_eq_true] at h
    have hm : Monotone H := fun a b hab => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hab _) (mul_nonneg (Nat.cast_nonneg _) rate_pos.le))
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ((hm.iterate _) (stepOK_sound h.1)).trans (ih h.2)

theorem pathGF : H^[20] (109/100) ≤ 2 := by
  have h := ladder_sound (b := 2)
    [1094244/1000000,1098905/1000000,1104046/1000000,1109746/1000000,11161/10000,
     1123227/1000000,1131276/1000000,1140437/1000000,1150955/1000000,1163152/1000000,
     1177461/1000000,1194476/1000000,1215035/1000000,1240355/1000000,1272277/1000000,
     1313714/1000000,1369555/1000000,1448642/1000000,1568661/1000000,2]
    (x := 109/100) (by decide +kernel)
  norm_num only [Rat.cast_div, Rat.cast_ofNat] at h
  exact h

def pathTail : ℝ := CHAIN_RADIX * (1 / 10^114 : ℝ)

theorem path_markov (g : ℕ) (hg : g ≤ 20) : tail g 3072 (109/100) ≤ pathTail := by
  have le : Monotone (fun k : ℕ => H^[k] (109/100)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Function.iterate_succ_apply']
    have hh := iter_one n (by norm_num : (1:ℝ) ≤ 109/100)
    have h : (1:ℝ) ≤ CHAIN_RADIX * rate := by norm_num [CHAIN_RADIX, HI_A,rate]
    exact le_trans (by linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hh)]) (Real.add_one_le_exp
      ((CHAIN_RADIX:ℝ) * rate * (H^[n] (109/100) - 1)))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (div_le_div_of_nonneg_right ((le hg).trans pathGF) (by positivity)).trans ?_
  have h : (2 : ℚ) / (109/100)^3072 ≤ 1 / 10^114 := by decide +kernel
  have e := (Rat.cast_le (K := ℝ)).mpr h
  push_cast at e
  exact e

def rootCost : ℝ := ((81 * 3072 + 16812) * rate)^2 + 54 * pathTail
def halfCost : ℝ := ((9 * 3072 + 306) * rate)^2 + 6 * pathTail
def quarterCost : ℝ := ((3 * 3072 + 27) * rate)^2 + 2 * pathTail

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint

open ShrincsGolf ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section

/-! The stopped driver needs only the target of an external probe.
Other calls and retries advance its state. We enlarge the event to
the first query anywhere in the Cartesian product. This makes replies
on the product irrelevant, including the private mask at a winner. -/

variable {I K T S : Type}

structure Driver (T I S : Type) where
  init : S
  code : Peek T → Peek T → (I × I → Raw) → S → Pair × (Raw → S)

variable (l r : Side T I K) (d : Driver T I S)

def run (prog : S → Pair × (Raw → S)) (tab : Pair → Raw) (s : S) (n : ℕ) :=
  (fun t => (prog t).2 (tab (prog t).1))^[n] s

def action (w : WorldAt T I) := d.code (l.peek w.2.1) (r.peek w.2.2)
  (fun i => w.1.1 (keys l r w.2 i))

def target (w : WorldAt T I) (n : ℕ) :=
  (action l r d w (run (action l r d w) w.1.1 d.init n)).1

def BadAt (w : WorldAt T I) (n : ℕ) := ProductAt l r w.2 (target l r d w n)

def Occurs (Q : ℕ) (w : WorldAt T I) := ∃ n < Q, BadAt l r d w n

variable [Nonempty I]

def aux (v : Cell I) (p q : Peek T) (n : ℕ) : Pair :=
  let prog := d.code p q (matrix l r p q v.2)
  (prog (run prog v.1 d.init n)).1

theorem action_moved (w : WorldAt T I) :
    action l r d (moved l r w) =
    d.code (l.peek w.2.1) (r.peek w.2.2) (matrix l r (l.peek w.2.1) (r.peek w.2.2) w.1.2) := by
  unfold action
  change d.code _ _ (fun i => (moved l r w).1.1 (keys l r w.2 i)) = _
  rw [honest_matrix]
  rfl

theorem replay_prefix (w : WorldAt T I) (n : ℕ)
    (hn : ∀ j < n, ¬ BadAt l r d (moved l r w) j) :
    run (action l r d (moved l r w)) (moved l r w).1.1 d.init n =
      run (action l r d (moved l r w)) w.1.1 d.init n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let prog := action l r d (moved l r w)
    have e := ih (fun j hj => hn j (by omega))
    have off : ¬ ProductAt l r w.2 (target l r d (moved l r w) n) := hn n (by omega)
    rw [run,run,Function.iterate_succ_apply',Function.iterate_succ_apply' _ (n := n)]
    change (prog (run prog (moved l r w).1.1 d.init n)).2
      ((moved l r w).1.1 (target l r d (moved l r w) n)) =
      (prog (run prog w.1.1 d.init n)).2 (w.1.1 (prog (run prog w.1.1 d.init n)).1)
    rw [real_off l r w off]
    unfold target
    rw [e]

theorem transfer (Q : ℕ) (w : WorldAt T I) (h : Occurs l r d Q (moved l r w)) :
    ∃ n : Fin Q, ProductAt l r w.2 (aux l r d w.1 (l.peek w.2.1) (r.peek w.2.2) n) := by
  classical
  obtain ⟨n,hq,hb⟩ := h
  have he : ∃ j, BadAt l r d (moved l r w) j := ⟨n,hb⟩
  have hfirst := Nat.find_spec he
  refine ⟨⟨Nat.find he,lt_of_le_of_lt (Nat.find_min' he hb) hq⟩,?_⟩
  rw [BadAt,target,replay_prefix l r d w _ (fun _ hj => Nat.find_min he hj),action_moved] at hfirst
  exact hfirst

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint

open ShrincsGolf ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
set_option maxHeartbeats 800000

/-! First Cartesian strike, followed by deterministic unions. Each local
    factorization is from the original probability space, never from the
    law at first touch. No independence across times, positions, alternative
    hidden-quarter choices, or half and root events is needed. -/

variable {T I K S : Type} [Fintype T] [Nonempty T] [Fintype I] [Nonempty I]
  [DecidableEq I] [Fintype K]

variable (l r : Side T I K) (d : Driver T I S)

omit [Fintype K] [Nonempty T] in
theorem local_bill (Q : ℕ) {b : ℝ} (hb : ∀ ask : Peek T → Peek T → Pair,
    pr (fun w : Both T => ProductAt l r w (ask (l.peek w.1) (r.peek w.2))) ≤ b) :
    pr (Occurs l r d Q) ≤ Q * b := by
  rw [← pr_equiv (moved l r)]
  apply pr_prod_le
  intro v
  let P (n : Fin Q) (w : Both T) :=
    ProductAt l r w (aux l r d v (l.peek w.1) (r.peek w.2) n)
  have h := union_all P b fun n => hb (fun p q => aux l r d v p q n)
  rw [Fintype.card_fin] at h
  exact (pr_mono fun w h => transfer l r d Q (v,w) h).trans h

set_option maxRecDepth 10000
set_option maxHeartbeats 250000

def Costs (b : ℝ) : Prop := ∀ ask : Peek T → Peek T → Pair,
    pr (fun w : Both T => ProductAt l r w (ask (l.peek w.1) (r.peek w.2))) ≤ b

omit [DecidableEq I] [Nonempty I] in
theorem costs_of (M g : ℕ) {s u b : ℝ} (hs : 1 ≤ s)
    (hl : pr l.Dirty ≤ u * rate) (hr : pr r.Dirty ≤ u * rate)
    (fl : ∀ k, Law (fun t => l.path t k) g) (fr : ∀ k, Law (fun t => r.path t k) g)
    (num : ((Fintype.card I * M + u) * rate)^2 + 2 * Fintype.card K * tail g M s ≤ b) :
    Costs l r b := fun ask => (joint_price l r M g hs hl hr fl fr ask).trans num

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000

theorem root_price (a b : Direction) : Costs (half a) (half b) rootCost := by
  refine costs_of (half a) (half b) 3072 20 (u := 16812) (s := 109/100) (by norm_num)
    (half_dirty a) (half_dirty b) (half_path a) (half_path b) ?_
  norm_num [rootCost,Digit,QuarterIndex,HalfIndex]
  exact path_markov 20 (by decide)

theorem half_price (a b : Bool) : Costs (quarter a) (quarter b) halfCost := by
  refine costs_of (quarter a) (quarter b) 3072 15 (u := 306) (s := 109/100) (by norm_num)
    (quarter_dirty a) (quarter_dirty b) (quarter_path a) (quarter_path b) ?_
  norm_num [halfCost,Digit,QuarterIndex]
  exact path_markov 15 (by decide)

theorem quarter_price : Costs eighth eighth quarterCost := by
  refine costs_of eighth eighth 3072 8 (u := 27) (s := 109/100) (by norm_num)
    eighth_dirty eighth_dirty eighth_path eighth_path ?_
  norm_num [quarterCost,Digit]
  exact path_markov 8 (by decide)

/-- The extra coordinates can include old Plant randomness, external
    coins, the independent mask and unrelated tables, fixed in the driver.
    Give a different splitting of the same world for each union term. -/
structure Slice (Ω A T I S : Type) where
  split : Ω ≃ A × WorldAt T I
  prog : A → Driver T I S

variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

def Slice.event (c : Slice Ω A T I S) (l r : Side T I K)
    (Q : ℕ) (w : Ω) : Prop :=
  Occurs l r (c.prog (c.split w).1) Q (c.split w).2

omit [Fintype K] [Nonempty T] in
theorem slice_bill (c : Slice Ω A T I S) (Q : ℕ) {b : ℝ}
    (hb : Costs l r b) :
    pr (c.event l r Q) ≤ Q * b := by
  let P (p : A × WorldAt T I) := Occurs l r (c.prog p.1) Q p.2
  exact (pr_equiv c.split P).le.trans
    (pr_prod_le P _ fun a => local_bill l r (c.prog a) Q hb)

abbrev OwnerSlot := PosN × Fin 64

abbrev Roots (Ω A S : Type) := OwnerSlot → Direction × Direction → Slice Ω A HalfTables V S
abbrev Halves (Ω B S : Type) := OwnerSlot → Fin 2 × Direction → Slice Ω B QuarterTables QuarterIndex S
abbrev Quarters (Ω C S : Type) := OwnerSlot → Fin 4 → Slice Ω C (Deck 8) Digit S

variable {C : Type} [Fintype C] [Nonempty C]
variable (roots : Roots Ω A S) (halves : Halves Ω B S) (quarters : Quarters Ω C S) (Q : ℕ)

def OwnerBad (j : OwnerSlot) (w : Ω) :=
  (∃ u, (roots j u).event (half u.1) (half u.2) Q w) ∨
  (∃ i, (halves j i).event (quarter i.2.1) (quarter i.2.2) Q w) ∨
  (∃ i, (quarters j i).event eighth eighth Q w)

theorem owner_bill (j : OwnerSlot) :
    pr (OwnerBad roots halves quarters Q j) ≤ Q * (16 * rootCost + 8 * halfCost + 4 * quarterCost) := by
  let P (u : Direction × Direction) := (roots j u).event (half u.1) (half u.2) Q
  let R (i : Fin 2 × Direction) := (halves j i).event (quarter i.2.1) (quarter i.2.2) Q
  let S' (i : Fin 4) := (quarters j i).event eighth eighth Q
  have hp := union_all P (Q * rootCost) fun u =>
    slice_bill (half u.1) (half u.2) (roots j u) Q (root_price u.1 u.2)
  have hr := union_all R (Q * halfCost) fun i =>
    slice_bill (quarter i.2.1) (quarter i.2.2) (halves j i) Q (half_price i.2.1 i.2.2)
  have hs := union_all S' (Q * quarterCost) fun i =>
    slice_bill eighth eighth (quarters j i) Q quarter_price
  refine (pr_or (fun w => ∃ u, P u w) _).trans
    ((add_le_add hp ((pr_or _ _).trans (add_le_add hr hs))).trans ?_)
  rw [show Fintype.card (Direction × Direction) = 16 by decide,
    show Fintype.card (Fin 2 × Direction) = 8 by decide,Fintype.card_fin]
  push_cast; exact le_of_eq (by ring)

def Global (w : Ω) := ∃ j, OwnerBad roots halves quarters Q j w

theorem slot_count : Fintype.card OwnerSlot = 2^43 := by
  have h (m n : ℕ) : Fintype.card (Fin m × Fin n) = m * n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact (h (2^37) 64).trans (by decide)

theorem rate_eq : (2 : ℝ)^43 * (16 * rootCost + 8 * halfCost + 4 * quarterCost) = (J8.Extra.pairs : ℝ) := by
  norm_num [J8.Extra.pairs,J8.Extra.root,J8.Extra.half,J8.Extra.quarter,J8.Extra.p,J8.Extra.pathTail,rootCost,halfCost,quarterCost,rate,
    pathTail,CHAIN_RADIX,HI_A]

theorem global_bill : pr (Global roots halves quarters Q) ≤ Q * (J8.Extra.pairs : ℝ) := by
  refine (union_all (OwnerBad roots halves quarters Q) (Q * (16 * rootCost + 8 * halfCost + 4 * quarterCost))
    (owner_bill roots halves quarters Q)).trans ?_
  rw [slot_count, Nat.cast_pow, Nat.cast_ofNat, mul_left_comm,rate_eq]

open ShrincsGolfCandidate.S2795.Red (Gen.unif Gen.prob_unif)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

theorem unif_pr (P : Ω → Prop) (h : ∃ _ : Ω, True) :
    Pr[P | Gen.unif (fun _ => True) h] = ENNReal.ofReal (pr P) := by
  classical
  rw [Gen.prob_unif, pr_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, ENNReal.ofReal_div_of_pos]
  · simp
  · have : Nonempty Ω := ⟨h.choose⟩
    exact_mod_cast Fintype.card_pos

theorem global_unif (h : ∃ _ : Ω, True) :
    Pr[Global roots halves quarters Q | Gen.unif (fun _ => True) h] ≤
      (Q : ℝ≥0∞) * S2795.Security.ofQ J8.Extra.pairs := by
  rw [unif_pr, S2795.Security.ofQ, ← ENNReal.ofReal_natCast Q,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (global_bill roots halves quarters Q)

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint

namespace ShrincsGolfCandidate.S2769.Red.Gate38.Joint

open ShrincsGolf ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.Match Finset BigOperators
noncomputable section
set_option maxHeartbeats 800000

/-! One common sample space. All root, half and quarter choices
    reuse the same physical pair tables, chains, starts and spare entries.
    Retain the out-of-range part of each internal table in the complement. -/

def packPair (p : X × X) : Pair := (node p.1,node p.2)
theorem pack_inj : Function.Injective packPair := by
  intro p q e
  exact Prod.ext (node_inj (congrArg Prod.fst e)) (node_inj (congrArg Prod.snd e))

abbrev Outside := {p : Pair // p ∉ Set.range packPair} → Raw

open Classical in
def splitTable : (Pair → Raw) ≃ Outside × (X × X → Raw) :=
  (Equiv.piEquivPiSubtypeProd (fun p => p ∈ Set.range packPair) (fun _ => Raw)).trans
    ((Equiv.prodComm _ _).trans (Equiv.prodCongr (Equiv.refl _)
      (Equiv.arrowCongr (Equiv.ofInjective packPair pack_inj).symm (Equiv.refl Raw))))

theorem split_read (t : Pair → Raw) (p : X × X) : (splitTable t).2 p = t (packPair p) := rfl

abbrev QuarterCoins := Deck 6 × WorldAt (Deck 8) Digit
abbrev HalfCoins := Deck 4 × Cell QuarterIndex × QuarterCoins × QuarterCoins
abbrev Coin := Cell V × HalfCoins × HalfCoins
abbrev Scrap (I : Type) := Outside × (I × I → Raw)
abbrev Residue := Scrap QuarterIndex × Scrap Digit × Scrap Digit
abbrev Up := Residue × Residue
abbrev Spare := (V × V → Raw) × HalfCoins × Deck 4
abbrev Down := (Pair → Raw) × Spare × Scrap Digit × Scrap Digit
abbrev Bottom := (Pair → Raw) × Spare × Cell QuarterIndex × QuarterCoins × Deck 6

def flipSides {A : Type} (b : Bool) : Equiv.Perm (A × A) :=
  if b then Equiv.prodComm A A else Equiv.refl _

def asFork (T I : Type) (n : ℕ) (b : Bool) :
    Deck n × WorldAt T I ≃ Scrap I × Sample (Fork T n) :=
  let reindex : Deck n × WorldAt T I ≃ ((Outside × (X × X → Raw)) × (I × I → Raw)) ×
      Deck n × (Sample T × Sample T) :=
    { toFun := fun w => ((splitTable w.2.1.1,w.2.1.2),w.1,flipSides b w.2.2)
      invFun := fun w => (w.2.1,(splitTable.symm w.1.1,w.1.2),(flipSides b).symm w.2.2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp }
  reindex.trans
    { toFun := fun w => ((w.1.1.1,w.1.2), (w.2.2.2,w.2.2.1.1,w.1.1.2,w.2.1),w.2.2.1.2)
      invFun := fun w => (((w.1.1,w.2.1.2.2.1),w.1.2), w.2.1.2.2.2,(w.2.1.2.1,w.2.2),w.2.1.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def asQuarter (b : Bool) := asFork (Deck 8) Digit 6 b

def twin {T I D U : Type} (a b : U ≃ D × Sample T) :
    Cell I × U × U ≃ (D × D) × WorldAt T I :=
  (Equiv.prodCongr (Equiv.refl (Cell I)) (Equiv.prodCongr a b)).trans
    { toFun := fun w => ((w.2.1.1,w.2.2.1),w.1,w.2.1.2,w.2.2.2)
      invFun := fun w => (w.2.1,(w.1.1,w.2.2.1),w.1.2,w.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def asSide (b : Direction) : HalfCoins ≃ Residue × Sample HalfTables :=
  let orient := (Equiv.prodCongr (Equiv.refl (Cell QuarterIndex))
      (flipSides (A := QuarterCoins) b.1)).trans
        (twin (asQuarter b.2) (asQuarter false))
  let unfoldSide := (Equiv.prodCongr (Equiv.refl (Deck 4)) orient).trans
    (show _ ≃ (Scrap Digit × Scrap Digit) × Deck 4 × WorldAt QuarterTables QuarterIndex from
      { toFun := fun w => (w.2.1,w.1,w.2.2)
        invFun := fun w => (w.2.1,w.1,w.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  (unfoldSide.trans (Equiv.prodCongr (Equiv.refl _)
    (asFork QuarterTables QuarterIndex 4 false))).trans
      { toFun := fun w => ((w.2.1,w.1),w.2.2)
        invFun := fun w => (w.1.2,w.1.1,w.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

def asRoot (u : Direction × Direction) : Coin ≃ Up × WorldAt HalfTables V :=
  twin (asSide u.1) (asSide u.2)

abbrev Mid := Cell QuarterIndex × QuarterCoins × QuarterCoins

def pluck (i : Fin 2) : Coin ≃ ((Pair → Raw) × Spare) × Mid :=
  (Equiv.prodCongr (Equiv.refl (Cell V)) (flipSides (decide (i = 1)))).trans
    { toFun := fun w => ((w.1.1,w.1.2,w.2.2,w.2.1.1),w.2.1.2)
      invFun := fun w => ((w.1.1,w.1.2.1),(w.1.2.2.2,w.2),w.1.2.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def partition {D W : Type} (i : Fin 2) (e : Mid ≃ D × W) :
    Coin ≃ ((Pair → Raw) × Spare × D) × W :=
  ((pluck i).trans (Equiv.prodCongr (Equiv.refl _) e)).trans
    { toFun := fun w => ((w.1.1,w.1.2,w.2.1),w.2.2)
      invFun := fun w => ((w.1.1,w.1.2.1),w.1.2.2,w.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def partitionHalf (i : Fin 2 × Direction) : Coin ≃ Down × WorldAt QuarterTables QuarterIndex :=
  partition i.1 (twin (asQuarter i.2.1) (asQuarter i.2.2))

def partitionQuarter (i : Fin 4) : Coin ≃ Bottom × WorldAt (Deck 8) Digit :=
  partition ⟨i.val / 2, by omega⟩
    ((Equiv.prodCongr (Equiv.refl (Cell QuarterIndex))
      (flipSides (A := QuarterCoins) (decide (i.val % 2 = 1)))).trans
        { toFun := fun w => ((w.1,w.2.2,w.2.1.1),w.2.1.2)
          invFun := fun w => (w.1.1,(w.1.2.2,w.2),w.1.2.1)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })

/- The upper layer uses the separate search stream. Its auxiliary table
supplies replies outside the product, while the actual table supplies all
indexed reads on the product. -/
section
variable {T I K D : Type} (l r : Side T I K)
abbrev Split (D T I : Type) := ((Pair → Raw) × D) × WorldAt T I

open Classical in
def exchangeOff (w : Split D T I) : Split D T I :=
  let on := ProductAt l r w.2.2
  ((fun a => if on a then w.1.1 a else w.2.1.1 a,w.1.2),
    (fun a => if on a then w.2.1.1 a else w.1.1 a,w.2.1.2),w.2.2)

theorem exchangeOff_twice : Function.Involutive (exchangeOff (D := D) l r) := by
  intro w
  refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext (Prod.ext ?_ rfl) rfl)
  all_goals funext a; by_cases h : ProductAt l r w.2.2 a <;> simp [exchangeOff,h]
end

def asHalf (i : Fin 2 × Direction) : Coin ≃ Down × WorldAt QuarterTables QuarterIndex :=
  (partitionHalf i).trans (exchangeOff_twice (quarter i.2.1) (quarter i.2.2)).toPerm

def asQuarterSite (i : Fin 4) : Coin ≃ Bottom × WorldAt (Deck 8) Digit :=
  (partitionQuarter i).trans (exchangeOff_twice eighth eighth).toPerm

theorem half_off (i : Fin 2 × Direction) (z : Coin) (a : Pair)
    (h : ¬ ProductAt (quarter i.2.1) (quarter i.2.2) (asHalf i z).2.2 a) :
    (asHalf i z).1.1 a = (partitionHalf i z).2.1.1 a := if_neg h

theorem half_on (i : Fin 2 × Direction) (z : Coin) (a : V) :
    (asHalf i z).2.1.1 (keys (quarter i.2.1) (quarter i.2.2) (asHalf i z).2.2 a) =
      (partitionHalf i z).2.1.1 (keys (quarter i.2.1) (quarter i.2.2) (partitionHalf i z).2.2 a) :=
  if_pos ((keys_iff ..).mp ⟨a,rfl⟩)

theorem quarter_off (i : Fin 4) (z : Coin) (a : Pair)
    (h : ¬ ProductAt eighth eighth (asQuarterSite i z).2.2 a) :
    (asQuarterSite i z).1.1 a = (partitionQuarter i z).2.1.1 a := if_neg h

theorem quarter_on (i : Fin 4) (z : Coin) (a : QuarterIndex) :
    (asQuarterSite i z).2.1.1 (keys eighth eighth (asQuarterSite i z).2.2 a) =
      (partitionQuarter i z).2.1.1 (keys eighth eighth (partitionQuarter i z).2.2 a) :=
  if_pos ((keys_iff ..).mp ⟨a,rfl⟩)

def quarterIndex (u : Bool) (i : QuarterIndex) := if u then i.swap else i

def quarterEnd (z : QuarterCoins) (i : QuarterIndex) :=
  walk 6 z.1 (red (z.2.1.1 (keys eighth eighth z.2.2 i)))

theorem quarter_input (u : Bool) (z : QuarterCoins) (i : QuarterIndex) :
    (quarter u).ends (asQuarter u z).2 (quarterIndex u i) = quarterEnd z i := by
  cases u <;> rfl

def sideIndex (u : Direction) (i : V) : V :=
  if u.1 then (quarterIndex u.2 i.2,i.1) else (quarterIndex u.2 i.1,i.2)

def sideEnd (z : HalfCoins) (i : V) :=
  walk 4 z.1 (red (z.2.1.1 (packPair (quarterEnd z.2.2.1 i.1,quarterEnd z.2.2.2 i.2))))

theorem side_input (u : Direction) (z : HalfCoins) (i : V) :
    (half u).ends (asSide u z).2 (sideIndex u i) = sideEnd z i := by
  rcases u with ⟨a,b⟩; cases a <;> cases b <;> rfl

abbrev Pool (A : Type) := A × (OwnerSlot → Coin)
abbrev Others (A : Type) := A × ({j : OwnerSlot // j ≠ default} → Coin)

variable {A R U S : Type}

/-- Move the desired slot to a fixed coordinate. Even the residual type
    can thus be shared across all owners. -/
def takeSlot (j : OwnerSlot) : Pool A ≃ Others A × Coin :=
  let rot := (Equiv.arrowCongr (Equiv.swap j default) (Equiv.refl Coin)).trans
    (Equiv.funSplitAt default Coin)
  (Equiv.prodCongr (Equiv.refl A) rot).trans
    { toFun := fun w => ((w.1,w.2.2),w.2.1)
      invFun := fun w => (w.1.1,w.2,w.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem takeSlot_read (j : OwnerSlot) (w : Pool A) : (takeSlot j w).2 = w.2 j := by
  simp [takeSlot, Equiv.funSplitAt, Equiv.piSplitAt]

def atSlot (j : OwnerSlot) (e : Coin ≃ R × U) : Pool A ≃ (Others A × R) × U :=
  (takeSlot j).trans ((Equiv.prodCongr (Equiv.refl _) e).trans (Equiv.prodAssoc _ _ _).symm)

def sharedRoots (run : OwnerSlot → Direction × Direction → Others A × Up → Driver HalfTables V S) :
    Roots (Pool A) (Others A × Up) S :=
  fun j u => ⟨atSlot j (asRoot u),run j u⟩

def sharedHalves (run : OwnerSlot → Fin 2 × Direction → Others A × Down → Driver QuarterTables QuarterIndex S) :
    Halves (Pool A) (Others A × Down) S :=
  fun j i => ⟨atSlot j (asHalf i),run j i⟩

def sharedQuarters (run : OwnerSlot → Fin 4 → Others A × Bottom → Driver (Deck 8) Digit S) :
    Quarters (Pool A) (Others A × Bottom) S :=
  fun j i => ⟨atSlot j (asQuarterSite i),run j i⟩

end
end ShrincsGolfCandidate.S2769.Red.Gate38.Joint
