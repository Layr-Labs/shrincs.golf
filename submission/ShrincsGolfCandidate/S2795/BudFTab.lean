-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.S2795.BudFLeaf
import ShrincsGolfCandidate.S2795.DigestProof

/-!
# All messages at once, on one table (`BudFTab.lean`)

`Places`: where the counter searches of the leaves and the digest trials of the messages read a uniform table, and the carries that they need.
`table_le`: with chance at least `1 - 2^-146`, every one of the `2^256` messages meets a good digest among its `2^26` trials, and none meets 26
failed leaves before it.
-/

namespace ShrincsGolfCandidate.S2795.BudF

open ShrincsGolf OracleComp OracleComp.EvalDist ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Red ShrincsGolfCandidate.S2795.Budgets.SignV
open scoped BigOperators ENNReal

attribute [local instance 10] Classical.propDecidable
attribute [local instance] fintypeLeaf

/-! ### Digests -/

/-- Answers whose digest lies in `S`. -/
def HitS (t3 : Nat → Nat) (S : HTPos → Prop) (u : BitVec 256) : Prop := ∃ gd, decodeHMsgTarget t3 u = some gd ∧ S gd.pos

theorem decodeHMsgTarget_iff {t3 : Nat → Nat} {a : BitVec 256} {gd : GoodDigest} :
    decodeHMsgTarget t3 a = some gd ↔ decodeHMsg a = some (gd, t3 gd.pos.lf3.val) := by
  unfold decodeHMsgTarget
  rcases decodeHMsg a with _ | ⟨g, c⟩
  · simp
  · dsimp only
    split_ifs with h
    · subst h; constructor
      · intro e; cases e; rfl
      · intro e; cases e; rfl
    · constructor
      · intro e; cases e
      · intro e; cases e; exact absurd rfl h

/-- Answers per unit of weight. -/
noncomputable def unitW : ℝ≥0∞ := ((Fintype.card Choice * HMSG_MULT : Nat) : ℝ≥0∞) / Fintype.card (BitVec 256)

theorem count_split (S : HTPos → Prop) (K : Nat) :
    ∑ x ∈ Finset.univ.filter S ×ˢ (Finset.univ : Finset Choice), x.1.slot * K = wgt (Finset.univ.filter S) * (Fintype.card Choice * K) := by
  rw [Finset.sum_product, wgt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  dsimp only; rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring

theorem pr_hitS {t3 : Nat → Nat} (ht : ∀ x, t3 x < HMSG_T) (S : HTPos → Prop) : pr (HitS t3 S) = wgt (Finset.univ.filter S) * unitW := by
  have h1 : Finset.univ.filter (HitS t3 S) = (Finset.univ.filter S ×ˢ (Finset.univ : Finset Choice)).biUnion fun x =>
      Finset.univ.filter fun a : BitVec 256 => decodeHMsg a = some (⟨x.1, x.2⟩, t3 x.1.lf3.val) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product, and_true, HitS, decodeHMsgTarget_iff]
    exact ⟨fun ⟨gd, e, h⟩ => ⟨(gd.pos, gd.ch), h, e⟩, fun ⟨x, h, e⟩ => ⟨⟨x.1, x.2⟩, e, h⟩⟩
  have h2 : (Finset.univ.filter (HitS t3 S)).card = wgt (Finset.univ.filter S) * (Fintype.card Choice * HMSG_MULT) := by
    rw [h1, Finset.card_biUnion, ← count_split]
    · refine Finset.sum_congr rfl fun x _ => ?_
      refine Eq.trans (congrArg Finset.card ?_) (card_decodeHMsg ⟨x.1, x.2⟩ (ht x.1.lf3.val))
      ext a; simp only [Finset.mem_filter]
    · intro x _ y _ hxy
      refine Finset.disjoint_filter.2 fun a _ e e' => hxy ?_
      rw [e] at e'
      have e1 := congrArg Prod.fst (Option.some.inj e')
      exact Prod.ext (congrArg GoodDigest.pos e1) (congrArg GoodDigest.ch e1)
  unfold pr unitW
  rw [h2, Nat.cast_mul, mul_div_assoc]

/-! ### Places -/

/-- A program of uniform tables, for lemmas about `ProbComp`. -/
theorem exists_draw (α : Type) [Fintype α] [DecidableEq α] : ∃ σ : ProbComp (α → BitVec 256), ∀ P, Pr[P | σ] = pr P := by
  let _ : FinEnum α := { card := Fintype.card α, equiv := Fintype.equivFin α }
  exact ⟨$ᵗ (α → BitVec 256), fun P => probEvent_uniformSample _ P⟩

/-- Where the searches and the digest trials read the table. -/
structure Places (α : Type) where
  pw : WotsLeaf → Nat → α
  pm : Message → Nat → α
  tw : WotsLeaf → Nat
  t3 : Nat → Nat
  pw_inj : ∀ {w w' c c'}, c < 2 ^ 24 → c' < 2 ^ 24 → pw w c = pw w' c' → w = w' ∧ c = c'
  pm_inj : ∀ {m i j}, i < 2 ^ 26 → j < 2 ^ 26 → pm m i = pm m j → i = j
  ne : ∀ m i w c, pm m i ≠ pw w c
  tw_lt : ∀ w, tw w < htCarryT w.l.val
  t3_lt : ∀ x, t3 x < HMSG_T

namespace Places
variable {α : Type} [Fintype α] [DecidableEq α] (L : Places α)

/-- Places of the search of leaf `w`, and of the trials of message `m`. -/
def wq (w : WotsLeaf) : List α := (List.range' 0 (htMaxCtr w.l.val)).map (L.pw w)
def mq (m : Message) : List α := (List.range' 0 M_FTS).map (L.pm m)

/-- Leaf `w` finds no word. -/
def Fail (g : α → BitVec 256) (w : WotsLeaf) : Prop := Miss (decodeHWotsTarget w.l.val (L.tw w)) (skipOK w.l.val) SKIP_K ((L.wq w).map g)
/-- No leaf on the route fails. -/
def Alive (g : α → BitVec 256) (p : HTPos) : Prop := ∀ l, ¬ L.Fail g (wotsLeafAt l p)
/-- Digest at a route without a failed leaf; digest behind leaf `w`. -/
def GoodD (g : α → BitVec 256) : BitVec 256 → Prop := HitS L.t3 (L.Alive g)
def HitW (w : WotsLeaf) : BitVec 256 → Prop := HitS L.t3 fun p => wotsLeafAt w.l p = w
/-- The usable positions have enough weight. -/
def Heavy (g : α → BitVec 256) : Prop := Sheet.Zw ≤ wgt (Finset.univ.filter (L.Alive g))
/-- The signer meets 26 failed leaves before a good digest. -/
def Cap (m : Message) (g : α → BitVec 256) : Prop :=
  ∃ β : List WotsLeaf, β.length = 26 ∧ Valid ∅ β ∧ (∀ w ∈ β, L.Fail g w) ∧ EB (L.GoodD g) (β.map L.HitW) ((L.mq m).map g)
/-- No trial gives a good digest. -/
def NoGood (m : Message) (g : α → BitVec 256) : Prop := ∀ u ∈ (L.mq m).map g, ¬ L.GoodD g u

omit [Fintype α] [DecidableEq α] in
theorem mq_length (m : Message) : (L.mq m).length = M_FTS := by rw [mq, List.length_map, List.length_range']

omit [Fintype α] [DecidableEq α] in
theorem mq_wq {m : Message} {w : WotsLeaf} {x : α} (h : x ∈ L.mq m) : x ∉ L.wq w := fun h' => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  obtain ⟨c, -, e⟩ := List.mem_map.1 h'
  exact L.ne m i w c e.symm

omit [Fintype α] [DecidableEq α] in
/-- `Fail` reads only the places of its leaf. -/
theorem fail_ov {T : α → Prop} {w : WotsLeaf} (h : ∀ x ∈ L.wq w, ¬ T x) (g g0 : α → BitVec 256) : L.Fail (ov T g g0) w ↔ L.Fail g0 w := by
  unfold Fail; rw [List.map_congr_left fun x hx => ov_neg (h x hx)]

/-! ### One message -/

omit [Fintype α] [DecidableEq α] in
theorem goodD_ov (m : Message) (g g0 : α → BitVec 256) : L.GoodD (ov (fun x => x ∈ L.mq m) g g0) = L.GoodD g0 := by
  have : L.Alive (ov (fun x => x ∈ L.mq m) g g0) = L.Alive g0 := funext fun p => propext (forall_congr' fun l =>
    not_congr (L.fail_ov (fun x hx hm => L.mq_wq hm hx) g g0))
  unfold GoodD; rw [this]
omit [Fintype α] [DecidableEq α] in
theorem heavy_ov (m : Message) (g g0 : α → BitVec 256) : L.Heavy (ov (fun x => x ∈ L.mq m) g g0) ↔ L.Heavy g0 := by
  have : L.Alive (ov (fun x => x ∈ L.mq m) g g0) = L.Alive g0 := funext fun p => propext (forall_congr' fun l =>
    not_congr (L.fail_ov (fun x hx hm => L.mq_wq hm hx) g g0))
  unfold Heavy; rw [this]
omit [Fintype α] [DecidableEq α] in
theorem mq_ov (m : Message) (g g0 : α → BitVec 256) : (L.mq m).map (ov (fun x => x ∈ L.mq m) g g0) = (L.mq m).map g :=
  List.map_congr_left fun x hx => ov_pos (T := fun x => x ∈ L.mq m) hx

theorem prod_div (β : List WotsLeaf) (z : ℝ≥0∞) : (β.map fun w => (wS w : ℝ≥0∞) / z).prod = (β.map fun w => (wS w : ℝ≥0∞)).prod * z⁻¹ ^ β.length := by
  induction β with
  | nil => rw [List.map_nil, List.map_nil, List.length_nil, List.prod_nil, pow_zero, one_mul]
  | cons b β ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons, pow_succ, div_eq_mul_inv]; ring

end Places

/-! ### Numbers -/

theorem fuel_aux {a b : Nat} (hb : 0 < b) (h : 340 * b ≤ 2 ^ 26 * a) : (1 - (a : ℝ≥0∞) / b) ^ M_FTS ≤ (2 ^ 483)⁻¹ := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have e : (a : ℝ≥0∞) / b = ENNReal.ofReal ((a : ℝ) / b) := by
    rw [ENNReal.ofReal_div_of_pos hb', ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hy : 340 ≤ (2 : ℝ) ^ 26 * ((a : ℝ) / b) := by
    rw [← mul_div_assoc, le_div_iff₀ hb']; exact_mod_cast h
  generalize (a : ℝ) / b = y at e hy
  rw [e, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by nlinarith)]
  have h1 : ENNReal.ofReal (1 - y) ≤ ENNReal.ofReal (Real.exp (-y)) := ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-y)])
  refine (pow_le_pow_left' h1 _).trans ?_
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
  have h2 : Real.exp ((M_FTS : Nat) * -y) ≤ ((2 : ℝ) ^ 483)⁻¹ := by
    have : ((2 : ℝ) ^ 483)⁻¹ = Real.exp (-((483 : Nat) * Real.log 2)) := by rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    have hl := Real.log_two_lt_d9
    have hM : ((M_FTS : Nat) : ℝ) = 2 ^ 26 := by norm_num [M_FTS]
    apply Real.exp_le_exp.2
    rw [hM]; push_cast; nlinarith
  refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

set_option exponentiation.threshold 1000 in
theorem total_num : ENNReal.ofReal ((1 / 2 ^ 160 : ℚ) : ℝ) + (2 : ℝ≥0∞) ^ 256 * ((2 ^ 483)⁻¹ + (2 ^ 483)⁻¹) ≤ (2 ^ 146)⁻¹ := by
  have e : ∀ n : Nat, ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal ((2 ^ n : ℝ)⁻¹) := fun n => by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have e2 : (2 : ℝ≥0∞) ^ 256 = ENNReal.ofReal (2 ^ 256) := by rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [e, e, e2, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num

end ShrincsGolfCandidate.S2795.BudF
