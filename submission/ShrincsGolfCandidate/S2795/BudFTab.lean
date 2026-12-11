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

theorem wgt_congr {P Q : HTPos → Prop} {_ : DecidablePred P} {_ : DecidablePred Q} (h : ∀ p, P p ↔ Q p) :
    wgt (Finset.univ.filter P) = wgt (Finset.univ.filter Q) := congrArg wgt (by ext p; rw [Finset.mem_filter, Finset.mem_filter, h])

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
theorem maxCtr_lt {l : Nat} : htMaxCtr l < 2 ^ 24 := by unfold htMaxCtr; split <;> decide

omit [Fintype α] [DecidableEq α] in
theorem wq_nodup (w : WotsLeaf) : (L.wq w).Nodup :=
  List.Nodup.map_on (fun x hx y hy h => (L.pw_inj (by rw [List.mem_range'_1] at hx; have := maxCtr_lt (l := w.l.val); omega)
    (by rw [List.mem_range'_1] at hy; have := maxCtr_lt (l := w.l.val); omega) h).2) List.nodup_range'

omit [Fintype α] [DecidableEq α] in
theorem mq_nodup (m : Message) : (L.mq m).Nodup :=
  List.Nodup.map_on (fun x hx y hy h => L.pm_inj (by rw [List.mem_range'_1] at hx; exact lt_of_lt_of_eq hx.2 (Nat.zero_add _)) (by rw [List.mem_range'_1] at hy; exact lt_of_lt_of_eq hy.2 (Nat.zero_add _)) h)
    List.nodup_range'

omit [Fintype α] [DecidableEq α] in
theorem mq_length (m : Message) : (L.mq m).length = M_FTS := by rw [mq, List.length_map, List.length_range']

omit [Fintype α] [DecidableEq α] in
theorem wq_disj {w w' : WotsLeaf} {x : α} (h : x ∈ L.wq w) (h' : x ∈ L.wq w') : w = w' := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
  obtain ⟨c', hc', e⟩ := List.mem_map.1 h'
  rw [List.mem_range'_1] at hc hc'
  have h1 := maxCtr_lt (l := w.l.val); have h2 := maxCtr_lt (l := w'.l.val)
  exact (L.pw_inj (by omega) (by omega) e).1.symm

omit [Fintype α] [DecidableEq α] in
theorem mq_wq {m : Message} {w : WotsLeaf} {x : α} (h : x ∈ L.mq m) : x ∉ L.wq w := fun h' => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  obtain ⟨c, -, e⟩ := List.mem_map.1 h'
  exact L.ne m i w c e.symm

omit [Fintype α] [DecidableEq α] in
/-- `Fail` reads only the places of its leaf. -/
theorem fail_ov {T : α → Prop} {w : WotsLeaf} (h : ∀ x ∈ L.wq w, ¬ T x) (g g0 : α → BitVec 256) : L.Fail (ov T g g0) w ↔ L.Fail g0 w := by
  unfold Fail; rw [List.map_congr_left fun x hx => ov_neg (h x hx)]

/-- **Failed leaves are as rare as independent ones.** -/
theorem fail_law (F : Finset WotsLeaf) : pr (fun g => ∀ w ∈ F, L.Fail g w) ≤ ∏ w ∈ F, pF w.l.val := by
  induction F using Finset.induction_on with
  | empty => exact (pr_le_one _).trans_eq Finset.prod_empty.symm
  | insert w F hw ih =>
    rw [Finset.prod_insert hw, mul_comm]
    refine (pr_mono (Q := fun g => (∀ w' ∈ F, L.Fail g w') ∧ L.Fail g w) fun g hg =>
      ⟨fun w' h' => hg w' (Finset.mem_insert_of_mem h'), hg w (Finset.mem_insert_self _ _)⟩).trans
      ((pr_and_le (fun x => x ∈ L.wq w) _ _ (pF w.l.val) (fun g g0 => ?_) fun g0 _ => ?_).trans (mul_le_mul' ih le_rfl))
    · exact forall₂_congr fun w' h' => L.fail_ov (fun x hx hx' => hw (by rw [L.wq_disj (show x ∈ L.wq w from hx') hx]; exact h')) g g0
    · refine (pr_mono fun g hg => ?_).trans (miss_le w.l.isLt (L.tw_lt w) (L.wq w) (L.wq_nodup w) (by rw [wq, List.length_map, List.length_range']))
      unfold Fail at hg
      rwa [List.map_congr_left fun x hx => ov_pos (T := fun x => x ∈ L.wq w) hx] at hg

/-- **The usable positions are heavy**, except with chance `2^-160`. -/
theorem heavy_tail : pr (fun g => ¬ L.Heavy g) ≤ ENNReal.ofReal ((1 / 2 ^ 160 : ℚ) : ℝ) := by
  obtain ⟨σ, hσ⟩ := exists_draw α
  have h := (Tail.core σ (fun g => {x | ∃ w, key w = x ∧ L.Fail g w}) fun F => ?_).2
  · rw [hσ] at h
    refine (pr_mono fun g hg => ?_).trans h
    refine lt_of_eq_of_lt (wgt_congr fun p => forall_congr' fun l => not_congr ?_) (not_le.1 hg)
    rw [← key_at]
    exact ⟨fun ⟨w, e, f⟩ => key_inj e ▸ f, fun f => ⟨_, rfl, f⟩⟩
  · rw [hσ]
    simp only [Tail.pR_eq]
    by_cases hF : ∀ x ∈ F, ∃ w, key w = x
    · have e : F = (Finset.univ.filter fun w => key w ∈ F).image key := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hx => by obtain ⟨w, rfl⟩ := hF x hx; exact ⟨w, hx, rfl⟩, fun ⟨w, hw, e⟩ => e ▸ hw⟩
      refine le_trans (pr_mono fun g hg w hw => ?_) ((L.fail_law (Finset.univ.filter fun w => key w ∈ F)).trans (le_of_eq ?_))
      · obtain ⟨w', e', f⟩ := hg _ (Finset.mem_filter.1 hw).2
        exact key_inj e' ▸ f
      · conv_rhs => rw [e]
        rw [Finset.prod_image fun x _ y _ h => key_inj h]; rfl
    · refine (pr_mono (Q := fun _ => False) fun g hg => hF fun x hx => ?_).trans (pr_false.le.trans bot_le)
      obtain ⟨w, e, -⟩ := hg x hx; exact ⟨w, e⟩

/-! ### One message -/

omit [Fintype α] [DecidableEq α] in
theorem pr_hitW (w : WotsLeaf) {g : α → BitVec 256} (h : L.Heavy g) : pr (L.HitW w) ≤ (wS w : ℝ≥0∞) / Sheet.Zw * pr (L.GoodD g) := by
  have hz : (Sheet.Zw : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by decide +kernel : Sheet.Zw ≠ 0)
  unfold HitW GoodD
  rw [pr_hitS L.t3_lt, pr_hitS L.t3_lt, ← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  refine le_trans (le_of_eq (congrArg Nat.cast (wgt_congr fun _ => Iff.rfl))) (?_ : (wS w : ℝ≥0∞) ≤ _)
  calc (wS w : ℝ≥0∞) = (wS w : ℝ≥0∞) / Sheet.Zw * Sheet.Zw := (ENNReal.div_mul_cancel hz (ENNReal.natCast_ne_top _)).symm
    _ ≤ _ := mul_le_mul' le_rfl (by exact_mod_cast h)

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

theorem seq_le (m : Message) (β : List WotsLeaf) (hβ : Valid ∅ β) :
    pr (fun g => (∀ w ∈ β.toFinset, L.Fail g w) ∧ L.Heavy g ∧ EB (L.GoodD g) (β.map L.HitW) ((L.mq m).map g)) ≤
      patW ∅ β * (Sheet.Zw : ℝ≥0∞)⁻¹ ^ β.length := by
  refine (pr_and_le (fun x => x ∈ L.mq m) _ _ ((β.map fun w => (wS w : ℝ≥0∞) / Sheet.Zw).prod) (fun g g0 => ?_) fun g0 _ => ?_).trans ?_
  · exact forall₂_congr fun w _ => L.fail_ov (fun x hx hm => L.mq_wq hm hx) g g0
  · simp only [L.heavy_ov, L.goodD_ov, L.mq_ov]
    by_cases h : L.Heavy g0
    · exact (pr_mono fun g hg => hg.2).trans (pr_EB_le (L.GoodD g0) L.HitW _ _ (L.mq_nodup m) β fun w _ => L.pr_hitW w h)
    · exact (pr_mono (Q := fun _ => False) fun g hg => h hg.1).trans (pr_false.le.trans bot_le)
  · refine (mul_le_mul' (L.fail_law _) le_rfl).trans (le_of_eq ?_)
    rw [prod_div, ← patW_valid β ∅ hβ, Finset.sdiff_empty]; ring

theorem cap_le (m : Message) : pr (fun g => L.Heavy g ∧ L.Cap m g) ≤ (Sheet.Nc 26 0 : ℝ≥0∞) * (Sheet.Zw : ℝ≥0∞)⁻¹ ^ 26 := by
  have h1 : pr (fun g => L.Heavy g ∧ L.Cap m g) ≤ pr fun g => ∃ β ∈ pats 26, Valid ∅ β ∧ (∀ w ∈ β.toFinset, L.Fail g w) ∧ L.Heavy g ∧
      EB (L.GoodD g) (β.map L.HitW) ((L.mq m).map g) := pr_mono fun g ⟨hh, β, hl, hv, hf, he⟩ =>
    ⟨β, hl ▸ mem_pats β, hv, fun w hw => hf w (List.mem_toFinset.1 hw), hh, he⟩
  refine h1.trans ((pr_exists_le _ _).trans ?_)
  refine (Finset.sum_le_sum (g := fun β => patW ∅ β * (Sheet.Zw : ℝ≥0∞)⁻¹ ^ 26) fun β hβ => ?_).trans ?_
  · by_cases hv : Valid ∅ β
    · have := L.seq_le m β hv
      rw [length_pats 26 β hβ] at this
      exact (pr_mono fun g hg => hg.2).trans this
    · exact (pr_mono (Q := fun _ => False) fun g hg => hv hg.1).trans (pr_false.le.trans bot_le)
  · rw [← Finset.sum_mul]
    exact mul_le_mul' (patsum_le 26 ∅ (by rw [Finset.card_empty])) le_rfl

theorem noGood_le (m : Message) : pr (fun g => L.Heavy g ∧ L.NoGood m g) ≤ (1 - (Sheet.Zw : ℝ≥0∞) * unitW) ^ M_FTS := by
  refine pr_le_ov (fun x => x ∈ L.mq m) _ _ fun g0 => ?_
  simp only [NoGood, L.heavy_ov, L.goodD_ov, L.mq_ov]
  by_cases h : L.Heavy g0
  · refine (pr_mono fun g hg => hg.2).trans ((pr_none_le (L.GoodD g0) _ (L.mq_nodup m)).trans ?_)
    rw [L.mq_length]
    refine pow_le_pow_left' ?_ _
    have e := pr_add_not (L.GoodD g0)
    have hle : (Sheet.Zw : ℝ≥0∞) * unitW ≤ pr (L.GoodD g0) := by
      unfold GoodD; rw [pr_hitS L.t3_lt]; exact mul_le_mul' (by exact_mod_cast h) le_rfl
    refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top (hle.trans (pr_le_one _))) ?_
    rw [← e]; exact add_le_add hle le_rfl
  · exact (pr_mono (Q := fun _ => False) fun g hg => h hg.1).trans (pr_false.le.trans bot_le)

end Places

/-! ### Numbers -/

theorem cap_num : (Sheet.Nc 26 0 : ℝ≥0∞) * (Sheet.Zw : ℝ≥0∞)⁻¹ ^ 26 ≤ (2 ^ 483)⁻¹ := by
  have h0 : Sheet.Z - 3 * Sheet.Z / 16 ≤ Sheet.Zw := by decide +kernel
  have h : Sheet.Nc 26 0 * 2 ^ 483 ≤ Sheet.Zw ^ 26 := Sheet.rejcap.2.trans (Nat.pow_le_pow_left h0 26)
  have hz : (Sheet.Zw : ℝ≥0∞) ^ 26 ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by decide +kernel : Sheet.Zw ≠ 0))
  have ht : (Sheet.Zw : ℝ≥0∞) ^ 26 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  generalize Sheet.Nc 26 0 = a at h ⊢
  generalize Sheet.Zw = z at h hz ht ⊢
  have h' : (a : ℝ≥0∞) * 2 ^ 483 ≤ (z : ℝ≥0∞) ^ 26 := by exact_mod_cast h
  rw [← ENNReal.inv_pow, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul ?_
  rw [mul_comm, ← div_eq_mul_inv]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ two_ne_zero)) (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))).2 h'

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

theorem fuel_num : (1 - (Sheet.Zw : ℝ≥0∞) * unitW) ^ M_FTS ≤ (2 ^ 483)⁻¹ := by
  have h : 340 * 2 ^ 256 ≤ 2 ^ 26 * (Sheet.Zw * (2 ^ 52 * 173 * 167 * 47 ^ 12 * 143 * HMSG_MULT)) := by decide +kernel
  have hc : Fintype.card (BitVec 256) = 2 ^ 256 := Budgets.card_bitVec_any 256
  rw [← card_choice, ← hc] at h
  unfold unitW
  rw [← mul_div_assoc, ← Nat.cast_mul]
  exact fuel_aux (hc ▸ Nat.two_pow_pos 256) h

set_option exponentiation.threshold 1000 in
theorem total_num : ENNReal.ofReal ((1 / 2 ^ 160 : ℚ) : ℝ) + (2 : ℝ≥0∞) ^ 256 * ((2 ^ 483)⁻¹ + (2 ^ 483)⁻¹) ≤ (2 ^ 146)⁻¹ := by
  have e : ∀ n : Nat, ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal ((2 ^ n : ℝ)⁻¹) := fun n => by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have e2 : (2 : ℝ≥0∞) ^ 256 = ENNReal.ofReal (2 ^ 256) := by rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  rw [e, e, e2, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  norm_num

/-- **All messages at once.** -/
theorem table_le {α : Type} [Fintype α] [DecidableEq α] (L : Places α) : pr (fun g => ∃ m, L.Cap m g ∨ L.NoGood m g) ≤ (2 ^ 146)⁻¹ := by
  have h1 : pr (fun g => ∃ m, L.Cap m g ∨ L.NoGood m g) ≤ pr (fun g => ¬ L.Heavy g) +
      pr fun g => ∃ m ∈ (Finset.univ : Finset Message), (L.Heavy g ∧ L.Cap m g) ∨ (L.Heavy g ∧ L.NoGood m g) := by
    refine (pr_mono fun g ⟨m, hg⟩ => ?_).trans (pr_or_le _ _)
    by_cases hh : L.Heavy g
    · exact .inr ⟨m, Finset.mem_univ _, hg.imp (fun x => ⟨hh, x⟩) fun x => ⟨hh, x⟩⟩
    · exact .inl hh
  have h2 : ∀ m ∈ (Finset.univ : Finset Message), pr (fun g => (L.Heavy g ∧ L.Cap m g) ∨ (L.Heavy g ∧ L.NoGood m g)) ≤ (2 ^ 483)⁻¹ + (2 ^ 483)⁻¹ :=
    fun m _ => (pr_or_le _ _).trans (add_le_add ((L.cap_le m).trans cap_num) ((L.noGood_le m).trans fuel_num))
  have hc : ((Finset.univ : Finset Message).card : ℝ≥0∞) = 2 ^ 256 := by
    rw [Finset.card_univ, show Fintype.card Message = 2 ^ 256 from Budgets.card_bitVec_any 256, Nat.cast_pow, Nat.cast_ofNat]
  refine h1.trans ((add_le_add L.heavy_tail ((pr_exists_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ h2))).trans ?_)
  rw [nsmul_eq_mul, hc]
  exact total_num

end ShrincsGolfCandidate.S2795.BudF
