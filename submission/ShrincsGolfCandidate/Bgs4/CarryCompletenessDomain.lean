import ShrincsGolfCandidate.Bgs4.BudgetsCompleteness

namespace ShrincsGolfCandidate.Bgs4.CarryCompleteness
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4 Scheme Wire Codebook Budgets
open scoped BigOperators ENNReal
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
attribute [local irreducible] Budgets.footprint Budgets.tableDraw Budgets.extend M_FTS

section Eager
variable (sk : SecretKey) (Dbase : Finset Query)

noncomputable def Dc (_sk : SecretKey) (Dbase : Finset Query) : Finset Query := Dbase ∪ Q_fts ∪ Q_ht
noncomputable def Dlo : Finset Query := (Dc sk Dbase).filter (fun q => queryTag q < 3)
noncomputable def Dhi : Finset Query := (Dc sk Dbase).filter (fun q => ¬ queryTag q < 3)
noncomputable def Dm : Finset Query := (Dhi sk Dbase).filter (fun q => queryTag q = TAG_H_MSG)
noncomputable def Dw : Finset Query := (Dhi sk Dbase).filter (fun q => ¬ queryTag q = TAG_H_MSG)

noncomputable def splitD : (Dc sk Dbase → BitVec 256) ≃ (Dlo sk Dbase → BitVec 256) × (Dhi sk Dbase → BitVec 256) where
  toFun g := (fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩, fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)
  invFun p q :=
    if h : queryTag q.1 < 3 then p.1 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
    else p.2 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
  left_inv g := by funext ⟨q, hq⟩; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨glo, ghi⟩
    apply Prod.ext
    · funext ⟨q, hq⟩; dsimp only; rw [dif_pos (Finset.mem_filter.mp hq).2]
    · funext ⟨q, hq⟩; dsimp only; rw [dif_neg (Finset.mem_filter.mp hq).2]

noncomputable def splitH : (Dhi sk Dbase → BitVec 256) ≃ (Dm sk Dbase → BitVec 256) × (Dw sk Dbase → BitVec 256) where
  toFun g := (fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩, fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)
  invFun p q :=
    if h : queryTag q.1 = TAG_H_MSG then p.1 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
    else p.2 ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
  left_inv g := by funext ⟨q, hq⟩; dsimp only; split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨gm, gw⟩
    apply Prod.ext
    · funext ⟨q, hq⟩; dsimp only; rw [dif_pos (Finset.mem_filter.mp hq).2]
    · funext ⟨q, hq⟩; dsimp only; rw [dif_neg (Finset.mem_filter.mp hq).2]

/-- The oracle of an eager table split as `(structure answers, H_msg answers, H_wots answers)`. -/
noncomputable def hOf (glo : Dlo sk Dbase → BitVec 256) (gm : Dm sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256) : Hash :=
  extend (Dc sk Dbase) ∅ ((splitD sk Dbase).symm (glo, (splitH sk Dbase).symm (gm, gw)))

theorem hOf_lo (glo : Dlo sk Dbase → BitVec 256) (gm gw) (q : Query) (hq : q ∈ Dlo sk Dbase) :
    hOf sk Dbase glo gm gw q = glo ⟨q, hq⟩ := by
  have hqD : q ∈ Dc sk Dbase := (Finset.mem_filter.mp hq).1
  have ht : queryTag q < 3 := (Finset.mem_filter.mp hq).2
  simp [hOf, extend, hqD, splitD, ht]

theorem hOf_m (glo : Dlo sk Dbase → BitVec 256) (gm gw) (q : Query) (hq : q ∈ Dm sk Dbase) :
    hOf sk Dbase glo gm gw q = gm ⟨q, hq⟩ := by
  have hqH : q ∈ Dhi sk Dbase := (Finset.mem_filter.mp hq).1
  have hqD : q ∈ Dc sk Dbase := (Finset.mem_filter.mp hqH).1
  have ht : ¬ queryTag q < 3 := (Finset.mem_filter.mp hqH).2
  have ht3 : queryTag q = TAG_H_MSG := (Finset.mem_filter.mp hq).2
  simp [hOf, extend, hqD, splitD, ht, splitH, ht3, TAG_H_MSG]

theorem hOf_w (glo : Dlo sk Dbase → BitVec 256) (gm gw) (q : Query) (hq : q ∈ Dw sk Dbase) :
    hOf sk Dbase glo gm gw q = gw ⟨q, hq⟩ := by
  have hqH : q ∈ Dhi sk Dbase := (Finset.mem_filter.mp hq).1
  have hqD : q ∈ Dc sk Dbase := (Finset.mem_filter.mp hqH).1
  have ht : ¬ queryTag q < 3 := (Finset.mem_filter.mp hqH).2
  have ht3 : ¬ queryTag q = TAG_H_MSG := (Finset.mem_filter.mp hq).2
  simp [hOf, extend, hqD, splitD, ht, splitH, ht3]

theorem hOf_out (glo : Dlo sk Dbase → BitVec 256) (gm gw) (q : Query) (hq : q ∉ Dc sk Dbase) : hOf sk Dbase glo gm gw q = 0 := by
  simp [hOf, extend, hq] <;> rfl

/-- `H_msg` answers never influence a path rejection. -/
theorem layerFails_hOf_m (glo gm gm' gw) {l pos : Nat} (hpos : pos < POS_LIMIT) :
    layerFails (hOf sk Dbase glo gm gw) (skSeedOf sk) l pos ↔ layerFails (hOf sk Dbase glo gm' gw) (skSeedOf sk) l pos := by
  refine layerFails_congr_hash (fun q hq => ?_) _ hpos
  by_cases hD : q ∈ Dc sk Dbase
  · by_cases hlo : queryTag q < 3
    · rw [hOf_lo sk Dbase glo gm gw q (Finset.mem_filter.mpr ⟨hD, hlo⟩), hOf_lo sk Dbase glo gm' gw q (Finset.mem_filter.mpr ⟨hD, hlo⟩)]
    · have hH : q ∈ Dhi sk Dbase := Finset.mem_filter.mpr ⟨hD, hlo⟩
      rw [hOf_w sk Dbase glo gm gw q (Finset.mem_filter.mpr ⟨hH, hq⟩), hOf_w sk Dbase glo gm' gw q (Finset.mem_filter.mpr ⟨hH, hq⟩)]
  · rw [hOf_out sk Dbase glo gm gw q hD, hOf_out sk Dbase glo gm' gw q hD]


/-- Structure-only oracle (circuit / `PRF` / `PRF_msg` answers). -/
noncomputable def hLo (glo : Dlo sk Dbase → BitVec 256) : Hash := fun q => if h : q ∈ Dlo sk Dbase then glo ⟨q, h⟩ else 0

theorem hOf_tag_lt3 (glo : Dlo sk Dbase → BitVec 256) (gm gw) (q : Query) (hq : queryTag q < 3) :
    hOf sk Dbase glo gm gw q = hLo sk Dbase glo q := by
  by_cases hD : q ∈ Dc sk Dbase
  · have hlo : q ∈ Dlo sk Dbase := Finset.mem_filter.mpr ⟨hD, hq⟩
    rw [hOf_lo sk Dbase glo gm gw q hlo]; simp [hLo, hlo]
  · have hlo : q ∉ Dlo sk Dbase := fun h => hD (Finset.mem_filter.mp h).1
    rw [hOf_out sk Dbase glo gm gw q hD]; simp [hLo, hlo]

/-- Canonical children are fixed by the structure answers. -/
noncomputable def chFix (glo : Dlo sk Dbase → BitVec 256) (l pos : Nat) : Node × Node :=
  canonCur (hLo sk Dbase glo) (skSeedOf sk) l pos

theorem canonCur_hOf (glo : Dlo sk Dbase → BitVec 256) (gm gw) {l pos : Nat} (hpos : pos < POS_LIMIT) :
    canonCur (hOf sk Dbase glo gm gw) (skSeedOf sk) l pos = chFix sk Dbase glo l pos :=
  canonCur_congr (fun q hq => hOf_tag_lt3 sk Dbase glo gm gw q (by omega)) _ hpos

/-- Canonical carry is fixed by the structure answers. -/
noncomputable def carryFix (glo : Dlo sk Dbase → BitVec 256) (l pos : Nat) : Nat :=
  canonCarry (hLo sk Dbase glo) (skSeedOf sk) l pos

theorem carryFix_lt (glo : Dlo sk Dbase → BitVec 256) (l pos : Nat) : carryFix sk Dbase glo l pos < htCarryT l :=
  auth0Carry_lt l _

theorem canonCarry_hOf (glo : Dlo sk Dbase → BitVec 256) (gm gw) (l pos : Nat) :
    canonCarry (hOf sk Dbase glo gm gw) (skSeedOf sk) l pos = carryFix sk Dbase glo l pos :=
  canonCarry_congr (fun q hq => hOf_tag_lt3 sk Dbase glo gm gw q (by omega)) _ l pos

/-- Number of layer-`l` prefixes. -/
def nL (l : Nat) : Nat := POS_LIMIT / 2 ^ htBitOffset l

theorem nL_mul {l : Nat} (hl : l < D_LAYERS) : nL l * 2 ^ htBitOffset l = POS_LIMIT := by
  have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
  rcases hcases with rfl | rfl | rfl | rfl <;> decide

theorem rep_lt {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) : x * 2 ^ htBitOffset l < POS_LIMIT := by
  have h := nL_mul hl
  have : x * 2 ^ htBitOffset l < nL l * 2 ^ htBitOffset l := Nat.mul_lt_mul_of_pos_right hx (by positivity)
  omega

theorem rep_div (l x : Nat) : x * 2 ^ htBitOffset l / 2 ^ htBitOffset l = x :=
  Nat.mul_div_cancel x (by positivity)

theorem memQB {l x c : Nat} (hl : l < D_LAYERS) (hx : x < nL l) (hc : c < htMaxCtr l) (ch : Node × Node) :
    wireHWots l (htTree l (x * 2 ^ htBitOffset l)) (htLeaf l (x * 2 ^ htBitOffset l)) c ch.1 ch.2 ∈ Dw sk Dbase := by
  have hD : _ ∈ Dc sk Dbase := Finset.mem_union_right _ (mem_Q_ht hl (rep_lt hl hx) hc ch.1 ch.2)
  have ht := queryTag_wireHWots l (htTree l (x * 2 ^ htBitOffset l)) (htLeaf l (x * 2 ^ htBitOffset l)) c ch.1 ch.2
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hD, ?_⟩, ?_⟩
  · rw [ht]; unfold TAG_H_WOTS; omega
  · rw [ht]; unfold TAG_H_WOTS TAG_H_MSG; omega

/-- The `range_l` search queries of layer-`l` prefix `x` (on the canonical path). -/
noncomputable def QB (glo : Dlo sk Dbase → BitVec 256) (l x : Nat) : Finset (Dw sk Dbase) :=
  if h : l < D_LAYERS ∧ x < nL l then
    (Finset.range (htMaxCtr l)).attach.image fun c =>
      ⟨wireHWots l (htTree l (x * 2 ^ htBitOffset l)) (htLeaf l (x * 2 ^ htBitOffset l)) c.1
        (chFix sk Dbase glo l (x * 2 ^ htBitOffset l)).1 (chFix sk Dbase glo l (x * 2 ^ htBitOffset l)).2,
        memQB sk Dbase h.1 h.2 (Finset.mem_range.mp c.2) _⟩
  else ∅

theorem mem_QB {glo : Dlo sk Dbase → BitVec 256} {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) (q : Dw sk Dbase) :
    q ∈ QB sk Dbase glo l x ↔ ∃ c, c < htMaxCtr l ∧ q.1 = wireHWots l (htTree l (x * 2 ^ htBitOffset l))
      (htLeaf l (x * 2 ^ htBitOffset l)) c (chFix sk Dbase glo l (x * 2 ^ htBitOffset l)).1
      (chFix sk Dbase glo l (x * 2 ^ htBitOffset l)).2 := by
  unfold QB
  rw [dif_pos ⟨hl, hx⟩, Finset.mem_image]
  constructor
  · rintro ⟨⟨c, hc⟩, _, rfl⟩; exact ⟨c, Finset.mem_range.mp hc, rfl⟩
  · rintro ⟨c, hc, hq⟩
    exact ⟨⟨c, Finset.mem_range.mpr hc⟩, Finset.mem_attach _ _, Subtype.ext hq.symm⟩

theorem QB_card (glo : Dlo sk Dbase → BitVec 256) {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) :
    (QB sk Dbase glo l x).card = htMaxCtr l := by
  unfold QB
  rw [dif_pos ⟨hl, hx⟩, Finset.card_image_of_injective _ ?_]
  · simp
  · rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩ heq
    have hq := congrArg Subtype.val heq
    dsimp only at hq
    have hl16 : l < 16 := lt_of_lt_of_le hl (by unfold D_LAYERS; decide)
    have hp := pos_lt_pow37 (rep_lt hl hx)
    exact Subtype.ext (wireHWots_inj hl16 hl16 (htTree_lt hp) (htTree_lt hp) (htLeaf_lt hl) (htLeaf_lt hl)
      (lt_trans (Finset.mem_range.mp hc1) (htMaxCtr_lt_pow24 l))
      (lt_trans (Finset.mem_range.mp hc2) (htMaxCtr_lt_pow24 l)) hq).2.2.2.1

theorem QB_disj (glo : Dlo sk Dbase → BitVec 256) {l : Nat} (hl : l < D_LAYERS) :
    ∀ x y, x < nL l → y < nL l → x ≠ y → Disjoint (QB sk Dbase glo l x) (QB sk Dbase glo l y) := by
  intro x y hx hy hxy
  rw [Finset.disjoint_left]
  intro q hqx hqy
  obtain ⟨c1, hc1, h1⟩ := (mem_QB sk Dbase hl hx q).mp hqx
  obtain ⟨c2, hc2, h2⟩ := (mem_QB sk Dbase hl hy q).mp hqy
  rw [h1] at h2
  have hl16 : l < 16 := lt_of_lt_of_le hl (by unfold D_LAYERS; decide)
  have hpx := pos_lt_pow37 (rep_lt hl hx)
  have hpy := pos_lt_pow37 (rep_lt hl hy)
  obtain ⟨-, htt, hlf, -⟩ := wireHWots_inj hl16 hl16 (htTree_lt hpx) (htTree_lt hpy) (htLeaf_lt hl) (htLeaf_lt hl)
    (lt_trans hc1 (htMaxCtr_lt_pow24 l)) (lt_trans hc2 (htMaxCtr_lt_pow24 l)) h2
  apply hxy
  have hpre := prefix_eq_tree_leaf l (x * 2 ^ htBitOffset l)
  have hpre' := prefix_eq_tree_leaf l (y * 2 ^ htBitOffset l)
  rw [rep_div] at hpre hpre'
  rw [hpre, hpre', htt, hlf]

/-- A path rejection at layer `l` of the representative of prefix `x` is "all of `QB x` misses". -/
theorem layerFails_iff_QB (glo : Dlo sk Dbase → BitVec 256) (gm gw) {l x : Nat} (hl : l < D_LAYERS) (hx : x < nL l) :
    layerFails (hOf sk Dbase glo gm gw) (skSeedOf sk) l (x * 2 ^ htBitOffset l) ↔
      ∀ q ∈ QB sk Dbase glo l x, decodeHWotsTarget l (carryFix sk Dbase glo l (x * 2 ^ htBitOffset l)) (gw q) = none := by
  rw [layerFails_iff, canonCur_hOf sk Dbase glo gm gw (rep_lt hl hx), canonCarry_hOf sk Dbase glo gm gw l _]
  constructor
  · intro hall q hq
    obtain ⟨c, hc, hqc⟩ := (mem_QB sk Dbase hl hx q).mp hq
    have := hall c hc
    rw [hOf_w sk Dbase glo gm gw _ (memQB sk Dbase hl hx hc _)] at this
    rw [show q = ⟨_, memQB sk Dbase hl hx hc (chFix sk Dbase glo l (x * 2 ^ htBitOffset l))⟩ from Subtype.ext hqc]
    exact this
  · intro hall c hc
    rw [hOf_w sk Dbase glo gm gw _ (memQB sk Dbase hl hx hc _)]
    exact hall _ ((mem_QB sk Dbase hl hx _).mpr ⟨c, hc, rfl⟩)

/-- Rejected layer-`l` prefixes. -/
noncomputable def badSet (glo : Dlo sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256) (l : Nat) : Finset Nat :=
  (Finset.range (nL l)).filter (fun x => ∀ q ∈ QB sk Dbase glo l x,
    decodeHWotsTarget l (carryFix sk Dbase glo l (x * 2 ^ htBitOffset l)) (gw q) = none)

/-- The concentration event: some layer has at least `n_l / 16` rejected prefixes. -/
def ConcBad (glo : Dlo sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256) : Prop :=
  ∃ l, l < D_LAYERS ∧ nL l / 16 ≤ (badSet sk Dbase glo gw l).card

open Classical in
/-- Outside the concentration event at most a quarter of the positions are rejected on some layer. -/
theorem badPos_card_le (glo : Dlo sk Dbase → BitVec 256) (gm gw) (hE : ¬ ConcBad sk Dbase glo gw) :
    ((Finset.range POS_LIMIT).filter
      (fun pos => ∃ l, l < D_LAYERS ∧ layerFails (hOf sk Dbase glo gm gw) (skSeedOf sk) l pos)).card ≤ POS_LIMIT / 4 := by
  classical
  have hlayer : ∀ l, l < D_LAYERS →
      ((Finset.range POS_LIMIT).filter (fun pos => layerFails (hOf sk Dbase glo gm gw) (skSeedOf sk) l pos)).card ≤
        POS_LIMIT / 16 := by
    intro l hl
    have hsub : (Finset.range POS_LIMIT).filter (fun pos => layerFails (hOf sk Dbase glo gm gw) (skSeedOf sk) l pos) ⊆
        (badSet sk Dbase glo gw l).biUnion
          (fun x => (Finset.range POS_LIMIT).filter (fun pos => pos / 2 ^ htBitOffset l = x)) := by
      intro pos hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      rw [Finset.mem_biUnion]
      have hx : pos / 2 ^ htBitOffset l < nL l := by
        have h := nL_mul hl
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, h]; exact hp.1)
      refine ⟨pos / 2 ^ htBitOffset l, ?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.1, rfl⟩⟩
      unfold badSet
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr hx, (layerFails_iff_QB sk Dbase glo gm gw hl hx).mp ?_⟩
      refine (layerFails_congr _ _ ?_).mp hp.2
      rw [rep_div]
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _
      (fun x _ => card_prefix_class_le POS_LIMIT (htBitOffset l) x))
    have hlt : (badSet sk Dbase glo gw l).card < nL l / 16 := by
      by_contra hc; exact hE ⟨l, hl, by omega⟩
    have hcases : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by unfold D_LAYERS at hl; omega
    have hb : (nL l / 16) * 2 ^ htBitOffset l ≤ POS_LIMIT / 16 := by
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    calc _ ≤ (badSet sk Dbase glo gw l).card * 2 ^ htBitOffset l := hcard
      _ ≤ (nL l / 16) * 2 ^ htBitOffset l := Nat.mul_le_mul_right _ hlt.le
      _ ≤ POS_LIMIT / 16 := hb
  have hsub : (Finset.range POS_LIMIT).filter
      (fun pos => ∃ l, l < D_LAYERS ∧ layerFails (hOf sk Dbase glo gm gw) (skSeedOf sk) l pos) ⊆
      (Finset.range D_LAYERS).biUnion
        (fun l => (Finset.range POS_LIMIT).filter (fun pos => layerFails (hOf sk Dbase glo gm gw) (skSeedOf sk) l pos)) := by
    intro pos hp
    rw [Finset.mem_filter] at hp
    obtain ⟨l, hl, hf⟩ := hp.2
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr hl, Finset.mem_filter.mpr ⟨hp.1, hf⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.range D_LAYERS).card * (POS_LIMIT / 16) :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun l hl => hlayer l (Finset.mem_range.mp hl))
    _ ≤ POS_LIMIT / 4 := by rw [Finset.card_range]; unfold D_LAYERS POS_LIMIT HT_INST; omega


end Eager

end ShrincsGolfCandidate.Bgs4.CarryCompleteness
