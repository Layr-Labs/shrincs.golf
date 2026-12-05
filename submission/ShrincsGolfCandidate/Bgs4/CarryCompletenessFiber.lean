import ShrincsGolfCandidate.Bgs4.CarryCompletenessDomain

namespace ShrincsGolfCandidate.Bgs4.CarryCompleteness
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4 Scheme Wire Codebook Budgets
open scoped BigOperators ENNReal
set_option maxRecDepth 65536
set_option maxHeartbeats 1200000
attribute [local irreducible] Budgets.footprint Budgets.tableDraw Budgets.extend M_FTS

private def BadSDep {α β : Type} (Q : Nat → Finset α) (dec : Nat → BitVec 256 → Option β)
    (S : Finset Nat) (q : α) (u : BitVec 256) : Prop :=
  ∀ x ∈ S, q ∈ Q x → dec x u = none

open Classical in
/-- Generalization of `ratio_count_ge` to a block-indexed decoder `dec : Nat → BitVec 256 → Option β`
    whose failure mass is bounded by `f` uniformly across `x < n`. -/
theorem ratio_count_ge_dep {α β : Type} [Fintype α] [DecidableEq α] (n k R : Nat) (Q : Nat → Finset α)
    (hQcard : ∀ x, x < n → (Q x).card = R)
    (hdisj : ∀ x y, x < n → y < n → x ≠ y → Disjoint (Q x) (Q y))
    (dec : Nat → BitVec 256 → Option β) (f : ENNReal)
    (hBad : ∀ x, x < n → failMass (dec x) ≤ f)
    (bs : (α → BitVec 256) → Finset Nat)
    (hbs : ∀ g x, x ∈ bs g ↔ x < n ∧ ∀ q ∈ Q x, dec x (g q) = none) :
    ((Finset.univ.filter fun g : α → BitVec 256 => k ≤ (bs g).card).card : ENNReal) ≤
      (n.choose k : ENNReal) * f ^ (k * R) * Fintype.card (α → BitVec 256) := by
  have hsub : (Finset.univ.filter fun g : α → BitVec 256 => k ≤ (bs g).card) ⊆
      ((Finset.range n).powersetCard k).biUnion
        (fun S => Finset.univ.filter fun g : α → BitVec 256 => ∀ q ∈ S.biUnion Q, BadSDep Q dec S q (g q)) := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hg.2
    rw [Finset.mem_biUnion]
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_range.mpr ((hbs g x).mp (hS hx)).1, hcard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro q _ x hx hqx
    exact ((hbs g x).mp (hS hx)).2 q hqx
  have hSbound : ∀ S ∈ (Finset.range n).powersetCard k,
      ((Finset.univ.filter fun g : α → BitVec 256 => ∀ q ∈ S.biUnion Q, BadSDep Q dec S q (g q)).card : ENNReal) ≤
        f ^ (k * R) * Fintype.card (α → BitVec 256) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [← Fintype.card_subtype (p := fun g : α → BitVec 256 => ∀ q ∈ S.biUnion Q, BadSDep Q dec S q (g q))]
    rw [card_fun_forall_dep (S.biUnion Q) (BadSDep Q dec S)]
    refine mul_le_mul' ?_ le_rfl
    rw [Finset.prod_biUnion (fun x hx y hy hxy => hdisj x y (Finset.mem_range.mp (hS.1 hx))
      (Finset.mem_range.mp (hS.1 hy)) hxy)]
    calc ∏ x ∈ S, ∏ q ∈ Q x, (Fintype.card {u : BitVec 256 // BadSDep Q dec S q u} : ENNReal) / 2 ^ 256
        ≤ ∏ x ∈ S, ∏ _q ∈ Q x, f := by
          apply Finset.prod_le_prod'
          intro x hx
          apply Finset.prod_le_prod'
          intro q hq
          refine le_trans ?_ (hBad x (Finset.mem_range.mp (hS.1 hx)))
          rw [failMass_eq_card_subtype]
          apply ENNReal.div_le_div_right
          exact_mod_cast Fintype.card_subtype_mono _ _ (fun u (hu : BadSDep Q dec S q u) => hu x hx hq)
      _ = ∏ _x ∈ S, f ^ R := Finset.prod_congr rfl fun x hx => by
          rw [Finset.prod_const, hQcard x (Finset.mem_range.mp (hS.1 hx))]
      _ = f ^ (k * R) := by rw [Finset.prod_const, hS.2, ← pow_mul, mul_comm]
  calc ((Finset.univ.filter fun g : α → BitVec 256 => k ≤ (bs g).card).card : ENNReal)
      ≤ ((((Finset.range n).powersetCard k).biUnion
          (fun S => Finset.univ.filter fun g : α → BitVec 256 => ∀ q ∈ S.biUnion Q, BadSDep Q dec S q (g q))).card : ENNReal) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ S ∈ (Finset.range n).powersetCard k,
          ((Finset.univ.filter fun g : α → BitVec 256 => ∀ q ∈ S.biUnion Q, BadSDep Q dec S q (g q)).card : ENNReal) := by
        rw [← Nat.cast_sum]; exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ (Finset.range n).powersetCard k, f ^ (k * R) * Fintype.card (α → BitVec 256) :=
        Finset.sum_le_sum hSbound
    _ = (n.choose k : ENNReal) * f ^ (k * R) * Fintype.card (α → BitVec 256) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_range, mul_assoc]


section Eager2
variable (sk : SecretKey) (Dbase : Finset Query)

/-- A message's trial answer is useless if it does not decode, or decodes onto a rejected path. -/
def BadM (glo : Dlo sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256) (u : BitVec 256) : Prop :=
  ∀ gd, decodeHMsg u = some gd → ∃ l, l < D_LAYERS ∧ layerFails (hOf sk Dbase glo (fun _ => 0) gw) (skSeedOf sk) l gd.pos.toNat

open Classical in
theorem badM_fraction (glo : Dlo sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256) (hE : ¬ ConcBad sk Dbase glo gw) :
    (Fintype.card {u : BitVec 256 // BadM sk Dbase glo gw u} : ENNReal) / 2 ^ 256 ≤
      ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) := by
  have hpr : (Fintype.card {u : BitVec 256 // BadM sk Dbase glo gw u} : ENNReal) / 2 ^ 256 =
      expectedValue ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun u => if BadM sk Dbase glo gw u then 1 else 0) := by
    rw [expectedValue_ite_one, probEvent_uniformSample, card_bitVec_any, Fintype.card_subtype, Nat.cast_pow,
      Nat.cast_ofNat]
  rw [hpr]
  refine le_trans (ev_decodeHMsg_le _ 1
    (fun pos => if ∃ l, l < D_LAYERS ∧ layerFails (hOf sk Dbase glo (fun _ => 0) gw) (skSeedOf sk) l pos then 1 else 0)
    (fun u _ => by split_ifs <;> simp) (fun u gd hd => ?_)) ?_
  · by_cases hb : BadM sk Dbase glo gw u
    · rw [if_pos hb, if_pos (hb gd hd)]
    · rw [if_neg hb]; exact bot_le
  · rw [mul_one, Finset.sum_boole, failMass_decodeHMsg_eq, posWeight_eq]
    have hc := badPos_card_le sk Dbase glo (fun _ => 0) gw hE
    calc ENNReal.ofReal fmMsgR + ENNReal.ofReal pwR *
          (((Finset.range POS_LIMIT).filter
            (fun pos => ∃ l, l < D_LAYERS ∧ layerFails (hOf sk Dbase glo (fun _ => 0) gw) (skSeedOf sk) l pos)).card : ENNReal)
        ≤ ENNReal.ofReal fmMsgR + ENNReal.ofReal pwR * ((POS_LIMIT / 4 : Nat) : ENNReal) := by
          gcongr
      _ = ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) := by
          rw [ENNReal.ofReal_add fmMsgR_nonneg (mul_nonneg pwR_nonneg (Nat.cast_nonneg _)),
            ENNReal.ofReal_mul pwR_nonneg, ENNReal.ofReal_natCast]


/-- `R_0` of message `msg` (fixed by the structure answers). -/
noncomputable def rFix (glo : Dlo sk Dbase → BitVec 256) (msg : Message) : RVal :=
  rOfAns (hLo sk Dbase glo (wirePrfMsg (skPrfOf sk) msg))

theorem memDm (glo : Dlo sk Dbase → BitVec 256) (msg : Message) {c : Nat} (hc : c < M_FTS) :
    wireHMsg (rAt (rFix sk Dbase glo msg) c) msg ∈ Dm sk Dbase := by
  have hD : wireHMsg (rAt (rFix sk Dbase glo msg) c) msg ∈ Dc sk Dbase :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_Q_fts hc (rFix sk Dbase glo msg) msg))
  have ht := queryTag_wireHMsg (rAt (rFix sk Dbase glo msg) c) msg
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hD, ?_⟩, ht⟩
  rw [ht]; unfold TAG_H_MSG; omega

/-- The `M_FTS = 2^25` trial queries of message `msg`. -/
noncomputable def Smsg (glo : Dlo sk Dbase → BitVec 256) (msg : Message) : Finset (Dm sk Dbase) :=
  (Finset.range M_FTS).attach.image fun c =>
    ⟨wireHMsg (rAt (rFix sk Dbase glo msg) c.1) msg, memDm sk Dbase glo msg (Finset.mem_range.mp c.2)⟩

theorem Smsg_card (glo : Dlo sk Dbase → BitVec 256) (msg : Message) : (Smsg sk Dbase glo msg).card = M_FTS := by
  unfold Smsg
  rw [Finset.card_image_of_injective _ ?_]
  · simp
  · rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩ heq
    have hq := congrArg Subtype.val heq
    dsimp only at hq
    exact Subtype.ext (rAt_inj (lt_of_lt_of_le (Finset.mem_range.mp hc1) M_FTS_le27)
      (lt_of_lt_of_le (Finset.mem_range.mp hc2) M_FTS_le27) (wireHMsg_inj hq).1)

theorem card_fun_ne_zero (α : Type) [Fintype α] [DecidableEq α] : (Fintype.card (α → BitVec 256) : ENNReal) ≠ 0 := by
  rw [Fintype.card_fun, card_bitVec_any, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.pow_ne_zero (ENNReal.pow_ne_zero (by norm_num) _) _

theorem card_fun_ne_top (α : Type) [Fintype α] [DecidableEq α] : (Fintype.card (α → BitVec 256) : ENNReal) ≠ ⊤ :=
  ENNReal.natCast_ne_top _


/-! #### SIGN-CAP: good / hit answers, the cap link and the per-message events -/

/-- Positions none of whose four layer searches fails (under the fixed `H_wots` table `gw`). -/
def goodPos (glo : Dlo sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256) (pos : Nat) : Prop :=
  ∀ l, l < D_LAYERS → ¬ layerFails (hOf sk Dbase glo (fun _ => 0) gw) (skSeedOf sk) l pos

/-- Positions under block `b = (l, x)` whose layer-`l` search fails. -/
def hitPos (glo : Dlo sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256) (b : Nat × Nat) (pos : Nat) : Prop :=
  memoIdx b.1 pos = b.2 ∧ layerFails (hOf sk Dbase glo (fun _ => 0) gw) (skSeedOf sk) b.1 pos

/-- Block `b` is rejected: every counter of its layer search misses. -/
def blockBad (glo : Dlo sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256) (b : Nat × Nat) : Prop :=
  blockBadRaw sk Dbase glo gw b.1 b.2

theorem badM_of_not_good (glo : Dlo sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256) {u : BitVec 256}
    (h : ¬ DecPos (goodPos sk Dbase glo gw) u) : BadM sk Dbase glo gw u := by
  intro gd hd
  by_contra hno
  push_neg at hno
  exact h ⟨gd, hd, fun l hl hf => (hno l hl) hf⟩

theorem memoIdx_lt {l pos : Nat} (hl : l < D_LAYERS) (hpos : pos < POS_LIMIT) : memoIdx l pos < nL l := by
  unfold memoIdx
  have h := nL_mul hl
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, h]; exact hpos)

open Classical in
theorem good_card_ge (glo : Dlo sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256) (hE : ¬ ConcBad sk Dbase glo gw) :
    POS_LIMIT - POS_LIMIT / 4 ≤ ((Finset.range POS_LIMIT).filter (goodPos sk Dbase glo gw)).card := by
  have hc := badPos_card_le sk Dbase glo (fun _ => 0) gw hE
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range POS_LIMIT) (goodPos sk Dbase glo gw)
  have heq : (Finset.range POS_LIMIT).filter (fun pos => ¬ goodPos sk Dbase glo gw pos) =
      (Finset.range POS_LIMIT).filter
        (fun pos => ∃ l, l < D_LAYERS ∧ layerFails (hOf sk Dbase glo (fun _ => 0) gw) (skSeedOf sk) l pos) := by
    ext pos
    simp only [Finset.mem_filter, goodPos, not_forall, not_not, exists_prop]
  rw [heq, Finset.card_range] at hsplit
  omega

open Classical in
theorem card_good (glo : Dlo sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256) :
    Fintype.card {u : BitVec 256 // DecPos (goodPos sk Dbase glo gw) u} =
      HMSG_MULT * ((2 ^ 51 * BGS_NP ^ 8) * ((Finset.range POS_LIMIT).filter (goodPos sk Dbase glo gw)).card) := by
  have h := card_decode_pos (goodPos sk Dbase glo gw)
  exact_mod_cast h

open Classical in
theorem card_good_ne_zero (glo : Dlo sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256) (hE : ¬ ConcBad sk Dbase glo gw) :
    Fintype.card {u : BitVec 256 // DecPos (goodPos sk Dbase glo gw) u} ≠ 0 := by
  rw [card_good]
  have hg := good_card_ge sk Dbase glo gw hE
  have hpos : 0 < POS_LIMIT - POS_LIMIT / 4 := by unfold POS_LIMIT HT_INST; norm_num
  have hM : 0 < HMSG_MULT := by unfold HMSG_MULT T_GATE BGS_Q4; norm_num
  have hC : 0 < 2 ^ 51 * BGS_NP ^ 8 := Nat.mul_pos (pow_pos (by norm_num) _)
    (pow_pos (by unfold BGS_NP; norm_num) _)
  exact Nat.pos_iff_ne_zero.mp (Nat.mul_pos hM (Nat.mul_pos hC (lt_of_lt_of_le hpos hg)))

open Classical in
/-- **Per-block hit ratio**: `|hit(b)| / |good| ≤ [b rejected] · 2^offset / G0`, `G0 = 3/4 · POS_LIMIT`. -/
theorem rr_le (glo : Dlo sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256) (hE : ¬ ConcBad sk Dbase glo gw)
    (b : Nat × Nat) (hb : b ∈ Blocks) :
    (Fintype.card {u : BitVec 256 // DecPos (hitPos sk Dbase glo gw b) u} : ENNReal) /
        (Fintype.card {u : BitVec 256 // DecPos (goodPos sk Dbase glo gw) u} : ENNReal) ≤
      (if blockBad sk Dbase glo gw b then (bw b : ENNReal) else 0) * ((POS_LIMIT - POS_LIMIT / 4 : Nat) : ENNReal)⁻¹ := by
  have hb' := mem_Blocks.mp hb
  rw [card_decode_pos, card_decode_pos, ← mul_assoc, ← mul_assoc]
  have hC0 : (HMSG_MULT : ENNReal) * ((2 ^ 51 * BGS_NP ^ 8 : Nat) : ENNReal) ≠ 0 := by
    have hM : 0 < HMSG_MULT := by unfold HMSG_MULT T_GATE BGS_Q4; norm_num
    have hC : 0 < 2 ^ 51 * BGS_NP ^ 8 := Nat.mul_pos (pow_pos (by norm_num) _)
      (pow_pos (by unfold BGS_NP; norm_num) _)
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') (Nat.cast_ne_zero.mpr hC.ne')
  have hCt : (HMSG_MULT : ENNReal) * ((2 ^ 51 * BGS_NP ^ 8 : Nat) : ENNReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  rw [ENNReal.mul_div_mul_left _ _ hC0 hCt, div_eq_mul_inv]
  apply mul_le_mul'
  · split_ifs with hbad
    · have hsub : (Finset.range POS_LIMIT).filter (hitPos sk Dbase glo gw b) ⊆
          (Finset.range POS_LIMIT).filter (fun pos => pos / 2 ^ htBitOffset b.1 = b.2) := by
        intro pos hp
        simp only [Finset.mem_filter] at hp ⊢
        exact ⟨hp.1, hp.2.1⟩
      have := (Finset.card_le_card hsub).trans (card_prefix_class_le POS_LIMIT (htBitOffset b.1) b.2)
      unfold bw
      exact_mod_cast this
    · have hempty : (Finset.range POS_LIMIT).filter (hitPos sk Dbase glo gw b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro pos hpos hhit
        apply hbad
        have hx : pos / 2 ^ htBitOffset b.1 = b.2 * 2 ^ htBitOffset b.1 / 2 ^ htBitOffset b.1 := by
          rw [rep_div]; exact hhit.1
        have hrep := (layerFails_congr _ _ hx).mp hhit.2
        exact (layerFails_iff_blockBadRaw sk Dbase glo (fun _ => 0) gw hb'.1 hb'.2).mp hrep
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  · apply ENNReal.inv_le_inv.mpr
    exact_mod_cast good_card_ge sk Dbase glo gw hE

theorem resFailBound_le_qq {l : Nat} (hl : l < D_LAYERS) : resFailBound l ≤ qq := by
  rw [resFailBound_eq_ofReal]
  have hR : resFailBoundR l ≤ (1 / 2) ^ 30 := by
    have := ht_range_fail l hl; unfold PR_BITS at this; exact this
  refine (ENNReal.ofReal_le_ofReal hR).trans (le_of_eq ?_)
  unfold qq
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
  simp [ENNReal.inv_pow]

open Classical in
/-- **Annealing over the `H_wots` table**: all blocks of a pattern are rejected w.p. `≤ 2^(-30 · #distinct)`. -/
theorem card_gw_allBad (glo : Dlo sk Dbase → BitVec 256) (β : List (Nat × Nat)) (hβ : ∀ b ∈ β, b ∈ Blocks) :
    (Fintype.card {gw : Dw sk Dbase → BitVec 256 // ∀ b ∈ β, blockBad sk Dbase glo gw b} : ENNReal) ≤
      qq ^ β.toFinset.card * Fintype.card (Dw sk Dbase → BitVec 256) := by
  have hS : ∀ b ∈ β.toFinset, b ∈ Blocks := fun b hb => hβ b (List.mem_toFinset.mp hb)
  have hEq : Fintype.card {gw : Dw sk Dbase → BitVec 256 // ∀ b ∈ β, blockBad sk Dbase glo gw b} =
      Fintype.card {gw : Dw sk Dbase → BitVec 256 // ∀ b ∈ β.toFinset,
        resSearchFails b.1 (carryFix sk Dbase glo b.1 (b.2 * 2 ^ htBitOffset b.1)) (htWireRadix b.1) HT_CANDS
          (htMaxCtr b.1) 0 0 (fun c => gw (qBlock sk Dbase glo b.1 b.2 c)) = true} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun gw => by simp [blockBad, blockBadRaw])
  rw [hEq]
  have hbound := card_forall_resSearchFails_le (α := Dw sk Dbase) β.toFinset (fun b => b.1)
    (fun b => carryFix sk Dbase glo b.1 (b.2 * 2 ^ htBitOffset b.1)) (fun b c => qBlock sk Dbase glo b.1 b.2 c)
    (fun b _ => carryFix_lt sk Dbase glo b.1 _)
    (fun b hb c1 c2 hc1 hc2 => by
      have hbB := mem_Blocks.mp (hS b hb)
      rw [htWireRadix_eq b.1] at hc1 hc2
      exact qBlock_inj sk Dbase glo hbB.1 hbB.2 hc1 hc2)
    (fun b1 hb1 b2 hb2 hne c1 c2 hc1 hc2 => by
      have hb1B := mem_Blocks.mp (hS b1 hb1)
      have hb2B := mem_Blocks.mp (hS b2 hb2)
      rw [htWireRadix_eq b1.1] at hc1; rw [htWireRadix_eq b2.1] at hc2
      exact qBlock_disj sk Dbase glo hb1B.1 hb1B.2 hb2B.1 hb2B.2 hne hc1 hc2)
  refine hbound.trans (mul_le_mul' ?_ le_rfl)
  calc ∏ b ∈ β.toFinset, resFailBound b.1
      ≤ ∏ _b ∈ β.toFinset, qq := Finset.prod_le_prod' fun b hb => resFailBound_le_qq (mem_Blocks.mp (hS b hb)).1
    _ = qq ^ β.toFinset.card := by rw [Finset.prod_const]

/-- **SIGN-CAP link.** A failed capped trial loop either meets no good answer in its range, or hits a valid
    pattern of `REJ_CAP + 1 - k` blocks, in order, before its first good answer. -/
theorem cap_link (glo : Dlo sk Dbase → BitVec 256) (gm : Dm sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256)
    (msg : Message) :
    ∀ fuel i m k, MemoSound (hOf sk Dbase glo gm gw) (skSeedOf sk) m → k ≤ REJ_CAP →
      evalWithAnswerFn (hOf sk Dbase glo gm gw) (signTryLoopMemo (skSeedOf sk) (rFix sk Dbase glo msg) msg fuel i m k) = none →
      (∀ c, i ≤ c → c < i + fuel →
        ¬ DecPos (goodPos sk Dbase glo gw) (hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) c) msg))) ∨
      ∃ β ∈ Pats m (REJ_CAP + 1 - k), EB (DecPos (goodPos sk Dbase glo gw))
        (β.map (fun b => DecPos (hitPos sk Dbase glo gw b)))
        ((List.range' i fuel).map (fun c => hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) c) msg))) := by
  intro fuel
  induction fuel with
  | zero => intro i m k _ _ _; left; intro c h1 h2; omega
  | succ fuel ih =>
    intro i m k hm hk hnone
    have notGood : ∀ gd, decodeHMsg (hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) i) msg)) = some gd →
        (∃ l, l < D_LAYERS ∧ layerFails (hOf sk Dbase glo gm gw) (skSeedOf sk) l gd.pos.toNat) →
        ¬ DecPos (goodPos sk Dbase glo gw) (hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) i) msg)) := by
      rintro gd hd ⟨l, hl, hf⟩ ⟨gd', hd', hgood⟩
      rw [hd] at hd'
      cases hd'
      exact hgood l hl ((layerFails_hOf_m sk Dbase glo gm (fun _ => 0) gw gd.inRange).mp hf)
    have extL : ¬ DecPos (goodPos sk Dbase glo gw) (hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) i) msg)) →
        (∀ c, i + 1 ≤ c → c < i + 1 + fuel →
          ¬ DecPos (goodPos sk Dbase glo gw) (hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) c) msg))) →
        (∀ c, i ≤ c → c < i + (fuel + 1) →
          ¬ DecPos (goodPos sk Dbase glo gw) (hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) c) msg))) := by
      intro hnu hall c hc1 hc2
      by_cases hci : c = i
      · rw [hci]; exact hnu
      · exact hall c (by omega) (by omega)
    have extR : ∀ β : List (Nat × Nat),
        ¬ DecPos (goodPos sk Dbase glo gw) (hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) i) msg)) →
        EB (DecPos (goodPos sk Dbase glo gw)) (β.map (fun b => DecPos (hitPos sk Dbase glo gw b)))
          ((List.range' (i + 1) fuel).map (fun c => hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) c) msg))) →
        EB (DecPos (goodPos sk Dbase glo gw)) (β.map (fun b => DecPos (hitPos sk Dbase glo gw b)))
          (hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) i) msg) ::
            (List.range' (i + 1) fuel).map (fun c => hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) c) msg))) := by
      intro β hnu hE
      cases β with
      | nil => trivial
      | cons b β => exact Or.inr ⟨hnu, hE⟩
    rw [List.range'_succ, List.map_cons]
    unfold signTryLoopMemo at hnone
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hnone
    cases hd : decodeHMsg (hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) i) msg)) with
    | none =>
      rw [hd] at hnone
      have hnu : ¬ DecPos (goodPos sk Dbase glo gw) (hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) i) msg)) := by
        rintro ⟨gd', hd', _⟩; rw [hd] at hd'; cases hd'
      rcases ih (i + 1) m k hm hk hnone with hall | ⟨β, hβ, hE⟩
      · exact Or.inl (extL hnu hall)
      · exact Or.inr ⟨β, hβ, extR β hnu hE⟩
    | some gd =>
      rw [hd] at hnone
      dsimp only at hnone
      by_cases hs : memoSkip m gd.pos.toNat = true
      · rw [if_pos hs] at hnone
        have hnu := notGood gd hd (hm _ hs)
        rcases ih (i + 1) m k hm hk hnone with hall | ⟨β, hβ, hE⟩
        · exact Or.inl (extL hnu hall)
        · exact Or.inr ⟨β, hβ, extR β hnu hE⟩
      · rw [if_neg hs] at hnone
        simp only [evalWithAnswerFn_bind] at hnone
        have hch := (evalWithAnswerFn_bgsSignFtsM_spec (hOf sk Dbase glo gm gw) (skSeedOf sk) gd).1
        generalize evalWithAnswerFn (hOf sk Dbase glo gm gw) (bgsSignFtsM (skSeedOf sk) gd) = res at hch hnone
        rcases res with ⟨children, fts⟩
        dsimp only at hch hnone
        have hc := signHtLoopE_root_canon (hOf sk Dbase glo gm gw) (skSeedOf sk) gd.pos.toNat children hch
        cases hE : evalWithAnswerFn (hOf sk Dbase glo gm gw)
            (signHtLoopE (skSeedOf sk) D_LAYERS gd.pos.toNat children [] [] [] []) with
        | inr r => rw [hE] at hnone; simp at hnone
        | inl l =>
          rw [hE] at hc hnone
          dsimp only at hnone
          obtain ⟨hl, hf⟩ := hc
          have hnu := notGood gd hd ⟨l, hl, hf⟩
          have hhit : DecPos (hitPos sk Dbase glo gw (l, memoIdx l gd.pos.toNat))
              (hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) i) msg)) :=
            ⟨gd, hd, rfl, (layerFails_hOf_m sk Dbase glo gm (fun _ => 0) gw gd.inRange).mp hf⟩
          have hB : (l, memoIdx l gd.pos.toNat) ∈ Blocks := mem_Blocks.mpr ⟨hl, memoIdx_lt hl gd.inRange⟩
          have hok : okB m (l, memoIdx l gd.pos.toNat) := by
            simp only [memoSkip, Bool.or_eq_true, decide_eq_true_eq, not_or] at hs
            refine ⟨fun h2 => ?_, fun h3 => ?_⟩
            · dsimp only at h2 ⊢; subst h2; exact hs.2
            · dsimp only at h3 ⊢; subst h3; exact hs.1
          by_cases hkc : k = REJ_CAP
          · rw [if_pos hkc] at hnone
            right
            refine ⟨[(l, memoIdx l gd.pos.toNat)], ?_, Or.inl ⟨hhit, trivial⟩⟩
            rw [show REJ_CAP + 1 - k = 0 + 1 by omega, mem_Pats_cons]
            exact ⟨hB, hok, by rw [Pats]; exact Finset.mem_singleton_self _⟩
          · rw [if_neg hkc] at hnone
            rcases ih (i + 1) (memoAdd m l gd.pos.toNat) (k + 1) (memoSound_add hm hl hf) (by omega) hnone with
              hall | ⟨β, hβ, hE'⟩
            · exact Or.inl (extL hnu hall)
            · right
              refine ⟨(l, memoIdx l gd.pos.toNat) :: β, ?_, Or.inl ⟨hhit, hE'⟩⟩
              rw [show REJ_CAP + 1 - k = (REJ_CAP + 1 - (k + 1)) + 1 by omega, mem_Pats_cons, memoB_eq]
              exact ⟨hB, hok, hβ⟩

/-- A failed capped `signIdeal` has a failed trial loop. -/
theorem signIdeal_loop_none (h : Hash) (sk' : SecretKey) (msg : Message)
    (hn : evalWithAnswerFn h (signIdeal (sk', msg)) = none) :
    evalWithAnswerFn h (signTryLoopMemo (skSeedOf sk') (rOfAns (h (wirePrfMsg (skPrfOf sk') msg))) msg M_FTS 0
      MemoPR.empty 0) = none := by
  unfold signIdeal at hn
  dsimp only at hn
  simp only [evalWithAnswerFn_bind, evalWithAnswerFn_hQuery] at hn
  cases hr : evalWithAnswerFn h (signTryLoopMemo (skSeedOf sk') (rOfAns (h (wirePrfMsg (skPrfOf sk') msg))) msg
      M_FTS 0 MemoPR.empty 0) with
  | none => rfl
  | some res =>
    rw [hr] at hn
    rcases res with ⟨r, fts, s1s, oths, auths, ctrsHt⟩
    simp at hn

/-- The trial queries of message `msg`, in trial order. -/
noncomputable def qsm (glo : Dlo sk Dbase → BitVec 256) (msg : Message) : List (Dm sk Dbase) :=
  (List.range' 0 M_FTS).pmap (fun c hc => (⟨wireHMsg (rAt (rFix sk Dbase glo msg) c) msg, memDm sk Dbase glo msg hc⟩ : Dm sk Dbase))
    (fun c hc => by have := List.mem_range'_1.mp hc; omega)

theorem qsm_nodup (glo : Dlo sk Dbase → BitVec 256) (msg : Message) : (qsm sk Dbase glo msg).Nodup := by
  unfold qsm
  refine List.Nodup.pmap ?_ List.nodup_range'
  intro a ha b hb hab
  have hq := congrArg Subtype.val hab
  dsimp only at hq
  exact rAt_inj (lt_of_lt_of_le ha M_FTS_le27) (lt_of_lt_of_le hb M_FTS_le27) (wireHMsg_inj hq).1

theorem pmap_eq_map_of {α β : Type} {p : α → Prop} (f : ∀ a, p a → β) (g : α → β) (hfg : ∀ a h, f a h = g a) :
    ∀ (l : List α) (H : ∀ a ∈ l, p a), l.pmap f H = l.map g
  | [], _ => rfl
  | a :: l, H => by simp only [List.pmap, List.map]; rw [hfg, pmap_eq_map_of f g hfg l]

theorem qsm_map (glo : Dlo sk Dbase → BitVec 256) (gm : Dm sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256) (msg : Message) :
    (qsm sk Dbase glo msg).map gm =
      (List.range' 0 M_FTS).map (fun c => hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) c) msg)) := by
  unfold qsm
  rw [List.map_pmap]
  exact pmap_eq_map_of (p := fun c => c < M_FTS) _ (fun c => hOf sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) c) msg))
    (fun (c : Nat) (hc : c < M_FTS) =>
      (hOf_m sk Dbase glo gm gw (wireHMsg (rAt (rFix sk Dbase glo msg) c) msg) (memDm sk Dbase glo msg hc)).symm) _ _

attribute [irreducible] qsm

/-- The cap event of message `msg`: a valid 15-block pattern is hit before the first good answer. -/
def CapEv (glo : Dlo sk Dbase → BitVec 256) (msg : Message) (gm : Dm sk Dbase → BitVec 256) (gw : Dw sk Dbase → BitVec 256) : Prop :=
  ∃ β ∈ Pats MemoPR.empty (REJ_CAP + 1), EB (DecPos (goodPos sk Dbase glo gw))
    (β.map (fun b => DecPos (hitPos sk Dbase glo gw b))) ((qsm sk Dbase glo msg).map gm)

/-- A failed run has a message with no good trial answer, or a message whose cap event holds. -/
theorem fail_cases (glo : Dlo sk Dbase → BitVec 256) (gm : Dm sk Dbase → BitVec 256)
    (gw : Dw sk Dbase → BitVec 256)
    (hf : ∃ msg, evalWithAnswerFn (hOf sk Dbase glo gm gw) (signIdeal (sk, msg)) = none) :
    ∃ msg, (∀ q ∈ Smsg sk Dbase glo msg, BadM sk Dbase glo gw (gm q)) ∨ CapEv sk Dbase glo msg gm gw := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨msg, hnone⟩ := hf
  have hloop := signIdeal_loop_none (hOf sk Dbase glo gm gw) sk msg hnone
  have hr : rOfAns (hOf sk Dbase glo gm gw (wirePrfMsg (skPrfOf sk) msg)) = rFix sk Dbase glo msg := by
    rw [hOf_tag_lt3 sk Dbase glo gm gw _ (by rw [queryTag_wirePrfMsg]; decide)]; rfl
  rw [hr] at hloop
  rcases cap_link sk Dbase glo gm gw msg M_FTS 0 MemoPR.empty 0 (memoSound_empty _ _) (Nat.zero_le _) hloop with
    hall | ⟨β, hβ, hE⟩
  · obtain ⟨q, hq, hnb⟩ := (hcon msg).1
    apply hnb
    obtain ⟨⟨c, hc⟩, _, rfl⟩ := Finset.mem_image.mp hq
    have hc' : c < M_FTS := Finset.mem_range.mp hc
    apply badM_of_not_good
    rw [← hOf_m sk Dbase glo gm gw _ (memDm sk Dbase glo msg hc')]
    exact hall c (Nat.zero_le _) (by omega)
  · exact (hcon msg).2 (by unfold CapEv; exact ⟨β, hβ, by rw [qsm_map sk Dbase glo gm gw msg]; exact hE⟩)

set_option exponentiation.threshold 2000 in
/-- Combined numeric tail: `4 · 2^-364 + 2^-150 + 2^-129 ≤ 2^-128 = FAILURE`. -/
theorem total_tail :
    (D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 364) + ENNReal.ofReal ((1 / 2) ^ 150) +
      ENNReal.ofReal ((1 / 2) ^ 129) ≤ FAILURE := by
  have h4 : (D_LAYERS : ENNReal) = ENNReal.ofReal 4 := by unfold D_LAYERS; simp
  rw [h4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hF : FAILURE = ENNReal.ofReal ((1 / 2) ^ 128) := by
    rw [FAILURE, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [ENNReal.inv_pow]
  rw [hF]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Cap tail with the `2^256` messages: `2^256 · G0^-15 · Ncap 15 0 ≤ 2^-129`. -/
theorem cap_tail :
    (2 : ENNReal) ^ 256 * ((((POS_LIMIT - POS_LIMIT / 4 : Nat) : ENNReal))⁻¹ ^ (REJ_CAP + 1) *
      (Ncap (REJ_CAP + 1) 0 : ENNReal)) ≤ ENNReal.ofReal ((1 / 2) ^ 129) := by
  have hN := cap_num
  have hR : ENNReal.ofReal ((1 / 2) ^ 129) = ((2 : ENNReal) ^ 129)⁻¹ := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [ENNReal.inv_pow]
  have hNe : ((Ncap 15 0 * 2 ^ 385 : Nat) : ENNReal) ≤ (((POS_LIMIT - POS_LIMIT / 4) ^ 15 : Nat) : ENNReal) := by
    exact_mod_cast hN
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at hNe
  generalize ((POS_LIMIT - POS_LIMIT / 4 : Nat) : ENNReal) = g at hNe ⊢
  rw [show REJ_CAP + 1 = 15 from rfl, ← ENNReal.inv_pow, hR, ENNReal.le_inv_iff_mul_le]
  generalize (Ncap 15 0 : ENNReal) = N at hNe ⊢
  calc (2 : ENNReal) ^ 256 * ((g ^ 15)⁻¹ * N) * 2 ^ 129
      = N * (2 ^ 256 * 2 ^ 129) * (g ^ 15)⁻¹ := by ring
    _ = N * 2 ^ 385 * (g ^ 15)⁻¹ := by rw [← pow_add]
    _ ≤ 1 := by rw [← div_eq_mul_inv]; exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact hNe)

open Classical in
/-- **Fixed structure answers**: the failing `(H_msg, H_wots)` tables are at most a `FAILURE` fraction. -/
theorem fiber_bound (glo : Dlo sk Dbase → BitVec 256) :
    (Fintype.card {p : (Dm sk Dbase → BitVec 256) × (Dw sk Dbase → BitVec 256) //
        ∃ msg, evalWithAnswerFn (hOf sk Dbase glo p.1 p.2) (signIdeal (sk, msg)) = none} : ENNReal) ≤
      FAILURE * ((Fintype.card (Dm sk Dbase → BitVec 256) : ENNReal) * (Fintype.card (Dw sk Dbase → BitVec 256) : ENNReal)) := by
  set A := Fintype.card (Dm sk Dbase → BitVec 256) with hA
  set Bw := Fintype.card (Dw sk Dbase → BitVec 256) with hBw
  set G0inv : ENNReal := ((POS_LIMIT - POS_LIMIT / 4 : Nat) : ENNReal)⁻¹ with hG0inv
  let NG : Message → Finset ((Dm sk Dbase → BitVec 256) × (Dw sk Dbase → BitVec 256)) := fun msg =>
    Finset.univ.filter fun p => ¬ ConcBad sk Dbase glo p.2 ∧ ∀ q ∈ Smsg sk Dbase glo msg, BadM sk Dbase glo p.2 (p.1 q)
  let CP : Message → Finset ((Dm sk Dbase → BitVec 256) × (Dw sk Dbase → BitVec 256)) := fun msg =>
    Finset.univ.filter fun p => ¬ ConcBad sk Dbase glo p.2 ∧ CapEv sk Dbase glo msg p.1 p.2
  have hsub : (Finset.univ.filter fun p : (Dm sk Dbase → BitVec 256) × (Dw sk Dbase → BitVec 256) =>
      ∃ msg, evalWithAnswerFn (hOf sk Dbase glo p.1 p.2) (signIdeal (sk, msg)) = none) ⊆
      (Finset.univ.filter fun p : (Dm sk Dbase → BitVec 256) × (Dw sk Dbase → BitVec 256) => ConcBad sk Dbase glo p.2) ∪
      (Finset.univ : Finset Message).biUnion (fun msg => NG msg ∪ CP msg) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    by_cases hc : ConcBad sk Dbase glo p.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    · obtain ⟨msg, hmsg⟩ := fail_cases sk Dbase glo p.1 p.2 hp.2
      apply Finset.mem_union_right
      rw [Finset.mem_biUnion]
      refine ⟨msg, Finset.mem_univ _, ?_⟩
      rcases hmsg with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, h2⟩)
  -- concentration part (per-prefix `resSearch`, uniform fail bound `resFailBound l ≤ 2^-30`)
  have hlayer : ∀ l, l < D_LAYERS →
      ((Finset.univ.filter fun gw : Dw sk Dbase → BitVec 256 => nL l / 16 ≤ (badSet sk Dbase glo gw l).card).card : ENNReal) ≤
        ENNReal.ofReal ((1 / 2) ^ 364) * Bw := by
    intro l hl
    set k := nL l / 16
    have hsub : (Finset.univ.filter fun gw : Dw sk Dbase → BitVec 256 => k ≤ (badSet sk Dbase glo gw l).card) ⊆
        ((Finset.range (nL l)).powersetCard k).biUnion
          (fun S => Finset.univ.filter fun gw : Dw sk Dbase → BitVec 256 => ∀ x ∈ S, blockBadRaw sk Dbase glo gw l x) := by
      intro gw hg
      rw [Finset.mem_filter] at hg
      obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hg.2
      rw [Finset.mem_biUnion]
      refine ⟨S, Finset.mem_powersetCard.mpr ⟨fun x hx => (Finset.mem_filter.mp (show x ∈ (Finset.range (nL l)).filter (fun x => blockBadRaw sk Dbase glo gw l x) from hS hx)).1, hcard⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => (Finset.mem_filter.mp (show x ∈ (Finset.range (nL l)).filter (fun x => blockBadRaw sk Dbase glo gw l x) from hS hx)).2⟩⟩
    have hSbound : ∀ S ∈ (Finset.range (nL l)).powersetCard k,
        ((Finset.univ.filter fun gw : Dw sk Dbase → BitVec 256 => ∀ x ∈ S, blockBadRaw sk Dbase glo gw l x).card : ENNReal) ≤
          resFailBound l ^ k * Bw := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      rw [← Fintype.card_subtype (p := fun gw : Dw sk Dbase → BitVec 256 => ∀ x ∈ S, blockBadRaw sk Dbase glo gw l x)]
      have hb := card_forall_resSearchFails_le (α := Dw sk Dbase) S (fun _ => l)
        (fun x => carryFix sk Dbase glo l (x * 2 ^ htBitOffset l)) (fun x c => qBlock sk Dbase glo l x c)
        (fun x _ => carryFix_lt sk Dbase glo l _)
        (fun x hx c1 c2 hc1 hc2 => by
          rw [htWireRadix_eq l] at hc1 hc2
          exact qBlock_inj sk Dbase glo hl (Finset.mem_range.mp (hS.1 hx)) hc1 hc2)
        (fun x1 hx1 x2 hx2 hne c1 c2 hc1 hc2 => by
          rw [htWireRadix_eq l] at hc1 hc2
          exact qBlock_disj sk Dbase glo hl (Finset.mem_range.mp (hS.1 hx1)) hl (Finset.mem_range.mp (hS.1 hx2))
            (fun h => hne (congrArg Prod.snd h)) hc1 hc2)
      rw [Finset.prod_const, hS.2] at hb
      have hcardInst : ∀ {γ : Type} (i₁ i₂ : Fintype γ), @Fintype.card γ i₁ = @Fintype.card γ i₂ :=
        fun i₁ i₂ => @Fintype.card_congr _ _ i₁ i₂ (Equiv.refl _)
      exact le_trans (by exact_mod_cast le_of_eq (hcardInst _ _)) hb
    have hcardLe : ((Finset.univ.filter fun gw : Dw sk Dbase → BitVec 256 => k ≤ (badSet sk Dbase glo gw l).card).card : ENNReal) ≤
        ((nL l).choose k : ENNReal) * resFailBound l ^ k * Bw := by
      calc _ ≤ ((((Finset.range (nL l)).powersetCard k).biUnion
              (fun S => Finset.univ.filter fun gw : Dw sk Dbase → BitVec 256 => ∀ x ∈ S, blockBadRaw sk Dbase glo gw l x)).card : ENNReal) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ ∑ S ∈ (Finset.range (nL l)).powersetCard k,
              ((Finset.univ.filter fun gw : Dw sk Dbase → BitVec 256 => ∀ x ∈ S, blockBadRaw sk Dbase glo gw l x).card : ENNReal) := by
            rw [← Nat.cast_sum]; exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _S ∈ (Finset.range (nL l)).powersetCard k, resFailBound l ^ k * Bw := Finset.sum_le_sum hSbound
        _ = ((nL l).choose k : ENNReal) * resFailBound l ^ k * Bw := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_range, mul_assoc]
    exact le_trans hcardLe (mul_le_mul' (conc_tail hl) le_rfl)
  have hconcGw : ((Finset.univ.filter fun gw : Dw sk Dbase → BitVec 256 => ConcBad sk Dbase glo gw).card : ENNReal) ≤
      (D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 364) * Bw) := by
    have hU : (Finset.univ.filter fun gw : Dw sk Dbase → BitVec 256 => ConcBad sk Dbase glo gw) ⊆
        (Finset.range D_LAYERS).biUnion (fun l => Finset.univ.filter
          fun gw : Dw sk Dbase → BitVec 256 => nL l / 16 ≤ (badSet sk Dbase glo gw l).card) := by
      intro gw hg
      obtain ⟨l, hl, hc⟩ := (Finset.mem_filter.mp hg).2
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr hl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
    calc ((Finset.univ.filter fun gw : Dw sk Dbase → BitVec 256 => ConcBad sk Dbase glo gw).card : ENNReal)
        ≤ (((Finset.range D_LAYERS).biUnion (fun l => Finset.univ.filter
            fun gw : Dw sk Dbase → BitVec 256 => nL l / 16 ≤ (badSet sk Dbase glo gw l).card)).card : ENNReal) := by
          exact_mod_cast Finset.card_le_card hU
      _ ≤ ∑ l ∈ Finset.range D_LAYERS, ((Finset.univ.filter
            fun gw : Dw sk Dbase → BitVec 256 => nL l / 16 ≤ (badSet sk Dbase glo gw l).card).card : ENNReal) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _l ∈ Finset.range D_LAYERS, ENNReal.ofReal ((1 / 2) ^ 364) * Bw :=
          Finset.sum_le_sum fun l hl => hlayer l (Finset.mem_range.mp hl)
      _ = (D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 364) * Bw) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hconc : ((Finset.univ.filter fun p : (Dm sk Dbase → BitVec 256) × (Dw sk Dbase → BitVec 256) =>
      ConcBad sk Dbase glo p.2).card : ENNReal) ≤ A * ((D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 364) * Bw)) := by
    rw [card_filter_prod]
    have hterm : ∀ gw : Dw sk Dbase → BitVec 256,
        (Finset.univ.filter fun gm : Dm sk Dbase → BitVec 256 => ConcBad sk Dbase glo (gm, gw).2).card =
          if ConcBad sk Dbase glo gw then A else 0 := by
      intro gw
      by_cases h : ConcBad sk Dbase glo gw
      · simp [h, hA]
      · simp [h]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, Nat.cast_mul, mul_comm]
    exact mul_le_mul' le_rfl hconcGw
  -- no-good-trial part
  have hmsgPart : ∀ msg : Message, ((NG msg).card : ENNReal) ≤
      Bw * (A * ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) ^ M_FTS) := by
    intro msg
    show ((Finset.univ.filter fun p : (Dm sk Dbase → BitVec 256) × (Dw sk Dbase → BitVec 256) =>
      ¬ ConcBad sk Dbase glo p.2 ∧ ∀ q ∈ Smsg sk Dbase glo msg, BadM sk Dbase glo p.2 (p.1 q)).card : ENNReal) ≤ _
    rw [card_filter_prod, Nat.cast_sum]
    calc ∑ gw : Dw sk Dbase → BitVec 256, ((Finset.univ.filter fun gm : Dm sk Dbase → BitVec 256 =>
          ¬ ConcBad sk Dbase glo (gm, gw).2 ∧ ∀ q ∈ Smsg sk Dbase glo msg, BadM sk Dbase glo (gm, gw).2 ((gm, gw).1 q)).card : ENNReal)
        ≤ ∑ _gw : Dw sk Dbase → BitVec 256, A * ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) ^ M_FTS := by
          refine Finset.sum_le_sum fun gw _ => ?_
          by_cases hC : ConcBad sk Dbase glo gw
          · have : (Finset.univ.filter fun gm : Dm sk Dbase → BitVec 256 =>
                ¬ ConcBad sk Dbase glo (gm, gw).2 ∧ ∀ q ∈ Smsg sk Dbase glo msg, BadM sk Dbase glo (gm, gw).2 ((gm, gw).1 q)) = ∅ := by
              ext gm; simp [hC]
            rw [this, Finset.card_empty, Nat.cast_zero]; exact bot_le
          · have hfe : (Finset.univ.filter fun gm : Dm sk Dbase → BitVec 256 =>
                ¬ ConcBad sk Dbase glo (gm, gw).2 ∧ ∀ q ∈ Smsg sk Dbase glo msg, BadM sk Dbase glo (gm, gw).2 ((gm, gw).1 q)) =
                Finset.univ.filter fun gm : Dm sk Dbase → BitVec 256 => ∀ q ∈ Smsg sk Dbase glo msg, BadM sk Dbase glo gw (gm q) := by
              ext gm; simp [hC]
            rw [hfe, ← Fintype.card_subtype]
            have hr := ratio_fun_forall (Smsg sk Dbase glo msg) (BadM sk Dbase glo gw)
            rw [Smsg_card] at hr
            have hb := le_of_eq_of_le hr (pow_le_pow_left' (badM_fraction sk Dbase glo gw hC) M_FTS)
            rw [ENNReal.div_le_iff (card_fun_ne_zero _) (card_fun_ne_top _)] at hb
            rw [mul_comm]; exact hb
      _ = Bw * (A * ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) ^ M_FTS) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- cap part
  have hcapPart : ∀ msg : Message, ((CP msg).card : ENNReal) ≤
      G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal) * (A * Bw) := by
    intro msg
    show ((Finset.univ.filter fun p : (Dm sk Dbase → BitVec 256) × (Dw sk Dbase → BitVec 256) =>
      ¬ ConcBad sk Dbase glo p.2 ∧ CapEv sk Dbase glo msg p.1 p.2).card : ENNReal) ≤ _
    rw [card_filter_prod, Nat.cast_sum]
    have hper : ∀ gw : Dw sk Dbase → BitVec 256, ((Finset.univ.filter fun gm : Dm sk Dbase → BitVec 256 =>
        ¬ ConcBad sk Dbase glo (gm, gw).2 ∧ CapEv sk Dbase glo msg (gm, gw).1 (gm, gw).2).card : ENNReal) ≤
        ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1),
          (if ∀ b ∈ β, blockBad sk Dbase glo gw b then (β.map (fun b => (bw b : ENNReal))).prod else 0) *
            (G0inv ^ (REJ_CAP + 1) * A) := by
      intro gw
      by_cases hC : ConcBad sk Dbase glo gw
      · have : (Finset.univ.filter fun gm : Dm sk Dbase → BitVec 256 =>
            ¬ ConcBad sk Dbase glo (gm, gw).2 ∧ CapEv sk Dbase glo msg (gm, gw).1 (gm, gw).2) = ∅ := by
          ext gm; simp [hC]
        rw [this, Finset.card_empty, Nat.cast_zero]; exact bot_le
      · have hsubβ : (Finset.univ.filter fun gm : Dm sk Dbase → BitVec 256 =>
            ¬ ConcBad sk Dbase glo (gm, gw).2 ∧ CapEv sk Dbase glo msg (gm, gw).1 (gm, gw).2) ⊆
            (Pats MemoPR.empty (REJ_CAP + 1)).biUnion (fun β => Finset.univ.filter fun gm : Dm sk Dbase → BitVec 256 =>
              EB (DecPos (goodPos sk Dbase glo gw)) (β.map (fun b => DecPos (hitPos sk Dbase glo gw b)))
                ((qsm sk Dbase glo msg).map gm)) := by
          intro gm hgm
          have hcap := (Finset.mem_filter.mp hgm).2.2
          unfold CapEv at hcap
          obtain ⟨β, hβ, hE⟩ := hcap
          exact Finset.mem_biUnion.mpr ⟨β, hβ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE⟩⟩
        refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card hsubβ).trans Finset.card_biUnion_le)) ?_
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun β hβ => ?_
        obtain ⟨hlen, hβB⟩ := Pats_props _ _ β hβ
        rw [← Fintype.card_subtype]
        have hEB := card_EB_le (α := Dm sk Dbase) (DecPos (goodPos sk Dbase glo gw)) (card_good_ne_zero sk Dbase glo gw hC)
          (qsm sk Dbase glo msg) (qsm_nodup sk Dbase glo msg) (β.map (fun b => DecPos (hitPos sk Dbase glo gw b)))
          (fun A' hA' u hu hg => by
            obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp hA'
            obtain ⟨gd, hd, _, hf⟩ := hu
            obtain ⟨gd', hd', hgood⟩ := hg
            rw [hd] at hd'; cases hd'
            exact hgood b.1 (mem_Blocks.mp (hβB b hbm)).1 hf)
        rw [List.map_map] at hEB
        refine hEB.trans ?_
        have hprod := prod_ite_le' (blockBad sk Dbase glo gw) (fun b => (bw b : ENNReal))
          ((fun A' => (Fintype.card {u : BitVec 256 // A' u} : ENNReal) /
            (Fintype.card {u : BitVec 256 // DecPos (goodPos sk Dbase glo gw) u} : ENNReal)) ∘
              (fun b => DecPos (hitPos sk Dbase glo gw b))) G0inv β (REJ_CAP + 1) hlen
          (fun b hb => rr_le sk Dbase glo gw hC b (hβB b hb))
        calc _ ≤ ((if ∀ b ∈ β, blockBad sk Dbase glo gw b then (β.map (fun b => (bw b : ENNReal))).prod else 0) *
              G0inv ^ (REJ_CAP + 1)) * A := mul_le_mul' hprod le_rfl
          _ = _ := by ring
    calc ∑ gw : Dw sk Dbase → BitVec 256, ((Finset.univ.filter fun gm : Dm sk Dbase → BitVec 256 =>
          ¬ ConcBad sk Dbase glo (gm, gw).2 ∧ CapEv sk Dbase glo msg (gm, gw).1 (gm, gw).2).card : ENNReal)
        ≤ ∑ gw : Dw sk Dbase → BitVec 256, ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1),
          (if ∀ b ∈ β, blockBad sk Dbase glo gw b then (β.map (fun b => (bw b : ENNReal))).prod else 0) *
            (G0inv ^ (REJ_CAP + 1) * A) := Finset.sum_le_sum fun gw _ => hper gw
      _ = ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1), (β.map (fun b => (bw b : ENNReal))).prod *
            (G0inv ^ (REJ_CAP + 1) * A) *
              (Fintype.card {gw : Dw sk Dbase → BitVec 256 // ∀ b ∈ β, blockBad sk Dbase glo gw b} : ENNReal) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ => ?_
          simp_rw [ite_mul, zero_mul]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            Fintype.card_subtype]
          ring
      _ ≤ ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1), (β.map (fun b => (bw b : ENNReal))).prod *
            (G0inv ^ (REJ_CAP + 1) * A) * (qq ^ β.toFinset.card * Bw) := by
          refine Finset.sum_le_sum fun β hβ => ?_
          exact mul_le_mul' le_rfl (card_gw_allBad sk Dbase glo β (Pats_props _ _ β hβ).2)
      _ = G0inv ^ (REJ_CAP + 1) * (A * Bw) * ∑ β ∈ Pats MemoPR.empty (REJ_CAP + 1),
            (β.map (fun b => (bw b : ENNReal))).prod * qpow ∅ β := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [qpow_eq β ∅, Finset.sdiff_empty]
          ring
      _ ≤ G0inv ^ (REJ_CAP + 1) * (A * Bw) * (Ncap (REJ_CAP + 1) 0 : ENNReal) := by
          gcongr
          exact patsum_le (REJ_CAP + 1) MemoPR.empty ∅ 0 (by simp) (by simp) (by simp)
            (by simp [WD, REJ_CAP])
      _ = G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal) * (A * Bw) := by ring
  -- assemble
  have hcardMsg : ((Finset.univ : Finset Message).card : ENNReal) = 2 ^ 256 := by
    rw [Finset.card_univ, card_bitVec_any]; norm_num
  rw [Fintype.card_subtype]
  calc ((Finset.univ.filter fun p : (Dm sk Dbase → BitVec 256) × (Dw sk Dbase → BitVec 256) =>
        ∃ msg, evalWithAnswerFn (hOf sk Dbase glo p.1 p.2) (signIdeal (sk, msg)) = none).card : ENNReal)
      ≤ ((Finset.univ.filter fun p : (Dm sk Dbase → BitVec 256) × (Dw sk Dbase → BitVec 256) => ConcBad sk Dbase glo p.2).card : ENNReal) +
        ∑ msg : Message, (((NG msg).card : ENNReal) + ((CP msg).card : ENNReal)) := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le
          (Finset.univ.filter fun p : (Dm sk Dbase → BitVec 256) × (Dw sk Dbase → BitVec 256) => ConcBad sk Dbase glo p.2)
          ((Finset.univ : Finset Message).biUnion (fun msg => NG msg ∪ CP msg))
        have h3 := Finset.card_biUnion_le (s := (Finset.univ : Finset Message)) (t := fun msg => NG msg ∪ CP msg)
        have h4 : ∑ msg : Message, (NG msg ∪ CP msg).card ≤ ∑ msg : Message, ((NG msg).card + (CP msg).card) :=
          Finset.sum_le_sum fun msg _ => Finset.card_union_le _ _
        have h5 := h1.trans (h2.trans (Nat.add_le_add_left (h3.trans h4) _))
        calc _ ≤ ((((Finset.univ.filter fun p : (Dm sk Dbase → BitVec 256) × (Dw sk Dbase → BitVec 256) =>
              ConcBad sk Dbase glo p.2).card + ∑ msg : Message, ((NG msg).card + (CP msg).card) : Nat)) : ENNReal) := by
              exact_mod_cast h5
          _ = _ := by simp only [Nat.cast_add, Nat.cast_sum]
    _ ≤ A * ((D_LAYERS : ENNReal) * (ENNReal.ofReal ((1 / 2) ^ 364) * Bw)) +
        ∑ _msg : Message, (Bw * (A * ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) ^ M_FTS) +
          G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal) * (A * Bw)) :=
        add_le_add hconc (Finset.sum_le_sum fun msg _ => add_le_add (hmsgPart msg) (hcapPart msg))
    _ = ((D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 364) +
          (2 : ENNReal) ^ 256 * ENNReal.ofReal (fmMsgR + pwR * ((POS_LIMIT / 4 : Nat) : ℝ)) ^ M_FTS +
          (2 : ENNReal) ^ 256 * (G0inv ^ (REJ_CAP + 1) * (Ncap (REJ_CAP + 1) 0 : ENNReal))) * (A * Bw) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardMsg]; ring
    _ ≤ ((D_LAYERS : ENNReal) * ENNReal.ofReal ((1 / 2) ^ 364) + ENNReal.ofReal ((1 / 2) ^ 150) +
          ENNReal.ofReal ((1 / 2) ^ 129)) * (A * Bw) := by
        gcongr
        · exact msg_tail
        · exact cap_tail
    _ ≤ FAILURE * (A * Bw) := mul_le_mul' total_tail le_rfl

end Eager2

end ShrincsGolfCandidate.Bgs4.CarryCompleteness
