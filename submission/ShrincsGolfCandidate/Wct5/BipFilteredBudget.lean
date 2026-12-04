import ShrincsGolfCandidate.Wct5.BipNumeric
import ShrincsGolfCandidate.Wct5.BipTrial
import ShrincsGolfCandidate.Wct5.BipUnion
import ShrincsGolfCandidate.Wct5.BipTableRatio
import ShrincsGolfCandidate.Wct5.BipMass

namespace ShrincsGolfCandidate.Wct5.BipFilteredBudget
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Wire Scheme Codebook Budgets BipPath BipTrial
open scoped BigOperators ENNReal

open private Q_fts Q_ht mem_Q_fts mem_Q_ht tableSampler tableDraw
  canonHtCurRoot_congr from ShrincsGolfCandidate.Wct5.Budgets

set_option maxHeartbeats 800000
set_option maxRecDepth 3000
attribute [local irreducible] Q_fts Q_ht

/-- The signer returns an actual old-format encoding of a value admitted by the new wire. -/
def Filtered (h : Hash) (sk : SecretKey) (msg : Message) : Prop :=
  ∃ p : ParsedSig, p.ctrFts.toNat < M_FTS ∧ (∀ l, (p.ctrsHt l).toNat < M_WOTS) ∧ (∑ l, (p.ctrsHt l).toNat / 65536) ≤ 142 ∧
    evalWithAnswerFn h (signIdeal (sk,msg)) = some (encodeSig p)

/-- Any oracle computation whose success follows from the filtered results simultaneously
for all messages succeeds with probability at least one minus the challenge failure mass. -/
theorem all_filtered (sk : SecretKey) (oa : OracleComp HashSpec Bool)
    (adequate : ∀ h : Hash, (∀ msg, Filtered h sk msg) → evalWithAnswerFn h oa = true) :
    1 - FAILURE ≤ Pr[= true | withRandomOracle oa] := by
  classical
  -- Step 1: reduce `1 - FAILURE ≤ Pr[= true | c]` to `Pr[= false | c] ≤ FAILURE`
  have hsum : Pr[= true | withRandomOracle oa] +
      Pr[= false | withRandomOracle oa] = 1 := by
    have hc := probEvent_compl (withRandomOracle oa)
      (fun b : Bool => b = true)
    have hfail : Pr[⊥ | withRandomOracle oa] = 0 := by simp
    have hne : (fun b : Bool => ¬ (b = true)) = (fun b : Bool => b = false) := by
      funext b; cases b <;> simp
    rw [hfail, tsub_zero, hne, probEvent_eq_eq_probOutput, probEvent_eq_eq_probOutput] at hc
    exact hc
  suffices hfailBound : Pr[= false | withRandomOracle oa] ≤ FAILURE by
    exact tsub_le_iff_right.mpr (by rw [← hsum]; exact add_le_add le_rfl hfailBound)
  -- Step 2: pass to eager finite table on D = footprint ∪ Q_fts ∪ Q_ht
  let D : Finset Query := footprint oa ∪ Q_fts ∪ Q_ht
  have hfoot : footprint oa ⊆ D :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hQfts : Q_fts ⊆ D := Finset.subset_union_right.trans Finset.subset_union_left
  have hQht : Q_ht ⊆ D := Finset.subset_union_right
  have heager := hashEager oa D hfoot ∅
  have hprobEq : Pr[= false | withRandomOracle oa] =
      ((Fintype.card {g : D → BitVec 256 //
          evalWithAnswerFn (extend D ∅ g) oa = false} : ENNReal) /
        (Fintype.card (D → BitVec 256) : ENNReal)) := by
    rw [probOutput_def, withRandomOracle, heager, ← probOutput_def,
      ← probEvent_eq_eq_probOutput, probEvent_bind_eq_tsum]
    have hstep : ∀ g : D → BitVec 256,
        Pr[fun b => b = false | (pure (evalWithAnswerFn (extend D ∅ g)
            oa) : ProbComp Bool)] =
          if evalWithAnswerFn (extend D ∅ g) oa = false then 1 else 0 := by
      intro g; by_cases hb : evalWithAnswerFn (extend D ∅ g) oa = false
      · simp [hb]
      · simp [hb]
    simp_rw [hstep]
    let _ : SampleableType (D → BitVec 256) := tableSampler D
    have hprobUnif : ∀ g : D → BitVec 256,
        Pr[= g | tableDraw D] = (Fintype.card (D → BitVec 256) : ENNReal)⁻¹ := by
      intro g
      unfold tableDraw
      rw [probOutput_uniformSample]
    simp_rw [hprobUnif]
    rw [tsum_fintype, Finset.sum_congr rfl (fun g _ => by rw [mul_ite, mul_one, mul_zero]),
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv, ← Fintype.card_subtype]
  rw [hprobEq]
  -- Step 3: partition D into D_lo (tag < 3) and D_hi (tag ≥ 3)
  let D_lo : Finset Query := D.filter (fun q => queryTag q < 3)
  let D_hi : Finset Query := D.filter (fun q => ¬ queryTag q < 3)
  let splitD : (D → BitVec 256) ≃ (D_lo → BitVec 256) × (D_hi → BitVec 256) := {
    toFun := fun g =>
      (fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩,
       fun q => g ⟨q.1, (Finset.mem_filter.mp q.2).1⟩)
    invFun := fun ⟨glo, ghi⟩ q =>
      if h : queryTag q.1 < 3 then glo ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
      else ghi ⟨q.1, Finset.mem_filter.mpr ⟨q.2, h⟩⟩
    left_inv := fun g => by
      funext ⟨q, hq⟩; dsimp only; split_ifs <;> rfl
    right_inv := fun ⟨glo, ghi⟩ => by
      apply Prod.ext
      · funext ⟨q, hq⟩; dsimp only; rw [dif_pos (Finset.mem_filter.mp hq).2]
      · funext ⟨q, hq⟩; dsimp only; rw [dif_neg (Finset.mem_filter.mp hq).2]
  }
  -- Fiber-wise bound for each fixed glo : D_lo → BitVec 256
  have hfiber : ∀ glo : D_lo → BitVec 256,
      (Fintype.card {ghi : D_hi → BitVec 256 //
          evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
            oa = false} : ENNReal) /
        (Fintype.card (D_hi → BitVec 256) : ENNReal) ≤ FAILURE := by
    intro glo
    let hLo : Hash := fun q => if h : q ∈ D_lo then glo ⟨q, h⟩ else 0
    have hagree : ∀ ghi q, queryTag q < 3 →
        extend D ∅ (splitD.symm (glo, ghi)) q = hLo q := by
      intro ghi q hlt
      unfold extend
      simp only [Option.getD, QueryCache.empty_apply]
      by_cases hqD : q ∈ D
      · have hqLo : q ∈ D_lo := Finset.mem_filter.mpr ⟨hqD, hlt⟩
        simp only [hqD, ↓reduceDIte, hLo, hqLo, splitD, Equiv.coe_fn_symm_mk, hlt]
      · have hqLo : q ∉ D_lo := fun hm => hqD (Finset.mem_filter.mp hm).1
        simp only [hqD, ↓reduceDIte, hLo, hqLo]
    have hhiVal : ∀ ghi (q : Query) (hq : q ∈ D_hi),
        extend D ∅ (splitD.symm (glo, ghi)) q = ghi ⟨q, hq⟩ := by
      intro ghi q hq
      have hqD : q ∈ D := (Finset.mem_filter.mp hq).1
      have hqGe : ¬ queryTag q < 3 := (Finset.mem_filter.mp hq).2
      unfold extend
      simp only [Option.getD, QueryCache.empty_apply, hqD, ↓reduceDIte, splitD,
        Equiv.coe_fn_symm_mk, hqGe]

    let rFix (msg : Message) := (hLo (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128
    let fAddr (msg : Message) (c : Fin M_FTS) : D_hi :=
      ⟨wireHMsg c.val (rFix msg) msg, Finset.mem_filter.mpr ⟨hQfts (mem_Q_fts c.isLt _ _),
        by rw [queryTag_wireHMsg]; decide⟩⟩
    let htAddr (i : Pattern) (x : Trial i) : D_hi :=
      ⟨htQuery hLo (skSeedOf sk) (point i x) (counter i x),
        Finset.mem_filter.mpr ⟨hQht (mem_Q_ht (point i x) (counter_lt i x) _),
          by unfold htQuery; rw [queryTag_wireHWots]; decide⟩⟩
    have fInj (msg : Message) : Function.Injective (fAddr msg) := by
      intro x y heq
      exact Fin.ext (wireHMsg_inj (lt_trans x.isLt (by decide)) (lt_trans y.isLt (by decide))
        (congrArg Subtype.val heq)).1
    have htInj (i : Pattern) : Function.Injective (htAddr i) := by
      intro x y heq
      exact BipTrial.injective hLo (skSeedOf sk) i (congrArg Subtype.val heq)
    let badF (msg : Message) (g : D_hi → BitVec 256) :=
      ∀ c, decodeHMsg (g (fAddr msg c)) = none
    let badH (i : Pattern) (g : D_hi → BitVec 256) :=
      ∀ x, decodeWots (point i x).1.val (g (htAddr i x)) = none
    let fail (g : D_hi → BitVec 256) :=
      evalWithAnswerFn (extend D ∅ (splitD.symm (glo,g))) oa = false
    have incl (g : D_hi → BitVec 256) (failed : fail g) :
        ∃ i : Message ⊕ Pattern, Sum.elim badF badH i g := by
      by_contra! no
      let h := extend D ∅ (splitD.symm (glo,g))
      have hgoodF (msg : Message) : ∃ c < M_FTS,
          (decodeHMsg (h (wireHMsg c ((h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128) msg))).isSome := by
        have hn : ¬ (∀ c, decodeHMsg (g (fAddr msg c)) = none) := no (.inl msg)
        obtain ⟨c,hc⟩ := Classical.not_forall.mp hn
        refine ⟨c.val,c.isLt, ?_⟩
        have hr : (h (wirePrfMsg (skPrfOf sk) msg)).extractLsb' 0 128 = rFix msg := by
          change ((extend _ _ _) _).extractLsb' _ _ = _
          rw [hagree g _ (by rw [queryTag_wirePrfMsg]; decide)]
        rw [hr]
        change (decodeHMsg (h (fAddr msg c).val)).isSome
        rw [show h (fAddr msg c).val = g (fAddr msg c) from hhiVal g _ (fAddr msg c).property]
        exact Option.isSome_iff_ne_none.mpr hc
      have hgoodH : ∀ pos, GoodPath h (skSeedOf sk) pos := by
        apply BipTrial.bridge
        intro i
        have hn : ¬ (∀ x, decodeWots (point i x).1.val (g (htAddr i x)) = none) := no (.inr i)
        obtain ⟨x,hx⟩ := Classical.not_forall.mp hn
        refine ⟨x, ?_⟩
        have hr := canonHtCurRoot_congr (fun q hq => hagree g q hq) (skSeedOf sk)
          (point i x).1.val (point i x).2.val
        have hq : htQuery h (skSeedOf sk) (point i x) (counter i x) = (htAddr i x).val := by
          change wireHWots _ _ _ _ (canonHtCurRoot _ _ _ _) = wireHWots _ _ _ _ _
          rw [hr]
        rw [hq,show h (htAddr i x).val = g (htAddr i x) from hhiVal g _ (htAddr i x).property]
        exact Option.isSome_iff_ne_none.mpr hx
      have had := adequate h (fun msg => sign_of_good h sk msg (hgoodF msg) hgoodH)
      change evalWithAnswerFn h oa = false at failed
      rw [had] at failed
      cases failed
    have bound := mass_union fAddr fInj htAddr htInj fail (by
      intro g failed
      obtain ⟨i,hi⟩ := incl g failed
      refine ⟨i, ?_⟩
      cases i <;> exact hi)
    simpa only [BipUnion.cardInstance] using bound
  -- Step 4: average fiber-wise bound over glo : D_lo → BitVec 256
  let eAll : {g : D → BitVec 256 //
      evalWithAnswerFn (extend D ∅ g) oa = false} ≃
      (glo : D_lo → BitVec 256) × {ghi : D_hi → BitVec 256 //
        evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
          oa = false} := {
    toFun := fun ⟨g, hg⟩ =>
      ⟨(splitD g).1, ⟨(splitD g).2, by simpa [splitD.symm_apply_apply] using hg⟩⟩
    invFun := fun ⟨glo, ⟨ghi, hgh⟩⟩ => ⟨splitD.symm (glo, ghi), hgh⟩
    left_inv := fun ⟨g, _⟩ => by apply Subtype.ext; exact splitD.symm_apply_apply g
    right_inv := fun ⟨glo, ⟨ghi, hgh⟩⟩ => by
      have h1 : (splitD (splitD.symm (glo, ghi))).1 = glo :=
        congrArg Prod.fst (splitD.apply_symm_apply (glo, ghi))
      have h2 : (splitD (splitD.symm (glo, ghi))).2 = ghi :=
        congrArg Prod.snd (splitD.apply_symm_apply (glo, ghi))
      exact Sigma.ext h1 ((Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [h1])).mpr h2)
  }
  have hcardAll :
      (Fintype.card {g : D → BitVec 256 //
          evalWithAnswerFn (extend D ∅ g) oa = false} : ENNReal) =
      ∑ glo : D_lo → BitVec 256,
        (Fintype.card {ghi : D_hi → BitVec 256 //
          evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
            oa = false} : ENNReal) := by
    rw [Fintype.card_congr eAll, Fintype.card_sigma, Nat.cast_sum]
  have hcardDenom :
      (Fintype.card (D → BitVec 256) : ENNReal) =
        (Fintype.card (D_lo → BitVec 256) : ENNReal) *
        (Fintype.card (D_hi → BitVec 256) : ENNReal) := by
    rw [Fintype.card_congr splitD, Fintype.card_prod, Nat.cast_mul]
  have hloPos : (Fintype.card (D_lo → BitVec 256) : ENNReal) ≠ 0 := by
    rw [Fintype.card_fun, card_bitVec_any, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.pow_ne_zero (ENNReal.pow_ne_zero (by norm_num) _) _
  have hloTop : (Fintype.card (D_lo → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hhiPos : (Fintype.card (D_hi → BitVec 256) : ENNReal) ≠ 0 := by
    rw [Fintype.card_fun, card_bitVec_any, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.pow_ne_zero (ENNReal.pow_ne_zero (by norm_num) _) _
  have hhiTop : (Fintype.card (D_hi → BitVec 256) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [hcardAll, hcardDenom]
  have hsumDiv : (∑ glo : D_lo → BitVec 256,
        (Fintype.card {ghi : D_hi → BitVec 256 //
          evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
            oa = false} : ENNReal)) /
        ((Fintype.card (D_lo → BitVec 256) : ENNReal) *
          (Fintype.card (D_hi → BitVec 256) : ENNReal)) =
      ∑ glo : D_lo → BitVec 256,
        (Fintype.card {ghi : D_hi → BitVec 256 //
          evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
            oa = false} : ENNReal) /
        ((Fintype.card (D_lo → BitVec 256) : ENNReal) *
          (Fintype.card (D_hi → BitVec 256) : ENNReal)) := by
    rw [ENNReal.div_eq_inv_mul, Finset.mul_sum]
    simp_rw [← ENNReal.div_eq_inv_mul]
  rw [hsumDiv]
  calc ∑ glo : D_lo → BitVec 256,
        (Fintype.card {ghi : D_hi → BitVec 256 //
          evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
            oa = false} : ENNReal) /
        ((Fintype.card (D_lo → BitVec 256) : ENNReal) *
          (Fintype.card (D_hi → BitVec 256) : ENNReal))
      = ∑ glo : D_lo → BitVec 256,
        ((Fintype.card {ghi : D_hi → BitVec 256 //
          evalWithAnswerFn (extend D ∅ (splitD.symm (glo, ghi)))
            oa = false} : ENNReal) /
          (Fintype.card (D_hi → BitVec 256) : ENNReal)) /
        (Fintype.card (D_lo → BitVec 256) : ENNReal) := by
          apply Finset.sum_congr rfl; intro glo _
          rw [mul_comm, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hhiPos) (Or.inl hhiTop)]
          rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
    _ ≤ ∑ _glo : D_lo → BitVec 256, FAILURE / (Fintype.card (D_lo → BitVec 256) : ENNReal) :=
        Finset.sum_le_sum fun glo _ => ENNReal.div_le_div_right (hfiber glo) _
    _ = FAILURE := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          ENNReal.div_eq_inv_mul, ← mul_assoc, ENNReal.mul_inv_cancel hloPos hloTop, one_mul]


/-- Final interface for an RV64 implementation of the filtered wire. The deterministic
hypothesis is the one proved from its three program refinements and honest correctness. -/
theorem completeness (sub : Submission)
    (honestOK : ∀ (h : Hash) (sk : SecretKey) (msg : Message), Filtered h sk msg →
      (evalWithAnswerFn h (sub.honest sk msg)).success = true) :
    sub.Completeness := by
  intro sk
  apply all_filtered sk
  intro h valid
  have hhon (msg : Message) := honestOK h sk msg (valid msg)
  have loop : ∀ (messages : List Message),
      evalWithAnswerFn h
        (forIn messages true fun msg ok => do
          let result ← sub.honest sk msg
          pure (ForInStep.yield (ok && result.success))) = true := by
    intro messages
    induction messages with
    | nil => simp only [List.forIn_nil, evalWithAnswerFn_pure]
    | cons msg rest ih =>
      rw [List.forIn_cons]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure, hhon, Bool.and_true]
      exact ih
  simpa only [Submission.everyMessageSucceeds, bind_pure] using loop Finset.univ.toList


end ShrincsGolfCandidate.Wct5.BipFilteredBudget
