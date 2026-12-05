import ShrincsGolfCandidate.Bgs4.Ext2899.CapReduce2899
import ShrincsGolfCandidate.Bgs4.CarrySignTop
import ShrincsGolfCandidate.Bgs4.CarryBudgetInfra

namespace ShrincsGolfCandidate.Bgs4.CarryGame.CapTransport

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4 Scheme Wire
open Security.FiniteTable
open scoped ENNReal BigOperators

set_option maxHeartbeats 1200000
set_option maxRecDepth 65536
attribute [local irreducible] Budgets.footprint Security.FiniteTable.extend

noncomputable def nodes (D : Finset Query) (seed : BitVec 128) (g : D → BitVec 256) : HMsgCarry.TopPair :=
  TopCache.halves (evalWithAnswerFn (extend D ∅ g) (TopCacheScheme.buildTopRowsM seed))

noncomputable def trans (D : Finset Query) (seed : BitVec 128) (g : D → BitVec 256) : D → BitVec 256 :=
  fun q => CarryOracle.twistHash (nodes D seed g) (extend D ∅ g) q

theorem extend_mem (D : Finset Query) (g : D → BitVec 256) (q : D) : extend D ∅ g q = g q := by
  simp [Security.FiniteTable.extend, q.property]

theorem extend_trans_other (D : Finset Query) (seed : BitVec 128) (g : D → BitVec 256)
    (q : Query) (hq : queryTag q ≠ TAG_H_MSG) :
    extend D ∅ (trans D seed g) q = extend D ∅ g q := by
  classical
  by_cases hm : q ∈ D
  · exact (extend_mem D (trans D seed g) ⟨q, hm⟩).trans
      (CarryOracle.twistHash_other _ _ _ hq)
  · simp [Security.FiniteTable.extend, hm]

theorem nodes_trans (D : Finset Query) (seed : BitVec 128) (g : D → BitVec 256) :
    nodes D seed (trans D seed g) = nodes D seed g := by
  apply congrArg TopCache.halves
  apply Budgets.evalWithAnswerFn_congr_of_onlyQueries (CarryBudgetInfra.onlyQueries_buildTopM seed)
  intro q hq
  exact extend_trans_other D seed g q (by unfold TAG_H_MSG; omega)

theorem trans_involutive (D : Finset Query) (seed : BitVec 128) : Function.Involutive (trans D seed) := by
  intro g
  funext q
  change CarryOracle.twistHash (nodes D seed (trans D seed g)) (extend D ∅ (trans D seed g)) q = g q
  rw [nodes_trans]
  unfold CarryOracle.twistHash
  rw [extend_mem]
  change (if queryTag q = TAG_H_MSG then HMsgCarry.twist (nodes D seed g) (trans D seed g q)
    else trans D seed g q) = g q
  unfold trans CarryOracle.twistHash
  rw [extend_mem]
  split_ifs <;> simp [HMsgCarry.twist_twist]

noncomputable def equiv (D : Finset Query) (seed : BitVec 128) : (D → BitVec 256) ≃ (D → BitVec 256) :=
  (trans_involutive D seed).toPerm

theorem prob_trans (D : Finset Query) (seed : BitVec 128) (P : (D → BitVec 256) → Prop) :
    Pr[fun g => P (trans D seed g) | tableDraw D] = Pr[P | tableDraw D] := by
  classical
  have he : {g : D → BitVec 256 // P (trans D seed g)} ≃ {g : D → BitVec 256 // P g} :=
    (equiv D seed).subtypeEquiv (fun _ => Iff.rfl)
  unfold tableDraw
  rw [probEvent_uniformSample, probEvent_uniformSample, ← Fintype.card_subtype,
    ← Fintype.card_subtype, Fintype.card_congr he]

theorem eval_footprint {α : Type} (p : OracleComp HashSpec α) (h₁ h₂ : Hash)
    (hag : ∀ q ∈ Budgets.footprint p, h₁ q = h₂ q) :
    evalWithAnswerFn h₁ p = evalWithAnswerFn h₂ p := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q k ih =>
    change evalWithAnswerFn h₁ (k (h₁ q)) = evalWithAnswerFn h₂ (k (h₂ q))
    rw [hag q (Budgets.footprint_head_mem q k)]
    exact ih (h₂ q) (fun r hr => hag r (Budgets.footprint_tail_sub q k (h₂ q) hr))

theorem eval_trans {α : Type} (D : Finset Query) (seed : BitVec 128) (g : D → BitVec 256)
    (p : OracleComp HashSpec α) (hp : Budgets.footprint p ⊆ D) :
    evalWithAnswerFn (extend D ∅ (trans D seed g)) p =
      evalWithAnswerFn (CarrySignTop.cachedHash (extend D ∅ g) seed) p := by
  apply eval_footprint
  intro q hq
  exact extend_mem D (trans D seed g) ⟨q, hp hq⟩

noncomputable def oldSigns (sk : SecretKey) : Finset Query := by
  classical
  exact Finset.univ.biUnion fun msg : Message =>
    Budgets.footprint (Scheme.signIdeal (sk, msg)) ∪ Budgets.footprint (Scheme.signIdealPlain (sk, msg))

private theorem family_sub {ι α : Type} [Fintype ι] [DecidableEq α]
    (f g : ι → Finset α) (i : ι) :
    f i ⊆ Finset.univ.biUnion (fun j => f j ∪ g j) ∧
    g i ⊆ Finset.univ.biUnion (fun j => f j ∪ g j) := by
  constructor
  · intro q hq; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ hq⟩
  · intro q hq; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_right _ hq⟩

theorem old_signs_sub (sk : SecretKey) (msg : Message) :
    Budgets.footprint (Scheme.signIdeal (sk, msg)) ⊆ oldSigns sk ∧
    Budgets.footprint (Scheme.signIdealPlain (sk, msg)) ⊆ oldSigns sk := by
  classical
  exact family_sub (fun msg => Budgets.footprint (Scheme.signIdeal (sk, msg)))
    (fun msg => Budgets.footprint (Scheme.signIdealPlain (sk, msg))) msg

theorem prob_exists_ne (sk : SecretKey) (D : Finset Query)
    (hFts : Budgets.Q_fts ⊆ D) (hHt : Budgets.Q_ht ⊆ D) (hOld : oldSigns sk ⊆ D) :
    Pr[fun g : D → BitVec 256 =>
      ∃ msg : Message, evalWithAnswerFn (extend D ∅ g) (CarryScheme.signIdeal (sk, msg)) ≠
        evalWithAnswerFn (extend D ∅ g) (CarryScheme.signIdealPlain (sk, msg)) | tableDraw D] ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 135) := by
  classical
  let Bad := fun g : D → BitVec 256 => ∃ msg : Message,
    evalWithAnswerFn (extend D ∅ g) (Scheme.signIdeal (sk, msg)) ≠
      evalWithAnswerFn (extend D ∅ g) (Scheme.signIdealPlain (sk, msg))
  have hmono : Pr[fun g : D → BitVec 256 =>
      ∃ msg : Message, evalWithAnswerFn (extend D ∅ g) (CarryScheme.signIdeal (sk, msg)) ≠
        evalWithAnswerFn (extend D ∅ g) (CarryScheme.signIdealPlain (sk, msg)) | tableDraw D] ≤
      Pr[fun g => Bad (trans D (skSeedOf sk) g) | tableDraw D] := by
    apply probEvent_mono
    rintro g _ ⟨msg, hne⟩
    refine ⟨msg, fun heq => hne ?_⟩
    rw [CarrySignTop.eval_sign, CarrySignTop.eval_sign_plain]
    apply congrArg (Option.map CarryWire.skeleton)
    rw [eval_trans D (skSeedOf sk) g _ ((old_signs_sub sk msg).1.trans hOld),
      eval_trans D (skSeedOf sk) g _ ((old_signs_sub sk msg).2.trans hOld)] at heq
    exact heq
  rw [prob_trans] at hmono
  exact hmono.trans (Ext2899.CapReduce.prob_exists_signIdeal_ne_plain sk D hFts hHt)

end ShrincsGolfCandidate.Bgs4.CarryGame.CapTransport
