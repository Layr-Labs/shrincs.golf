-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.EarlyFalling
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.TailFiniteSieve
import ShrincsGolfCandidate.CamusA156.Scheme.Security.StoppedPrefix
import ShrincsGolfCandidate.CamusA156.Scheme.Security.PolySigner
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OfferFresh
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningBernstein
import Std
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SheetReserve
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4Tiers
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.C4DigestRate
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.SamplingFiber
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.RepricingCoverage
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.PinsChronology
import ShrincsGolfCandidate.CamusA156.Scheme.Security.TraceUniform
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.GuardedRoots
import ShrincsGolfCandidate.CamusA156.Scheme.Prob.ThinningB1
import ShrincsGolfCandidate.CamusA156.Scheme.Security.FtsFrozen
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 512
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
section
noncomputable section
namespace A156.G2.Adaptive
open A156.C4 A156.Partition A156.Sampling A156.Accepted A156.Tail A156.Frequency A156.Window
open A156.Trace A156.Flow A156.Paid A156.G2.Thinning A156.G2.Thinning.B1 A156.G2.Lift
open scoped Classical
theorem passAns_eq_passAt (y : Target) :
   ∀ (E : List Position) (i : Fin (totalPass E)),passAns y E i=passAt y E i
 | [],i=>Fin.elim0 i
 | p :: ps,i=>by
   change (if h : i.val < total p then visit y p ⟨i.val,h⟩
     else passAns y ps ⟨i.val - total p,_⟩) =
     (if h : i.val < total p then visit y p ⟨i.val,h⟩
     else passAt y ps ⟨i.val - total p,_⟩)
   by_cases h : i.val < total p
   · rw [dif_pos h,dif_pos h]
   · rw [dif_neg h,dif_neg h]
     exact passAns_eq_passAt y ps _
def toStepTape (β : Books) (E : List Position) (hpos : 0 < retained E) (L : List Answer) :
  List (Fin E.length × Mark) :=
 L.map (observedStep β E hpos)
def extractAtList {k : Nat} (p : Fin k) : List (Fin k × Mark)→ List Mark
  | []=>[]
  | (i,mk) :: rest=>if i=p then mk :: extractAtList p rest else extractAtList p rest
theorem extractAtList_append {k : Nat} (p : Fin k) (xs ys : List (Fin k × Mark)) :
    extractAtList p (xs ++ ys)=extractAtList p xs ++ extractAtList p ys:=by
  induction xs with
  | nil=>rfl
  | cons s rest ih =>
    rcases s with ⟨i,mk⟩
    simp only [List.cons_append,extractAtList]
    split
    · simp only [List.cons_append,ih]
    · exact ih
theorem extractAtList_singleton {k : Nat} (p i : Fin k) (mk : Mark) :
    extractAtList p [(i,mk)]=if i=p then [mk] else []:=by
  simp [extractAtList]
theorem extractAtList_toList {k : Nat} (p : Fin k) :
    ∀ {m : Nat} (τ : Fin m→ Fin k × Mark),
      extractAtList p (toList τ)=extractAt p τ
  | 0,_=>rfl
  | m + 1,τ => by
    simp only [toList,extractAtList,extractAt]
    rw [extractAtList_toList p (fun r => τ r.succ)]
theorem answerPadMean_eq_multiTapeMean (β : Books) (y : Target) (E : List Position)
  (nd : E.Nodup) (hpos : 0 < retained E) :
  ∀ (m : Nat) (Ψ : List (Fin E.length × Mark)→ Rat),
   (answerPadMean y E (totalPass_pos hpos) m).run (fun L => Ψ (toStepTape β E hpos L)) =
    (multiTapeMean β y E hpos m).run (fun τ => Ψ (toList τ))
 | 0,Ψ => rfl
 | m + 1,Ψ => by
  rw [answerPadMean_succ]
  change (uniform (totalMask E) (totalMask_pos hpos)).run (fun u =>
    (answerPadMean y E (totalPass_pos hpos) m).run (fun rest =>
     Ψ (observedStep β E hpos (passAns y E u) :: toStepTape β E hpos rest))) =
   (posDist E hpos).run (fun idx =>
    (law β y E[idx]).run (fun mk =>
     (multiTapeMean β y E hpos m).run (fun rest =>
      Ψ (toList (Fin.cases (idx,mk) rest)))))
  have hcongr1 : ∀ u : Fin (totalMask E),
    (answerPadMean y E (totalPass_pos hpos) m).run (fun rest =>
     Ψ (observedStep β E hpos (passAns y E u) :: toStepTape β E hpos rest)) =
    (multiTapeMean β y E hpos m).run (fun rest =>
     Ψ (observedStep β E hpos (passAt y E u) :: toList rest)):=by
   intro u
   rw [passAns_eq_passAt y E u]
   exact answerPadMean_eq_multiTapeMean β y E nd hpos m
    (fun steps => Ψ (observedStep β E hpos (passAt y E u) :: steps))
  rw [(uniform (totalMask E) (totalMask_pos hpos)).cong hcongr1,
    uniform_passAt_eq y E hpos (fun a =>
     (multiTapeMean β y E hpos m).run (fun rest =>
      Ψ (observedStep β E hpos a :: toList rest)))]
  apply (posDist E hpos).cong
  intro idx
  change (uniform (total E[idx]) (positive E[idx])).run (fun v =>
    (multiTapeMean β y E hpos m).run (fun rest =>
     Ψ (observedStep β E hpos (visit y E[idx] v) :: toList rest))) =
   (law β y E[idx]).run (fun mk =>
    (multiTapeMean β y E hpos m).run (fun rest =>
     Ψ (toList (Fin.cases (idx,mk) rest))))
  apply (uniform (total E[idx]) (positive E[idx])).cong
  intro v
  rw [observedStep_visit β y E nd hpos idx v]
  apply (multiTapeMean β y E hpos m).cong
  intro rest
  rw [toList_cases]
  rfl
def stepWeightedScore {k : Nat} (α : Fin k→ Rat) (F : Fin k→ List Mark→ Rat)
    (steps : List (Fin k × Mark)) : Rat :=
  sumFinQ k (fun p => α p * F p (extractAtList p steps))
def stepGlobalScore (E : List Position) (F : Fin E.length→ List Mark→ Rat)
  (steps : List (Fin E.length × Mark)) : Rat :=
 stepWeightedScore (fun p=>(slotW E p : Rat) / (retained E : Rat)) F steps
def adaptiveTrueScore (β : Books) (y : Target) (E : List Position) (hpos : 0 < retained E)
  (L : List Answer) : Rat :=
 stepGlobalScore E (fun p=>localTrue (law β y E[p])) (toStepTape β E hpos L)
theorem stepWeightedScore_nonneg {k : Nat} {α : Fin k→ Rat} {F : Fin k→ List Mark→ Rat}
    (hα : ∀ p,0 ≤ α p) (hF : ∀ p L,0 ≤ F p L) (steps : List (Fin k × Mark)) :
    0 ≤ stepWeightedScore α F steps:=by
  unfold stepWeightedScore
  exact sumFinQ_nonneg (fun p=>Rat.mul_nonneg (hα p) (hF p _))
theorem stepWeightedScore_append_mono {k : Nat} {α : Fin k→ Rat} {F : Fin k→ List Mark→ Rat}
    (hα : ∀ p,0 ≤ α p) (hF : ∀ p xs x,F p xs ≤ F p (xs ++ [x]))
    (steps : List (Fin k × Mark)) (s : Fin k × Mark) :
    stepWeightedScore α F steps ≤ stepWeightedScore α F (steps ++ [s]):=by
  unfold stepWeightedScore
  apply sumFinQ_le_sumFinQ
  intro p
  apply Rat.mul_le_mul_of_nonneg_left _ (hα p)
  rw [extractAtList_append,extractAtList_singleton]
  split
  · exact hF p _ s.2
  · rw [List.append_nil]; exact Rat.le_refl
theorem multiTapeMean_stepGlobalScore_sq_eq (β : Books) (y : Target) (E : List Position)
   (hpos : 0 < retained E) (m : Nat) (F : Fin E.length→ List Mark→ Rat) :
   (multiTapeMean β y E hpos m).run (fun τ => stepGlobalScore E F (toList τ) ^ 2) =
     globalSecondMoment (slotW E) m
       (fun p q=>(listMean (law β y E[p]) q).run (F p))
       (fun p q=>(listMean (law β y E[p]) q).run (fun L=>F p L ^ 2)):=by
 have hcongr : (fun τ : Fin m→ Fin E.length × Mark=>stepGlobalScore E F (toList τ) ^ 2) =
     fun τ => sumFinQ E.length (fun p =>
       sumFinQ E.length (fun q =>
         (((slotW E p : Rat) / (retained E : Rat)) * ((slotW E q : Rat) / (retained E : Rat))) *
           (F p (extractAt p τ) * F q (extractAt q τ)))):=by
   funext τ
   unfold stepGlobalScore stepWeightedScore
   rw [rat_sq_eq_mul,sumFinQ_mul_sumFinQ]
   apply sumFinQ_congr
   intro p
   apply sumFinQ_congr
   intro q
   rw [extractAtList_toList,extractAtList_toList]
   grind
 rw [hcongr,mean_sumFinQ]
 unfold globalSecondMoment
 rw [sumFinNat_slotW_eq_retained]
 apply sumFinQ_congr
 intro p
 rw [mean_sumFinQ]
 apply sumFinQ_congr
 intro q
 rw [(multiTapeMean β y E hpos m).scale]
 congr 1
 by_cases hpq : p=q
 · subst hpq
   rw [if_pos rfl]
   have hmulsq : (fun τ : Fin m→ Fin E.length × Mark =>
         F p (extractAt p τ) * F p (extractAt p τ)) =
       fun τ => (fun L=>F p L ^ 2) (extractAt p τ):=by
     funext τ; exact (rat_sq_eq_mul _).symm
   rw [hmulsq,multiTapeMean_single_eq_multiExpQ β y E hpos m p (fun L=>F p L ^ 2)]
 · rw [if_neg hpq,multiTapeMean_pair_eq_multiExpQ β y E hpos m hpq (F p) (F q)]
end A156.G2.Adaptive
end
end
section
noncomputable section
namespace A156.Two
open A156.Partition A156.Sampling A156.C4 A156.Tail A156.Accepted
def num : Nat:=0x7fe1e8d283646e3d903bd49eb18ad99b71f5e845f5f802d7
def den : Nat:=(0xdd42b0943b20d5f8c267dbeb99809228d29505072dc * 10^48 +
   0x6f4e09e802a5ed53647d4ba3b224000000000000)
def result : Rat:=(num : Rat) / (den : Rat)
def rounded : Nat:=0xd83ec1327e19819dac98feac9f94f0aa4817a35c
def upper : Nat:=0x157816d8513e88026aad7c12650697a984196d8ecd
theorem receipt :
  (rounded-1)*den < 2^300*num∧2^300*num ≤ rounded*den∧rounded < upper ∧
  colUpper .u64 2 32=(upper : Rat) / ((2^300 : Nat) : Rat) ∧
  result ≤ colUpper .u64 2 32:=by decide +kernel
def measured (a : Mean Mark) :=
 (A156.Tail.sample a 2).prob (fun x ↦ Alias x.2 x.1∧finalTest x.2 x.1 ∧
  ∀ e,e<38→ gate x.2 x.1 e)
theorem measured_eq (a : Mean Mark) : measured a=paired a:=by
 rw [← paired_eq]
 change _=(A156.Tail.sample a 2).run (fun x ↦ ind (Extra x.2 x.1))
 unfold measured Mean.prob
 exact Mean.cong _ (fun x ↦ congrArg ind (propext (check x.2 x.1 (by decide)).symm))
end A156.Two
end
end
section
noncomputable section
namespace A156.G2.Schedule
open A156.C4 A156.Partition A156.Sampling A156.Accepted A156.Tail A156.Frequency A156.Window
open A156.Trace A156.Flow A156.Paid A156.Detach A156.Frozen A156.Support A156.Shared
open A156.G2.Thinning A156.G2.Thinning.B1 A156.G2.Lift A156.G2.Adaptive
open A156.Early.Weighted A156.Early.Falling A156.Early.FlowBridge
open A156.Early.KeyHiding A156.Early.StoppedPrefix A156.Early.PaxInterface
open A156.MaskFloor A156.C4Gates A156.OfferCheck
open scoped Classical
attribute [local irreducible] keygen sign verify signFull generate signer A156.Flow.table play
 Detach.background A156.Frozen.retained after A156.Flow.scan attempt stage search
 A156.Frozen.verifier A156.Frozen.Wire.pack
theorem stoppedWorlds_balancedKeys {R : Type} (seed : Key) (z : World) (adv : Key→ Adv R)
    (Q_budget : Nat) :
    BalancedKeys (stoppedWorlds seed z adv Q_budget) :=
  fun _ _ _=>Support.balanced z (one_block_in_stoppedDomain seed adv Q_budget _)
def sheetBg0 (seed : Key) (g : World) : Background :=
 Detach.background concreteCtrl (mkSecret seed 0#128) g
def sheetTarget (seed : Key) (g : World) : Target :=
 (Detach.pick (sheetBg0 seed g)).target
def sheetMaskList (seed : Key) (g : World) : List Position :=
 if HasSheet (sheetBg0 seed g) then
  maskList (keep (Detach.pick (sheetBg0 seed g)).gates)
 else []
theorem sheetMaskList_nodup (seed : Key) (g : World) : (sheetMaskList seed g).Nodup:=by
 unfold sheetMaskList
 split
 · exact maskList_nodup _
 · exact List.nodup_nil
def GoodMaskY (seed : Key) (Y : Nat) (g : World) : Prop :=
 HasSheet (sheetBg0 seed g)∧Y ≤ Tail.retained (sheetMaskList seed g)
def BadMaskY (seed : Key) (Y : Nat) (g : World) : Prop :=
 HasSheet (sheetBg0 seed g)∧Tail.retained (sheetMaskList seed g) < Y
private theorem view_gates_eq_pick_gates (seed : Key) (g : World)
  (hok : HasSheet (sheetBg0 seed g)) :
  (Physical.view concreteCtrl (mkSecret seed 0#128) g).gates =
   (Detach.pick (sheetBg0 seed g)).gates:=by
 unfold Physical.view Physical.project sheetBg0
 unfold sheetBg0 at hok
 dsimp only
 rw [if_pos hok]
theorem finn_goodStrong_implies_goodMaskY1 (a : Leaves.Atlas) (seed : Key) (g : World)
  (hok : HasSheet (sheetBg0 seed g))
  (hg : goodStrong a (Physical.view concreteCtrl (mkSecret seed 0#128) g)) :
  GoodMaskY seed A156.G2.Thinning.B1.Y1 g:=by
 refine ⟨hok,?_⟩
 rw [retained_eq_totalWeight]
 have hcov : ∀ p,keep (Physical.view concreteCtrl (mkSecret seed 0#128) g).gates p→
   p ∈ sheetMaskList seed g:=by
  intro p hp
  rw [view_gates_eq_pick_gates seed g hok] at hp
  unfold sheetMaskList
  rw [if_pos hok]
  exact (congrFun (maskOfE_maskList (keep (Detach.pick (sheetBg0 seed g)).gates)) p).mpr hp
 exact (strong_mask_bounds a _ (sheetMaskList seed g) (sheetMaskList_nodup seed g) hcov hg).1
theorem finn_goodWeak_implies_goodMaskY2 (a : Leaves.Atlas) (seed : Key) (g : World)
  (hok : HasSheet (sheetBg0 seed g))
  (hg : goodWeak a (Physical.view concreteCtrl (mkSecret seed 0#128) g)) :
  GoodMaskY seed A156.G2.Thinning.B1.Y2 g:=by
 refine ⟨hok,?_⟩
 rw [retained_eq_totalWeight]
 have hcov : ∀ p,keep (Physical.view concreteCtrl (mkSecret seed 0#128) g).gates p→
   p ∈ sheetMaskList seed g:=by
  intro p hp
  rw [view_gates_eq_pick_gates seed g hok] at hp
  unfold sheetMaskList
  rw [if_pos hok]
  exact (congrFun (maskOfE_maskList (keep (Detach.pick (sheetBg0 seed g)).gates)) p).mpr hp
 exact (weak_mask_bounds a _ (sheetMaskList seed g) (sheetMaskList_nodup seed g) hcov hg).1
end A156.G2.Schedule
end
end
section
noncomputable section
namespace A156.G2.Schedule
open A156.C4 A156.Partition A156.Sampling A156.Accepted A156.Tail A156.Frequency A156.Window
open A156.Trace A156.Flow A156.Paid A156.Detach A156.Frozen A156.Support A156.Shared
open A156.G2.Thinning A156.G2.Thinning.B1 A156.G2.Lift A156.G2.Adaptive
open A156.Early.Weighted A156.Early.Falling A156.Early.FlowBridge
open A156.Early.KeyHiding A156.Early.StoppedPrefix A156.Early.PaxInterface
open A156.MaskFloor A156.C4Gates A156.OfferCheck
open scoped Classical
attribute [local irreducible] keygen sign verify signFull generate signer A156.Flow.table play
 Detach.background A156.Frozen.retained after A156.Flow.scan attempt stage search
 A156.Frozen.verifier A156.Frozen.Wire.pack
structure GoodSheetTrueBound (β : Books) (Y : Nat) (A : Rat) : Prop where
 A_nonneg : 0 ≤ A
 trueMean_le : ∀ (y : Target) (E : List Position),E.Nodup→ Y ≤ Tail.retained E→
  globalMean (slotW E) A156.G2.Thinning.B1.N (fun i q=>success (law β y E[i]) q) ≤ A
end A156.G2.Schedule
end
end
section
noncomputable section
namespace A156.G2.Supply
open A156.C4 A156.Partition A156.Sampling A156.Accepted A156.Tail A156.Frequency A156.Window
open A156.Trace A156.Flow A156.Paid A156.Detach A156.Frozen A156.Support A156.Shared
open A156.G2.Thinning A156.G2.Thinning.B1 A156.G2.Lift A156.G2.Adaptive
open A156.G2.Schedule
open A156.Early.Weighted A156.Early.Falling A156.Early.FlowBridge
open A156.Early.KeyHiding A156.Early.StoppedPrefix A156.Early.PaxInterface
open A156.MaskFloor A156.C4Gates A156.OfferCheck A156.Supply
open scoped Classical
attribute [local irreducible] keygen sign verify signFull generate signer A156.Flow.table play
 Detach.background A156.Frozen.retained after A156.Flow.scan attempt stage search
 A156.Frozen.verifier A156.Frozen.Wire.pack Offer.M Flow.limit
private def dedupLeaf : List Leaves.Leaf→ List Leaves.Leaf
 | []=>[]
 | x :: xs=>if x ∈ xs then dedupLeaf xs else x :: dedupLeaf xs
private theorem mem_dedupLeaf (xs : List Leaves.Leaf) (x : Leaves.Leaf) :
   x ∈ dedupLeaf xs ↔ x ∈ xs:=by
 induction xs with
 | nil=>simp [dedupLeaf]
 | cons y ys ih =>
   unfold dedupLeaf
   by_cases h : y ∈ ys
   · rw [if_pos h,ih,List.mem_cons]
     exact ⟨fun hx => .inr hx,fun hx=>hx.elim (fun e=>e ▸ h) id⟩
   · rw [if_neg h,List.mem_cons,List.mem_cons,ih]
private theorem nodup_dedupLeaf (xs : List Leaves.Leaf) : (dedupLeaf xs).Nodup:=by
 induction xs with
 | nil=>exact List.nodup_nil
 | cons y ys ih =>
   unfold dedupLeaf
   by_cases h : y ∈ ys
   · rw [if_pos h]; exact ih
   · rw [if_neg h,List.nodup_cons]
     exact ⟨fun hm=>h ((mem_dedupLeaf ys y).mp hm),ih⟩
def canonicalAtlas : Leaves.Atlas where
 ps:=allPositions
 nd:=allPositions_nodup
 all:=mem_allPositions
 ws:=dedupLeaf (allPositions.flatMap fun p =>
  [Leaves.lookup p 0,Leaves.lookup p 1,Leaves.lookup p 2,Leaves.lookup p 3])
 distinct:=nodup_dedupLeaf _
 full:=fun p l=>by
  rw [mem_dedupLeaf,List.mem_flatMap]
  refine ⟨p,mem_allPositions p,?_⟩
  match l with
  | ⟨0,_⟩=>simp
  | ⟨1,_⟩=>simp
  | ⟨2,_⟩=>simp
  | ⟨3,_⟩=>simp
theorem privQueries_subset_stoppedDomain {R : Type} (seed : Key) (adv : Key→ Adv R)
    (Q_budget : Nat) (p : Position) (l : Layer) :
    privQueries p l ⊆ stoppedDomain seed adv Q_budget:=by
  intro q hq
  have hpriv:=(mem_privQueries_iff p l q).mp hq
  rcases q with ⟨n,v⟩
  have hn : n=0:=hpriv.1
  subst hn
  exact one_block_in_stoppedDomain seed adv Q_budget v
theorem closedOn_stoppedWorlds {R : Type} (seed : Key) (z : World) (adv : Key→ Adv R)
    (Q_budget : Nat) (p : Position) (l : Layer) :
    ClosedOn (stoppedWorlds seed z adv Q_budget) (privQueries p l) :=
  closedOn_allTables z (privQueries_subset_stoppedDomain seed adv Q_budget p l)
theorem stoppedWorlds_sameLayer_of_fullCap {R : Type} (seed : Key) (z z₀ : World)
    (adv : Key→ Adv R) (Q_budget : Nat) (a : Leaves.Atlas)
    (h0 : ∀ p tops,2 ^ 29 * mass (allTables z₀ (privQueries p 0))
      (fun g=>cursorSupply (ownerInitCursor p tops) g (limit 0) < limit 0) ≤
      (allTables z₀ (privQueries p 0)).length)
    (h1 : ∀ p rs,2 ^ 25 * mass (allTables z₀ (privQueries p 1))
      (fun g=>cursorSupply (treeInitCursor 1 p rs) g (limit 1) < limit 1) ≤
      (allTables z₀ (privQueries p 1)).length)
    (h2 : ∀ p rs,2 ^ 38 * mass (allTables z₀ (privQueries p 2))
      (fun g=>cursorSupply (treeInitCursor 2 p rs) g (limit 2) < limit 2) ≤
      (allTables z₀ (privQueries p 2)).length)
    (h3 : ∀ p rs,2 ^ 44 * mass (allTables z₀ (privQueries p 3))
      (fun g=>cursorSupply (treeInitCursor 3 p rs) g (limit 3) < limit 3) ≤
      (allTables z₀ (privQueries p 3)).length) :
    Pools.sameLayer a (stoppedWorlds seed z adv Q_budget)
      (Physical.view concreteCtrl (mkSecret seed 0#128)) :=
  sameLayer_of_fullCap
    (r:=Frozen.renderWith wirePack default)
    (sk:=mkSecret seed 0#128)
    (z₀ := z₀)
    (stoppedWorlds_balancedKeys seed z adv Q_budget)
    (closedOn_stoppedWorlds seed z adv Q_budget)
    h0 h1 h2 h3
theorem stoppedWorlds_badStrong_of_sameLayer {R : Type} (seed : Key) (z : World)
    (adv : Key→ Adv R) (Q_budget : Nat) (a : Leaves.Atlas)
    (hlaw : Pools.sameLayer a (stoppedWorlds seed z adv Q_budget)
      (Physical.view concreteCtrl (mkSecret seed 0#128))) :
    let X:=stoppedWorlds seed z adv Q_budget
    2 ^ 25 * mass X (fun g=>badStrong a (Physical.view concreteCtrl (mkSecret seed 0#128) g)) ≤
      X.length :=
  strong_bad_bound_sharp a (stoppedWorlds seed z adv Q_budget)
    (Physical.view concreteCtrl (mkSecret seed 0#128)) hlaw
theorem stoppedWorlds_badWeak_of_sameLayer {R : Type} (seed : Key) (z : World)
    (adv : Key→ Adv R) (Q_budget : Nat) (a : Leaves.Atlas)
    (hlaw : Pools.sameLayer a (stoppedWorlds seed z adv Q_budget)
      (Physical.view concreteCtrl (mkSecret seed 0#128))) :
    let X:=stoppedWorlds seed z adv Q_budget
    2 ^ 160 * mass X (fun g=>badWeak a (Physical.view concreteCtrl (mkSecret seed 0#128) g)) ≤
      X.length :=
  weak_bad_bound a (stoppedWorlds seed z adv Q_budget)
    (Physical.view concreteCtrl (mkSecret seed 0#128)) hlaw
theorem stoppedWorlds_badMaskY1_of_sameLayer {R : Type} (seed : Key) (z : World)
    (adv : Key→ Adv R) (Q_budget : Nat) (a : Leaves.Atlas)
    (hlaw : Pools.sameLayer a (stoppedWorlds seed z adv Q_budget)
      (Physical.view concreteCtrl (mkSecret seed 0#128))) :
    let X:=stoppedWorlds seed z adv Q_budget
    2 ^ 25 * mass X (BadMaskY seed A156.G2.Thinning.B1.Y1) ≤ X.length:=by
  dsimp only
  let X:=stoppedWorlds seed z adv Q_budget
  have hsub : mass X (BadMaskY seed A156.G2.Thinning.B1.Y1) ≤
      mass X (fun g=>badStrong a (Physical.view concreteCtrl (mkSecret seed 0#128) g)):=by
    apply mass_mono
    intro g _ ⟨hok,hlt⟩
    apply Classical.byContradiction
    intro hnb
    have hgood:=(not_badStrong_iff a _).mp hnb
    have hge:=(finn_goodStrong_implies_goodMaskY1 a seed g hok hgood).2
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ hsub)
    (stoppedWorlds_badStrong_of_sameLayer seed z adv Q_budget a hlaw)
theorem stoppedWorlds_badMaskY2_of_sameLayer {R : Type} (seed : Key) (z : World)
    (adv : Key→ Adv R) (Q_budget : Nat) (a : Leaves.Atlas)
    (hlaw : Pools.sameLayer a (stoppedWorlds seed z adv Q_budget)
      (Physical.view concreteCtrl (mkSecret seed 0#128))) :
    let X:=stoppedWorlds seed z adv Q_budget
    2 ^ 160 * mass X (BadMaskY seed A156.G2.Thinning.B1.Y2) ≤ X.length:=by
  dsimp only
  let X:=stoppedWorlds seed z adv Q_budget
  have hsub : mass X (BadMaskY seed A156.G2.Thinning.B1.Y2) ≤
      mass X (fun g=>badWeak a (Physical.view concreteCtrl (mkSecret seed 0#128) g)):=by
    apply mass_mono
    intro g _ ⟨hok,hlt⟩
    apply Classical.byContradiction
    intro hnb
    have hgood:=(not_badWeak_iff a _).mp hnb
    have hge:=(finn_goodWeak_implies_goodMaskY2 a seed g hok hgood).2
    omega
  exact Nat.le_trans (Nat.mul_le_mul_left _ hsub)
    (stoppedWorlds_badWeak_of_sameLayer seed z adv Q_budget a hlaw)
theorem stoppedWorlds_tier_badMasks_of_fullCap {R : Type} (seed : Key) (z z₀ : World)
    (adv : Key→ Adv R) (Q_budget : Nat)
    (h0 : ∀ p tops,2 ^ 29 * mass (allTables z₀ (privQueries p 0))
      (fun g=>cursorSupply (ownerInitCursor p tops) g (limit 0) < limit 0) ≤
      (allTables z₀ (privQueries p 0)).length)
    (h1 : ∀ p rs,2 ^ 25 * mass (allTables z₀ (privQueries p 1))
      (fun g=>cursorSupply (treeInitCursor 1 p rs) g (limit 1) < limit 1) ≤
      (allTables z₀ (privQueries p 1)).length)
    (h2 : ∀ p rs,2 ^ 38 * mass (allTables z₀ (privQueries p 2))
      (fun g=>cursorSupply (treeInitCursor 2 p rs) g (limit 2) < limit 2) ≤
      (allTables z₀ (privQueries p 2)).length)
    (h3 : ∀ p rs,2 ^ 44 * mass (allTables z₀ (privQueries p 3))
      (fun g=>cursorSupply (treeInitCursor 3 p rs) g (limit 3) < limit 3) ≤
      (allTables z₀ (privQueries p 3)).length) :
    let X:=stoppedWorlds seed z adv Q_budget
    2 ^ 25 * mass X (BadMaskY seed A156.G2.Thinning.B1.Y1) ≤ X.length ∧
    2 ^ 160 * mass X (BadMaskY seed A156.G2.Thinning.B1.Y2) ≤ X.length:=by
  have hlaw:=stoppedWorlds_sameLayer_of_fullCap seed z z₀ adv Q_budget canonicalAtlas h0 h1 h2 h3
  exact ⟨stoppedWorlds_badMaskY1_of_sameLayer seed z adv Q_budget canonicalAtlas hlaw,
         stoppedWorlds_badMaskY2_of_sameLayer seed z adv Q_budget canonicalAtlas hlaw⟩
end A156.G2.Supply
end
end
section
noncomputable section
namespace A156.G2.Consumer
open A156.C4 A156.Partition A156.Sampling A156.Accepted A156.Tail A156.Frequency A156.Window
open A156.Trace A156.Flow A156.Paid A156.Detach A156.Frozen A156.Support A156.Shared
open A156.G2.Thinning A156.G2.Thinning.B1 A156.G2.Lift A156.G2.Adaptive
open A156.G2.Schedule A156.G2.Supply
open A156.Early.Weighted A156.Early.Falling A156.Early.FlowBridge
open A156.Early.FrozenO1 A156.Early.KeyHiding A156.Early.StoppedPrefix A156.Early.PaxInterface
open A156.MaskFloor A156.C4Gates
open scoped Classical
attribute [local irreducible] keygen sign verify signFull generate signer A156.Flow.table play
 Detach.background A156.Frozen.retained after A156.Flow.scan attempt stage search
 A156.Frozen.verifier A156.Frozen.Wire.pack Offer.M Flow.limit A156.Support.words
theorem frozen_z_eq_c4_Z : A156.Frozen.z=A156.C4.Z_A150:=by
 unfold A156.Frozen.z A156.C4.Z_A150 A156.C4.zNum
 decide +kernel
theorem b1_N_eq_c4_N_pad : A156.G2.Thinning.B1.N=A156.C4.N_pad:=rfl
theorem c4_Y0_cast_eq_frozen_Y0 : ((A156.C4.Y0 : Nat) : Rat)=A156.Frozen.Y0:=by
 unfold A156.C4.Y0 A156.Frozen.Y0
 decide +kernel
theorem b1_Y1_cast_eq_frozen_Y1 : ((A156.G2.Thinning.B1.Y1 : Nat) : Rat)=A156.Frozen.Y1:=by
 unfold A156.G2.Thinning.B1.Y1 A156.Frozen.Y1
 decide +kernel
theorem b1_Y2_cast_eq_frozen_Y2 : ((A156.G2.Thinning.B1.Y2 : Nat) : Rat)=A156.Frozen.Y2:=by
 unfold A156.G2.Thinning.B1.Y2 A156.Frozen.Y2
 decide +kernel
theorem c4_strong_alloc_eq_gs : A156.C4.Tier.strong.alloc=A156.Frozen.gs:=by
 unfold A156.C4.Tier.alloc A156.Frozen.gs
 decide +kernel
theorem c4_weak_alloc_eq_gw : A156.C4.Tier.weak.alloc=A156.Frozen.gw:=by
 unfold A156.C4.Tier.alloc A156.Frozen.gw
 decide +kernel
theorem frozen_z_pos : (0 : Rat) < A156.Frozen.z:=by
 unfold A156.Frozen.z
 decide +kernel
theorem c4_Y0_pos : 0 < A156.C4.Y0:=by
 unfold A156.C4.Y0
 decide
theorem frozen_margin_pos : (0 : Rat) < A156.Frozen.margin :=
 b1_frozen_clip_pins.2.2.2
private theorem sumFinQ_mul_left {k : Nat} (c : Rat) (f : Fin k→ Rat) :
    sumFinQ k (fun i=>c * f i)=c * sumFinQ k f:=by
  induction k with
  | zero=>simp [sumFinQ]
  | succ k ih =>
    simp only [sumFinQ,ih]
    grind
private theorem sumFinQ_add_eq {k : Nat} (f g : Fin k→ Rat) :
    sumFinQ k (fun i=>f i + g i)=sumFinQ k f + sumFinQ k g:=by
  induction k with
  | zero=>simp [sumFinQ]; grind
  | succ k ih =>
    simp only [sumFinQ,ih]
    grind
private theorem sumFinQ_eq_ratSum_map {α : Type} (L : List α) (f : α → Rat) :
    sumFinQ L.length (fun i=>f L[i])=C4.ratSum (L.map f):=by
  induction L with
  | nil=>rfl
  | cons x xs ih =>
    change sumFinQ (xs.length + 1) (fun i=>f (x :: xs)[i])=f x + C4.ratSum (xs.map f)
    rw [sumFinQ_cons]
    have h0 : f (x :: xs)[(0 : Fin (xs.length + 1))]=f x:=rfl
    have hrest : (fun i : Fin xs.length=>f (x :: xs)[i.succ])=fun i=>f xs[i]:=by
      funext i; rfl
    rw [h0,hrest,ih]
private theorem sumFinNat_slotW_eq (E : List Position) :
  sumFinNat E.length (slotW E)=Tail.retained E :=
 A156.G2.Lift.sumFinNat_slotW_eq_retained E
def a150Weight (p : Position) : Rat :=
 A156.Frozen.z * (slots p : Rat) / (A156.C4.Y0 : Rat)
theorem a150Weight_eq_c4 (p : Position) :
  a150Weight p=A156.C4.Z_A150 * ((Tail.stratum p).slot : Rat) / (A156.C4.Y0 : Rat):=by
 unfold a150Weight
 rw [frozen_z_eq_c4_Z,(Tail.shape_slot p).1]
theorem a150Weight_nonneg (p : Position) : 0 ≤ a150Weight p:=by
 unfold a150Weight
 rw [Rat.div_def]
 exact Rat.mul_nonneg
  (Rat.mul_nonneg (Rat.le_of_lt frozen_z_pos) Rat.natCast_nonneg)
  (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr c4_Y0_pos)))
theorem choose_eq_natChoose : ∀ (n k : Nat),
  A156.G2.Thinning.choose n k=A156.C4.natChoose n k
 | _,0=>by cases ‹Nat› <;> rfl
 | 0,_ + 1=>rfl
 | n + 1,k + 1=>by
  rw [A156.G2.Thinning.choose,A156.C4.natChoose,choose_eq_natChoose n k,
    choose_eq_natChoose n (k + 1)]
theorem sumUpTo_eq_sumRange : ∀ (n : Nat) (f : Nat→ Rat),
  sumUpTo n f=C4.sumRange f n
 | 0,_=>rfl
 | n + 1,f=>by rw [sumUpTo,C4.sumRange,sumUpTo_eq_sumRange n f]
theorem binomWeight_div_pow_eq_binomPMF (S w N q : Nat) (hS : 0 < S) (hw : w ≤ S) (hq : q ≤ N) :
  (binomWeight (S - w) w N q : Rat) / (S : Rat) ^ N =
   C4.binomPMF N ((w : Rat) / (S : Rat)) q:=by
 unfold binomWeight C4.binomPMF
 rw [choose_eq_natChoose,Rat.natCast_mul,Rat.natCast_mul,
   C4.rat_natCast_pow,C4.rat_natCast_pow]
 have hSpos : (0 : Rat) < (S : Rat):=Rat.natCast_pos.mpr hS
 have hSne : (S : Rat) ≠ 0:=rat_ne_zero_of_pos hSpos
 have h1sub : (1 : Rat) - (w : Rat) / (S : Rat)=((S - w : Nat) : Rat) / (S : Rat):=by
  have hadd : (S - w) + w=S:=Nat.sub_add_cancel hw
  have hcast : ((S - w : Nat) : Rat) + (w : Rat)=(S : Rat):=by
   rw [← Rat.natCast_add,hadd]
  have hdiv : ((S - w : Nat) : Rat) / (S : Rat) + (w : Rat) / (S : Rat)=1:=by
   simp only [Rat.div_def]
   rw [← Rat.add_mul,hcast,Rat.mul_inv_cancel _ hSne]
  grind
 rw [h1sub,C4.rat_div_pow,C4.rat_div_pow]
 have hpow_split : (S : Rat) ^ N=(S : Rat) ^ q * (S : Rat) ^ (N - q):=by
  rw [← C4.rat_pow_add,Nat.add_sub_of_le hq]
 have hSq_pos : (0 : Rat) < (S : Rat) ^ q:=C4.rat_pow_pos hSpos q
 have hSnq_pos : (0 : Rat) < (S : Rat) ^ (N - q):=C4.rat_pow_pos hSpos (N - q)
 rw [hpow_split]
 simp only [Rat.div_def,rat_inv_mul_pos hSq_pos hSnq_pos]
 grind
theorem visitsQ_div_eq_sumRange_binomPMF (S w N : Nat) (hS : 0 < S) (hw : w ≤ S) (f : Nat→ Rat) :
  VisitsQ (S - w) w N f / (S : Rat) ^ N =
   C4.sumRange (fun q=>C4.binomPMF N ((w : Rat) / (S : Rat)) q * f q) (N + 1):=by
 rw [visitsQ_eq_binomSum,sumUpTo_eq_sumRange]
 rw [Rat.div_def,Rat.mul_comm,← C4.sumRange_mul_left]
 apply C4.sumRange_congr
 intro q hq
 have hqle : q ≤ N:=Nat.le_of_lt_succ hq
 rw [← binomWeight_div_pow_eq_binomPMF S w N q hS hw hqle]
 simp only [Rat.div_def]
 grind
theorem multiExpQ_single_div_eq_binomPMF (E : List Position) (hpos : 0 < Tail.retained E)
  (N : Nat) (i : Fin E.length) (f : Nat→ Rat) :
  MultiExpQ (slotW E) N (fun c=>f (c i)) / (Tail.retained E : Rat) ^ N =
   C4.sumRange (fun q =>
    C4.binomPMF N (((Tail.stratum E[i]).slot : Rat) / (Tail.retained E : Rat)) q * f q)
    (N + 1):=by
 rw [multiExpQ_single,sumFinNat_slotW_eq]
 have hwle : slotW E i ≤ Tail.retained E:=by
  rw [← sumFinNat_slotW_eq]
  exact sumFinNat_le_self (slotW E) i
 have hslot : (Tail.stratum E[i]).slot=slotW E i:=(Tail.shape_slot E[i]).1
 rw [hslot]
 exact visitsQ_div_eq_sumRange_binomPMF (Tail.retained E) (slotW E i) N hpos hwle f
theorem ellDirectCapMean_plateau (c : Nat) (D α : Rat) (a : Mean Mark) {q : Nat} (hcq : c ≤ q) :
    ellDirectCapMean c D α a q=ellDirectCapMean c D α a c :=
  listMean_congr_of_take_eq a hcq (fun L=>ell D (α * localDirect a L))
theorem fullN_extra_eq_c4_maskExtraCharge (β : Books) (y : Target) (E : List Position)
  (hpos : 0 < Tail.retained E) :
  sumFinQ E.length (fun i =>
   a150Weight E[i] *
    (MultiExpQ (slotW E) A156.G2.Thinning.B1.N (fun c=>gap β y E[i] (c i)) /
     (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N)) =
  C4.maskExtraCharge E Tail.stratum (Tail.retained E) (gap β y):=by
 unfold C4.maskExtraCharge
 rw [← sumFinQ_eq_ratSum_map]
 apply sumFinQ_congr
 intro i
 rw [a150Weight_eq_c4,b1_N_eq_c4_N_pad,multiExpQ_single_div_eq_binomPMF E hpos C4.N_pad i]
structure DirectClipInputsAtFullN (β : Books) (Y : Nat) (H_high : Rat) : Prop where
 H_nonneg : 0 ≤ H_high
 capMean_le : ∀ (y : Target) (E : List Position),E.Nodup→ Y ≤ Tail.retained E→
  sumFinQ E.length (fun i =>
   a150Weight E[i] *
    (MultiExpQ (slotW E) A156.G2.Thinning.B1.N
     (fun c=>directCapMean 28 (law β y E[i]) (c i)) /
     (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N)) ≤ A156.Frozen.capMean
 ell_le : ∀ (y : Target) (E : List Position),E.Nodup→ Y ≤ Tail.retained E→
  sumFinQ E.length (fun i =>
   MultiExpQ (slotW E) A156.G2.Thinning.B1.N (fun c =>
    ellDirectCapMean 28 A156.Frozen.margin (a150Weight E[i]) (law β y E[i]) (c i)) /
    (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N) ≤ 17210 / 100000
 high_le : ∀ (y : Target) (E : List Position),E.Nodup→ Y ≤ Tail.retained E→
  sumFinQ E.length (fun i =>
   a150Weight E[i] *
    (MultiExpQ (slotW E) A156.G2.Thinning.B1.N (fun c =>
     direct (law β y E[i]) (c i) - directCapMean 28 (law β y E[i]) (c i)) /
     (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N)) ≤ H_high
structure DirectMeanBoundAtFullN (β : Books) (Y : Nat) (μ : Rat) : Prop where
 mu_nonneg : 0 ≤ μ
 direct_le : ∀ (y : Target) (E : List Position),E.Nodup→ Y ≤ Tail.retained E→
  sumFinQ E.length (fun i =>
   a150Weight E[i] *
    (MultiExpQ (slotW E) A156.G2.Thinning.B1.N (fun c=>direct (law β y E[i]) (c i)) /
     (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N)) ≤ μ
structure ExtraBoundAtFullN (β : Books) (Y : Nat) (G : Rat) : Prop where
 G_nonneg : 0 ≤ G
 extra_le : ∀ (y : Target) (E : List Position),E.Nodup→ Y ≤ Tail.retained E→
  C4.maskExtraCharge E Tail.stratum (Tail.retained E) (gap β y) ≤ G
def C4LowRows (β : Books) : Prop :=
 ∀ (y : Target) (p : Position) (q : Nat),2 ≤ q→ q < 80→
  gap β y p q ≤ C4.rowUpper (Tail.stratum p) q
theorem extraBoundAtFullN_strong_of_c4LowRows {β : Books} (h : C4LowRows β) :
    ExtraBoundAtFullN β A156.G2.Thinning.B1.Y1 A156.Frozen.gs where
  G_nonneg:=by unfold A156.Frozen.gs; decide +kernel
  extra_le:=fun y E nd hS=>by
    have hr:=(Tail.rows_suffice β y .strong E nd hS (fun p _ q lo hi=>h y p q lo hi)).2
    rw [c4_strong_alloc_eq_gs] at hr
    exact Rat.le_of_lt hr
theorem extraBoundAtFullN_weak_of_c4LowRows {β : Books} (h : C4LowRows β) :
    ExtraBoundAtFullN β A156.G2.Thinning.B1.Y2 A156.Frozen.gw where
  G_nonneg:=by unfold A156.Frozen.gw; decide +kernel
  extra_le:=fun y E nd hS=>by
    have hr:=(Tail.rows_suffice β y .weak E nd hS (fun p _ q lo hi=>h y p q lo hi)).2
    rw [c4_weak_alloc_eq_gw] at hr
    exact Rat.le_of_lt hr
private theorem multiExpQ_nonneg_fun {k : Nat} (w : Fin k→ Nat) (n : Nat)
    (Φ : (Fin k→ Nat)→ Rat) (hΦ : ∀ c,0 ≤ Φ c) : 0 ≤ MultiExpQ w n Φ := by
  induction n generalizing Φ with
  | zero=>exact hΦ _
  | succ n ih =>
    rw [MultiExpQ]
    exact sumFinQ_nonneg (fun p=>Rat.mul_nonneg Rat.natCast_nonneg (ih _ (fun c=>hΦ _)))
private theorem multiExpQ_mono_fun {k : Nat} (w : Fin k→ Nat) (n : Nat)
    (Φ Ψ : (Fin k→ Nat)→ Rat) (hle : ∀ c,Φ c ≤ Ψ c) :
    MultiExpQ w n Φ ≤ MultiExpQ w n Ψ := by
  induction n generalizing Φ Ψ with
  | zero=>exact hle _
  | succ n ih =>
    rw [MultiExpQ,MultiExpQ]
    apply sumFinQ_le_sumFinQ
    intro p
    exact Rat.mul_le_mul_of_nonneg_left (ih _ _ (fun c=>hle _)) Rat.natCast_nonneg
private theorem ellDirectCapMean_mono_alpha (c : Nat) {D α₁ α₂ : Rat}
    (hD : 0 < D) (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (a : Mean Mark) (q : Nat) :
    ellDirectCapMean c D α₁ a q ≤ ellDirectCapMean c D α₂ a q:=by
  unfold ellDirectCapMean
  apply (listMean a q).mono
  intro L
  have hnn : 0 ≤ localDirectCap c a L:=localDirectCap_nonneg c a L
  exact ell_mono hD (Rat.mul_nonneg hα₁ hnn) (Rat.mul_le_mul_of_nonneg_right hα hnn)
theorem directClipInputs_of_weight_envelope {β : Books} {Y : Nat} {H_high : Rat}
    (α : (E : List Position)→ Fin E.length→ Rat)
    (hYpos : 0 < Y)
    (hα_ge : ∀ (E : List Position),E.Nodup→ Y ≤ Tail.retained E→
      ∀ i : Fin E.length,a150Weight E[i] ≤ α E i)
    (hHnn : 0 ≤ H_high)
    (hCap : ∀ (y : Target) (E : List Position),E.Nodup→ Y ≤ Tail.retained E→
      sumFinQ E.length (fun i =>
        α E i * (MultiExpQ (slotW E) A156.G2.Thinning.B1.N
          (fun c=>directCapMean 28 (law β y E[i]) (c i)) /
          (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N)) ≤ A156.Frozen.capMean)
    (hEll : ∀ (y : Target) (E : List Position),E.Nodup→ Y ≤ Tail.retained E→
      sumFinQ E.length (fun i =>
        MultiExpQ (slotW E) A156.G2.Thinning.B1.N (fun c =>
          ellDirectCapMean 28 A156.Frozen.margin (α E i) (law β y E[i]) (c i)) /
          (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N) ≤ 17210 / 100000)
    (hHigh : ∀ (y : Target) (E : List Position),E.Nodup→ Y ≤ Tail.retained E→
      sumFinQ E.length (fun i =>
        α E i * (MultiExpQ (slotW E) A156.G2.Thinning.B1.N (fun c =>
          direct (law β y E[i]) (c i) - directCapMean 28 (law β y E[i]) (c i)) /
          (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N)) ≤ H_high) :
    DirectClipInputsAtFullN β Y H_high where
  H_nonneg:=hHnn
  capMean_le:=fun y E nd hS=>by
    have hSpos : (0 : Rat) < (Tail.retained E : Rat) :=
      Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le hYpos hS)
    have hpow_pos : (0 : Rat) < (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N :=
      C4.rat_pow_pos hSpos _
    refine Rat.le_trans ?_ (hCap y E nd hS)
    apply sumFinQ_le_sumFinQ
    intro i
    have hterm_nn : 0 ≤ MultiExpQ (slotW E) A156.G2.Thinning.B1.N
        (fun c=>directCapMean 28 (law β y E[i]) (c i)) /
        (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N:=by
      rw [Rat.div_def]
      exact Rat.mul_nonneg
        (multiExpQ_nonneg_fun _ _ _ (fun c=>directCapMean_nonneg 28 (law β y E[i]) (c i)))
        (Rat.le_of_lt (Rat.inv_pos.mpr hpow_pos))
    exact Rat.mul_le_mul_of_nonneg_right (hα_ge E nd hS i) hterm_nn
  ell_le:=fun y E nd hS=>by
    have hSpos : (0 : Rat) < (Tail.retained E : Rat) :=
      Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le hYpos hS)
    have hpow_pos : (0 : Rat) < (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N :=
      C4.rat_pow_pos hSpos _
    refine Rat.le_trans ?_ (hEll y E nd hS)
    apply sumFinQ_le_sumFinQ
    intro i
    rw [Rat.div_def,Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right
      (multiExpQ_mono_fun _ _ _ _ (fun c =>
        ellDirectCapMean_mono_alpha 28 frozen_margin_pos (a150Weight_nonneg E[i])
          (hα_ge E nd hS i) (law β y E[i]) (c i)))
      (Rat.le_of_lt (Rat.inv_pos.mpr hpow_pos))
  high_le:=fun y E nd hS=>by
    have hSpos : (0 : Rat) < (Tail.retained E : Rat) :=
      Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le hYpos hS)
    have hpow_pos : (0 : Rat) < (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N :=
      C4.rat_pow_pos hSpos _
    refine Rat.le_trans ?_ (hHigh y E nd hS)
    apply sumFinQ_le_sumFinQ
    intro i
    have hdiff_nn : ∀ c : Fin E.length→ Nat,
        0 ≤ direct (law β y E[i]) (c i) - directCapMean 28 (law β y E[i]) (c i):=fun c=>by
      have hle:=directCapMean_le_direct 28 β y E[i] (c i)
      grind
    have hterm_nn : 0 ≤ MultiExpQ (slotW E) A156.G2.Thinning.B1.N
        (fun c=>direct (law β y E[i]) (c i) - directCapMean 28 (law β y E[i]) (c i)) /
        (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N:=by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (multiExpQ_nonneg_fun _ _ _ hdiff_nn)
        (Rat.le_of_lt (Rat.inv_pos.mpr hpow_pos))
    exact Rat.mul_le_mul_of_nonneg_right (hα_ge E nd hS i) hterm_nn
theorem raw_eq_quad_plus_lin (μ g Y : Rat) :
  let A:=A156.Frozen.Y0 * (μ + g) / (Y * A156.Frozen.z)
  A ^ 2 + ((A156.G2.Thinning.B1.Wmax : Rat) / Y) * A=A156.Frozen.raw μ g Y:=by
 dsimp only
 unfold A156.Frozen.raw A156.G2.Thinning.B1.Wmax
 rw [rat_sq_eq_mul]
 grind
theorem fullN_a150TrueMean_eq_direct_add_extra (β : Books) (y : Target) (E : List Position)
  (hpos : 0 < Tail.retained E) :
  sumFinQ E.length (fun i =>
   a150Weight E[i] *
    (MultiExpQ (slotW E) A156.G2.Thinning.B1.N (fun c=>success (law β y E[i]) (c i)) /
     (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N)) =
  sumFinQ E.length (fun i =>
   a150Weight E[i] *
    (MultiExpQ (slotW E) A156.G2.Thinning.B1.N (fun c=>direct (law β y E[i]) (c i)) /
     (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N)) +
  C4.maskExtraCharge E Tail.stratum (Tail.retained E) (gap β y):=by
 rw [← fullN_extra_eq_c4_maskExtraCharge β y E hpos,← sumFinQ_add_eq]
 apply sumFinQ_congr
 intro i
 have hsucc_eq : (fun c : Fin E.length→ Nat=>success (law β y E[i]) (c i)) =
   fun c=>direct (law β y E[i]) (c i) + gap β y E[i] (c i):=by
  funext c
  have hex:=A156.Tail.exact_gap (law β y E[i]) (c i)
  unfold gap
  grind
 have hme_add : ∀ (n : Nat) (Φ Ψ : (Fin E.length→ Nat)→ Rat),
   MultiExpQ (slotW E) n (fun c => Φ c + Ψ c) =
    MultiExpQ (slotW E) n Φ + MultiExpQ (slotW E) n Ψ := by
  intro n
  induction n with
  | zero=>intro Φ Ψ; rfl
  | succ n ih =>
   intro Φ Ψ
   rw [MultiExpQ,MultiExpQ,MultiExpQ,← sumFinQ_add_eq]
   apply sumFinQ_congr
   intro p
   rw [ih]
   grind
 rw [hsucc_eq,hme_add]
 simp only [Rat.div_def]
 grind
theorem goodSheetTrueBound_of_fullN {β : Books} {Y : Nat} {μ G : Rat}
    (hY : A156.G2.Thinning.B1.Y2 ≤ Y)
    (hDir : DirectMeanBoundAtFullN β Y μ)
    (hExt : ExtraBoundAtFullN β Y G) :
    GoodSheetTrueBound β Y (A156.Frozen.Y0 * (μ + G) / ((Y : Rat) * A156.Frozen.z)) where
  A_nonneg:=by
    have hYpos : (0 : Rat) < (Y : Rat) :=
      Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le (by unfold A156.G2.Thinning.B1.Y2; decide) hY)
    have hY0nn : (0 : Rat) ≤ A156.Frozen.Y0:=by unfold A156.Frozen.Y0; decide +kernel
    rw [Rat.div_def]
    exact Rat.mul_nonneg
      (Rat.mul_nonneg hY0nn (by have:=hDir.mu_nonneg; have:=hExt.G_nonneg; grind))
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hYpos frozen_z_pos)))
  trueMean_le:=fun y E nd hS=>by
    have hYpos_nat : 0 < Y:=Nat.lt_of_lt_of_le (by unfold A156.G2.Thinning.B1.Y2; decide) hY
    have hpos : 0 < Tail.retained E:=Nat.lt_of_lt_of_le hYpos_nat hS
    have hYpos : (0 : Rat) < (Y : Rat):=Rat.natCast_pos.mpr hYpos_nat
    have hSpos : (0 : Rat) < (Tail.retained E : Rat):=Rat.natCast_pos.mpr hpos
    have hSne : (Tail.retained E : Rat) ≠ 0:=rat_ne_zero_of_pos hSpos
    have hzne : A156.Frozen.z ≠ 0:=rat_ne_zero_of_pos frozen_z_pos
    have hY0pos : (0 : Rat) < (A156.C4.Y0 : Rat):=Rat.natCast_pos.mpr c4_Y0_pos
    have hY0ne : (A156.C4.Y0 : Rat) ≠ 0:=rat_ne_zero_of_pos hY0pos
    have hpow_pos : (0 : Rat) < (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N :=
      C4.rat_pow_pos hSpos _
    have hgm_eq :
        globalMean (slotW E) A156.G2.Thinning.B1.N (fun i q=>success (law β y E[i]) q) =
        ((A156.C4.Y0 : Rat) / ((Tail.retained E : Rat) * A156.Frozen.z)) *
          sumFinQ E.length (fun i =>
            a150Weight E[i] *
              (MultiExpQ (slotW E) A156.G2.Thinning.B1.N (fun c=>success (law β y E[i]) (c i)) /
                (Tail.retained E : Rat) ^ A156.G2.Thinning.B1.N)):=by
      unfold globalMean
      rw [sumFinNat_slotW_eq,← sumFinQ_mul_left]
      apply sumFinQ_congr
      intro i
      rw [multiExpQ_single,sumFinNat_slotW_eq]
      unfold a150Weight slotW
      have hfac :
          ((A156.C4.Y0 : Rat) / ((Tail.retained E : Rat) * A156.Frozen.z)) *
            (A156.Frozen.z * (slots E[i] : Rat) / (A156.C4.Y0 : Rat)) =
          (slots E[i] : Rat) / (Tail.retained E : Rat):=by
        simp only [Rat.div_def,rat_inv_mul_pos hSpos frozen_z_pos]
        calc
          (A156.C4.Y0 : Rat) * ((Tail.retained E : Rat)⁻¹ * A156.Frozen.z⁻¹) *
              (A156.Frozen.z * (slots E[i] : Rat) * (A156.C4.Y0 : Rat)⁻¹)
              = (slots E[i] : Rat) * (Tail.retained E : Rat)⁻¹ *
                  ((A156.C4.Y0 : Rat) * (A156.C4.Y0 : Rat)⁻¹) *
                  (A156.Frozen.z * A156.Frozen.z⁻¹):=by grind
          _=(slots E[i] : Rat) * (Tail.retained E : Rat)⁻¹ * 1 * 1:=by
              rw [Rat.mul_inv_cancel _ hY0ne,Rat.mul_inv_cancel _ hzne]
          _=(slots E[i] : Rat) * (Tail.retained E : Rat)⁻¹ := by rw [Rat.mul_one,Rat.mul_one]
      rw [← Rat.mul_assoc,hfac]
    rw [hgm_eq,fullN_a150TrueMean_eq_direct_add_extra β y E hpos]
    have hsum_le:=rat_add_le_add (hDir.direct_le y E nd hS) (hExt.extra_le y E nd hS)
    have hsum_nn : 0 ≤ μ + G:=by have:=hDir.mu_nonneg; have:=hExt.G_nonneg; grind
    have hcoeff_nn : 0 ≤ (A156.C4.Y0 : Rat) / ((Tail.retained E : Rat) * A156.Frozen.z):=by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (Rat.le_of_lt hY0pos)
        (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hSpos frozen_z_pos)))
    have hstep1:=Rat.mul_le_mul_of_nonneg_left hsum_le hcoeff_nn
    have hcoeff_le :
        (A156.C4.Y0 : Rat) / ((Tail.retained E : Rat) * A156.Frozen.z) ≤
        A156.Frozen.Y0 / ((Y : Rat) * A156.Frozen.z):=by
      rw [c4_Y0_cast_eq_frozen_Y0]
      apply rat_div_le_div_of_cross (Rat.mul_pos hSpos frozen_z_pos) (Rat.mul_pos hYpos frozen_z_pos)
      have hSY : (Y : Rat) ≤ (Tail.retained E : Rat):=Rat.natCast_le_natCast.mpr hS
      have hmul : (Y : Rat) * A156.Frozen.z ≤ (Tail.retained E : Rat) * A156.Frozen.z :=
        Rat.mul_le_mul_of_nonneg_right hSY (Rat.le_of_lt frozen_z_pos)
      exact Rat.mul_le_mul_of_nonneg_left hmul (by unfold A156.Frozen.Y0; decide +kernel)
    have hstep2:=Rat.mul_le_mul_of_nonneg_right hcoeff_le hsum_nn
    have hrew : A156.Frozen.Y0 / ((Y : Rat) * A156.Frozen.z) * (μ + G) =
        A156.Frozen.Y0 * (μ + G) / ((Y : Rat) * A156.Frozen.z):=by
      simp only [Rat.div_def]; grind
    rw [hrew] at hstep2
    exact Rat.le_trans hstep1 hstep2
end A156.G2.Consumer
end
end
section
noncomputable section
namespace A156.Antichain
open A156.C4Gates
theorem agrees (cs : List Nat) (s : Nat) : Frozen.words cs s=book cs s:=by
 induction cs generalizing s with
 | nil=>rw [Frozen.words,book]
 | cons c cs ih=>simp only [Frozen.words,book,ih]
theorem root_book (b : Nat) : Frozen.roots b=roots b:=by
 rw [Frozen.roots,agrees]
 rfl
theorem roots_unique (b : Fin 2) {i j : Fin 3264}
    (h : ∀ k < 6,frozenBooks.roots b i k ≤ frozenBooks.roots b j k) : i=j:=by
  have nd : (roots b.val).Nodup:=List.Pairwise.filter _ (distinct _ _)
  have cert (w : List Nat) (hw : w ∈ roots b.val) : w.length=6∧w.sum=15 :=
    fixed (List.mem_filter.mp hw).1
  have room:=enough b
  have inj : slotRank (roots b.val).length i.val = slotRank (roots b.val).length j.val → i = j := by
    intro eq
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim ((Nat.ne_of_lt (slotRank_lt room lt j.isLt)) eq)
    · exact e
    · exact False.elim ((Nat.ne_of_lt (slotRank_lt room gt i.isLt)) eq.symm)
  apply inj
  apply index nd (slotRank_spec room i.isLt).1 (slotRank_spec room j.isLt).1 cert
  intro k hk
  have cmp:=h k hk
  simp only [frozenBooks,root_book] at cmp
  exact cmp
theorem triples_unique {i j : Fin 52}
    (h : ∀ k,frozenBooks.triples i k ≤ frozenBooks.triples j k) : i=j:=by
  have len : (book [8,8,8] 9).length=52:=by decide +kernel
  have cert (w : List Nat) (hw : w ∈ book [8,8,8] 9) : w.length=3∧w.sum=9:=fixed hw
  apply Fin.ext
  apply index (distinct [8,8,8] 9) (by omega) (by omega) cert
  intro k hk
  have cmp:=h ⟨k,hk⟩
  simp only [frozenBooks,Frozen.triples,agrees] at cmp
  exact cmp
def coords (t : Tail.Quad):=[t.1,t.2.1,t.2.2.1,t.2.2.2]
theorem table_eq : Tail.table.map coords=book [8,8,14,0] 14:=by
 decide +kernel
theorem terminal_at (i : Fin 78) (k : Fin 4) :
   ((book [8,8,14,0] 14).getD i.val []).getD k.val 0=Tail.readWord i k:=by
 have hi : i.val < Tail.table.length:=Tail.table_card.symm ▸ i.isLt
 rw [← table_eq,List.getD_eq_getElem?_getD (l:=Tail.table.map coords),
   List.getElem?_eq_getElem (by rw [List.length_map]; exact hi),List.getElem_map]
 change (coords (Tail.row i)).getD k.val 0=Tail.readWord i k
 rcases (show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 by omega) with a | a | a | a <;>
   rw [Tail.readWord,a] <;> rfl
theorem terminal_unique {i j : Fin 78}
    (h : ∀ k,Tail.readWord i k ≤ Tail.readWord j k) : i=j:=by
  have len : (book [8,8,14,0] 14).length=78:=by
    rw [← table_eq,List.length_map,Tail.table_card]
  have cert (w : List Nat) (hw : w ∈ book [8,8,14,0] 14) : w.length=4∧w.sum=14:=fixed hw
  apply Fin.ext
  apply index (distinct [8,8,14,0] 14) (by omega) (by omega) cert
  intro k hk
  have cmp:=h ⟨k,hk⟩
  rw [← terminal_at,← terminal_at] at cmp
  exact cmp
end A156.Antichain
end
end
section
noncomputable section
namespace A156.OneVisit
open A156.Partition A156.Sampling A156.Accepted A156.C4Gates
def single (u : Mark) : Tape 1:=fun _ ↦ u
theorem self (t : Mark) : Direct (single t) t:=by
 refine ⟨fun k ↦ ⟨0,rfl,Nat.le_refl _⟩,?_,?_⟩
 · exact fun i _ ↦ .inr ⟨0,rfl,rfl,Nat.le_refl _⟩
 · exact fun i _ ↦ .inr ⟨0,rfl,Nat.le_refl _⟩
variable {u t : Mark} (h : Direct (single u) t)
include h
theorem previous (i : Nat) (hi : i < 38) (same : u.site (i+1)=t.site (i+1)) :
   u.site i=t.site i∧u.path i=t.path i∧t.rank i ≤ u.rank i:=by
 rcases h.2.2 i hi with ⟨j,e⟩ | ⟨j,e,r⟩
 · have e' : t.site (i+1) = sib t i := same.symm.trans e
   rw [t.follow i] at e'
   exact False.elim (other (t.site i) (t.path i) e')
 · rw [u.follow i,t.follow i] at same
   have z:=parent (b:=u.path i) (c:=t.path i) (u.bounded i) (t.bounded i) same e
   exact ⟨z.1,z.2,r⟩
theorem sites (i : Nat) (hi : i ≤ 38) : u.site i=t.site i:=by
 have down (k : Nat) (hk : k ≤ 38) : u.site (38-k)=t.site (38-k):=by
   induction k with
   | zero =>
     obtain ⟨j,e,_⟩:=h.1 0
     exact e
   | succ k ih =>
     exact (previous h (38-(k+1)) (by omega)
       (by rw [show 38-(k+1)+1=38-k by omega]; exact ih (by omega))).1
 simpa only [show 38-(38-i)=i by omega] using down (38-i) (by omega)
theorem ranks (i : Nat) (hi : i < 38) : t.rank i ≤ u.rank i :=
 (previous h i hi (sites h _ hi)).2.2
theorem owners_eq : u.owner=t.owner:=by
 rcases h.2.1 0 (by decide) with ⟨j,e,_⟩ | ⟨j,e,_⟩ <;> exact e
theorem leaves_eq : u.leaf=t.leaf:=by
 have eq:=sites h 0 (by decide)
 rw [u.start,t.start,owners_eq h] at eq
 exact same_owner_injective t _ _ eq
theorem root_le (i : Nat) (hi : i < 6) : t.rootRank i ≤ u.rootRank i:=by
 rcases h.2.1 i hi with ⟨j,_,w⟩ | ⟨j,_,_,e⟩
 · exact False.elim (w.2 (congrArg (fun l ↦ branch l i) (leaves_eq h)))
 · exact e
theorem bottom_le (k : Fin 2) : t.bottom k ≤ u.bottom k:=by
 obtain ⟨j,_,e⟩:=h.1 k
 exact e
omit h
def observed (d : Draw):=mark (Tail.pinned frozenBooks) d
theorem ordinary_at (d : Draw) (j : Fin 12) (k : Fin 3) :
  (observed d).rank (3*j.val+k.val) =
   frozenBooks.triples (digit (by decide) d.ordinary j) k:=by
 have hi : 3*j.val+k.val < 36:=by omega
 have a : (⟨(3*j.val+k.val)/3,by omega⟩ : Fin 12)=j:=Fin.ext (by simp <;> omega)
 have b : (⟨(3*j.val+k.val)%3,by omega⟩ : Fin 3)=k:=Fin.ext (by simp <;> omega)
 simp only [observed,mark,digits,dif_pos hi,Tail.pinned,a,b]
variable {d v : Draw} (ok : Direct (single (observed d)) (observed v))
include ok
theorem ordinary_eq : d.ordinary=v.ordinary:=by
 have eq : digit (by decide) d.ordinary = digit (by decide) v.ordinary := by
   funext j
   symm
   apply Antichain.triples_unique
   intro k
   rw [← ordinary_at,← ordinary_at]
   exact ranks ok _ (by omega)
 exact (rank_digits (by decide) 12 d.ordinary).symm.trans
   ((congrArg (rank 12) eq).trans (rank_digits (by decide) 12 v.ordinary))
theorem terminal_eq : d.terminal=v.terminal:=by
 symm
 apply Antichain.terminal_unique
 intro k
 rcases (show k=0∨k=1∨k=2∨k=3 by omega) with rfl | rfl | rfl | rfl
 · exact ranks ok 36 (by decide)
 · exact ranks ok 37 (by decide)
 · exact bottom_le ok 0
 · exact bottom_le ok 1
theorem root_eq : d.root=v.root:=by
 have leaf : Sampling.leaf d=Sampling.leaf v:=congrArg Fin.val (leaves_eq ok)
 have col : color d=color v:=Fin.ext (congrArg (· % 2) leaf)
 symm
 apply Antichain.roots_unique (color v)
 intro i hi
 have cmp:=root_le ok i hi
 change frozenBooks.roots (color v) v.root i ≤ frozenBooks.roots (color d) d.root i at cmp
 rw [col] at cmp
 exact cmp
theorem route_eq : d.route=v.route:=by
 have eq6 : walk d 6=walk v 6:=by
   have leaf : Sampling.leaf d=Sampling.leaf v:=congrArg Fin.val (leaves_eq ok)
   have own : d.owner.val=v.owner.val:=owners_eq ok
   rw [at_root,at_root,leaf,own]
 have eq : digit (by decide) d.route = digit (by decide) v.route := by
   funext i
   have bit : routeBit d i.val=routeBit v i.val:=by
     by_cases early : i.val < 6
     · rw [← recover d 6 _ early,← recover v 6 _ early,eq6]
     · have p := (previous ok (i.val-6) (by omega) (sites ok _ (by omega))).2.1
       change routeBit d (6+(i.val-6))=routeBit v (6+(i.val-6)) at p
       rwa [show 6+(i.val-6)=i.val by omega] at p
   simpa only [routeBit,dif_pos i.isLt] using bit
 exact (rank_digits (by decide) 44 d.route).symm.trans
   ((congrArg (rank 44) eq).trans (rank_digits (by decide) 44 v.route))
theorem draw_eq (pos : d.pos=v.pos) : d=v:=by
 have own : d.owner.val=v.owner.val:=owners_eq ok
 apply observation_injective
 simp only [observation,(guard_rule _).2,own,route_eq ok,pos,
  root_eq ok,ordinary_eq ok,terminal_eq ok]
omit ok
theorem iff_eq (p : Position) (i j : Local p) :
   Direct (single (observed (atPos p i))) (observed (atPos p j)) ↔ i=j:=by
 constructor
 · intro ok
   exact atPos_inj i j (draw_eq ok rfl)
 · rintro rfl
   exact self _
end A156.OneVisit
end
end
section
noncomputable section
namespace A156.OneVisit.PointLaw
open A156.Partition A156.Tail A156.G2.Lift
open scoped Classical
theorem singleton_list (x : Mark) : ofList [x]=single x:=by
 funext j
 have e : j=0:=(show ∀ i : Fin 1,i=0 by decide) j
 subst j
 rfl
variable {n : Nat} (hn : 0 < n) (a : Mean Mark) (v : Fin n→ Mark)
  (uniformly : ∀ f,a.run f=(uniform n hn).run (fun i ↦ f (v i)))
  (diagonal : ∀ i j,Direct (single (v i)) (v j) ↔ j=i)
include uniformly diagonal
theorem local_one (i : Fin n) :
   localDirect a [v i]=(n : Rat)⁻¹ := by
 have eq (j : Fin n) : Direct (ofList [v i]) (v j)=(j=i):=by
   rw [singleton_list]
   exact propext (diagonal i j)
 calc
   _=(uniform n hn).run (fun j ↦ ind (Direct (ofList [v i]) (v j))) :=
     uniformly (fun t ↦ ind (Direct (ofList [v i]) t))
   _=(uniform n hn).prob (· = i):=(uniform n hn).cong (fun j ↦ congrArg ind (eq j))
   _=_:=atom hn i
theorem averaged (F : Rat→ Rat) :
  (listMean a 1).run (fun L ↦ F (localDirect a L))=F ((n : Rat)⁻¹):=by
 calc
  _=(uniform n hn).run (fun i ↦ F (localDirect a [v i])) :=
   uniformly (fun x ↦ F (localDirect a [x]))
  _=(uniform n hn).run (fun _ ↦ F ((n : Rat)⁻¹)) :=
   (uniform n hn).cong (fun i ↦ congrArg F (local_one hn a v uniformly diagonal i))
  _=_:=(uniform n hn).const _
theorem direct_price (eq : direct a 1=(listMean a 1).run (localDirect a)) :
  direct a 1=(n : Rat)⁻¹ :=
 eq.trans (averaged hn a v uniformly diagonal id)
theorem priced (D c : Rat) :
  ellDirectCapMean 28 D c a 1=ell D (c * (n : Rat)⁻¹) :=
 averaged hn a v uniformly diagonal (fun x ↦ ell D (c*x))
end A156.OneVisit.PointLaw
end
end
section
noncomputable section
namespace A156.G2.ClipBridge
open A156.Sampling hiding total
open A156.Tail A156.G2.Thinning A156.G2.Lift A156.G2.Consumer
open Candidate.Scheme.A156.ClipMass
def rowMass (E : List Position) (n : Nat) (i : Fin E.length) : Nat→ Rat :=
 C4.binomPMF n (((stratum E[i]).slot : Rat) / (retained E : Rat))
theorem range_eq_total (f : Nat→ Rat) (n : Nat) : C4.sumRange f n=total f n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>rw [C4.sumRange_succ,total,ih]
theorem positive_of_floor {E : List Position} (h : B1.Y1 ≤ retained E) : 0 < retained E :=
  Nat.lt_of_lt_of_le (by decide : 0 < B1.Y1) h
theorem marginal (E : List Position) (hs : 0 < retained E) (n : Nat) (i : Fin E.length)
  (f : Nat→ Rat) :
  MultiExpQ (slotW E) n (fun c ↦ f (c i)) / (retained E : Rat) ^ n =
   total (fun q ↦ rowMass E n i q * f q) (n + 1):=by
 rw [multiExpQ_single_div_eq_binomPMF E hs n i f,range_eq_total]
 rfl
theorem mass_one (E : List Position) (hs : 0 < retained E) (n : Nat) (i : Fin E.length) :
  total (rowMass E n i) (n + 1)=1:=by
 have h:=marginal E hs n i (fun _ ↦ 1)
 have hn:=C4.rat_pow_pos (Rat.natCast_pos.mpr hs) n
 simp only [Rat.mul_one,multiExpQ_const,sumFinNat_slotW_eq_retained,Rat.one_mul] at h
 rw [← h,Rat.div_def,Rat.mul_inv_cancel _ (C4.rat_ne_zero_of_pos hn)]
theorem prefix_le_one (w : Nat→ Rat) (n c : Nat) (hc : c ≤ n)
  (unit : total w n=1) (hn : ∀ j,0 ≤ w j) : total w c ≤ 1:=by
 have rise : ∀ d,total w c ≤ total w (c + d):=by
  intro d
  induction d with
  | zero=>exact Rat.le_refl
  | succ d ih =>
   rw [Nat.add_succ,total]
   have h:=hn (c + d)
   grind
 obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hc
 rw [← unit]
 exact rise d
def baseTarget : Target:=fun _ ↦ ⟨0,by decide⟩
theorem cap_agrees {q c : Nat} (hq : q ≤ c) (β : Accepted.Books) (y : Target) (p : Position) :
    directCapMean c (law β y p) q=direct (law β y p) q:=by
  rw [direct_eq_listMean]
  unfold directCapMean
  apply listMean_length_congr
  intro L hL
  unfold localDirectCap
  rw [List.take_of_length_le (hL.symm ▸ hq : L.length ≤ c)]
end A156.G2.ClipBridge
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop
open A156.Sampling A156.Tail A156.G2.Lift A156.G2.Thinning
open A156.C4 (Owner)
abbrev Row:=Owner→ Rat
abbrev Cost:=Nat→ Row
def bill (w : Row) (a b c : Nat) : Rat :=
 (a : Rat) * w .u16 + (b : Rat) * w .u32 + (c : Rat) * w .u64
def full (w : Row) : Rat :=
 bill w Owner.u16.fullPos Owner.u32.fullPos Owner.u64.fullPos
def missing (E : List Position) (g : Owner):=g.fullPos - population E g
def slotsLost (a b c : Nat):=25*a + 30*b + 36*c
def limit:=B1.Y0 - B1.Y1
theorem constants : limit=54300924 ∧
  slotsLost Owner.u16.fullPos Owner.u32.fullPos Owner.u64.fullPos=B1.Y0:=by
 decide +kernel
def charge (w : Cost) (E : List Position) : Rat :=
 sumFinQ E.length (fun i ↦ w (retained E) (stratum E[i]))
theorem grouped (w : Row) (E : List Position) :
  sumFinQ E.length (fun i ↦ w (stratum E[i])) =
   bill w (population E .u16) (population E .u32) (population E .u64):=by
 induction E with
 | nil=>simp [population,sumFinQ,bill,Rat.zero_mul,Rat.zero_add]
 | cons x xs ih =>
  change sumFinQ (xs.length + 1) _=_
  rw [sumFinQ_cons]
  have h0 : w (stratum (x :: xs)[(0 : Fin (xs.length + 1))])=w (stratum x):=rfl
  have ht : (fun i : Fin xs.length ↦ w (stratum (x :: xs)[i.succ])) =
    fun i ↦ w (stratum xs[i]):=by funext; rfl
  rw [h0,ht,ih]
  simp only [bill,population,List.filter_cons]
  cases stratum x <;> simp [Rat.natCast_add] <;> grind
theorem missing_eq (E : List Position) (nd : E.Nodup) :
  slotsLost (missing E .u16) (missing E .u32) (missing E .u64) + retained E=B1.Y0:=by
 have h (g : Owner) : missing E g + population E g=g.fullPos :=
  Nat.sub_add_cancel (class_bound E nd g)
 have a:=h .u16
 have b:=h .u32
 have c:=h .u64
 rw [retained_eq,← constants.2]
 unfold slotsLost
 omega
theorem charge_add_missing (w : Cost) (E : List Position) (nd : E.Nodup) :
  charge w E + bill (w (retained E)) (missing E .u16) (missing E .u32) (missing E .u64) =
   full (w (retained E)):=by
 have h (g : Owner) : ((population E g : Nat) : Rat) + (missing E g : Rat) =
   (g.fullPos : Rat):=by
  rw [← Rat.natCast_add,Nat.add_comm,missing,Nat.sub_add_cancel (show population E g ≤ g.fullPos from class_bound E nd g)]
 unfold charge
 rw [grouped]
 unfold full bill
 rw [← h,← h,← h]
 grind
def Budget (w : Cost) (cap : Rat) :=
 ∀ d,d ≤ limit→ ∀ a b c,slotsLost a b c=d→
  full (w (B1.Y0-d)) ≤ cap + bill (w (B1.Y0-d)) a b c
theorem fits {w : Cost} {cap : Rat} (ok : Budget w cap) (E : List Position)
    (nd : E.Nodup) (hs : B1.Y1 ≤ retained E) : charge w E ≤ cap:=by
  let d:=slotsLost (missing E .u16) (missing E .u32) (missing E .u64)
  have eq : d + retained E=B1.Y0:=missing_eq E nd
  have h:=ok d (by unfold limit; omega) _ _ _ rfl
  rw [show B1.Y0 - d=retained E by omega,← charge_add_missing w E nd] at h
  exact Rat.add_le_add_right.mp h
end A156.G2.ClipBridge.Pop
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop
open A156.G2.Thinning
def Corner (a b c : Nat) : Prop :=
 b < 5∧c < 25∨a < 6∧c < 5∨a < 36∧b < 6
theorem split_cast (n k : Nat) :
  (n : Rat)=((n % k : Nat) : Rat) + (k : Rat) * ((n / k : Nat) : Rat):=by
 rw [← Rat.natCast_mul,← Rat.natCast_add,Nat.mod_add_div]
theorem cheapest (w : Row) :
  (6 * w .u16 ≤ 5 * w .u32∧36 * w .u16 ≤ 25 * w .u64) ∨
  (5 * w .u32 ≤ 6 * w .u16∧6 * w .u32 ≤ 5 * w .u64) ∨
  (25 * w .u64 ≤ 36 * w .u16∧5 * w .u64 ≤ 6 * w .u32):=by
 grind
theorem minimize (w : Row) (a b c : Nat) :
   ∃ i j k,Corner i j k∧slotsLost i j k=slotsLost a b c∧bill w i j k ≤ bill w a b c:=by
 have scale {p q : Rat} (h : p ≤ q) (n : Nat) :=
   Rat.mul_le_mul_of_nonneg_left h (Rat.natCast_nonneg (a:=n))
 rcases cheapest w with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
 · refine ⟨a + 6*(b/5) + 36*(c/25), b%5, c%25, .inl ⟨by omega, by omega⟩, ?_, ?_⟩
   · unfold slotsLost; omega
   · have u:=scale h1 (b/5)
     have v:=scale h2 (c/25)
     unfold bill
     rw [split_cast b 5,split_cast c 25]
     simp only [Rat.natCast_add,Rat.natCast_mul]
     grind
 · refine ⟨a%6, b + 5*(a/6) + 6*(c/5), c%5, .inr (.inl ⟨by omega, by omega⟩), ?_, ?_⟩
   · unfold slotsLost; omega
   · have u:=scale h1 (a/6)
     have v:=scale h2 (c/5)
     unfold bill
     rw [split_cast a 6,split_cast c 5]
     simp only [Rat.natCast_add,Rat.natCast_mul]
     grind
 · refine ⟨a%36, b%6, c + 25*(a/36) + 5*(b/6), .inr (.inr ⟨by omega, by omega⟩), ?_, ?_⟩
   · unfold slotsLost; omega
   · have u:=scale h1 (a/36)
     have v:=scale h2 (b/6)
     unfold bill
     rw [split_cast a 36,split_cast b 6]
     simp only [Rat.natCast_add,Rat.natCast_mul]
     grind
def Corners (w : Cost) (cap : Rat) :=
 ∀ d,d ≤ limit→ ∀ a b c,slotsLost a b c=d→ Corner a b c→
  full (w (B1.Y0-d)) ≤ cap + bill (w (B1.Y0-d)) a b c
theorem corners_iff (w : Cost) (cap : Rat) : Corners w cap ↔ Budget w cap:=by
 constructor
 · intro h d hd a b c eq
   obtain ⟨i,j,k,ok,weight,price⟩:=minimize (w (B1.Y0-d)) a b c
   exact Rat.le_trans (h d hd i j k (weight.trans eq) ok) (Rat.add_le_add_left.mpr price)
 · exact fun h d hd a b c eq _ ↦ h d hd a b c eq
def blocks (d : Nat):=(d - 25*(d%6) - 36*(d%5)) / 30
theorem residues (a b c : Nat) :
   slotsLost a b c % 6=a % 6∧slotsLost a b c % 5=c % 5 ∧
     blocks (slotsLost a b c)=5*(a/6) + b + 6*(c/5):=by
 have h6 : slotsLost a b c % 6=a % 6:=by
   rw [show slotsLost a b c = a + 6 * (4*a + 5*b + 6*c) by unfold slotsLost; omega,
     Nat.add_mul_mod_self_left]
 have h5 : slotsLost a b c % 5=c % 5:=by
   rw [show slotsLost a b c = c + 5 * (5*a + 6*b + 7*c) by unfold slotsLost; omega,
     Nat.add_mul_mod_self_left]
 refine ⟨h6,h5,?_⟩
 rw [blocks,h6,h5,slotsLost]
 omega
def decode (d : Nat) (i : Fin 12) : Nat × Nat × Nat :=
 if i.val < 5 then
  let r:=blocks d - 6*i.val
  (d%6 + 6*(r/5),r%5,d%5 + 5*i.val)
 else if i.val=5 then
  (d%6,blocks d,d%5)
 else
  let r:=blocks d - 5*(i.val-6)
  (d%6 + 6*(i.val-6),r%6,d%5 + 5*(r/6))
theorem covers (a b c : Nat) (h : Corner a b c) :
   ∃ i : Fin 12,decode (slotsLost a b c) i=(a,b,c):=by
 obtain ⟨r6,r5,eq⟩:=residues a b c
 rcases h with ⟨hb,hc⟩ | ⟨ha,hc⟩ | ⟨ha,hb⟩
 · refine ⟨⟨c/5, by omega⟩, ?_⟩
   simp only [decode,if_pos (show c/5 < 5 by omega),eq,r6,r5,Prod.mk.injEq]
   omega
 · refine ⟨⟨5, by decide⟩, ?_⟩
   simp only [decode,if_neg (show ¬5 < 5 by decide),if_true,eq,r6,r5,Prod.mk.injEq]
   omega
 · refine ⟨⟨a/6+6, by omega⟩, ?_⟩
   simp only [decode, if_neg (show ¬a/6+6 < 5 by omega),
     if_neg (show ¬a/6+6=5 by omega),eq,r6,r5,Prod.mk.injEq]
   omega
def Twelve (w : Cost) (cap : Rat) :=
 ∀ d,d ≤ limit→ ∀ i : Fin 12,
  let u:=decode d i
  slotsLost u.1 u.2.1 u.2.2=d→
   full (w (B1.Y0-d)) ≤ cap + bill (w (B1.Y0-d)) u.1 u.2.1 u.2.2
theorem twelve_iff (w : Cost) (cap : Rat) : Twelve w cap ↔ Budget w cap:=by
 constructor
 · intro h
   apply (corners_iff w cap).mp
   intro d hd a b c e ok
   obtain ⟨i,hi⟩:=covers a b c ok
   rw [e] at hi
   have v:=h d hd i
   rw [hi] at v
   exact v e
 · intro h d hd i
   exact h d hd _ _ _
end A156.G2.ClipBridge.Pop
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop
open A156.G2.Thinning
open A156.C4 (Owner)
theorem between {a b x y l r t : Rat} (left : l ≤ t) (right : t ≤ r)
    (hl : a + l*b ≤ x + l*y) (hr : a + r*b ≤ x + r*y) : a + t*b ≤ x + t*y:=by
  by_cases h : b ≤ y
  · have := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ t-l by grind)
    grind
  · have := Rat.mul_le_mul_of_nonneg_left (show y ≤ b by grind) (show 0 ≤ r-t by grind)
    grind
def line (u v : Row) (t : Rat) : Row:=fun g ↦ u g + t * v g
theorem full_line (u v : Row) (t : Rat) : full (line u v t)=full u + t * full v:=by
 unfold full bill line
 grind
def Endpoint (u v : Row) (price cap t : Rat) :=
 (∀ g : Owner,(g.slot : Rat) * price ≤ line u v t g) ∧
  full (line u v t) ≤ cap + t * price
theorem interval {u v : Row} {price cap l r t : Rat} (left : l ≤ t) (right : t ≤ r)
    (lo : Endpoint u v price cap l) (hi : Endpoint u v price cap r) :
    Endpoint u v price cap t:=by
  obtain ⟨ml,fl⟩:=lo
  obtain ⟨mr,fr⟩:=hi
  constructor
  · intro g
    have h:=between (a:=(g.slot : Rat)*price) (b:=0) (x:=u g) (y:=v g)
      left right (by simpa only [line, Rat.mul_zero, Rat.add_zero] using ml g)
        (by simpa only [line,Rat.mul_zero,Rat.add_zero] using mr g)
    simpa only [line,Rat.mul_zero,Rat.add_zero] using h
  · rw [full_line] at fl fr ⊢
    exact between left right fl fr
theorem slot_floor {w : Row} {price : Rat} (h : ∀ g : Owner,(g.slot : Rat)*price ≤ w g)
    (a b c : Nat) : (slotsLost a b c : Rat) * price ≤ bill w a b c:=by
  have ha:=Rat.mul_le_mul_of_nonneg_left (h .u16) (Rat.natCast_nonneg (a:=a))
  have hb:=Rat.mul_le_mul_of_nonneg_left (h .u32) (Rat.natCast_nonneg (a:=b))
  have hc:=Rat.mul_le_mul_of_nonneg_left (h .u64) (Rat.natCast_nonneg (a:=c))
  simp only [Owner.slot] at ha hb hc
  simp only [slotsLost,bill,Rat.natCast_add,Rat.natCast_mul]
  grind
theorem residual_mono {w z : Row} (h : ∀ g,w g ≤ z g) (a b c : Nat)
    (ha : a ≤ Owner.u16.fullPos) (hb : b ≤ Owner.u32.fullPos) (hc : c ≤ Owner.u64.fullPos)
    {cap : Rat} (hz : full z ≤ cap + bill z a b c) : full w ≤ cap + bill w a b c:=by
  have step (g : Owner) (n : Nat) (hn : n ≤ g.fullPos) :
      ((g.fullPos : Rat) - (n : Rat)) * w g ≤ ((g.fullPos : Rat) - (n : Rat)) * z g :=
    Rat.mul_le_mul_of_nonneg_left (h g) (by have:=Rat.natCast_le_natCast.mpr hn; grind)
  have s:=step .u16 a ha
  have t:=step .u32 b hb
  have u:=step .u64 c hc
  unfold full bill at hz ⊢
  grind
structure Segment where
 lo : Nat
 hi : Nat
 base : Row
 slope : Row
 price : Rat
def Segment.valid (seg : Segment) (w : Cost) (cap : Rat) :=
 Endpoint seg.base seg.slope seg.price cap seg.lo ∧
 Endpoint seg.base seg.slope seg.price cap seg.hi ∧
 ∀ d,seg.lo ≤ d→ d ≤ seg.hi→ ∀ g,
  w (B1.Y0-d) g ≤ line seg.base seg.slope d g
def Envelope (w : Cost) (cap : Rat) :=
 ∃ cells : List Segment,(∀ seg ∈ cells,seg.valid w cap) ∧
  ∀ d,d ≤ limit→ ∃ seg ∈ cells,seg.lo ≤ d∧d ≤ seg.hi
theorem affine_budget {w : Cost} {cap : Rat} (ok : Envelope w cap) : Budget w cap:=by
  obtain ⟨cells,valid,cover⟩:=ok
  intro d hd a b c eq
  obtain ⟨seg,mem,hl,hr⟩:=cover d hd
  obtain ⟨L,R,up⟩:=valid seg mem
  obtain ⟨floor,top⟩:=interval (Rat.natCast_le_natCast.mpr hl)
    (Rat.natCast_le_natCast.mpr hr) L R
  have paid:=slot_floor floor a b c
  rw [eq] at paid
  have enough:=Rat.le_trans top (Rat.add_le_add_left.mpr paid)
  rw [constants.1] at hd
  unfold slotsLost at eq
  exact residual_mono (up d hl hr) a b c (by rw [Owner.fullPos]; omega)
    (by rw [Owner.fullPos]; omega) (by rw [Owner.fullPos]; omega) enough
theorem one_line {w : Cost} {cap : Rat} (u v : Row) (p : Rat)
    (start : Endpoint u v p cap 0) (finish : Endpoint u v p cap limit)
    (up : ∀ d,d ≤ limit→ ∀ g,w (B1.Y0-d) g ≤ line u v d g) :
    Budget w cap:=by
  apply affine_budget
  let seg : Segment:=⟨0,limit,u,v,p⟩
  refine ⟨[seg],?_,fun d hd ↦ ⟨seg,List.mem_cons_self,Nat.zero_le d,hd⟩⟩
  intro s h
  rw [List.mem_singleton] at h
  subst s
  exact ⟨start,finish,fun d _ h ↦ up d h⟩
end A156.G2.ClipBridge.Pop
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop
open A156.Sampling A156.Tail A156.G2.Thinning
open A156.C4 (Owner)
theorem position_at (g : Owner) (n : Nat) (h : n < g.fullPos) :
   ∃ p : Position,stratum p=g∧index p=n:=by
 let k:=n / 262144
 let x : Fin 512:=⟨(n % 262144)/512,by omega⟩
 let y : Fin 512:=⟨(n % 262144)%512,by omega⟩
 have low : k*262144 + x.val*512 + y.val=n:=by unfold k x y; dsimp; omega
 cases g with
 | u16 =>
   rw [Owner.fullPos] at h
   have hk : k/312 < 960:=by unfold k; omega
   refine ⟨⟨x,⟨k/312,by omega⟩,y,⟨k%312,by omega⟩⟩,?_,?_⟩
   · simp [stratum,hk,Nat.mod_lt _ (by decide : 0 < 312)]
   · simp only [A156.Tail.index, if_pos hk, if_pos (Nat.mod_lt _ (by decide : 0 < 312))]
     rw [show k/312*312+k%312=k by omega]
     exact low
 | u32 =>
   rw [Owner.fullPos] at h
   by_cases he : k < 96000
   · have hk : k/100 < 960 := by omega
     have hn : ¬312 + k%100 < 312:=by omega
     refine ⟨⟨x,⟨k/100,by omega⟩,y,⟨312+k%100,by omega⟩⟩,?_,?_⟩
     · simp [stratum,hk,hn]
     · simp only [A156.Tail.index,if_pos hk,if_neg hn]
       rw [show k/100*100+(312+k%100-312)=k by omega]
       exact low
   · have hk : 960+(k-96000)/312 < 992 := by unfold k; omega
     have hn : ¬960+(k-96000)/312 < 960:=by omega
     have hl : (k-96000)%312 < 312:=by omega
     refine ⟨⟨x,⟨960+(k-96000)/312,hk⟩,y,⟨(k-96000)%312,by omega⟩⟩,?_,?_⟩
     · simp [stratum,hn,hl]
     · simp only [A156.Tail.index,if_neg hn,if_pos hl]
       rw [show 96000+(960+(k-96000)/312-960)*312+(k-96000)%312=k by omega]
       exact low
 | u64 =>
   rw [Owner.fullPos] at h
   have hk : 960+k/100 < 992:=by unfold k; omega
   have hn : ¬960+k/100 < 960:=by omega
   have hl : ¬312+k%100 < 312:=by omega
   refine ⟨⟨x,⟨960+k/100,hk⟩,y,⟨312+k%100,by omega⟩⟩,?_,?_⟩
   · simp [stratum,hn,hl]
   · simp only [A156.Tail.index,if_neg hn,if_neg hl]
     rw [show (960+k/100-960)*100+(312+k%100-312)=k by omega]
     exact low
theorem class_list (g : Owner) (n : Nat) (h : n ≤ g.fullPos) :
   ∃ xs : List Position,xs.Nodup∧xs.length=n∧(∀ p ∈ xs,stratum p=g):=by
 have atIndex (i : Fin n):=position_at g i.val (Nat.lt_of_lt_of_le i.isLt h)
 let f:=fun i ↦ (atIndex i).choose
 have spec (i : Fin n) : stratum (f i)=g∧index (f i)=i.val:=(atIndex i).choose_spec
 refine ⟨(List.finRange n).map f,?_,by rw [List.length_map,List.length_finRange],?_⟩
 · apply List.pairwise_map.mpr
   refine List.Pairwise.imp ?_ (List.nodup_finRange n)
   intro i j ne eq
   apply ne
   apply Fin.ext
   rw [← (spec i).2,← (spec j).2,eq]
 · intro p hp
   obtain ⟨i,_,rfl⟩:=List.mem_map.mp hp
   exact (spec i).1
theorem population_append (xs ys : List Position) (g : Owner) :
  population (xs ++ ys) g=population xs g + population ys g:=by
 rw [population,List.filter_append,List.length_append]
 rfl
theorem population_class (xs : List Position) (g : Owner) (h : ∀ p ∈ xs,stratum p=g)
   (f : Owner) : population xs f=if g=f then xs.length else 0:=by
 unfold population
 by_cases same : g=f
 · rw [if_pos same,List.filter_eq_self.mpr (fun p hp ↦ by simp [h p hp,same])]
 · rw [if_neg same, List.filter_eq_nil_iff.mpr (fun p hp ↦ by simp [h p hp, same])]
   rfl
theorem realize (a b c : Nat) (ha : a ≤ Owner.u16.fullPos) (hb : b ≤ Owner.u32.fullPos)
   (hc : c ≤ Owner.u64.fullPos) :
   ∃ E : List Position,E.Nodup∧missing E .u16=a∧missing E .u32=b∧missing E .u64=c:=by
 obtain ⟨x,nx,lx,hx⟩:=class_list .u16 (Owner.u16.fullPos-a) (Nat.sub_le _ _)
 obtain ⟨y,ny,ly,hy⟩:=class_list .u32 (Owner.u32.fullPos-b) (Nat.sub_le _ _)
 obtain ⟨z,nz,lz,hz⟩:=class_list .u64 (Owner.u64.fullPos-c) (Nat.sub_le _ _)
 refine ⟨x ++ (y ++ z),?_,?_⟩
 · refine List.nodup_append.mpr ⟨nx,List.nodup_append.mpr ⟨ny,nz,?_⟩,?_⟩
   · intro p hp q hq eq
     subst q
     exact absurd ((hy p hp).symm.trans (hz p hq)) (by decide)
   · intro p hp q hq eq
     subst q
     rcases List.mem_append.mp hq with hi | hi
     · exact absurd ((hx p hp).symm.trans (hy p hi)) (by decide)
     · exact absurd ((hx p hp).symm.trans (hz p hi)) (by decide)
 · simp [missing,population_append,population_class x _ hx,population_class y _ hy,
     population_class z _ hz,lx,ly,lz]
   omega
def Lists (w : Cost) (cap : Rat) :=
 ∀ E : List Position,E.Nodup→ B1.Y1 ≤ retained E→ charge w E ≤ cap
theorem budget_iff (w : Cost) (cap : Rat) : Budget w cap ↔ Lists w cap:=by
 refine ⟨fun h ↦ fits h,?_⟩
 intro ok d hd a b c eq
 have small : slotsLost a b c ≤ 54300924:=by rw [eq,← constants.1]; exact hd
 unfold slotsLost at small
 obtain ⟨E,nd,hx,hy,hz⟩ := realize a b c (by rw [Owner.fullPos]; omega)
   (by rw [Owner.fullPos]; omega) (by rw [Owner.fullPos]; omega)
 have val:=missing_eq E nd
 rw [hx,hy,hz,eq] at val
 have pos : B1.Y1 ≤ B1.Y0:=by decide
 have h:=ok E nd (by unfold limit at hd; omega)
 have book:=charge_add_missing w E nd
 rw [hx,hy,hz] at book
 rw [show B1.Y0-d=retained E by omega,← book]
 exact Rat.add_le_add_right.mpr h
theorem finite_exact (w : Cost) (cap : Rat) : Twelve w cap ↔ Lists w cap :=
 (twelve_iff w cap).trans (budget_iff w cap)
end A156.G2.ClipBridge.Pop
end
end
section
noncomputable section
namespace A156.G2.ClipBridge
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.C4Gates A156.G2.Thinning A156.G2.Lift A156.G2.Consumer
open Candidate.Scheme.A156.ClipMean Candidate.Scheme.A156.ClipMargin
def marginPart (branch : Rat→ Rat→ Rat→ Rat) (p : Position) (q : Nat) : Rat :=
 let a:=law frozenBooks baseTarget p
 (listMean a q).run (fun L ↦ branch Frozen.margin (a150Weight p) (localDirect a L))
theorem margin_split (p : Position) (q : Nat) (hq : q ≤ 28) :
  ellDirectCapMean 28 Frozen.margin (a150Weight p) (law frozenBooks baseTarget p) q =
   marginPart small p q + marginPart large p q:=by
 let a:=law frozenBooks baseTarget p
 let m:=listMean a q
 have parts:=split_mean m.run m.add Frozen.margin (a150Weight p) (localDirect a)
 refine Eq.trans ?_ parts
 unfold ellDirectCapMean
 apply listMean_length_congr
 intro L hL
 unfold localDirectCap
 rw [List.take_of_length_le (hL.symm ▸ hq : L.length ≤ 28)]
 rfl
def marginTable (E : List Position) : Rat :=
 sumFinQ E.length fun i ↦
  row (rowMass E B1.N i) (fun q ↦ marginPart small E[i] q + marginPart large E[i] q)
def marginCharge (y : Target) (E : List Position) : Rat :=
 sumFinQ E.length fun i ↦
  MultiExpQ (slotW E) B1.N (fun c ↦
   ellDirectCapMean 28 Frozen.margin (a150Weight E[i]) (law frozenBooks y E[i]) (c i)) /
   (retained E : Rat) ^ B1.N
theorem margin_exact (y : Target) (E : List Position) (hs : B1.Y1 ≤ retained E) :
  marginCharge y E=marginTable E:=by
 apply sumFinQ_congr
 intro i
 let a:=law frozenBooks baseTarget E[i]
 let f:=ellDirectCapMean 28 Frozen.margin (a150Weight E[i]) a
 have hpos:=positive_of_floor hs
 rw [carry_irrelevant frozenBooks y baseTarget E[i],marginal E hpos B1.N i f]
 exact compress_mean (rowMass E B1.N i) f (marginPart small E[i]) (marginPart large E[i])
  (mass_one E hpos B1.N i) (ellDirectCapMean_zero 28 frozen_margin_pos _ a)
  (fun _ h ↦ ellDirectCapMean_plateau 28 _ _ a h) (fun q _ h ↦ margin_split E[i] q h)
theorem margin_iff :
   (∀ (y : Target) (E : List Position),E.Nodup→ B1.Y1 ≤ retained E→
     marginCharge y E ≤ 17210 / 100000) ↔
   (∀ E : List Position,E.Nodup→ B1.Y1 ≤ retained E→ marginTable E ≤ 17210 / 100000):=by
 constructor
 · intro h E nd hs
   rw [← margin_exact baseTarget E hs]
   exact h baseTarget E nd hs
 · intro h y E nd hs
   rw [margin_exact y E hs]
   exact h E nd hs
end A156.G2.ClipBridge
end
end
section
noncomputable section
namespace A156.G2.ClipBridge
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.C4Gates A156.G2.Thinning A156.G2.Lift A156.G2.Consumer
open Candidate.Scheme.A156.ClipMass Candidate.Scheme.A156.ClipMean
def meanTable (E : List Position) : Rat :=
 sumFinQ E.length fun i ↦
  a150Weight E[i] * row (rowMass E B1.N i) (direct (law frozenBooks baseTarget E[i]))
def meanCharge (y : Target) (E : List Position) : Rat :=
 sumFinQ E.length fun i ↦
  a150Weight E[i] *
   (MultiExpQ (slotW E) B1.N (fun c ↦ directCapMean 28 (law frozenBooks y E[i]) (c i)) /
    (retained E : Rat) ^ B1.N)
theorem cap_row (E : List Position) (hs : 0 < retained E) (i : Fin E.length) (y : Target) :
   MultiExpQ (slotW E) B1.N (fun c ↦ directCapMean 28 (law frozenBooks y E[i]) (c i)) /
       (retained E : Rat) ^ B1.N =
     row (rowMass E B1.N i) (direct (law frozenBooks baseTarget E[i])):=by
 let a:=law frozenBooks baseTarget E[i]
 rw [carry_irrelevant frozenBooks y baseTarget E[i],
   marginal E hs B1.N i (directCapMean 28 a)]
 rw [compress _ _ (by decide) (mass_one E hs B1.N i) (directCapMean_zero 28 a)
   (fun _ h ↦ directCapMean_plateau 28 a h)]
 unfold row a
 rw [cap_agrees (Nat.le_refl 28)]
 apply congrArg (· + _)
 unfold spanSum
 apply agree
 intro k hk
 dsimp only
 rw [cap_agrees (by omega : 1 + k ≤ 28)]
theorem mean_exact (y : Target) (E : List Position) (hs : B1.Y1 ≤ retained E) :
   meanCharge y E=meanTable E:=by
 apply sumFinQ_congr
 intro i
 exact congrArg (a150Weight E[i] * ·) (cap_row E (positive_of_floor hs) i y)
theorem capMean_iff :
   (∀ (y : Target) (E : List Position),E.Nodup→ B1.Y1 ≤ retained E→
     meanCharge y E ≤ Frozen.capMean) ↔
   (∀ E : List Position,E.Nodup→ B1.Y1 ≤ retained E→ meanTable E ≤ Frozen.capMean):=by
 constructor
 · intro h E nd hs
   rw [← mean_exact baseTarget E hs]
   exact h baseTarget E nd hs
 · intro h y E nd hs
   rw [mean_exact y E hs]
   exact h E nd hs
end A156.G2.ClipBridge
end
end
section
noncomputable section
namespace A156.G2.ClipBridge
open A156.Sampling hiding total
open A156.Tail A156.C4Gates A156.G2.Thinning A156.G2.Lift A156.G2.Consumer
open Candidate.Scheme.A156.ClipTail
def highCharge (y : Target) (E : List Position) : Rat :=
 sumFinQ E.length fun i ↦
  a150Weight E[i] *
   (MultiExpQ (slotW E) B1.N (fun c ↦
    direct (law frozenBooks y E[i]) (c i) - directCapMean 28 (law frozenBooks y E[i]) (c i)) /
    (retained E : Rat) ^ B1.N)
def tailTable (E : List Position) : Rat :=
 sumFinQ E.length fun i ↦
  a150Weight E[i] * tail (rowMass E B1.N i) (direct (law frozenBooks baseTarget E[i])) B1.N
theorem high_exact (y : Target) (E : List Position) (hs : B1.Y1 ≤ retained E) :
   highCharge y E=tailTable E:=by
 apply sumFinQ_congr
 intro i
 let a:=law frozenBooks baseTarget E[i]
 rw [carry_irrelevant frozenBooks y baseTarget E[i],
   marginal E (positive_of_floor hs) B1.N i (fun q ↦ direct a q - directCapMean 28 a q)]
 exact congrArg (a150Weight E[i] * ·)
   (reduction (rowMass E B1.N i) (direct a) (directCapMean 28 a) (by decide : 28 ≤ B1.N)
     (fun _ h ↦ cap_agrees h frozenBooks baseTarget E[i])
     (fun _ h ↦ directCapMean_plateau 28 a h))
theorem high_iff :
   (∀ (y : Target) (E : List Position),E.Nodup→ B1.Y1 ≤ retained E→
     highCharge y E ≤ Frozen.loss) ↔
   (∀ E : List Position,E.Nodup→ B1.Y1 ≤ retained E→ tailTable E ≤ Frozen.loss):=by
 constructor
 · intro h E nd hs
   rw [← high_exact baseTarget E hs]
   exact h baseTarget E nd hs
 · intro h y E nd hs
   rw [high_exact y E hs]
   exact h E nd hs
end A156.G2.ClipBridge
end
end
section
noncomputable section
namespace A156.G2.ClipBridge
open A156.Sampling A156.Tail A156.C4Gates A156.G2.Thinning A156.G2.Consumer
theorem ratio_nonneg (m n : Nat) : (0 : Rat) ≤ (m : Rat) / (n : Rat):=by
 by_cases h : n=0
 · rw [h,Rat.div_def,show ((0 : Nat) : Rat)=0 from rfl,Rat.inv_zero,Rat.mul_zero]
   exact Rat.le_refl
 · have hpos : (0 : Rat) < (n : Rat):=Rat.natCast_pos.mpr (Nat.pos_of_ne_zero h)
   rw [Rat.div_def]
   exact Rat.mul_nonneg Rat.natCast_nonneg (C4.rat_inv_nonneg_of_pos hpos)
theorem loss_nonneg : 0 ≤ Frozen.loss:=by
 unfold Frozen.loss
 exact ratio_nonneg _ _
end A156.G2.ClipBridge
end
end
section
noncomputable section
namespace A156.G2.ClipBridge.Pop
open A156.Sampling hiding total
open A156.Tail hiding row
open A156.G2.Thinning A156.G2.Lift A156.G2.Consumer A156.C4Gates
open A156.C4 (Owner)
open Candidate.Scheme.A156.ClipMass Candidate.Scheme.A156.ClipMean
open Candidate.Scheme.A156.ClipMargin Candidate.Scheme.A156.ClipTail
structure Profile where
 mean : Owner→ Nat→ Rat
 margin : Owner→ Nat→ Rat
 cutoff : Owner→ Nat
 excess : Owner→ Nat→ Rat
 floor : Owner→ Rat
def factor (g : Owner):=Frozen.z * (g.slot : Rat) / (C4.Y0 : Rat)
def mass (y : Nat) (g : Owner):=C4.binomPMF B1.N ((g.slot : Rat) / (y : Rat))
theorem factor_eq (p : Position) : factor (stratum p)=a150Weight p:=by
 rw [factor,(shape_slot p).1]
 rfl
def meanPrice (b : Profile) : Cost :=
 fun y g ↦ factor g * row (mass y g) (b.mean g)
def marginPrice (b : Profile) : Cost :=
 fun y g ↦ row (mass y g) (b.margin g)
def excessPrice (b : Profile) : Cost:=fun y g ↦
 let w:=mass y g
 factor g * (spanSum (fun q ↦ w q * b.excess g q) 29 (b.cutoff g) +
  (1 - total w (b.cutoff g)) * (1 - b.floor g))
def marginLimit : Rat:=17210 / 100000
def Prices (test : Cost→ Rat→ Prop) (b : Profile) :=
 test (meanPrice b) Frozen.capMean∧test (marginPrice b) marginLimit ∧
  test (excessPrice b) Frozen.loss
end A156.G2.ClipBridge.Pop
end
end
section
noncomputable section
namespace A156.OneVisit
open A156.Partition A156.Sampling A156.Tail A156.C4Gates A156.G2.Lift
open scoped Classical
def card (p : Position):=owners p * (2^44 * (3264 * (52^12 * 78)))
def listing (p : Position) : Enumeration (Local p) (card p) :=
 together (Sampling.base (owners p)) (together (Sampling.base (2^44))
  (together (Sampling.base 3264) (together (Sampling.base (52^12)) (Sampling.base 78))))
theorem nonzero (p : Position) : 0 < card p∧0 < count p:=by
 have h : 0 < card p * count p:=positive p
 exact ⟨Nat.pos_of_mul_pos_right h,Nat.pos_of_mul_pos_left h⟩
def value (p : Position) (i : Fin (card p)):=observed (atPos p ((listing p).read i))
def unit (p : Position):=(card p : Rat)⁻¹
def first (p : Position) (i : Fin (total p)) : Fin (card p) :=
 (splitPair (m:=card p) (n:=count p) i).1
theorem read (y : Target) (p : Position) (i : Fin (total p)) :
  observed (readDraw (visit y p i))=value p (first p i):=by
 have step : readDraw (visit y p i)=atPos p ((allIndices p).read i).1 :=
  read_nth y (atPos p ((allIndices p).read i).1) ((allIndices p).read i).2
 exact congrArg observed step
theorem run (y : Target) (p : Position) (f : Mark→ Rat) :
  (law frozenBooks y p).run f =
   (uniform (card p) (nonzero p).1).run (fun i ↦ f (value p i)):=by
 have a:=(uniform (total p) (positive p)).cong
  (f:=fun i ↦ f (observed (readDraw (visit y p i))))
  (g:=fun i ↦ f (value p (first p i)))
  (fun i ↦ congrArg f (read y p i))
 exact a.trans (left_uniform (nonzero p).1 (nonzero p).2 (fun i ↦ f (value p i)))
theorem successful (p : Position) (i j : Fin (card p)) :
   Direct (single (value p i)) (value p j) ↔ j=i:=by
 rw [value,value,iff_eq]
 constructor
 · intro e
   have c:=congrArg (listing p).write e
   rw [Enumeration.write_read,Enumeration.write_read] at c
   exact c.symm
 · rintro rfl
   rfl
end A156.OneVisit
end
end
section
noncomputable section
namespace A156.OneVisit
open A156.Partition A156.Sampling A156.Tail A156.C4Gates A156.G2.Lift
theorem exact_direct (y : Target) (p : Position) :
  direct (law frozenBooks y p) 1=(card p : Rat)⁻¹ :=
 @PointLaw.direct_price (card p) (nonzero p).1 (law frozenBooks y p) (value p)
  (run y p) (successful p) (direct_eq_listMean frozenBooks y p 1)
theorem exact_price (y : Target) (p : Position) (D c : Rat) :
  ellDirectCapMean 28 D c (law frozenBooks y p) 1=ell D (c * (card p : Rat)⁻¹) :=
 @PointLaw.priced (card p) (nonzero p).1 (law frozenBooks y p) (value p)
  (run y p) (successful p) D c
end A156.OneVisit
end
end
section
noncomputable section
namespace A156.OneVisit
open A156.Partition A156.Sampling A156.Tail A156.C4Gates A156.G2.Lift
open scoped Classical
theorem copy {q : Nat} (H : Tape q) (t : Mark) (j : Fin q) (eq : H j=t) :
    Direct H t:=by
  subst t
  refine ⟨fun _ ↦ ⟨j,rfl,Nat.le_refl _⟩,?_,?_⟩
  · exact fun _ _ ↦ .inr ⟨j,rfl,rfl,Nat.le_refl _⟩
  · exact fun _ _ ↦ .inr ⟨j,rfl,Nat.le_refl _⟩
theorem value_eq (p : Position) (i j : Fin (card p)) : value p j=value p i ↔ j=i:=by
 constructor
 · intro h
   exact (successful p i j).mp (by rw [h]; exact self _)
 · rintro rfl
   rfl
theorem unit_atom (y : Target) (p : Position) (i : Fin (card p)) :
   (law frozenBooks y p).prob (· = value p i)=unit p:=by
 have f:=run y p (fun t ↦ ind (t=value p i))
 have h:=(uniform (card p) (nonzero p).1).cong
   (f:=fun j ↦ ind (value p j=value p i)) (g:=fun j ↦ ind (j=i))
   (fun j ↦ congrArg ind (propext (value_eq p i j)))
 exact f.trans (h.trans (atom (nonzero p).1 i))
theorem complement (a : Mean Mark) (t : Mark) :
   a.prob (· ≠ t)=1 - a.prob (· = t):=by
 have h : a.prob (· ≠ t) + a.prob (· = t)=1:=by
   rw [Mean.prob,Mean.prob,← a.add,← a.const 1]
   apply a.cong
   intro x
   by_cases e : x=t <;> simp [ind,e,Rat.zero_add,Rat.add_zero]
 grind
def missing {q : Nat} (t : Mark) (H : Tape q):=FiniteSieve.Inside (· ≠ t) H
def rest (a : Mean Mark) (q : Nat) :=
 a.run (fun t ↦ (a.iid q).prob (fun H ↦ missing t H∧Direct H t))
theorem point {q : Nat} (t : Mark) (H : Tape q) :
    ind (Direct H t) + ind (missing t H)=1 + ind (missing t H∧Direct H t):=by
  by_cases m : missing t H
  · simp only [m,true_and,ind,if_true]
    exact Rat.add_comm _ _
  · have j : ∃ i,H i=t:=by
      apply Classical.byContradiction
      intro no
      exact m (fun i e ↦ no ⟨i,e⟩)
    obtain ⟨i,e⟩:=j
    simp [m,copy H t i e,ind]
theorem separated (a : Mean Mark) (q : Nat) :
   direct a q + a.run (fun t ↦ (a.prob (· ≠ t))^q)=1 + rest a q:=by
 unfold rest
 change a.run (fun t ↦ (a.iid q).prob (fun H ↦ Direct H t)) + _=_
 rw [← a.add,← a.const 1,← a.add]
 apply a.cong
 intro t
 rw [← FiniteSieve.inside_mass,Mean.prob,Mean.prob,Mean.prob,← Mean.add,
   ← (a.iid q).const 1,← Mean.add]
 exact (a.iid q).cong (point t)
theorem split (y : Target) (p : Position) (q : Nat) :
   direct (law frozenBooks y p) q =
     1 - (1 - unit p)^q + rest (law frozenBooks y p) q:=by
 have h:=separated (law frozenBooks y p) q
 have a:=run y p (fun t ↦ ((law frozenBooks y p).prob (· ≠ t))^q)
 simp only [complement,unit_atom,Mean.const] at a
 simp only [complement] at h
 rw [a] at h
 grind
theorem lower (y : Target) (p : Position) (q : Nat) :
  1 - (1 - unit p)^q ≤ direct (law frozenBooks y p) q:=by
 rw [split]
 have nr : 0 ≤ rest (law frozenBooks y p) q:=by
  let a:=law frozenBooks y p
  rw [rest,← a.const 0]
  exact a.mono (fun t ↦ (a.iid q).nonneg _)
 grind
end A156.OneVisit
end
end
section
noncomputable section
namespace A156.OneVisit.Subsets
open A156.Partition A156.Sampling A156.Tail A156.C4Gates A156.G2.Lift
open A156.SubsetFold
open A156.C4 (ratSum)
open scoped Classical
theorem cast_sum {A : Type} (xs : List A) (f : A→ Nat) (c : Rat) :
    ratSum (xs.map (fun x ↦ c * (f x : Rat)))=c * (SubsetFold.sum xs f : Rat):=by
  induction xs with
  | nil=>simp [SubsetFold.sum,ratSum,Rat.mul_zero]
  | cons a xs ih =>
    simp only [SubsetFold.sum,List.map_cons,List.sum_cons,ratSum,
      Rat.natCast_add,Rat.mul_add] at ih ⊢
    rw [ih]
def book (p : Position):=(List.finRange (card p)).map (value p)
theorem size (p : Position) : (book p).length=card p:=by simp [book]
theorem distinct (p : Position) : (book p).Nodup:=by
 rw [book,List.Nodup,List.pairwise_map]
 apply List.Pairwise.imp _ (List.nodup_finRange _)
 exact fun {i j} ne h ↦ ne ((value_eq p j i).mp h)
theorem mean_book (y : Target) (p : Position) (f : Mark→ Rat) :
  (law frozenBooks y p).run f=unit p * ratSum ((book p).map f):=by
 rw [run,book,List.map_map]
 rfl
theorem average (y : Target) (p : Position) (q : Nat) (F : List Mark→ Nat) (c : Rat) :
  (listMean (law frozenBooks y p) q).run (fun L ↦ c * (F L : Rat)) =
   c * (unit p)^q * (draws (book p) q F : Rat):=by
 induction q generalizing F with
 | zero=>simp [listMean,Mean.point,draws,Rat.pow_zero,Rat.mul_one]
 | succ q ih =>
  let a:=law frozenBooks y p
  change a.run (fun x ↦ (listMean a q).run (fun L ↦ c * (F (x :: L) : Rat)))=_
  have e (x : Mark):=ih (fun L ↦ F (x :: L))
  unfold a
  simp only [e]
  rw [mean_book,cast_sum (book p) (fun x ↦ draws (book p) q (fun L ↦ F (x :: L))),
   Rat.pow_succ,draws]
  grind
theorem folded (y : Target) (p : Position) (q : Nat) (F : List Mark→ Nat)
  (h : Stable F) (c : Rat) :
  (listMean (law frozenBooks y p) q).run (fun L ↦ c * (F L : Rat)) =
   c * (unit p)^q * (compressed (book p) q F : Rat):=by
 rw [average,exact_count _ _ _ h]
end A156.OneVisit.Subsets
end
end
section
noncomputable section
namespace A156.OneVisit.Subsets
open A156.Partition A156.Sampling A156.Tail A156.C4Gates A156.G2.Lift
open A156.SubsetFold
open scoped Classical
theorem incl {L R : List Mark} (h : ∀ a,a ∈ L→ a ∈ R) :
    Included (ofList L) (ofList R):=by
  intro i
  obtain ⟨j,e⟩:=List.mem_iff_get.mp (h _ (L.get_mem i))
  exact ⟨j,e.symm⟩
theorem same {L R : List Mark} (h : ∀ a,a ∈ L ↔ a ∈ R) (t : Mark) :
    Direct (ofList L) t ↔ Direct (ofList R) t :=
  ⟨direct_included _ _ t (incl (fun a ↦ (h a).mp)),
   direct_included _ _ t (incl (fun a ↦ (h a).mpr))⟩
def accepted (p : Position) (L : List Mark) :=
 SubsetFold.sum (book p) (fun t ↦ if Direct (ofList L) t then 1 else 0)
theorem stable (p : Position) : Stable (accepted p):=by
 intro L R h
 unfold accepted
 simp only [fun t ↦ same h t]
theorem local_count (y : Target) (p : Position) (L : List Mark) :
  localDirect (law frozenBooks y p) L=unit p * (accepted p L : Rat):=by
 rw [localDirect,Mean.prob,mean_book,accepted]
 have eq (t : Mark) : ind (Direct (ofList L) t) =
   1 * ((if Direct (ofList L) t then 1 else 0 : Nat) : Rat):=by
  by_cases h : Direct (ofList L) t <;> simp [ind,h]
 simp only [eq]
 rw [cast_sum (book p) (fun t ↦ if Direct (ofList L) t then 1 else 0) 1,Rat.one_mul]
def directRow (p : Position) (q : Nat) :=
 unit p * (unit p)^q * (compressed (book p) q (accepted p) : Rat)
theorem direct_eq (y : Target) (p : Position) (q : Nat) :
  direct (law frozenBooks y p) q=directRow p q:=by
 rw [direct_eq_listMean,directRow,← folded y p q _ (stable p)]
 exact (listMean _ _).cong (local_count y p)
def fee (p : Position) (D c : Rat) (L : List Mark) :=
 ClipUnits.units (c * unit p) D (accepted p L)
theorem fee_stable (p : Position) (D c : Rat) : Stable (fee p D c):=by
 intro L R h
 rw [fee,fee,stable p L R h]
def priceRow (p : Position) (D c : Rat) (q : Nat) :=
 ClipUnits.scale (c * unit p) D * (unit p)^q * (compressed (book p) q (fee p D c) : Rat)
theorem local_fee (y : Target) (p : Position) (L : List Mark)
  {D c : Rat} (hp : 0 < D) (hc : 0 ≤ c) :
  ell D (c * localDirect (law frozenBooks y p) L) =
   ClipUnits.scale (c * unit p) D * (fee p D c L : Rat):=by
 have hu : 0 < unit p:=Rat.inv_pos.mpr (Rat.natCast_pos.mpr (nonzero p).1)
 rw [local_count,← Rat.mul_assoc,fee]
 exact ClipUnits.exact_price (Rat.mul_nonneg hc (Rat.le_of_lt hu)) hp _
theorem priced (y : Target) (p : Position) {q cap : Nat} (small : q ≤ cap)
    {D c : Rat} (hp : 0 < D) (hc : 0 ≤ c) :
    ellDirectCapMean cap D c (law frozenBooks y p) q=priceRow p D c q:=by
  rw [priceRow,← folded y p q _ (fee_stable p D c),ellDirectCapMean]
  apply listMean_length_congr
  intro L h
  unfold localDirectCap
  rw [List.take_of_length_le (h.symm ▸ small : L.length ≤ cap)]
  exact local_fee y p L hp hc
end A156.OneVisit.Subsets
end
end
section
noncomputable section
namespace A156.OneVisit.Subsets.ExtraRows
open A156.Partition A156.Sampling A156.Tail A156.C4Gates A156.G2.Lift
open A156.SubsetFold
open scoped Classical
theorem same_extra {L R : List Mark} (h : ∀ a,a ∈ L ↔ a ∈ R) (t : Mark) :
    Extra (ofList L) t ↔ Extra (ofList R) t:=by
  have e : Full (ofList L) t ↔ Full (ofList R) t :=
    ⟨full_included _ _ _ (incl (fun a=>(h a).mp)),
     full_included _ _ _ (incl (fun a=>(h a).mpr))⟩
  rw [Extra,Extra,e,same h t]
theorem outside {L : List Mark} {t : Mark} (h : Extra (ofList L) t) : t ∉ L:=by
  intro e
  obtain ⟨i,w⟩:=List.mem_iff_get.mp e
  exact h.2 (OneVisit.copy (ofList L) t i w)
def contribution (L : List Mark) (t : Mark) : Nat :=
 if Extra (ofList L) t then 1 else 0
def total (p : Position) (L : List Mark):=SubsetFold.sum (book p) (contribution L)
theorem unchanged (p : Position) : Stable (total p):=by
 intro L R h
 unfold total contribution
 simp only [fun t=>same_extra h t]
end A156.OneVisit.Subsets.ExtraRows
end
end
section
noncomputable section
namespace A156.OneVisit.Subsets.ExtraRows
open A156.Partition A156.Sampling A156.Tail A156.C4Gates A156.G2.Lift
open A156.SubsetFold
open scoped Classical
theorem counted (y : Target) (p : Position) (L : List Mark) :
  localExtra (law frozenBooks y p) L=unit p * (total p L : Rat):=by
 rw [localExtra,Mean.prob,mean_book,total]
 have e (t : Mark) : ind (Extra (ofList L) t)=1 * (contribution L t : Rat):=by
  by_cases h : Extra (ofList L) t <;> simp [ind,contribution,h]
 simp only [e]
 rw [cast_sum (book p) (contribution L) 1,Rat.one_mul]
def layer (p : Position) (k : Nat) :=
 choose (book p) k (total p)
def restored (p : Position) (q : Nat):=triangle q (layer p) 0
theorem counted_gap (y : Target) (p : Position) (q : Nat) :
  gap frozenBooks y p q=unit p ^ (q+1) * (restored p q : Rat):=by
 rw [gap,extra_eq_listMean]
 have c:=(listMean (law frozenBooks y p) q).cong (counted y p)
 refine c.trans ?_
 rw [folded y p q _ (unchanged p),Rat.pow_succ,Rat.mul_comm (unit p)]
 rfl
theorem short (p : Position) (L : List Mark) (h : L.length < 2) :
  total p L=0:=by
 have none (t : Mark) : contribution L t=0:=by
  refine if_neg fun e => ?_
  have need:=two_or_more (ofList L) t e
  omega
 unfold total SubsetFold.sum
 induction book p with
 | nil=>rfl
 | cons a t ih=>rw [List.map_cons,List.sum_cons,none,ih]
theorem zero_layer (p : Position) : layer p 0=0:=by
 rw [layer,SubsetFold.zero,short p [] (by decide)]
theorem one_layer (p : Position) : layer p 1=0:=by
 unfold layer
 generalize book p=xs
 induction xs with
 | nil=>rfl
 | cons a t ih =>
  rw [choose,ih,SubsetFold.zero,Nat.zero_add]
  exact short p [a] (by simp)
end A156.OneVisit.Subsets.ExtraRows
end
end
section
noncomputable section
namespace A156.OneVisit.Subsets.ExtraRows
open A156.Partition A156.Sampling A156.Tail A156.C4Gates A156.G2.Lift
open A156.SubsetFold
open scoped Classical
def before (n : Nat) (v : Nat→ Nat) (i : Nat):=if i < n then v i else 0
def ways (k : Nat) : Nat→ Nat
 | 0=>1
 | q+1=>(k+1) * ways (k+1) q
def factorial : Nat→ Nat
 | 0=>1
 | q+1=>(q+1) * factorial q
theorem ways_pos (k q : Nat) : 0 < ways k q:=by
 induction q generalizing k with
 | zero=>exact Nat.zero_lt_one
 | succ q ih=>exact Nat.mul_pos (Nat.succ_pos _) (ih _)
theorem ways_shift (k q : Nat) : ways k (q+1)=(k+q+1) * ways k q:=by
 induction q generalizing k with
 | zero=>rfl
 | succ q ih =>
  rw [ways,ih,ways]
  have e : k + 1 + q + 1=k + (q+1) + 1:=by omega
  rw [e,Nat.mul_left_comm]
theorem ways_zero (q : Nat) : ways 0 q=factorial q:=by
 induction q with
 | zero=>rfl
 | succ q ih=>rw [ways_shift,Nat.zero_add,ih,factorial]
theorem depends {v w : Nat→ Nat} (q k : Nat)
    (h : ∀ i,k ≤ i→ i ≤ k+q→ v i=w i) : triangle q v k=triangle q w k:=by
  induction q generalizing k with
  | zero=>exact h k (Nat.le_refl _) (Nat.le_refl _)
  | succ q ih =>
    rw [triangle,triangle,ih k (fun i a b => h i a (by omega)),
      ih (k+1) (fun i a b=>h i (by omega) (by omega))]
theorem isolate (v : Nat→ Nat) (q k : Nat) :
  triangle q v k=triangle q (before (k+q) v) k + ways k q * v (k+q):=by
 induction q generalizing k with
 | zero=>simp [triangle,before,ways]
 | succ q ih =>
  have smaller : triangle q v k=triangle q (before (k+(q+1)) v) k:=by
   apply depends
   intro i _ hi
   rw [before,if_pos (show i < k+(q+1) by omega)]
  rw [triangle,triangle,smaller,ih (k+1),ways]
  rw [show k+1+q=k+(q+1) by omega,Nat.mul_add,Nat.add_assoc,Nat.mul_assoc]
def repeats (p : Position) (q : Nat):=triangle q (before q (layer p)) 0
theorem last (p : Position) (q : Nat) :
  restored p q=repeats p q + factorial q * layer p q:=by
 simpa only [restored,repeats,Nat.zero_add,ways_zero] using isolate (layer p) q 0
end A156.OneVisit.Subsets.ExtraRows
end
end
section
noncomputable section
namespace A156.OneVisit.Subsets.ExtraRows
open A156.Partition A156.Sampling A156.Tail A156.C4Gates A156.G2.Lift
open A156.SubsetFold
open scoped Classical
def pairs (k : Nat) : Nat→ Nat
 | 0=>k
 | q+1=>k + pairs (k+1) q
theorem twice (k q : Nat) : 2 * pairs k q=(q+1) * (2*k+q):=by
 induction q generalizing k with
 | zero=>simp [pairs]
 | succ q ih =>
  rw [pairs,Nat.mul_add,ih]
  grind
theorem bound (v : Nat→ Nat) (k q : Nat) :
  triangle (q+1) (before (k+(q+1)) v) k ≤ pairs k q * triangle q v k:=by
 induction q generalizing k with
 | zero =>
  have a : k < k + 1:=Nat.lt_succ_self _
  simp [triangle,before,pairs,a]
 | succ q ih =>
  have h : triangle (q+1) (before (k+(q+1+1)) v) k=triangle (q+1) v k:=by
   apply depends
   intro i a b
   rw [before,if_pos (show i < k+(q+1+1) by omega)]
  have e : k+(q+1+1)=k+1+(q+1):=by omega
  rw [triangle,h,e,pairs,Nat.add_mul k (pairs (k+1) q)]
  apply Nat.add_le_add_left
  apply Nat.le_trans (Nat.mul_le_mul_left _ (ih (k+1)))
  rw [Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [triangle]
  exact Nat.le_add_left _ _
theorem preceding (p : Position) (q : Nat) :
  repeats p (q+1) ≤ pairs 0 q * restored p q:=by
 simpa only [repeats,restored,Nat.zero_add] using bound (layer p) 0 q
theorem adjacent (p : Position) (q : Nat) :
  2 * repeats p (q+1) ≤ (q+1) * q * restored p q:=by
 apply Nat.le_trans (Nat.mul_le_mul_left 2 (preceding p q))
 rw [← Nat.mul_assoc,twice,Nat.mul_zero,Nat.zero_add]
 exact Nat.le_refl _
end A156.OneVisit.Subsets.ExtraRows
end
end

