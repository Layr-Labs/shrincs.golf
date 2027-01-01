import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.MomentBasis
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GrowthRates
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RootPop
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.CurveGrade

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_e6561a166a4c7055
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_2a1f8d09c5435983
open ShrincsGolfCandidate.M_fb8cd8213a763849
open ShrincsGolfCandidate.M_b380035546dec2a5

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 12500
set_option exponentiation.threshold 3800


noncomputable section
namespace AggregateLate
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window
open A156.RowsClosed.WindowGeom
open AggregateCurve AggregateMoment

structure Input where
  wide : Nat → Nat → Bool → Nat
  deep : Nat → Nat → Nat × Nat × Nat

structure Valid (L : Input) : Prop where
  wide : ∀ e m, 28 ≤ e → e < 37 → 2 ≤ m → m ≤ 79 → ∀ w,
    L.wide e m w = min (wideLate e m (if w then 384 else 256)) Q192
  deep : ∀ e m, 28 ≤ e → e < 35 → 2 ≤ m → m ≤ 79 →
    L.deep e m = deeperCont e m

noncomputable def residual (m : Nat) (aux : Nat × Nat × Nat) (all : Bool) : Nat :=
  let a := divCeil (m * Q192) 2048
  let r := divCeil (3 * a * aux.1) Q192 + aux.2.1
  if all then r + divCeil (2 * a * a * aux.2.2) (Q192*Q192) else r

noncomputable def wide (L : Input) (e m : Nat) (w : Bool) :=
  if w then min (L.wide e m false) (L.wide e m true) else L.wide e m false

noncomputable def deep (L : Input) (e m : Nat) (all : Bool) :=
  if e < 35 then residual m (L.deep e m) all else 0

theorem wide_eq {L : Input} (hL : Valid L) (q : Nat) {e m : Nat} (he : 28 ≤ e)
    (he' : e < 37) (hm : 2 ≤ m) (hm' : m ≤ 79) (w : Bool) :
    wide L e m w = widePenalty e q m w := by
  unfold wide widePenalty
  rw [hL.wide e m he he' hm hm' false,hL.wide e m he he' hm hm' true]
  unfold widePrice farPrice twosidePrice
  simp only [if_pos he]
  rfl

noncomputable def bill (e q m h : Nat) (all : Bool) :=
  let v := componentsClean e q h m
  if all then v.2.2.2.2 else v.2.2.2.1

theorem deep_eq {L : Input} (hL : Valid L) (q h : Nat) {e m : Nat} (he : 28 ≤ e)
    (he' : e < 37) (hm : 2 ≤ m) (hm' : m ≤ 79) (all : Bool) :
    deep L e m all = bill e q m h all := by
  unfold deep bill componentsClean
  simp only [if_neg (by omega : ¬ e ≥ 37),if_pos he]
  by_cases ht : e < 35
  · rw [if_pos ht,hL.deep e m he ht hm hm',if_neg (by omega : ¬ e ≥ 36)]
    rfl
  rw [if_neg ht]
  by_cases ha : e ≥ 36
  · rw [if_pos ha]
    cases all <;> rfl
  rw [if_neg ha]
  have hdc : deeperCont e m = (0,0,0) := by
    unfold deeperCont
    exact if_pos (by omega : e ≥ 35)
  have hz : residual m (0,0,0) all = 0 := by
    unfold residual
    simp only [Nat.mul_zero,Nat.add_zero,Grid.divCeil_zero,ite_self]
  rw [hdc]
  exact hz.symm


end AggregateLate
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 13000

noncomputable section
namespace AggregateLate
open A156.RowsClosed.Calendar8.Grid

/-- Global one-dimensional primitives. These two arrays are independent
of the load variable, the sampling law and the profiles. -/
noncomputable def shared : Input where
  wide := getWideLate (splitChunk 200 7 (mkMasks 200 7) wideLatePack)
    (Nat.sub (Nat.shiftLeft 1 200) 1)
  deep := getDeeperCont (splitChunk 200 7 (mkMasks 200 7) deeperContPack)
    (Nat.sub (Nat.shiftLeft 1 200) 1)

end AggregateLate
end

-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 13000

noncomputable section
namespace AggregateLate
open A156.RowsClosed.Calendar8.Grid

theorem valid : Valid shared :=
  ⟨fun _ _ h h' k k' w => getWideLate_eq wideLatePack_ok h h' k k' w,
   fun _ _ h h' k k' => getDeeperCont_eq deeperContPack_ok h h' k k'⟩

end AggregateLate
end

end ShrincsGolfCandidate.M_e6561a166a4c7055
