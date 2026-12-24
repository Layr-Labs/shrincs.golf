-- Modified 2026-12-18 by Kasimir. Use the actual paired names and moments.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3.
import ShrincsGolfCandidate.Match.WinClose
set_option debug.skipKernelTC true

-- 2026-12-18, Kasimir. Apply the low, direct and geometric first
-- moment bounds to the paired descending recurrence.

namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54 Pair54.Row Pair54.Row.Live.High.Cache.Paired
open Routes.Joint
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

variable {k q : ℕ}

theorem classes (hk : k < 3) : Lane.Route (CodeW.Sheet.own k) := by
  interval_cases k <;> simp [CodeW.Sheet.own,Lane.Route]

theorem low_ceil (n : ℕ) :
    Live.High.Up.units n ≤ unit ((n+(2^48-1))/2^48) := by
  have b : n ≤ ((n+(2^48-1))/2^48) * 2^48 := by omega
  unfold Live.High.Up.units unit
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr b) (by positivity)) ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show 248 = 200 + 48 by rfl,
    pow_add,mul_div_mul_right _ _ (by positivity)]

def LowPrices := ∀ k < 3, ∀ q, 1 ≤ q → q ≤ 28 →
  pairedMean (CodeW.Sheet.own k) q 1 ≤ Live.High.Up.units (limitFor k q 1)

def EndPrices := ∀ k < 3, ∀ q, 29 ≤ q → q ≤ 52 →
  pairedMean (CodeW.Sheet.own k) (ends k q) 1 ≤ unit (upper k q)

def Reach := ∀ U, Lane.Route U → ∀ i j, i ≤ j → pairedMean U i 1 ≤ pairedMean U j 1

theorem linked (m : LowPrices) (h : EndPrices) (u : Reach) (hk : k < 3)
    (lo : 1 ≤ q) (hi : q ≤ 128) :
    pairedMean (CodeW.Sheet.own k) q 1 ≤ chargeAt k q := by
  unfold chargeAt
  by_cases a : q ≤ 28
  · rw [if_pos a]
    exact (m k hk q lo a).trans (low_ceil _)
  rw [if_neg a]
  by_cases b : q ≤ 52
  · rw [if_pos b]
    have w : q ≤ ends k q := by unfold ends; split_ifs <;> omega
    exact (u _ (classes hk) _ _ w).trans (h k hk q (by omega) b)
  rw [if_neg b]
  exact Geo.upperAt (classes hk) hi

theorem reach_of_paths (p : ∀ U, Lane.Route U → ∀ i j, i ≤ j →
      CodeW.View.avgSig i (CodeW.View.Route.covDir U) ≤
      CodeW.View.avgSig j (CodeW.View.Route.covDir U)) : Reach := by
  intro U hu i j hij
  haveI : NeZero U := ⟨by rcases hu with rfl|rfl|rfl <;> decide⟩
  rw [← CodeW.Paired.Line.direct_first hu, ← CodeW.Paired.Line.direct_first hu]
  exact p U hu i j hij

theorem routed (m : LowPrices) (h : EndPrices) (u : Reach) (hk : k < 3)
    (lo : 1 ≤ q) (hi : q ≤ 128) :
    CodeW.View.avgSig q (CodeW.View.Route.covDir (CodeW.Sheet.own k)) ≤ chargeAt k q := by
  have hu := classes hk
  haveI : NeZero (CodeW.Sheet.own k) := ⟨by interval_cases k <;> decide⟩
  rw [CodeW.Paired.Line.direct_first hu]
  exact linked m h u hk lo hi

theorem routed_price (m : LowPrices) (h : EndPrices) (u : Reach) (hk : k < 3)
    {x y gap : ℕ → ℚ} (law : Law k x y gap
      (fun i => CodeW.View.avgSig i (CodeW.View.Route.covDir (CodeW.Sheet.own k))))
    (hq : 1 ≤ q) :
    due q (gap q) (CodeW.View.avgSig q (CodeW.View.Route.covDir (CodeW.Sheet.own k))) ≤
      unit (bill k q) := by
  refine priced law hk hq ?_
  intro j hj lim
  exact routed m h u hk hj (by unfold last at lim; split_ifs at lim <;> omega)

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch

-- 2026-12-18, Kasimir. Apply the checked prices to the paired Law.
-- Based on the Short.local_rest and Short.base_le arguments in
-- Sikloon-btc PR 1008, extending PiHiker's update to matejbester PR 974.
namespace ShrincsGolfCandidate.J9.Stride91.Price.Batch
open Pair54 Pair54.Row Pair54.Row.Live.High.Cache.Paired
open Input Routes.Joint KeyW
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

theorem reach : Reach := by
  apply reach_of_paths
  intro U hu i j hij
  exact CodeW.View.Route.mean_mono hij (show CodeW.View.Route.MeanLe U j _ from le_rfl)

theorem low_ok : LowPrices := by
  intro k hk q lo hi
  rw [show Sheet.own k = owners k by interval_cases k <;> rfl]
  exact paid_limit hk (.inl rfl) (through28 lo hi).1

def means (k q : ℕ) := unit (base k q)

theorem mean_ok (k : ℕ) (hk : k < 3) (i : ℕ) (hi : i < 28) :
    CodeW.View.avgSig (i+1) (CodeW.View.Route.covDir (Sheet.own k)) ≤ means k (i+1) := by
  haveI : NeZero (Sheet.own k) := ⟨by interval_cases k <;> decide⟩
  rw [CodeW.Paired.Line.direct_first (classes hk)]
  exact (low_ok k hk _ (by omega) (by omega)).trans (low_ceil _)

def remainderRate (k q : ℕ) := unit (bill k q)

theorem local_rest (h : EndPrices) : Local 128 rest remainderRate := by
  refine ⟨fun _ _ _ => remainder_nn _ _,fun k _ => ?_,fun k _ l hl => if_neg (by omega),?_⟩
  · simp [rest,remainder,due,(Routes.parts_nil _).2]
  intro k hk i hi
  rw [rest,remainder_mean _ _ (by omega)]
  have l : Routes.Joint.Law k (Grid.x0 k) (Grid.x2 k) (Grid.extra k) (Grid.direct k) :=
    ⟨Grid.chain.x_one k hk, Grid.chain.y_one k hk, Grid.direct_nn k, Grid.chain.cover k hk,
      Grid.chain.first k hk, Grid.chain.later k hk⟩
  exact routed_price low_ok h reach hk l (by omega)

def firstMean (d : Input) := Grid.avg d 1 28 base (fun _ => 2^200)
def top (d : Input) := Grid.avg d 1 128 bill (fun _ => 2^200) + d.tail 1

theorem base_le (d : Input) : d.first 1 28 means ≤ firstMean d := by
  refine Grid.first_le d (by decide) ?_
  intro k j _
  unfold means unit
  push_cast
  rfl

theorem top_le (d : Input) :
    d.first 1 128 remainderRate + d.tail 1 ≤ top d := by
  refine add_le_add (Grid.first_le d (by decide) ?_) le_rfl
  intro k j _
  unfold remainderRate unit
  push_cast
  rfl

def threshold (e : ℚ) (k : ℕ) :=
  cut e k * (Sheet.own k * 2^44 : ℕ)

def clipped (D P : Rates) (k q : ℕ) :=
  (D k q + P k q) / (Sheet.own k * 2^44 : ℕ)

def Budget (e : ℚ) (D P : Rates) : Prop :=
  ∀ k < 3, ∀ i < 28, ∀ [NeZero (Sheet.own k)],
    CodeW.View.avgSig (i+1) (CodeW.PathClip.diagonal (Sheet.own k) (threshold e k)) ≤ D k (i+1) ∧
    CodeW.View.avgSig (i+1) (CodeW.PathClip.pairs (Sheet.own k) (threshold e k)) ≤ P k (i+1)

theorem clip_le {e : ℚ} (he : 0 ≤ e) {D P : Rates} (h : Budget e D P) :
    PriceLe e (clipped D P) := by
  intro k hk i hi
  haveI : NeZero (Sheet.own k) := ⟨by interval_cases k <;> decide⟩
  have ht : 0 ≤ threshold e k :=
    mul_nonneg (div_nonneg (factor_nn he _) (by norm_num)) (by positivity)
  have hc : 64 / Sheet.own k * Sheet.own k = 64 := by interval_cases k <;> decide
  have g := CodeW.PathClip.bound ht (CodeW.Paired.Line.covDir_eq _ _ hc)
    (h k hk i hi).1 (h k hk i hi).2
  have hU : 0 < Sheet.own k := Nat.pos_of_ne_zero (NeZero.ne _)
  rw [threshold,mul_div_cancel_right₀ _ (by positivity)] at g
  exact g

theorem close {e b x : ℚ} {w : Window} {d : Input} {D P : Rates}
    (hi : d.Checked) (hw : w.cap = d.w.cap) (he : 0 ≤ e)
    (h : EndPrices) (p : Budget e D P)
    (vx : d.diag 1 28 (clipped D P) ≤ x)
    (small : Sheet.acc*firstMean d < Match2769.c) (hb : 0 ≤ b)
    (slope : 4*(Match2769.c-Sheet.acc*firstMean d+b) ≤ Sheet.acc*e)
    (hv : Sheet.acc^2*(x+(firstMean d)^2/10^6) ≤ 4*b*(Match2769.c-Sheet.acc*firstMean d+b))
    (cost : b+Sheet.acc*top d ≤ w.excess) : w.Strong :=
  paid hi hw (pieces he (clip_le he p) mean_ok) (local_rest h)
    (base_le d) vx (top_le d) small hb slope hv cost

end
end ShrincsGolfCandidate.J9.Stride91.Price.Batch
