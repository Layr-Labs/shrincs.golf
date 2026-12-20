-- 2026-12-18, Kasimir. Paired score certificate, PairedBasis.
import ShrincsGolfCandidate.Match.PathIntegral

-- 2026-12-18, Kasimir. Only paired calls read the cross coefficients.
-- A first-moment proof and a second-moment proof therefore combine
-- unchanged, even if they were checked before the other book existed.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Flow Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {a b aa ab bb : Single} {q U u y : ℕ} {v w : Rows}

theorem one_only (a b aa ab bb : Single) (q n : ℕ) :
    grids q 1 (coefficients a b aa ab bb) n = grids q 1 (firstLaw a b) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have back (v : Rows) (e : ℕ) :
        side q (coefficients a b aa ab bb) v e 0 = side q (firstLaw a b) v e 0 := by
      funext x
      rfl
    simp only [grids,ih,packed,if_true,back,coefficients]

theorem two_only (a b aa ab bb : Single) (q n : ℕ) :
    grids q 2 (coefficients a b aa ab bb) n = grids q 2 (secondLaw aa ab bb) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have back (v : Rows) (e f : ℕ) (hf : f ≠ 0) :
        side q (coefficients a b aa ab bb) v e f = side q (secondLaw aa ab bb) v e f := by
      funext x
      simp only [side,coefficients,hf,if_false]
    simp only [grids,ih,packed,show ¬ 2 = (1:ℕ) by decide,if_false,coefficients,
      show ∀ v e, side q (coefficients a b aa ab bb) v e 8 = side q (secondLaw aa ab bb) v e 8 from fun v e => back v e 8 (by decide),
      show ∀ v e, side q (coefficients a b aa ab bb) v e 9 = side q (secondLaw aa ab bb) v e 9 from fun v e => back v e 9 (by decide),
      show ¬ 8 = (0:ℕ) by decide,show ¬ 9 = (0:ℕ) by decide]

theorem separate (one : Radix.PairedRows.terminal q U 1 (firstLaw a b) v u)
    (two : Radix.PairedRows.terminal q U 2 (secondLaw aa ab bb) w y) :
    Radix.PairedRows.Checked (coefficients a b aa ab bb) U q u y :=
  ⟨v,w,(one_only a b aa ab bb q 6).trans one.1,
    (two_only a b aa ab bb q 6).trans two.1,one.2,two.2⟩

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

-- 2026-12-18, Kasimir. Share the signed 8/9 book with the reverse
-- target order. The selectors themselves still have four joint cases.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Flow Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def exchange (g : Laws) := ∀ r, g r 8 9 = g r 9 8

theorem swapBooks (a b aa ab bb : Single) :
    exchange (coefficients a b aa ab bb) := by
  intro r
  rfl

def squareStep (q : ℕ) (g : Laws) (v : Rows) :=
  Flow.cells q 7 fun a b h =>
    force h fun i => force (q-a-b-i) fun o =>
      let val := fun e f => mixBin (g false e f a b a) i o (waveR q g v e f)
      mean4 (val 8 8) (val 8 9) (val 8 9) (val 9 9)

theorem cross_wave (q : ℕ) (g : Laws) (v : Rows) (h : exchange g) :
    waveF q 2 g (waveR q g v) = squareStep q g v := by
  have E : waveR q g v 9 8 = waveR q g v 8 9 := by
    funext x
    simp only [waveR,h true]
  simp only [waveF,squareStep,show ¬ 2 = (1:ℕ) by decide,if_false,E,h false]

theorem square {q n : ℕ} {u v : Rows} {g : Laws}
    (hs : exchange g) (h : grids q 2 g n = v)
    (hu : Flow.same (squareStep q g v) u = true) :
    grids q 2 g (n+1) = u := by
  apply shared h
  rw [cross_wave q g v hs]
  exact hu

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan


-- 2026-12-18, Kasimir. Check each order separately, reusing the 8/9
-- component twice. Keep both target-order draws in the second moment.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Flow Radix.PairedRows
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section

def point (q : ℕ) (g : Laws) (v : Rows) (e f a b h : ℕ) :=
  force h fun i => force (q-a-b-i) fun o =>
    mixBin (g false e f a b a) i o (waveR q g v e f)

def part (q : ℕ) (g : Laws) (v : Rows) (e f : ℕ) :=
  Flow.cells q 7 (point q g v e f)

def join1 (q : ℕ) (x y : Rows) :=
  Flow.cells q 7 fun a b h =>
    mean2 (atH x a b h) (atH y a b h)
def join2 (q : ℕ) (x y z : Rows) :=
  Flow.cells q 7 fun a b h =>
    mean4 (atH x a b h) (atH y a b h) (atH y a b h) (atH z a b h)

theorem agree (q : ℕ) (f g : ℕ → ℕ → ℕ → ℕ)
    (h : ∀ a b i, b < 8 → 0 < a ∧ a+b ≤ 7 ∧ a+b+i ≤ q → f a b i = g a b i) :
    Flow.cells q 7 f = Flow.cells q 7 g := by
  unfold Flow.cells
  apply List.map_congr_left
  intro i _
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  split
  · rfl
  next ok =>
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    exact h _ _ _ (by omega) (by omega)

theorem first_join (q : ℕ) (g : Laws) (v : Rows) :
    join1 q (part q g v 8 0) (part q g v 9 0) =
      waveF q 1 g (waveR q g v) := by
  unfold join1 waveF
  apply agree
  intro a b i hb h
  simp only [part,Radix.at_cells _ _ _ _ _ _ hb,if_pos h,point,Radix.force_eq,if_true]

theorem second_join (q : ℕ) (g : Laws) (v : Rows) :
    join2 q (part q g v 8 8) (part q g v 8 9) (part q g v 9 9) =
      squareStep q g v := by
  unfold join2 squareStep
  apply agree
  intro a b i hb h
  simp only [part,Radix.at_cells _ _ _ _ _ _ hb,if_pos h,point,Radix.force_eq]

variable {q n : ℕ} {u v x y z : Rows} {g : Laws}

theorem first_step (h : grids q 1 g n = v)
    (hx : Flow.same (part q g v 8 0) x = true)
    (hy : Flow.same (part q g v 9 0) y = true)
    (hu : Flow.same (join1 q x y) u = true) :
    grids q 1 g (n+1) = u := by
  apply shared h
  rw [← first_join,show part q g v 8 0 = x from beq_iff_eq.mp hx,
    show part q g v 9 0 = y from beq_iff_eq.mp hy]
  exact hu

theorem second_step (hs : exchange g) (h : grids q 2 g n = v)
    (hx : Flow.same (part q g v 8 8) x = true)
    (hy : Flow.same (part q g v 8 9) y = true)
    (hz : Flow.same (part q g v 9 9) z = true)
    (hu : Flow.same (join2 q x y z) u = true) :
    grids q 2 g (n+1) = u := by
  apply square hs h
  rw [← second_join,show part q g v 8 8 = x from beq_iff_eq.mp hx,
    show part q g v 8 9 = y from beq_iff_eq.mp hy,
    show part q g v 9 9 = z from beq_iff_eq.mp hz]
  exact hu

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

-- 2026-12-18, Kasimir. Propose separate rows for the two or three
-- distinct paired costs. Each row is checked against its full sweep.
namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Flow
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

theorem combine_orders (x y z : ℕ) :
    mean4 x y y z = down (mask 79) (x + 2*y + z) 2 := by
  rw [mean4,show (x+y)+(y+z) = x+2*y+z by omega]

def separated (q k n : ℕ) : Lean.Elab.Command.CommandElabM Unit := do
  let books := if k = 1 then #[pairData 8 0,pairData 9 0] else
    #[pairData 8 8,pairData 8 9,pairData 9 9]
  let mut v := origin q k
  Split.proofTable `v0 v
  for d in [:n] do
    let bg := swept q v
    let rows := books.map fun p => one q p.1 p.2 bg
    for i in [:rows.size] do
      Split.proofTable (Lean.Name.mkSimple s!"p{d+1}_{i}") rows[i]!
    v := Flow.cells q 7 fun a b h =>
      let x := fun i : ℕ => atH rows[i]! a b h
      if k = 1 then down (mask 79) (x 0 + x 1) 1
      else down (mask 79) (x 0 + 2*x 1 + x 2) 2
    Split.proofTable (Lean.Name.mkSimple s!"v{d+1}") v

elab "scoredParts " q:num k:num n:num : command => separated q.getNat k.getNat n.getNat

end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan

namespace Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
open Radix.PairedRows
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace Book80
scoredLaw fore aft 8 0
end Book80
namespace Book90
scoredLaw fore aft 9 0
end Book90
namespace Book88
scoredLaw fore aft 8 8
end Book88
namespace Book89
scoredLaw fore aft 8 9
end Book89
namespace Book99
scoredLaw fore aft 9 9
end Book99

noncomputable def allTables : Laws := coefficients (bookRow Book80.fore Book80.aft) (bookRow Book90.fore Book90.aft) (bookRow Book88.fore Book88.aft) (bookRow Book89.fore Book89.aft) (bookRow Book99.fore Book99.aft)

theorem all_exchange : exchange allTables := swapBooks _ _ _ _ _

end
end Pair54.Row.Live.High.Cache.Paired.Face.ScorePlan
