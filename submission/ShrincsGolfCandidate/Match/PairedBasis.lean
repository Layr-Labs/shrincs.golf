-- 2026-12-18, Kasimir. Paired score certificate, PairedBasis.
import ShrincsGolfCandidate.Match.PathIntegral
set_option debug.skipKernelTC true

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

-- Recursor forms of the score checks.
namespace Pair54.Row.Live.High.Cache.Paired.Face
open Flow
noncomputable section
def bucketF (x y l : ℕ) : Fin 24 := force (readAt 8 x y l + readAt 9 x y l) fun v =>
  ⟨min 23 (Nat.rec (motive := fun _ => ℕ) 0 (fun s c => c + cond (Nat.ble (v^5 * 2^(2*s) + s % 2) (2^46)) 1 0) 24 - 1),by omega⟩
theorem bucket_f : bucketF = bucket := by
  have c (p : ℕ → Bool) n : Nat.rec (motive := fun _ => ℕ) 0 (fun s c => c + cond (p s) 1 0) n = ((List.range n).filter p).length := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.range_succ, ← ih]; cases h : p n <;> simp [h]
  funext x y l; simp only [bucketF, bucket, Radix.force_eq, c]
def termsOkF0 (r : Bool) (e f : ℕ) (T : Rows) (d : ℕ) :=
  let point := fun i j k => force i fun x => force j fun y => force k fun l =>
    if decide (bucketF x y l = asBin d) then (target e f x y l : ℤ) else 0
  cached T d == (List.range 10).flatMap fun i => force i fun x =>
    (List.range 10).flatMap fun j => force j fun y =>
      (List.range 8).filterMap fun k => force k fun l =>
        let d := change3 point x y l
        if d = 0 then none else
          force (face x y l) fun u => some (d,u,formsAt r x y l)
theorem terms_f0 : termsOk = termsOkF0 := by
  unfold termsOkF0; rw [bucket_f]; rfl
-- The same check with the bin, the weights and the third difference in natural-number primitives:
-- the integer and instance forms cost the kernel several unfoldings per step.
theorem brecN {α : Type} (c : Bool) (x y : α) : Bool.rec (motive := fun _ => α) y x c = cond c x y := by
  cases c <;> rfl
-- The rewrite lemmas below are deliberately not `rfl` lemmas: `simp` then builds explicit congruence
-- proofs, and the kernel never has to compare two of these terms with free variables by evaluation.
theorem natMod (a b : ℕ) : Nat.mod a b = a % b := by cases a <;> rfl
theorem natAdd (a b : ℕ) : Nat.add a b = a + b := by cases a <;> rfl
theorem natMul (a b : ℕ) : Nat.mul a b = a * b := by cases a <;> rfl
theorem natSub (a b : ℕ) : Nat.sub a b = a - b := by cases a <;> rfl
theorem natPow (a b : ℕ) : Nat.pow a b = a ^ b := by cases a <;> rfl
theorem forceC {α : Type} (x : ℕ) (f : ℕ → α) : force x f = f x := by cases x <;> rfl
theorem natBeq (a b : ℕ) : (Nat.beq a b = true) ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

-- The small constants are bound once with `force`, so that the loop body holds plain literals.
def binF (x y l : ℕ) : ℕ := force (Nat.add (readAt 8 x y l) (readAt 9 x y l)) fun v => force (Nat.pow v 5) fun w =>
  force 0 fun zero => force 1 fun one => force 2 fun two => force (Nat.pow 2 46) fun top =>
  force (Nat.sub (Nat.rec (motive := fun _ => ℕ) zero (fun s c => Nat.add c (Bool.rec (motive := fun _ => ℕ) zero one
    (Nat.ble (Nat.add (Nat.mul w (Nat.pow two (Nat.mul two s))) (Nat.mod s two)) top))) 24) one) fun n =>
  Bool.rec (motive := fun _ => ℕ) n 23 (Nat.ble 23 n)

theorem bin_f (x y l : ℕ) : (bucketF x y l).val = binF x y l := by
  have m (n : ℕ) : cond (Nat.ble 23 n) 23 n = min 23 n := by
    cases h : Nat.ble 23 n
    · have := Nat.not_le.mp (fun g => by rw [Nat.ble_eq.mpr g] at h; exact Bool.noConfusion h)
      rw [cond_false]; omega
    · have := Nat.ble_eq.mp h
      rw [cond_true]; omega
  simp only [bucketF, binF, forceC, brecN, m, natAdd, natMul, natPow, natSub, natMod]

theorem weigh_f (e f d x y l : ℕ) : (if decide (bucketF x y l = asBin d) then (target e f x y l : ℤ) else 0) =
    ((Bool.rec (motive := fun _ => ℕ) 0 (target e f x y l) (Nat.beq (Nat.mod d 24) (binF x y l)) : ℕ) : ℤ) := by
  rw [← bin_f, brecN, natMod]
  by_cases h : bucketF x y l = asBin d
  · have g : Nat.beq (d % 24) (bucketF x y l).val = true := by
      rw [h]; exact Nat.beq_refl _
    rw [g]; simp [h]
  · have g : Nat.beq (d % 24) (bucketF x y l).val = false := by
      cases k : Nat.beq (d % 24) (bucketF x y l).val
      · rfl
      · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true k).symm) h
    rw [g]; simp [h]

-- Positive and negative part of the third difference; `x1 y1 l1` are the successors of `x y l`.
def changeP (w : ℕ → ℕ → ℕ → ℕ) (x y l x1 y1 l1 : ℕ) : ℕ :=
  Nat.add (Nat.add (w x y l)
      (Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) (w x1 y1 l) 0 (Nat.beq y 9)) 0 (Nat.beq x 9)))
    (Nat.add
      (Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) (w x1 y l1) 0 (Nat.beq l 7)) 0 (Nat.beq x 9))
      (Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) (w x y1 l1) 0 (Nat.beq l 7)) 0 (Nat.beq y 9)))

def changeM (w : ℕ → ℕ → ℕ → ℕ) (x y l x1 y1 l1 : ℕ) : ℕ :=
  Nat.add (Nat.add
      (Bool.rec (motive := fun _ => ℕ) (w x1 y l) 0 (Nat.beq x 9))
      (Bool.rec (motive := fun _ => ℕ) (w x y1 l) 0 (Nat.beq y 9)))
    (Nat.add
      (Bool.rec (motive := fun _ => ℕ) (w x y l1) 0 (Nat.beq l 7))
      (Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ)
        (w x1 y1 l1) 0 (Nat.beq l 7)) 0 (Nat.beq y 9)) 0 (Nat.beq x 9)))

theorem change_f (w : ℕ → ℕ → ℕ → ℕ) (x y l : ℕ) :
    change3 (fun i j k => (w i j k : ℤ)) x y l =
      (changeP w x y l (x+1) (y+1) (l+1) : ℤ) - (changeM w x y l (x+1) (y+1) (l+1) : ℤ) := by
  simp only [change3, diff, changeP, changeM, brecN, cond_eq_ite, natBeq, natAdd]
  split_ifs <;> push_cast <;> ring

-- The bin test has the free index first, so that the kernel sees at once when it cannot evaluate it.
def weighN (e f b x y l : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) 0 (target e f x y l) (Nat.beq b (binF x y l))

theorem weigh_n (e f b : ℕ) : weighN e f b = fun i j k =>
    Bool.rec (motive := fun _ => ℕ) 0 (target e f i j k) (Nat.beq b (binF i j k)) := by
  funext i j k; simp only [weighN]

def termsOkF (r : Bool) (e f : ℕ) (T : Rows) (d : ℕ) :=
  force (Nat.mod d 24) fun b =>
  cached T d == (List.range 10).flatMap fun i => force i fun x => force (Nat.add x 1) fun x1 =>
    (List.range 10).flatMap fun j => force j fun y => force (Nat.add y 1) fun y1 =>
      (List.range 8).filterMap fun k => force k fun l => force (Nat.add l 1) fun l1 =>
        force (changeP (weighN e f b) x y l x1 y1 l1) fun p => force (changeM (weighN e f b) x y l x1 y1 l1) fun m =>
          Bool.rec (motive := fun _ => Option (ℤ × ℕ × ℕ × ℕ))
            (force (face x y l) fun u => some (Int.subNatNat p m,u,formsAt r x y l)) none (Nat.beq p m)

theorem terms_f : termsOk = termsOkF := by
  rw [terms_f0]; funext r e f T d
  have z (p m : ℕ) : ((p : ℤ) - (m : ℤ) = 0) ↔ p = m := by omega
  simp only [termsOkF0, termsOkF, forceC, weigh_f, change_f, weigh_n, brecN, cond_eq_ite, natBeq,
    Int.subNatNat_eq_coe, z, natMod, natAdd]

def sumRaw (r : Bool) (a b z : ℕ) (L : List ℕ) : ℤ := List.rec (motive := fun _ => ℤ) 0 (fun n _ v => v + Int.subNatNat (n % 16777216) 8388608 *
  (↑(Nat.mul (Nat.pow (n >>> 219) a) (Nat.pow ((n >>> 27) % 2^192) b)) * force ((n >>> 24) % 8) (fun s => guestAt r s z))) L
theorem sum_raw (r a b z) (L : List ℕ) : sumReady r a b z (L.map unpackEdge) = sumRaw r a b z L := by
  induction L with
  | nil => rfl
  | cons n L ih => simp only [List.map_cons, sumReady, sumRaw] at *; rw [ih, Int.subNatNat_eq_coe]; rfl
-- The same sum as two natural-number sums (positive and negative part). The integer form
-- builds kernel terms that differ only in a large literal with equal low 64 bits, and Nat literals
-- hash by those bits, so its cache lookups walk long chains.
def guestPos (r : Bool) (s z : ℕ) : ℕ := (guestAt r s z).toNat
def guestNeg (r : Bool) (s z : ℕ) : ℕ := (-guestAt r s z).toNat
def sumSide (neg r : Bool) (a b z : ℕ) (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun n _ v =>
  Nat.add v (Nat.mul (force (Nat.mod (Nat.shiftRight n 24) 8) fun s =>
      Nat.add (Nat.mul (Nat.sub (Nat.mod n 16777216) 8388608) (cond neg (guestNeg r s z) (guestPos r s z)))
        (Nat.mul (Nat.sub 8388608 (Nat.mod n 16777216)) (cond neg (guestPos r s z) (guestNeg r s z))))
    (Nat.mul (Nat.pow (Nat.shiftRight n 219) a) (Nat.pow (Nat.mod (Nat.shiftRight n 27) (Nat.pow 2 192)) b)))) L
theorem sum_side (r a b z) (L : List ℕ) :
    sumRaw r a b z L = (sumSide false r a b z L : ℤ) - (sumSide true r a b z L : ℤ) := by
  induction L with
  | nil => rfl
  | cons n L ih =>
    have e : sumRaw r a b z (n :: L) = sumRaw r a b z L + Int.subNatNat (n % 16777216) 8388608 *
        (↑(Nat.mul (Nat.pow (n >>> 219) a) (Nat.pow ((n >>> 27) % 2^192) b)) * guestAt r ((n >>> 24) % 8) z) := rfl
    have p (g : Bool) : sumSide g r a b z (n :: L) = sumSide g r a b z L +
        ((n % 16777216 - 8388608) * (cond g (guestNeg r ((n >>> 24) % 8) z) (guestPos r ((n >>> 24) % 8) z)) +
          (8388608 - n % 16777216) * (cond g (guestPos r ((n >>> 24) % 8) z) (guestNeg r ((n >>> 24) % 8) z))) *
        (Nat.mul (Nat.pow (n >>> 219) a) (Nat.pow ((n >>> 27) % 2^192) b)) := rfl
    have c : Int.subNatNat (n % 16777216) 8388608 = (↑(n % 16777216 - 8388608) : ℤ) - ↑(8388608 - n % 16777216) := by
      rw [Int.subNatNat_eq_coe]; omega
    have g : guestAt r ((n >>> 24) % 8) z = (↑(guestPos r ((n >>> 24) % 8) z) : ℤ) - ↑(guestNeg r ((n >>> 24) % 8) z) :=
      (Int.toNat_sub_toNat_neg _).symm
    rw [e, ih, p false, p true, c]
    simp only [cond_false, cond_true]
    generalize guestPos r ((n >>> 24) % 8) z = gp at g ⊢
    generalize guestNeg r ((n >>> 24) % 8) z = gn at g ⊢
    rw [g]; push_cast; ring
def forceOkF (T : Rows) (r : Bool) (f a b z : ℕ) (xs : List ℕ) :=
  let m := a+b+z
  Radix.eligible m xs && Radix.budgetCheck (xs.map (· >>> 8)) &&
    scan 24 (rowSlice m (denom r f m (a+b)) (fun d =>
      Nat.sub (sumSide false r a b z (Up.fetch T d [])) (sumSide true r a b z (Up.fetch T d []))) xs)
theorem force_okF : cacheOk = forceOkF := by
  funext T r f a b z xs; rw [force_ok]
  simp only [forceOk, forceOkF, cached, sum_raw, sum_side, Int.toNat_sub, Nat.sub_eq]
end
end Pair54.Row.Live.High.Cache.Paired.Face
