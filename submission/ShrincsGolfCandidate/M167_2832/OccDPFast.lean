-- optimize-occdp: v2
import ShrincsGolfCandidate.M167_2832.OccDP
import ShrincsGolfCandidate.M167_2832.OccDPTables

/-!
# Fast Kernel-Verified `OccDP` Evaluator (`OccDPFast.lean`)

Drop-in kernel-verified acceleration layer over untouched `OccDP.lean`:
1. Direct primitive `Nat` arithmetic (`Nat.add`/`Nat.mul`/`Nat.sub`/`Nat.div`/`Nat.ble`)
   with precomputed literal `UNIT`/`UNIT - 1`/saturation threshold (zero `Nat.div` when saturated).
2. Column-transposed `Cols8` matrix layout (eliminates `dropRow` and `Row8.get` inside `mkTmpRow`).
3. Pre-reversed `b16P` and pre-scaled reversed `b16T` tables (eliminates `listGetListNat`,
   `listGetNat`, and `* UNIT` inside inner loops).
4. Fused `rootProjStepK0Fast` (computes only diagonal `m = min z 7` instead of all 8 columns),
   fused `stepKmAndRootK0Fast` (shares `tmp` between `p_{k+1}` and `v_k` in `runPrefFast`),
   precomputed `p1FullLit` (skips step 1 of `runPrefFast`), and `stepMatInitLFast`
   (uses `b16PrefSumRevLit` to skip `mkTmpRow` dot products on `m10` in `runMainFast`).

Proves `runMainFast_eq` and `runPrefFast_eq` directly against `OccDP.diagVal` and `OccDP.prefVal`
with zero new axioms.
-/

namespace ShrincsGolfCandidate.M167_2832.OccDPFast

open ShrincsGolfCandidate.M167_2832.OccLocal
open ShrincsGolfCandidate.M167_2832.OccLocalDataL
open ShrincsGolfCandidate.M167_2832.OccDP
open ShrincsGolfCandidate.M167_2832.OccDPTables
open scoped BigOperators

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-! ### 1. Primitive `Nat` Helpers -/

@[inline] def minNat (a b : Nat) : Nat :=
  if Nat.ble a b then a else b

@[inline] def rnd1Fast (x : Nat) : Nat :=
  if Nat.ble unitSqThreshLit x then unitLit
  else Nat.div (Nat.add x unitM1Lit) unitLit

def dotNatFast : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => Nat.add (Nat.mul a b) (dotNatFast as bs)

def dropFast {α : Type _} : Nat → List α → List α
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => dropFast n xs

def takeFast {α : Type _} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: takeFast n xs

def headListNat : List (List Nat) → List Nat
  | [] => []
  | a :: _ => a

def headNat : List Nat → Nat
  | [] => 0
  | a :: _ => a

private theorem nat_ble_false {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.ble_eq.mp hb) h

private theorem minNat_eq (a b : Nat) : minNat a b = min a b := by
  unfold minNat
  by_cases h : a ≤ b
  · rw [show Nat.ble a b = true from Nat.ble_eq.mpr h, if_pos rfl]; exact (Nat.min_eq_left h).symm
  · rw [nat_ble_false h, if_neg (by decide)]; exact (Nat.min_eq_right (by omega)).symm

private theorem rnd1Fast_eq (x : Nat) : rnd1Fast x = rnd1 x := by
  unfold rnd1Fast rnd1 cdiv
  rw [unitSqThreshLit_eq, unitLit_eq, unitM1Lit_eq]
  have hu : 0 < UNIT := unit_pos_nat
  have hmul : (UNIT - 1) * UNIT + UNIT = UNIT * UNIT := by
    calc (UNIT - 1) * UNIT + UNIT = (UNIT - 1 + 1) * UNIT := by ring
    _ = UNIT * UNIT := by rw [Nat.sub_add_cancel hu]
  change (if Nat.ble ((UNIT - 1) * UNIT + 1) x then UNIT else (x + (UNIT - 1)) / UNIT) =
    min UNIT ((x + UNIT - 1) / UNIT)
  have hadd : x + (UNIT - 1) = x + UNIT - 1 := by omega
  rw [hadd]
  by_cases h : (UNIT - 1) * UNIT + 1 ≤ x
  · rw [show Nat.ble ((UNIT - 1) * UNIT + 1) x = true from Nat.ble_eq.mpr h, if_pos rfl]
    have hge : UNIT * UNIT ≤ x + UNIT - 1 := by omega
    have hdiv : UNIT ≤ (x + UNIT - 1) / UNIT := (Nat.le_div_iff_mul_le hu).mpr hge
    exact (Nat.min_eq_left hdiv).symm
  · rw [nat_ble_false h, if_neg (by decide)]
    have hlt : x + UNIT - 1 < UNIT * UNIT := by omega
    have hdiv : (x + UNIT - 1) / UNIT < UNIT := (Nat.div_lt_iff_lt_mul hu).mpr hlt
    exact (Nat.min_eq_right (Nat.le_of_lt hdiv)).symm

private theorem dotNatFast_eq (xs ys : List Nat) : dotNatFast xs ys = dotNat xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons a as ih =>
    cases ys with
    | nil => rfl
    | cons b bs => simp only [dotNatFast, dotNat, ih bs]; rfl

private theorem dropFast_eq {α : Type _} (n : Nat) (xs : List α) : dropFast n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact ih xs

private theorem takeFast_eq {α : Type _} (n : Nat) (xs : List α) : takeFast n xs = xs.take n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp only [takeFast, List.take_succ_cons, ih xs]

/-! ### 2. Column-Transposed Fast Step & Fused Runners -/

structure Cols8 where
  c0 : List Nat
  c1 : List Nat
  c2 : List Nat
  c3 : List Nat
  c4 : List Nat
  c5 : List Nat
  c6 : List Nat
  c7 : List Nat

def toCols8 (old : List Row8) : Cols8 :=
  let d1 := match old with | [] => [] | _ :: t => t
  let d2 := match d1 with | [] => [] | _ :: t => t
  let d3 := match d2 with | [] => [] | _ :: t => t
  let d4 := match d3 with | [] => [] | _ :: t => t
  let d5 := match d4 with | [] => [] | _ :: t => t
  let d6 := match d5 with | [] => [] | _ :: t => t
  let d7 := match d6 with | [] => [] | _ :: t => t
  ⟨old.map Row8.c0, d1.map Row8.c1, d2.map Row8.c2, d3.map Row8.c3,
   d4.map Row8.c4, d5.map Row8.c5, d6.map Row8.c6, d7.map Row8.c7⟩

def mkTmpTail (bqz : List Nat) : List Nat → List Nat → Nat → List Nat
  | _, _, 0 => []
  | t :: ts, c7s, rem + 1 =>
    let tail7 := match c7s with | [] => [] | _ :: r => r
    rnd1Fast (Nat.add t (dotNatFast bqz c7s)) :: mkTmpTail bqz ts tail7 rem
  | [], c7s, rem + 1 =>
    let tail7 := match c7s with | [] => [] | _ :: r => r
    rnd1Fast (dotNatFast bqz c7s) :: mkTmpTail bqz [] tail7 rem

def mkTmpRowFast (bqz tqz : List Nat) (cols : Cols8) (z : Nat) : List Nat :=
  match z, tqz with
  | 0, t0 :: _ =>
    [rnd1Fast (Nat.add t0 (dotNatFast bqz cols.c0))]
  | 1, t0 :: t1 :: _ =>
    [rnd1Fast (Nat.add t0 (dotNatFast bqz cols.c0)),
     rnd1Fast (Nat.add t1 (dotNatFast bqz cols.c1))]
  | 2, t0 :: t1 :: t2 :: _ =>
    [rnd1Fast (Nat.add t0 (dotNatFast bqz cols.c0)),
     rnd1Fast (Nat.add t1 (dotNatFast bqz cols.c1)),
     rnd1Fast (Nat.add t2 (dotNatFast bqz cols.c2))]
  | 3, t0 :: t1 :: t2 :: t3 :: _ =>
    [rnd1Fast (Nat.add t0 (dotNatFast bqz cols.c0)),
     rnd1Fast (Nat.add t1 (dotNatFast bqz cols.c1)),
     rnd1Fast (Nat.add t2 (dotNatFast bqz cols.c2)),
     rnd1Fast (Nat.add t3 (dotNatFast bqz cols.c3))]
  | 4, t0 :: t1 :: t2 :: t3 :: t4 :: _ =>
    [rnd1Fast (Nat.add t0 (dotNatFast bqz cols.c0)),
     rnd1Fast (Nat.add t1 (dotNatFast bqz cols.c1)),
     rnd1Fast (Nat.add t2 (dotNatFast bqz cols.c2)),
     rnd1Fast (Nat.add t3 (dotNatFast bqz cols.c3)),
     rnd1Fast (Nat.add t4 (dotNatFast bqz cols.c4))]
  | 5, t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: _ =>
    [rnd1Fast (Nat.add t0 (dotNatFast bqz cols.c0)),
     rnd1Fast (Nat.add t1 (dotNatFast bqz cols.c1)),
     rnd1Fast (Nat.add t2 (dotNatFast bqz cols.c2)),
     rnd1Fast (Nat.add t3 (dotNatFast bqz cols.c3)),
     rnd1Fast (Nat.add t4 (dotNatFast bqz cols.c4)),
     rnd1Fast (Nat.add t5 (dotNatFast bqz cols.c5))]
  | 6, t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: _ =>
    [rnd1Fast (Nat.add t0 (dotNatFast bqz cols.c0)),
     rnd1Fast (Nat.add t1 (dotNatFast bqz cols.c1)),
     rnd1Fast (Nat.add t2 (dotNatFast bqz cols.c2)),
     rnd1Fast (Nat.add t3 (dotNatFast bqz cols.c3)),
     rnd1Fast (Nat.add t4 (dotNatFast bqz cols.c4)),
     rnd1Fast (Nat.add t5 (dotNatFast bqz cols.c5)),
     rnd1Fast (Nat.add t6 (dotNatFast bqz cols.c6))]
  | n + 7, t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: trest =>
    rnd1Fast (Nat.add t0 (dotNatFast bqz cols.c0)) ::
    rnd1Fast (Nat.add t1 (dotNatFast bqz cols.c1)) ::
    rnd1Fast (Nat.add t2 (dotNatFast bqz cols.c2)) ::
    rnd1Fast (Nat.add t3 (dotNatFast bqz cols.c3)) ::
    rnd1Fast (Nat.add t4 (dotNatFast bqz cols.c4)) ::
    rnd1Fast (Nat.add t5 (dotNatFast bqz cols.c5)) ::
    rnd1Fast (Nat.add t6 (dotNatFast bqz cols.c6)) ::
    mkTmpTail bqz trest cols.c7 (n + 1)
  | _, _ => []

def mkTmpInitL (psqz tqz : List Nat) (z : Nat) : List Nat :=
  match z, psqz, tqz with
  | 0, p0 :: _, t0 :: _ =>
    [rnd1Fast (Nat.add t0 (Nat.mul p0 tvLLit.c0))]
  | 1, p0 :: p1 :: _, t0 :: t1 :: _ =>
    [rnd1Fast (Nat.add t0 (Nat.mul p0 tvLLit.c0)),
     rnd1Fast (Nat.add t1 (Nat.mul p1 tvLLit.c1))]
  | 2, p0 :: p1 :: p2 :: _, t0 :: t1 :: t2 :: _ =>
    [rnd1Fast (Nat.add t0 (Nat.mul p0 tvLLit.c0)),
     rnd1Fast (Nat.add t1 (Nat.mul p1 tvLLit.c1)),
     rnd1Fast (Nat.add t2 (Nat.mul p2 tvLLit.c2))]
  | 3, p0 :: p1 :: p2 :: p3 :: _, t0 :: t1 :: t2 :: t3 :: _ =>
    [rnd1Fast (Nat.add t0 (Nat.mul p0 tvLLit.c0)),
     rnd1Fast (Nat.add t1 (Nat.mul p1 tvLLit.c1)),
     rnd1Fast (Nat.add t2 (Nat.mul p2 tvLLit.c2)),
     rnd1Fast (Nat.add t3 (Nat.mul p3 tvLLit.c3))]
  | 4, p0 :: p1 :: p2 :: p3 :: p4 :: _, t0 :: t1 :: t2 :: t3 :: t4 :: _ =>
    [rnd1Fast (Nat.add t0 (Nat.mul p0 tvLLit.c0)),
     rnd1Fast (Nat.add t1 (Nat.mul p1 tvLLit.c1)),
     rnd1Fast (Nat.add t2 (Nat.mul p2 tvLLit.c2)),
     rnd1Fast (Nat.add t3 (Nat.mul p3 tvLLit.c3)),
     rnd1Fast (Nat.add t4 (Nat.mul p4 tvLLit.c4))]
  | 5, p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: _, t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: _ =>
    [rnd1Fast (Nat.add t0 (Nat.mul p0 tvLLit.c0)),
     rnd1Fast (Nat.add t1 (Nat.mul p1 tvLLit.c1)),
     rnd1Fast (Nat.add t2 (Nat.mul p2 tvLLit.c2)),
     rnd1Fast (Nat.add t3 (Nat.mul p3 tvLLit.c3)),
     rnd1Fast (Nat.add t4 (Nat.mul p4 tvLLit.c4)),
     rnd1Fast (Nat.add t5 (Nat.mul p5 tvLLit.c5))]
  | 6, p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: _, t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: _ =>
    [rnd1Fast (Nat.add t0 (Nat.mul p0 tvLLit.c0)),
     rnd1Fast (Nat.add t1 (Nat.mul p1 tvLLit.c1)),
     rnd1Fast (Nat.add t2 (Nat.mul p2 tvLLit.c2)),
     rnd1Fast (Nat.add t3 (Nat.mul p3 tvLLit.c3)),
     rnd1Fast (Nat.add t4 (Nat.mul p4 tvLLit.c4)),
     rnd1Fast (Nat.add t5 (Nat.mul p5 tvLLit.c5)),
     rnd1Fast (Nat.add t6 (Nat.mul p6 tvLLit.c6))]
  | n + 7, p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: _, t0 :: t1 :: t2 :: t3 :: t4 :: t5 :: t6 :: _ =>
    rnd1Fast (Nat.add t0 (Nat.mul p0 tvLLit.c0)) ::
    rnd1Fast (Nat.add t1 (Nat.mul p1 tvLLit.c1)) ::
    rnd1Fast (Nat.add t2 (Nat.mul p2 tvLLit.c2)) ::
    rnd1Fast (Nat.add t3 (Nat.mul p3 tvLLit.c3)) ::
    rnd1Fast (Nat.add t4 (Nat.mul p4 tvLLit.c4)) ::
    rnd1Fast (Nat.add t5 (Nat.mul p5 tvLLit.c5)) ::
    rnd1Fast (Nat.add t6 (Nat.mul p6 tvLLit.c6)) ::
    List.replicate (n + 1) unitLit
  | _, _, _ => []

def mkRowFast (kz : List (List Nat)) (tmp : List Nat) : Row8 :=
  match kz with
  | [r0] =>
    ⟨rnd1Fast (dotNatFast r0 tmp), unitLit, unitLit, unitLit, unitLit, unitLit, unitLit, unitLit⟩
  | [r0, r1] =>
    ⟨rnd1Fast (dotNatFast r0 tmp), rnd1Fast (dotNatFast r1 tmp),
     unitLit, unitLit, unitLit, unitLit, unitLit, unitLit⟩
  | [r0, r1, r2] =>
    ⟨rnd1Fast (dotNatFast r0 tmp), rnd1Fast (dotNatFast r1 tmp), rnd1Fast (dotNatFast r2 tmp),
     unitLit, unitLit, unitLit, unitLit, unitLit⟩
  | [r0, r1, r2, r3] =>
    ⟨rnd1Fast (dotNatFast r0 tmp), rnd1Fast (dotNatFast r1 tmp),
     rnd1Fast (dotNatFast r2 tmp), rnd1Fast (dotNatFast r3 tmp),
     unitLit, unitLit, unitLit, unitLit⟩
  | [r0, r1, r2, r3, r4] =>
    ⟨rnd1Fast (dotNatFast r0 tmp), rnd1Fast (dotNatFast r1 tmp),
     rnd1Fast (dotNatFast r2 tmp), rnd1Fast (dotNatFast r3 tmp),
     rnd1Fast (dotNatFast r4 tmp), unitLit, unitLit, unitLit⟩
  | [r0, r1, r2, r3, r4, r5] =>
    ⟨rnd1Fast (dotNatFast r0 tmp), rnd1Fast (dotNatFast r1 tmp),
     rnd1Fast (dotNatFast r2 tmp), rnd1Fast (dotNatFast r3 tmp),
     rnd1Fast (dotNatFast r4 tmp), rnd1Fast (dotNatFast r5 tmp), unitLit, unitLit⟩
  | [r0, r1, r2, r3, r4, r5, r6] =>
    ⟨rnd1Fast (dotNatFast r0 tmp), rnd1Fast (dotNatFast r1 tmp),
     rnd1Fast (dotNatFast r2 tmp), rnd1Fast (dotNatFast r3 tmp),
     rnd1Fast (dotNatFast r4 tmp), rnd1Fast (dotNatFast r5 tmp),
     rnd1Fast (dotNatFast r6 tmp), unitLit⟩
  | [r0, r1, r2, r3, r4, r5, r6, r7] =>
    ⟨rnd1Fast (dotNatFast r0 tmp), rnd1Fast (dotNatFast r1 tmp),
     rnd1Fast (dotNatFast r2 tmp), rnd1Fast (dotNatFast r3 tmp),
     rnd1Fast (dotNatFast r4 tmp), rnd1Fast (dotNatFast r5 tmp),
     rnd1Fast (dotNatFast r6 tmp), rnd1Fast (dotNatFast r7 tmp)⟩
  | _ => ⟨unitLit, unitLit, unitLit, unitLit, unitLit, unitLit, unitLit, unitLit⟩

def stepKmLoop (dropT : Nat) (cols : Cols8) :
    Nat → Nat → List (List (List Nat)) → List (List Nat) → List (List Nat) → List Row8
  | 0, _, _, _, _ => []
  | rem + 1, z, kz :: krest, bqz :: brest, tqz :: trest =>
    let tmp := mkTmpRowFast bqz (dropFast dropT tqz) cols z
    mkRowFast kz tmp :: stepKmLoop dropT cols rem (Nat.add z 1) krest brest trest
  | _, _, _, _, _ => []

def stepMatKmFast (q : Nat) (old : List Row8) : List Row8 :=
  let zmax := minNat q zcLit
  let dropT := Nat.sub zcLit zmax
  let dropQ := Nat.sub qCutLit q
  let cols := toCols8 old
  stepKmLoop dropT cols (Nat.add zmax 1) 0 kmFullLit
    (dropFast dropQ b16PRevLit) (dropFast dropQ b16TUnitRevLit)

def stepInitLLoop (dropT : Nat) :
    Nat → Nat → List (List (List Nat)) → List (List Nat) → List (List Nat) → List Row8
  | 0, _, _, _, _ => []
  | rem + 1, z, kz :: krest, psqz :: psrest, tqz :: trest =>
    let tmp := mkTmpInitL (dropFast dropT psqz) (dropFast dropT tqz) z
    mkRowFast kz tmp :: stepInitLLoop dropT rem (Nat.add z 1) krest psrest trest
  | _, _, _, _, _ => []

def stepMatInitLFast (q : Nat) : List Row8 :=
  let zmax := minNat q zcLit
  let dropT := Nat.sub zcLit zmax
  let dropQ := Nat.sub qCutLit q
  stepInitLLoop dropT (Nat.add zmax 1) 0 kmFullLit
    (dropFast dropQ b16PrefSumRevLit) (dropFast dropQ b16TUnitRevLit)

def dotRowDiagTail : List Nat → List Row8 → Nat
  | [], _ => 0
  | _, [] => 0
  | p :: ps, r :: rs => Nat.add (Nat.mul p r.c7) (dotRowDiagTail ps rs)

def dotRowDiagFast (bq : List Nat) (mat : List Row8) : Nat :=
  match bq, mat with
  | p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: ps,
    r0 :: r1 :: r2 :: r3 :: r4 :: r5 :: r6 :: rs =>
    Nat.add (Nat.mul p0 r0.c0)
      (Nat.add (Nat.mul p1 r1.c1)
        (Nat.add (Nat.mul p2 r2.c2)
          (Nat.add (Nat.mul p3 r3.c3)
            (Nat.add (Nat.mul p4 r4.c4)
              (Nat.add (Nat.mul p5 r5.c5)
                (Nat.add (Nat.mul p6 r6.c6) (dotRowDiagTail ps rs)))))))
  | p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: _, r0 :: r1 :: r2 :: r3 :: r4 :: r5 :: _ =>
    Nat.add (Nat.mul p0 r0.c0)
      (Nat.add (Nat.mul p1 r1.c1)
        (Nat.add (Nat.mul p2 r2.c2)
          (Nat.add (Nat.mul p3 r3.c3)
            (Nat.add (Nat.mul p4 r4.c4) (Nat.mul p5 r5.c5)))))
  | p0 :: p1 :: p2 :: p3 :: p4 :: _, r0 :: r1 :: r2 :: r3 :: r4 :: _ =>
    Nat.add (Nat.mul p0 r0.c0)
      (Nat.add (Nat.mul p1 r1.c1)
        (Nat.add (Nat.mul p2 r2.c2)
          (Nat.add (Nat.mul p3 r3.c3) (Nat.mul p4 r4.c4))))
  | p0 :: p1 :: p2 :: p3 :: _, r0 :: r1 :: r2 :: r3 :: _ =>
    Nat.add (Nat.mul p0 r0.c0)
      (Nat.add (Nat.mul p1 r1.c1)
        (Nat.add (Nat.mul p2 r2.c2) (Nat.mul p3 r3.c3)))
  | p0 :: p1 :: p2 :: _, r0 :: r1 :: r2 :: _ =>
    Nat.add (Nat.mul p0 r0.c0) (Nat.add (Nat.mul p1 r1.c1) (Nat.mul p2 r2.c2))
  | p0 :: p1 :: _, r0 :: r1 :: _ =>
    Nat.add (Nat.mul p0 r0.c0) (Nat.mul p1 r1.c1)
  | p0 :: _, r0 :: _ => Nat.mul p0 r0.c0
  | _, _ => 0

def rootProjFast (q : Nat) (mat : List Row8) : Nat :=
  let zmax := minNat q zcLit
  let dropT := Nat.sub zcLit zmax
  let dropQ := Nat.sub qCutLit q
  let bq := headListNat (dropFast dropQ b16PRevLit)
  let tqUnit := headNat (dropFast dropT (headListNat (dropFast dropQ b16TUnitRevLit)))
  rnd1Fast (Nat.add tqUnit (dotRowDiagFast bq mat))

def rootStepK0Loop (dropT : Nat) (cols : Cols8) :
    Nat → Nat → List Nat → List (List Nat) → List (List Nat) → List (List Nat) → Nat
  | 0, _, _, _, _, _ => 0
  | rem + 1, z, p :: ps, kdz :: kdrest, bqz :: brest, tqz :: trest =>
    let tmp := mkTmpRowFast bqz (dropFast dropT tqz) cols z
    let diag := rnd1Fast (dotNatFast kdz tmp)
    Nat.add (Nat.mul p diag) (rootStepK0Loop dropT cols rem (Nat.add z 1) ps kdrest brest trest)
  | _, _, _, _, _, _ => 0

def rootProjStepK0Fast (q : Nat) (old : List Row8) : Nat :=
  let zmax := minNat q zcLit
  let dropT := Nat.sub zcLit zmax
  let dropQ := Nat.sub qCutLit q
  let bpq := dropFast dropQ b16PRevLit
  let btuq := dropFast dropQ b16TUnitRevLit
  let bq := headListNat bpq
  let tqUnit := headNat (dropFast dropT (headListNat btuq))
  let cols := toCols8 old
  rnd1Fast (Nat.add tqUnit (rootStepK0Loop dropT cols (Nat.add zmax 1) 0 bq k0DiagLit bpq btuq))

def stepKmRootK0Loop (dropT : Nat) (cols : Cols8) :
    Nat → Nat → List (List (List Nat)) → List Nat → List (List Nat) →
    List (List Nat) → List (List Nat) → List Row8 × Nat
  | 0, _, _, _, _, _, _ => ([], 0)
  | rem + 1, z, kz :: krest, p :: ps, kdz :: kdrest, bqz :: brest, tqz :: trest =>
    let tmp := mkTmpRowFast bqz (dropFast dropT tqz) cols z
    let row := mkRowFast kz tmp
    let diag := rnd1Fast (dotNatFast kdz tmp)
    let (rows, acc) := stepKmRootK0Loop dropT cols rem (Nat.add z 1) krest ps kdrest brest trest
    (row :: rows, Nat.add (Nat.mul p diag) acc)
  | _, _, _, _, _, _, _ => ([], 0)

def stepKmAndRootK0Fast (q : Nat) (old : List Row8) : List Row8 × Nat :=
  let zmax := minNat q zcLit
  let dropT := Nat.sub zcLit zmax
  let dropQ := Nat.sub qCutLit q
  let bpq := dropFast dropQ b16PRevLit
  let btuq := dropFast dropQ b16TUnitRevLit
  let bq := headListNat bpq
  let tqUnit := headNat (dropFast dropT (headListNat btuq))
  let cols := toCols8 old
  let (rows, acc) :=
    stepKmRootK0Loop dropT cols (Nat.add zmax 1) 0 kmFullLit bq k0DiagLit bpq btuq
  (rows, rnd1Fast (Nat.add tqUnit acc))

def runMainFast (q : Nat) : List Nat :=
  let m10 := stepMatInitLFast q
  let d10 := rootProjFast q m10
  let m9  := stepMatKmFast q m10
  let d9  := rootProjFast q m9
  let m8  := stepMatKmFast q m9
  let d8  := rootProjFast q m8
  let m7  := stepMatKmFast q m8
  let d7  := rootProjFast q m7
  let m6  := stepMatKmFast q m7
  let d6  := rootProjFast q m6
  let m5  := stepMatKmFast q m6
  let d5  := rootProjFast q m5
  let m4  := stepMatKmFast q m5
  let d4  := rootProjFast q m4
  let m3  := stepMatKmFast q m4
  let m2  := stepMatKmFast q m3
  let m1  := stepMatKmFast q m2
  let d0  := rootProjStepK0Fast q m1
  [d0, d4, d5, d6, d7, d8, d9, d10]

def runPrefFast (q : Nat) : List Nat :=
  let p1 := takeFast (Nat.add (minNat q zcLit) 1) p1FullLit
  let p2 := stepMatKmFast q p1
  let (p3, v2) := stepKmAndRootK0Fast q p2
  let (p4, v3) := stepKmAndRootK0Fast q p3
  let (p5, v4) := stepKmAndRootK0Fast q p4
  let (p6, v5) := stepKmAndRootK0Fast q p5
  let v6 := rootProjStepK0Fast q p6
  [v2, v3, v4, v5, v6]

/-! ### 3. Public Spec Bridges for `OccDPTables` -/

private def b16TailGoSpec (n den ps k : Nat) : Nat → List Nat
  | 0 => []
  | rem + 1 =>
    let ps' := if k ≤ n then ps + n.choose k * 15 ^ (n - k) else ps
    let t := if k < n then cdiv ((den - ps') * UNIT) den else 0
    t :: b16TailGoSpec n den ps' (k + 1) rem

private def b16TailRowSpec (n : Nat) : List Nat :=
  b16TailGoSpec n (16 ^ n) 0 0 (ZC + 1)

private def b16TailTblSpec : List (List Nat) :=
  (List.range (Q_CUT + 1)).map b16TailRowSpec

private def splitRows26Spec : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | r + 1, xs => xs.take (ZC + 1) :: splitRows26Spec r (xs.drop (ZC + 1))

private theorem b16TLit_eq_spec : b16TLit = b16TailTblSpec := by decide +kernel

private theorem locRows0_eq_spec :
    locRowsFast true = splitRows26Spec 28 OccLocalData0.loc0Arr160.toList := by decide +kernel

private theorem locRowsM_eq_spec :
    locRowsFast false = splitRows26Spec 28 OccLocalDataM.locMArr160.toList := by decide +kernel

attribute [local irreducible]
  unitLit unitM1Lit unitSqThreshLit qCutLit zcLit tvLLit
  b16PLit b16TLit k0Lit kmLit
  b16PRevLit b16TUnitRevLit b16PrefSumRevLit kmFullLit k0DiagLit p1FullLit

private theorem listGetNat_map_range (n : Nat) (f : Nat → Nat) {i : Nat} (hi : i < n) :
    listGetNat ((List.range n).map f) i = f i := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length),
      listGetNat (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih =>
      intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range n) i (by simpa using hi)]; simp

private theorem listGetListNat_map_range (n : Nat) (f : Nat → List Nat) {i : Nat} (hi : i < n) :
    listGetListNat ((List.range n).map f) i = f i := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length),
      listGetListNat (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih =>
      intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range n) i (by simpa using hi)]; simp

private theorem listGetList2Nat_map_range (n : Nat) (f : Nat → List (List Nat)) {i : Nat} (hi : i < n) :
    listGetList2Nat ((List.range n).map f) i = f i := by
  have hgen : ∀ (l : List Nat) (j : Nat) (hj : j < l.length),
      listGetList2Nat (l.map f) j = f (l[j]'hj) := by
    intro l; induction l with
    | nil => intro j hj; simp at hj
    | cons a as ih =>
      intro j hj; cases j with | zero => rfl | succ j' => exact ih j' (Nat.lt_of_succ_lt_succ hj)
  rw [hgen (List.range n) i (by simpa using hi)]; simp

private theorem listGetNat_take (n u : Nat) (xs : List Nat) (hu : u < n) :
    listGetNat (xs.take n) u = listGetNat xs u := by
  induction n generalizing u xs with
  | zero => omega
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a as =>
      cases u with
      | zero => rfl
      | succ u' => exact ih u' as (Nat.lt_of_succ_lt_succ hu)

private theorem listGetNat_drop (n u : Nat) (xs : List Nat) :
    listGetNat (xs.drop n) u = listGetNat xs (n + u) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons a as =>
      simp only [List.drop_succ_cons, ih as]
      rw [show n + 1 + u = (n + u) + 1 by omega]; rfl

private theorem listGetNat_splitRows26Spec (r k u : Nat) (xs : List Nat) (hk : k < r) (hu : u ≤ ZC) :
    listGetNat (listGetListNat (splitRows26Spec r xs) k) u = listGetNat xs (k * (ZC + 1) + u) := by
  induction r generalizing k xs with
  | zero => omega
  | succ r ih =>
    cases k with
    | zero =>
      simp only [splitRows26Spec, listGetListNat, Nat.zero_mul, Nat.zero_add]
      exact listGetNat_take (ZC + 1) u xs (by omega)
    | succ k' =>
      simp only [splitRows26Spec, listGetListNat]
      rw [ih k' (xs.drop (ZC + 1)) (Nat.lt_of_succ_lt_succ hk), listGetNat_drop]
      congr 1; ring

private theorem listGetNat_toList_eq_getD (arr : Array Nat) (i : Nat) :
    listGetNat arr.toList i = arr.getD i 0 := by
  have hgen : ∀ (l : List Nat) (j : Nat), listGetNat l j = l.getD j 0 := by
    intro l; induction l with
    | nil => intro j; cases j <;> rfl
    | cons a as ih => intro j; cases j with | zero => rfl | succ j' => exact ih j'
  rw [hgen, Array.getD, List.getD_eq_getElem?_getD]
  by_cases hi : i < arr.size
  · have hlt : i < arr.toList.length := by simpa using hi
    rw [dif_pos hi, List.getElem?_eq_getElem hlt]; rfl
  · have hge : arr.toList.length ≤ i := by simpa using Nat.le_of_not_lt hi
    rw [dif_neg hi, List.getElem?_eq_none hge]; rfl

private theorem locRowsFast_get (is0 : Bool) {v o u : Nat} (hvo : v + o ≤ 6) (hu : u ≤ ZC) :
    listGetNat (listGetListNat (locRowsFast is0) (v * (15 - v) / 2 + o)) u = locGL160 is0 v o u := by
  have hidx : v * (15 - v) / 2 + o < 28 := by
    have hv : v ≤ 6 := by omega
    have ho : o ≤ 6 := by omega
    interval_cases v <;> omega
  cases is0
  · rw [locRowsM_eq_spec]
    simp only [locGL160, hvo, hu, and_self, ↓reduceIte, Bool.false_eq_true]
    rw [listGetNat_splitRows26Spec 28 _ u _ hidx hu, listGetNat_toList_eq_getD]
  · rw [locRows0_eq_spec]
    simp only [locGL160, hvo, hu, and_self, ↓reduceIte]
    rw [listGetNat_splitRows26Spec 28 _ u _ hidx hu, listGetNat_toList_eq_getD]

private theorem foldl_add_range' (lo len : Nat) (f : Nat → Nat) :
    (List.range' lo len).foldl (fun acc v => acc + f v) 0 =
      ∑ v ∈ Finset.Ico lo (lo + len), f v := by
  have hgen : ∀ (n start init : Nat),
      (List.range' start n).foldl (fun acc v => acc + f v) init =
        init + ∑ v ∈ Finset.Ico start (start + n), f v := by
    intro n; induction n with
    | zero => intro start init; simp [List.range']
    | succ n ih =>
      intro start init
      rw [List.range'_succ, List.foldl_cons, ih (start + 1) (init + f start)]
      have hico : Finset.Ico start (start + (n + 1)) =
          insert start (Finset.Ico (start + 1) (start + 1 + n)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp), Nat.add_assoc]
  simpa using hgen len lo 0

private theorem listGetNat_b16PmfRowFast (n k : Nat) (hk : k ≤ min n ZC) :
    listGetNat (b16PmfRowFast n) k = b16Pmf n k := by
  unfold b16PmfRowFast b16Pmf
  exact listGetNat_map_range (min n ZC + 1) _ (by omega)

private theorem b16PLit_row {n : Nat} (hn : n ≤ Q_CUT) :
    listGetListNat b16PLit n = b16PmfRowFast n := by
  rw [b16PLit_eq]; unfold b16PmfTbl
  exact listGetListNat_map_range (Q_CUT + 1) _ (by omega)

private theorem b16PLit_entry {n k : Nat} (hn : n ≤ Q_CUT) (hk : k ≤ min n ZC) :
    listGetNat (listGetListNat b16PLit n) k = b16Pmf n k := by
  rw [b16PLit_row hn]; exact listGetNat_b16PmfRowFast n k hk

private theorem b16PLit_length : b16PLit.length = Q_CUT + 1 := by
  rw [b16PLit_eq]; unfold b16PmfTbl; simp

private theorem b16PLit_row_length {n : Nat} (hn : n ≤ Q_CUT) :
    (listGetListNat b16PLit n).length = min n ZC + 1 := by
  rw [b16PLit_row hn]; unfold b16PmfRowFast; simp

private theorem b16TailRowSpec_get (n t : Nat) (ht : t ≤ ZC) :
    listGetNat (b16TailRowSpec n) t = b16Tail n t := by
  have hgo : ∀ (rem k ps : Nat),
      ps = (∑ i ∈ Finset.range k, n.choose i * 15 ^ (n - i)) →
      ∀ j < rem,
        listGetNat (b16TailGoSpec n (16 ^ n) ps k rem) j = b16Tail n (k + j) := by
    intro rem; induction rem with
    | zero => intro _ _ _ _ hj; omega
    | succ rem ih =>
      intro k ps hps j hj
      cases j with
      | zero =>
        simp only [b16TailGoSpec, listGetNat, Nat.add_zero, b16Tail]
        by_cases hkn : k < n
        · have hle : k ≤ n := Nat.le_of_lt hkn
          rw [if_pos hle, if_pos hkn, if_pos hkn, hps, Finset.sum_range_succ]
        · rw [if_neg hkn, if_neg hkn]
      | succ j' =>
        simp only [b16TailGoSpec, listGetNat]
        have hps' : (if k ≤ n then ps + n.choose k * 15 ^ (n - k) else ps) =
            ∑ i ∈ Finset.range (k + 1), n.choose i * 15 ^ (n - i) := by
          rw [Finset.sum_range_succ, hps]
          split_ifs with hle
          · rfl
          · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.add_zero]
        have hres := ih (k + 1) _ hps' j' (Nat.lt_of_succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using hres
  simpa [b16TailRowSpec] using hgo (ZC + 1) 0 0 rfl t (by omega)

private theorem b16TLit_length : b16TLit.length = Q_CUT + 1 := by
  rw [b16TLit_eq_spec]; unfold b16TailTblSpec; simp

private theorem b16TLit_row {n : Nat} (hn : n ≤ Q_CUT) :
    listGetListNat b16TLit n = b16TailRowSpec n := by
  rw [b16TLit_eq_spec]; unfold b16TailTblSpec
  exact listGetListNat_map_range (Q_CUT + 1) _ (by omega)

private theorem b16TLit_row_length {n : Nat} (hn : n ≤ Q_CUT) :
    (listGetListNat b16TLit n).length = ZC + 1 := by
  have hlen : ∀ (n den ps k rem : Nat), (b16TailGoSpec n den ps k rem).length = rem := by
    intro n den ps k rem; induction rem generalizing ps k with
    | zero => rfl
    | succ rem ih => simp [b16TailGoSpec, ih]
  rw [b16TLit_row hn]; exact hlen n (16 ^ n) 0 0 (ZC + 1)

private theorem b16TLit_entry {n t : Nat} (hn : n ≤ Q_CUT) (ht : t ≤ ZC) :
    listGetNat (listGetListNat b16TLit n) t = b16Tail n t := by
  rw [b16TLit_row hn]; exact b16TailRowSpec_get n t ht

private theorem buildKFast_entry (is0 : Bool) {z m j : Nat}
    (hz : z ≤ ZC) (hm : m ≤ min z 6) (hj : j ≤ z) :
    listGetNat (listGetListNat (listGetList2Nat (buildKFast is0 b16PmfTbl) z) m) j =
      kEntry is0 z m j := by
  have hmz : m ≤ z := hm.trans (min_le_left _ _)
  have hm6 : m ≤ 6 := hm.trans (min_le_right _ _)
  unfold buildKFast
  rw [listGetList2Nat_map_range (ZC + 1) _ (by omega),
      listGetListNat_map_range (min z 6 + 1) _ (by omega),
      listGetNat_map_range (z + 1) _ (by omega)]
  unfold kEntry
  apply congrArg rnd2
  dsimp only
  rw [foldl_add_range']
  have hico : Finset.Ico (j - (z - m)) (j - (z - m) + (min m j + 1 - (j - (z - m)))) =
      Finset.Icc (j - (z - m)) (min m j) := by
    ext v; simp only [Finset.mem_Ico, Finset.mem_Icc, le_min_iff]; omega
  rw [hico]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvb := Finset.mem_Icc.mp hv
  have hv1 : j - (z - m) ≤ v := hvb.1
  have hv2 : v ≤ m := hvb.2.trans (min_le_left _ _)
  have hv3 : v ≤ j := hvb.2.trans (min_le_right _ _)
  have hpm : listGetNat (listGetListNat b16PmfTbl m) v = b16Pmf m v := by
    rw [← b16PLit_eq]; exact b16PLit_entry (by unfold ZC Q_CUT at *; omega) (by unfold ZC at *; omega)
  have hpzm : listGetNat (listGetListNat b16PmfTbl (z - m)) (j - v) = b16Pmf (z - m) (j - v) := by
    rw [← b16PLit_eq]; exact b16PLit_entry (by unfold ZC Q_CUT at *; omega) (by unfold ZC at *; omega)
  have hloc : listGetNat (listGetListNat (locRowsFast is0) (v * (15 - v) / 2 + (m - v)))
      ((z - m) - (j - v)) = locGL160 is0 v (m - v) ((z - m) - (j - v)) :=
    locRowsFast_get is0 (by omega) (by omega)
  rw [hpm, hpzm, hloc]

private theorem kmLit_row_len {z : Nat} (hz : z ≤ ZC) :
    (listGetList2Nat kmLit z).length = min z 6 + 1 := by
  rw [kmLit_eq]; unfold buildKFast
  rw [listGetList2Nat_map_range (ZC + 1) _ (by omega)]; simp

private theorem kmLit_inner_len {z m : Nat} (hz : z ≤ ZC) (hm : m ≤ min z 6) :
    (listGetListNat (listGetList2Nat kmLit z) m).length = z + 1 := by
  rw [kmLit_eq]; unfold buildKFast
  rw [listGetList2Nat_map_range (ZC + 1) _ (by omega),
      listGetListNat_map_range (min z 6 + 1) _ (by omega)]; simp

private theorem k0Lit_inner_len {z m : Nat} (hz : z ≤ ZC) (hm : m ≤ min z 6) :
    (listGetListNat (listGetList2Nat k0Lit z) m).length = z + 1 := by
  rw [k0Lit_eq]; unfold buildKFast
  rw [listGetList2Nat_map_range (ZC + 1) _ (by omega),
      listGetListNat_map_range (min z 6 + 1) _ (by omega)]; simp

/-! ### 4. Indexing Lemmas for Pre-Reversed & Pre-Scaled Tables -/

private theorem listGetNat_eq_getElem (xs : List Nat) (i : Nat) (hi : i < xs.length) :
    listGetNat xs i = xs[i]'hi := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

private theorem listGetListNat_eq_getElem (xs : List (List Nat)) (i : Nat) (hi : i < xs.length) :
    listGetListNat xs i = xs[i]'hi := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

private theorem listGetList2Nat_eq_getElem (xs : List (List (List Nat))) (i : Nat) (hi : i < xs.length) :
    listGetList2Nat xs i = xs[i]'hi := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

private theorem listGetRow_eq_getElem (xs : List Row8) (i : Nat) (hi : i < xs.length) :
    listGetRow xs i = xs[i]'hi := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i' => exact ih i' (Nat.lt_of_succ_lt_succ hi)

private theorem listGetRow_drop (k i : Nat) (rs : List Row8) :
    listGetRow (rs.drop k) i = listGetRow rs (k + i) := by
  induction k generalizing rs with
  | zero => simp
  | succ k ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      simp only [List.drop_succ_cons, ih rs]
      rw [show k + 1 + i = (k + i) + 1 by omega]; rfl

private theorem dotNatFast_eq_sum (xs ys : List Nat) :
    dotNatFast xs ys =
      ∑ i ∈ Finset.range (min xs.length ys.length), listGetNat xs i * listGetNat ys i := by
  induction xs generalizing ys with
  | nil => simp [dotNatFast]
  | cons a as ih =>
    cases ys with
    | nil => simp [dotNatFast]
    | cons b bs =>
      simp only [dotNatFast, List.length_cons]
      have hmin : min (as.length + 1) (bs.length + 1) = min as.length bs.length + 1 := by omega
      rw [hmin, Finset.sum_range_succ', ih bs, Nat.add_comm]
      rfl

private theorem dotNatFast_map (ps : List Nat) (rs : List Row8) (f : Row8 → Nat) :
    dotNatFast ps (rs.map f) =
      ∑ b ∈ Finset.range (min ps.length rs.length), listGetNat ps b * f (listGetRow rs b) := by
  induction ps generalizing rs with
  | nil => simp [dotNatFast]
  | cons p ps ih =>
    cases rs with
    | nil => simp [dotNatFast]
    | cons r rs =>
      simp only [List.map_cons, dotNatFast, List.length_cons]
      have hmin : min (ps.length + 1) (rs.length + 1) = min ps.length rs.length + 1 := by omega
      rw [hmin, Finset.sum_range_succ', ih rs, Nat.add_comm]
      rfl

private theorem list_sum_take_eq_finset_sum (xs : List Nat) (t : Nat) :
    (xs.take (t + 1)).sum = ∑ b ∈ Finset.range (min xs.length (t + 1)), listGetNat xs b := by
  induction xs generalizing t with
  | nil => simp
  | cons a as ih =>
    cases t with
    | zero => simp [listGetNat]
    | succ t' =>
      simp only [List.take_succ_cons, List.sum_cons, List.length_cons]
      have hmin : min (as.length + 1) (t' + 1 + 1) = min as.length (t' + 1) + 1 := by omega
      rw [hmin, Finset.sum_range_succ', ih t', Nat.add_comm]
      rfl

private theorem b16PRevLit_get {k : Nat} (hk : k ≤ Q_CUT) :
    b16PRevLit[k]'(by rw [b16PRevLit_eq, List.length_reverse, b16PLit_length]; omega) =
      listGetListNat b16PLit (Q_CUT - k) := by
  have hlen : b16PLit.length = Q_CUT + 1 := b16PLit_length
  have hk' : k < b16PLit.reverse.length := by rw [List.length_reverse, hlen]; omega
  have hidx : b16PLit.length - 1 - k = Q_CUT - k := by omega
  calc b16PRevLit[k]'(by rw [b16PRevLit_eq]; exact hk')
      = b16PLit.reverse[k]'hk' := by simp [b16PRevLit_eq]
    _ = b16PLit[b16PLit.length - 1 - k]'(by omega) := List.getElem_reverse hk'
    _ = b16PLit[Q_CUT - k]'(by omega) := by simp only [hidx]
    _ = listGetListNat b16PLit (Q_CUT - k) := (listGetListNat_eq_getElem b16PLit (Q_CUT - k) (by omega)).symm

private theorem b16TUnitRevLit_len : b16TUnitRevLit.length = Q_CUT + 1 := by
  rw [b16TUnitRevLit_eq, List.length_reverse, List.length_map, b16TLit_length]

private theorem b16TUnitRevLit_get {k : Nat} (hk : k ≤ Q_CUT) :
    b16TUnitRevLit[k]'(by rw [b16TUnitRevLit_len]; omega) =
      ((listGetListNat b16TLit (Q_CUT - k)).map (· * UNIT)).reverse := by
  have hlen : b16TLit.length = Q_CUT + 1 := b16TLit_length
  have hq : Q_CUT - k < b16TLit.length := by omega
  have hidx : b16TLit.length - 1 - k = Q_CUT - k := by omega
  have hk' : k < (b16TLit.map (fun row => (row.map (· * unitLit)).reverse)).reverse.length := by
    rw [List.length_reverse, List.length_map, hlen]; omega
  calc b16TUnitRevLit[k]'(by rw [b16TUnitRevLit_len]; omega)
      = (b16TLit.map (fun row => (row.map (· * unitLit)).reverse)).reverse[k]'hk' := by
          simp [b16TUnitRevLit_eq]
    _ = (b16TLit.map (fun row => (row.map (· * unitLit)).reverse))[b16TLit.length - 1 - k]'(by rw [List.length_map]; omega) := by
          simp [List.getElem_reverse hk']
    _ = ((b16TLit[b16TLit.length - 1 - k]'(by omega)).map (· * unitLit)).reverse := by
          rw [List.getElem_map]
    _ = ((b16TLit[Q_CUT - k]'hq).map (· * UNIT)).reverse := by
          rw [unitLit_eq]; simp only [hidx]
    _ = ((listGetListNat b16TLit (Q_CUT - k)).map (· * UNIT)).reverse := by
          rw [← listGetListNat_eq_getElem b16TLit (Q_CUT - k) hq]

private theorem b16TUnitRow_get {qz zmax j : Nat}
    (hqz : qz ≤ Q_CUT) (hzmax : zmax ≤ ZC) (hj : j ≤ zmax) :
    ((((listGetListNat b16TLit qz).map (· * UNIT)).reverse).drop (ZC - zmax))[j]'(by
        rw [List.length_drop, List.length_reverse, List.length_map, b16TLit_row_length hqz]; omega) =
      b16Tail qz (zmax - j) * UNIT := by
  have hrlen : (listGetListNat b16TLit qz).length = ZC + 1 := b16TLit_row_length hqz
  have hidx : ZC - zmax + j < ((listGetListNat b16TLit qz).map (· * UNIT)).reverse.length := by
    rw [List.length_reverse, List.length_map, hrlen]; omega
  rw [List.getElem_drop]
  rw [List.getElem_reverse hidx]
  simp only [List.length_map, hrlen]
  rw [List.getElem_map]
  have heq : ZC + 1 - 1 - (ZC - zmax + j) = zmax - j := by omega
  have hlt : zmax - j < (listGetListNat b16TLit qz).length := by omega
  have hg : (listGetListNat b16TLit qz)[ZC + 1 - 1 - (ZC - zmax + j)]'(by omega) =
      (listGetListNat b16TLit qz)[zmax - j]'hlt := by simp only [heq]
  rw [hg, ← listGetNat_eq_getElem _ _ hlt, b16TLit_entry hqz (by omega)]

private theorem b16PrefSumRevLit_len : b16PrefSumRevLit.length = Q_CUT + 1 := by
  rw [b16PrefSumRevLit_eq, List.length_reverse, List.length_map, b16PLit_length]

private theorem b16PrefSumRevLit_get {k : Nat} (hk : k ≤ Q_CUT) :
    b16PrefSumRevLit[k]'(by rw [b16PrefSumRevLit_len]; omega) =
      ((List.range (ZC + 1)).map (fun t => ((listGetListNat b16PLit (Q_CUT - k)).take (t + 1)).sum)).reverse := by
  have hlen : b16PLit.length = Q_CUT + 1 := b16PLit_length
  have hq : Q_CUT - k < b16PLit.length := by omega
  have hidx : b16PLit.length - 1 - k = Q_CUT - k := by omega
  have hk' : k < (b16PLit.map (fun row => ((List.range (zcLit + 1)).map (fun t => (row.take (t + 1)).sum)).reverse)).reverse.length := by
    rw [List.length_reverse, List.length_map, hlen]; omega
  calc b16PrefSumRevLit[k]'(by rw [b16PrefSumRevLit_len]; omega)
      = (b16PLit.map (fun row => ((List.range (zcLit + 1)).map (fun t => (row.take (t + 1)).sum)).reverse)).reverse[k]'hk' := by
          simp [b16PrefSumRevLit_eq]
    _ = (b16PLit.map (fun row => ((List.range (zcLit + 1)).map (fun t => (row.take (t + 1)).sum)).reverse))[b16PLit.length - 1 - k]'(by rw [List.length_map]; omega) := by
          simp [List.getElem_reverse hk']
    _ = ((List.range (zcLit + 1)).map (fun t => ((b16PLit[b16PLit.length - 1 - k]'(by omega)).take (t + 1)).sum)).reverse := by
          rw [List.getElem_map]
    _ = ((List.range (ZC + 1)).map (fun t => ((listGetListNat b16PLit (Q_CUT - k)).take (t + 1)).sum)).reverse := by
          rw [zcLit_eq]; simp only [hidx, listGetListNat_eq_getElem b16PLit (Q_CUT - k) hq]

private theorem b16PrefSumRow_get {qz zmax j : Nat}
    (hqz : qz ≤ Q_CUT) (hzmax : zmax ≤ ZC) (hj : j ≤ zmax) :
    ((((List.range (ZC + 1)).map (fun t => ((listGetListNat b16PLit qz).take (t + 1)).sum)).reverse).drop (ZC - zmax))[j]'(by
        rw [List.length_drop, List.length_reverse, List.length_map, List.length_range]; omega) =
      ∑ b ∈ Finset.range (min qz (zmax - j) + 1), b16Pmf qz b := by
  have hidx : ZC - zmax + j < (((List.range (ZC + 1)).map (fun t => ((listGetListNat b16PLit qz).take (t + 1)).sum)).reverse).length := by
    rw [List.length_reverse, List.length_map, List.length_range]; omega
  rw [List.getElem_drop, List.getElem_reverse hidx]
  simp only [List.length_map, List.length_range]
  rw [List.getElem_map, List.getElem_range]
  have heq : ZC + 1 - 1 - (ZC - zmax + j) = zmax - j := by omega
  rw [heq, list_sum_take_eq_finset_sum, b16PLit_row_length hqz]
  have hmin : min (min qz ZC + 1) (zmax - j + 1) = min qz (zmax - j) + 1 := by omega
  rw [hmin]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbl : b ≤ min qz (zmax - j) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  exact b16PLit_entry hqz (by omega)

private theorem b16RowSum_ge_unit_spec {qz t : Nat} (hqz : qz ≤ Q_CUT) (ht : t ≤ ZC) :
    UNIT ≤ b16Tail qz t + ∑ b ∈ Finset.range (min qz t + 1), b16Pmf qz b := by
  have h1 := List.all_eq_true.mp b16RowSum_ge_unit qz
    (List.mem_range.mpr (by rw [qCutLit_eq]; omega))
  have h2 := List.all_eq_true.mp h1 t
    (List.mem_range.mpr (by rw [zcLit_eq]; omega))
  have hle : unitLit ≤ listGetNat (listGetListNat b16TLit qz) t +
      ((listGetListNat b16PLit qz).take (t + 1)).sum := Nat.ble_eq.mp h2
  rw [unitLit_eq, b16TLit_entry hqz ht, list_sum_take_eq_finset_sum, b16PLit_row_length hqz] at hle
  have hmin : min (min qz ZC + 1) (t + 1) = min qz t + 1 := by omega
  rw [hmin] at hle
  have hsum : ∑ b ∈ Finset.range (min qz t + 1), listGetNat (listGetListNat b16PLit qz) b =
      ∑ b ∈ Finset.range (min qz t + 1), b16Pmf qz b := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbl : b ≤ min qz t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    exact b16PLit_entry hqz (by omega)
  rwa [hsum] at hle

private theorem rnd1_eq_unit_of_ge_mul {s : Nat} (h : UNIT * UNIT ≤ s) : rnd1 s = UNIT := by
  unfold rnd1 cdiv
  have hu : 0 < UNIT := unit_pos_nat
  have hge : UNIT * UNIT ≤ s + UNIT - 1 := by omega
  have hdiv : UNIT ≤ (s + UNIT - 1) / UNIT := (Nat.le_div_iff_mul_le hu).mpr hge
  exact Nat.min_eq_left hdiv

/-! ### 5. Equivalence Proofs: `OccDPFast` = `OccDP` Mathematical Spec (`q ≤ Q_CUT`) -/

private theorem tmpDef_col_eq {q z j : Nat} (hq : q ≤ Q_CUT) (hz : z ≤ min q ZC) (hj : j ≤ z)
    {old : List Row8} (hlen : old.length = min q ZC + 1)
    {f : Row8 → Nat} (hf : ∀ r : Row8, r.get j = f r) :
    rnd1Fast (Nat.add (b16Tail (q - z) (min q ZC - j) * UNIT)
      (dotNatFast (listGetListNat b16PLit (q - z)) ((old.drop j).map f))) =
      tmpDef q z j old := by
  rw [rnd1Fast_eq]
  change rnd1 (b16Tail (q - z) (min q ZC - j) * UNIT +
    dotNatFast (listGetListNat b16PLit (q - z)) ((old.drop j).map f)) = tmpDef q z j old
  unfold tmpDef
  dsimp only
  refine congrArg rnd1 (congrArg (b16Tail (q - z) (min q ZC - j) * UNIT + ·) ?_)
  rw [dotNatFast_map, b16PLit_row_length (by omega), List.length_drop, hlen]
  have hmin : min (min (q - z) ZC + 1) (min q ZC + 1 - j) = min (q - z) (min q ZC - j) + 1 := by omega
  rw [hmin]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbl : b ≤ min (q - z) (min q ZC - j) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  rw [b16PLit_entry (by omega) (by omega), listGetRow_drop, hf]

private theorem mkTmpTail_eq {z n : Nat} (bqz tlist : List Nat) {old : List Row8} (g : Nat → Nat)
    (htlen : tlist.length = n + 1) (hlen : old.length = n + 1) (hz : z ≤ n)
    (hstep : ∀ k (hk : k ≤ z) (_h7 : 7 ≤ k),
      rnd1Fast (Nat.add (tlist[k]'(by omega)) (dotNatFast bqz ((old.drop k).map Row8.c7))) = g k) :
    ∀ (rem k : Nat), k + rem ≤ z + 1 → 7 ≤ k →
      mkTmpTail bqz (tlist.drop k) ((old.drop k).map Row8.c7) rem =
      (List.range rem).map (fun i => g (k + i)) := by
  intro rem; induction rem with
  | zero => intro _ _ _; rfl
  | succ rem ih =>
    intro k hk h7
    have hklt : k < tlist.length := by omega
    have hdrop_t : tlist.drop k = tlist[k]'hklt :: tlist.drop (k + 1) := List.drop_eq_getElem_cons hklt
    have hk_old : k < old.length := by omega
    have hdrop_old : (old.drop k).map Row8.c7 =
        (old[k]'hk_old).c7 :: (old.drop (k + 1)).map Row8.c7 := by
      rw [List.drop_eq_getElem_cons hk_old, List.map_cons]
    rw [hdrop_t]
    simp only [mkTmpTail]
    have htail7 : (match (old.drop k).map Row8.c7 with | [] => [] | _ :: r => r) =
        (old.drop (k + 1)).map Row8.c7 := by
      rw [hdrop_old]
    rw [htail7, hstep k (by omega) h7, ih (k + 1) (by omega) (by omega)]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons ?_ ?_
    · rw [Nat.add_zero]
    · apply List.map_congr_left
      intro i _; simp only [Function.comp_apply, show k + 1 + i = k + (i + 1) by omega]

private theorem list_eq_cons1 {α : Type _} (l : List α) (h : 1 ≤ l.length) :
    l = l[0]'(by omega) :: l.drop 1 := by
  cases l with | nil => simp at h | cons _ _ => rfl

private theorem list_eq_cons2 {α : Type _} (l : List α) (h : 2 ≤ l.length) :
    l = l[0]'(by omega) :: l[1]'(by omega) :: l.drop 2 := by
  rcases l with _ | ⟨_, _ | ⟨_, _⟩⟩
  · simp at h
  · simp at h
  · rfl

private theorem list_eq_cons3 {α : Type _} (l : List α) (h : 3 ≤ l.length) :
    l = l[0]'(by omega) :: l[1]'(by omega) :: l[2]'(by omega) :: l.drop 3 := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · rfl

private theorem list_eq_cons4 {α : Type _} (l : List α) (h : 4 ≤ l.length) :
    l = l[0]'(by omega) :: l[1]'(by omega) :: l[2]'(by omega) :: l[3]'(by omega) :: l.drop 4 := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · rfl

private theorem list_eq_cons5 {α : Type _} (l : List α) (h : 5 ≤ l.length) :
    l = l[0]'(by omega) :: l[1]'(by omega) :: l[2]'(by omega) :: l[3]'(by omega) :: l[4]'(by omega) :: l.drop 5 := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · rfl

private theorem list_eq_cons6 {α : Type _} (l : List α) (h : 6 ≤ l.length) :
    l = l[0]'(by omega) :: l[1]'(by omega) :: l[2]'(by omega) :: l[3]'(by omega) :: l[4]'(by omega) :: l[5]'(by omega) :: l.drop 6 := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · rfl

private theorem list_eq_cons7 {α : Type _} (l : List α) (h : 7 ≤ l.length) :
    l = l[0]'(by omega) :: l[1]'(by omega) :: l[2]'(by omega) :: l[3]'(by omega) :: l[4]'(by omega) :: l[5]'(by omega) :: l[6]'(by omega) :: l.drop 7 := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · rfl

private theorem toCols8_fields (old : List Row8) :
    (toCols8 old).c0 = (old.drop 0).map Row8.c0 ∧
    (toCols8 old).c1 = (old.drop 1).map Row8.c1 ∧
    (toCols8 old).c2 = (old.drop 2).map Row8.c2 ∧
    (toCols8 old).c3 = (old.drop 3).map Row8.c3 ∧
    (toCols8 old).c4 = (old.drop 4).map Row8.c4 ∧
    (toCols8 old).c5 = (old.drop 5).map Row8.c5 ∧
    (toCols8 old).c6 = (old.drop 6).map Row8.c6 ∧
    (toCols8 old).c7 = (old.drop 7).map Row8.c7 := by
  have htl : ∀ (l : List Row8), (match l with | [] => [] | _ :: t => t) = l.drop 1 := by
    intro l; cases l <;> rfl
  simp [toCols8, htl]

private theorem mkTmpRowFast_eq {q z : Nat} (hq : q ≤ Q_CUT) (hz : z ≤ min q ZC)
    {old : List Row8} (hlen : old.length = min q ZC + 1) :
    mkTmpRowFast (listGetListNat b16PLit (q - z))
      ((((listGetListNat b16TLit (q - z)).map (· * UNIT)).reverse).drop (ZC - min q ZC))
      (toCols8 old) z =
      (List.range (z + 1)).map (fun j => tmpDef q z j old) := by
  set tlist := (((listGetListNat b16TLit (q - z)).map (· * UNIT)).reverse).drop (ZC - min q ZC)
  have htlen : tlist.length = min q ZC + 1 := by
    simp [tlist, b16TLit_row_length (show q - z ≤ Q_CUT by omega)]; omega
  have hcols := toCols8_fields old
  have ht : ∀ j (hj : j ≤ z), tlist[j]'(by omega) = b16Tail (q - z) (min q ZC - j) * UNIT :=
    fun j hj => b16TUnitRow_get (by omega) (min_le_right _ _) (by omega)
  have hc0 : ∀ (h0 : 0 ≤ z), rnd1Fast (Nat.add (tlist[0]'(by omega)) (dotNatFast (listGetListNat b16PLit (q - z)) (toCols8 old).c0)) = tmpDef q z 0 old :=
    fun h0 => by rw [ht 0 h0, hcols.1]; exact tmpDef_col_eq hq hz h0 hlen Row8.get_0
  have hc1 : ∀ (h1 : 1 ≤ z), rnd1Fast (Nat.add (tlist[1]'(by omega)) (dotNatFast (listGetListNat b16PLit (q - z)) (toCols8 old).c1)) = tmpDef q z 1 old :=
    fun h1 => by rw [ht 1 h1, hcols.2.1]; exact tmpDef_col_eq hq hz h1 hlen Row8.get_1
  have hc2 : ∀ (h2 : 2 ≤ z), rnd1Fast (Nat.add (tlist[2]'(by omega)) (dotNatFast (listGetListNat b16PLit (q - z)) (toCols8 old).c2)) = tmpDef q z 2 old :=
    fun h2 => by rw [ht 2 h2, hcols.2.2.1]; exact tmpDef_col_eq hq hz h2 hlen Row8.get_2
  have hc3 : ∀ (h3 : 3 ≤ z), rnd1Fast (Nat.add (tlist[3]'(by omega)) (dotNatFast (listGetListNat b16PLit (q - z)) (toCols8 old).c3)) = tmpDef q z 3 old :=
    fun h3 => by rw [ht 3 h3, hcols.2.2.2.1]; exact tmpDef_col_eq hq hz h3 hlen Row8.get_3
  have hc4 : ∀ (h4 : 4 ≤ z), rnd1Fast (Nat.add (tlist[4]'(by omega)) (dotNatFast (listGetListNat b16PLit (q - z)) (toCols8 old).c4)) = tmpDef q z 4 old :=
    fun h4 => by rw [ht 4 h4, hcols.2.2.2.2.1]; exact tmpDef_col_eq hq hz h4 hlen Row8.get_4
  have hc5 : ∀ (h5 : 5 ≤ z), rnd1Fast (Nat.add (tlist[5]'(by omega)) (dotNatFast (listGetListNat b16PLit (q - z)) (toCols8 old).c5)) = tmpDef q z 5 old :=
    fun h5 => by rw [ht 5 h5, hcols.2.2.2.2.2.1]; exact tmpDef_col_eq hq hz h5 hlen Row8.get_5
  have hc6 : ∀ (h6 : 6 ≤ z), rnd1Fast (Nat.add (tlist[6]'(by omega)) (dotNatFast (listGetListNat b16PLit (q - z)) (toCols8 old).c6)) = tmpDef q z 6 old :=
    fun h6 => by rw [ht 6 h6, hcols.2.2.2.2.2.2.1]; exact tmpDef_col_eq hq hz h6 hlen Row8.get_6
  cases z with
  | zero =>
    rw [list_eq_cons1 tlist (by omega)]
    simp only [mkTmpRowFast, hc0 (by omega)]; rfl
  | succ z1 => cases z1 with
    | zero =>
      rw [list_eq_cons2 tlist (by omega)]
      simp only [mkTmpRowFast, hc0 (by omega), hc1 (by omega)]; rfl
    | succ z2 => cases z2 with
      | zero =>
        rw [list_eq_cons3 tlist (by omega)]
        simp only [mkTmpRowFast, hc0 (by omega), hc1 (by omega), hc2 (by omega)]; rfl
      | succ z3 => cases z3 with
        | zero =>
          rw [list_eq_cons4 tlist (by omega)]
          simp only [mkTmpRowFast, hc0 (by omega), hc1 (by omega), hc2 (by omega), hc3 (by omega)]; rfl
        | succ z4 => cases z4 with
          | zero =>
            rw [list_eq_cons5 tlist (by omega)]
            simp only [mkTmpRowFast, hc0 (by omega), hc1 (by omega), hc2 (by omega), hc3 (by omega), hc4 (by omega)]; rfl
          | succ z5 => cases z5 with
            | zero =>
              rw [list_eq_cons6 tlist (by omega)]
              simp only [mkTmpRowFast, hc0 (by omega), hc1 (by omega), hc2 (by omega), hc3 (by omega), hc4 (by omega), hc5 (by omega)]; rfl
            | succ z6 => cases z6 with
              | zero =>
                rw [list_eq_cons7 tlist (by omega)]
                simp only [mkTmpRowFast, hc0 (by omega), hc1 (by omega), hc2 (by omega), hc3 (by omega), hc4 (by omega), hc5 (by omega), hc6 (by omega)]; rfl
              | succ n =>
                rw [list_eq_cons7 tlist (by omega)]
                simp only [mkTmpRowFast]
                rw [hc0 (by omega), hc1 (by omega), hc2 (by omega), hc3 (by omega),
                    hc4 (by omega), hc5 (by omega), hc6 (by omega),
                    hcols.2.2.2.2.2.2.2,
                    mkTmpTail_eq (listGetListNat b16PLit (q - (n + 7))) tlist (fun j => tmpDef q (n + 7) j old)
                      htlen hlen hz
                      (fun k hk h7 => by
                        rw [ht k hk]
                        exact tmpDef_col_eq hq hz hk hlen (fun r => by
                          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h7
                          exact Row8.get_ge7 r m))
                      (n + 1) 7 (by omega) (by omega)]
                have hrange : List.range (n + 7 + 1) =
                    0 :: 1 :: 2 :: 3 :: 4 :: 5 :: 6 :: (List.range (n + 1)).map (fun i => 7 + i) := by
                  rw [show n + 7 + 1 = 7 + (n + 1) by omega, List.range_add]
                  simp [List.range_succ]
                rw [hrange]
                simp [List.map_map, Function.comp_def]

private theorem tmpDef_initUnit_eq {q z j : Nat} (hq : q ≤ Q_CUT) (hz : z ≤ min q ZC) (hj : j ≤ z) :
    tmpDef q z j (initUnitMat q) = UNIT := by
  unfold tmpDef
  dsimp only
  have hsum : ∑ b ∈ Finset.range (min (q - z) (min q ZC - j) + 1),
      b16Pmf (q - z) b * (listGetRow (initUnitMat q) (j + b)).get j =
      (∑ b ∈ Finset.range (min (q - z) (min q ZC - j) + 1), b16Pmf (q - z) b) * UNIT := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbl : b ≤ min (q - z) (min q ZC - j) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hjb : j + b < min q ZC + 1 := by omega
    rw [initUnitMat, listGetRow_replicate _ _ hjb, Row8.unit_get]
  rw [hsum, ← Nat.add_mul]
  have hge := b16RowSum_ge_unit_spec (qz := q - z) (t := min q ZC - j) (by omega) (by omega)
  exact rnd1_eq_unit_of_ge_mul (Nat.mul_le_mul_right UNIT hge)

private theorem tmpDef_initL_ge7 {q z j : Nat} (hq : q ≤ Q_CUT) (hz : z ≤ min q ZC)
    (hj : j ≤ z) (h7 : 7 ≤ j) :
    tmpDef q z j (initLMat q) = UNIT := by
  unfold tmpDef
  dsimp only
  have hsum : ∑ b ∈ Finset.range (min (q - z) (min q ZC - j) + 1),
      b16Pmf (q - z) b * (listGetRow (initLMat q) (j + b)).get j =
      (∑ b ∈ Finset.range (min (q - z) (min q ZC - j) + 1), b16Pmf (q - z) b) * UNIT := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbl : b ≤ min (q - z) (min q ZC - j) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hjb : j + b < min q ZC + 1 := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h7
    rw [initLMat, listGetRow_replicate _ _ hjb, Row8.get_ge7]; rfl
  rw [hsum, ← Nat.add_mul]
  have hge := b16RowSum_ge_unit_spec (qz := q - z) (t := min q ZC - j) (by omega) (by omega)
  exact rnd1_eq_unit_of_ge_mul (Nat.mul_le_mul_right UNIT hge)

private theorem tmpDef_initL_lt7 {q z j : Nat} (_hq : q ≤ Q_CUT) (hz : z ≤ min q ZC) (hj : j ≤ z) :
    rnd1Fast (Nat.add (b16Tail (q - z) (min q ZC - j) * UNIT)
      (Nat.mul (∑ b ∈ Finset.range (min (q - z) (min q ZC - j) + 1), b16Pmf (q - z) b)
        (Row8.tvL.get j))) = tmpDef q z j (initLMat q) := by
  rw [rnd1Fast_eq]
  change rnd1 (b16Tail (q - z) (min q ZC - j) * UNIT +
    (∑ b ∈ Finset.range (min (q - z) (min q ZC - j) + 1), b16Pmf (q - z) b) * Row8.tvL.get j) =
    tmpDef q z j (initLMat q)
  unfold tmpDef
  congr 1; congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbl : b ≤ min (q - z) (min q ZC - j) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hjb : j + b < min q ZC + 1 := by omega
  rw [initLMat, listGetRow_replicate _ _ hjb]

private theorem mkTmpInitL_eq {q z : Nat} (hq : q ≤ Q_CUT) (hz : z ≤ min q ZC) :
    mkTmpInitL
      ((((List.range (ZC + 1)).map (fun t => ((listGetListNat b16PLit (q - z)).take (t + 1)).sum)).reverse).drop (ZC - min q ZC))
      ((((listGetListNat b16TLit (q - z)).map (· * UNIT)).reverse).drop (ZC - min q ZC)) z =
      (List.range (z + 1)).map (fun j => tmpDef q z j (initLMat q)) := by
  set pslist := (((List.range (ZC + 1)).map (fun t => ((listGetListNat b16PLit (q - z)).take (t + 1)).sum)).reverse).drop (ZC - min q ZC)
  set tlist := (((listGetListNat b16TLit (q - z)).map (· * UNIT)).reverse).drop (ZC - min q ZC)
  have hpslen : pslist.length = min q ZC + 1 := by simp [pslist]; omega
  have htlen : tlist.length = min q ZC + 1 := by
    simp [tlist, b16TLit_row_length (show q - z ≤ Q_CUT by omega)]; omega
  have hps : ∀ j (hj : j ≤ z), pslist[j]'(by omega) =
      ∑ b ∈ Finset.range (min (q - z) (min q ZC - j) + 1), b16Pmf (q - z) b :=
    fun j hj => b16PrefSumRow_get (by omega) (min_le_right _ _) (by omega)
  have ht : ∀ j (hj : j ≤ z), tlist[j]'(by omega) = b16Tail (q - z) (min q ZC - j) * UNIT :=
    fun j hj => b16TUnitRow_get (by omega) (min_le_right _ _) (by omega)
  have hc0 : ∀ (h0 : 0 ≤ z), rnd1Fast (Nat.add (tlist[0]'(by omega)) (Nat.mul (pslist[0]'(by omega)) tvLLit.c0)) = tmpDef q z 0 (initLMat q) :=
    fun h0 => by rw [ht 0 h0, hps 0 h0, tvLLit_eq]; exact tmpDef_initL_lt7 hq hz h0
  have hc1 : ∀ (h1 : 1 ≤ z), rnd1Fast (Nat.add (tlist[1]'(by omega)) (Nat.mul (pslist[1]'(by omega)) tvLLit.c1)) = tmpDef q z 1 (initLMat q) :=
    fun h1 => by rw [ht 1 h1, hps 1 h1, tvLLit_eq]; exact tmpDef_initL_lt7 hq hz h1
  have hc2 : ∀ (h2 : 2 ≤ z), rnd1Fast (Nat.add (tlist[2]'(by omega)) (Nat.mul (pslist[2]'(by omega)) tvLLit.c2)) = tmpDef q z 2 (initLMat q) :=
    fun h2 => by rw [ht 2 h2, hps 2 h2, tvLLit_eq]; exact tmpDef_initL_lt7 hq hz h2
  have hc3 : ∀ (h3 : 3 ≤ z), rnd1Fast (Nat.add (tlist[3]'(by omega)) (Nat.mul (pslist[3]'(by omega)) tvLLit.c3)) = tmpDef q z 3 (initLMat q) :=
    fun h3 => by rw [ht 3 h3, hps 3 h3, tvLLit_eq]; exact tmpDef_initL_lt7 hq hz h3
  have hc4 : ∀ (h4 : 4 ≤ z), rnd1Fast (Nat.add (tlist[4]'(by omega)) (Nat.mul (pslist[4]'(by omega)) tvLLit.c4)) = tmpDef q z 4 (initLMat q) :=
    fun h4 => by rw [ht 4 h4, hps 4 h4, tvLLit_eq]; exact tmpDef_initL_lt7 hq hz h4
  have hc5 : ∀ (h5 : 5 ≤ z), rnd1Fast (Nat.add (tlist[5]'(by omega)) (Nat.mul (pslist[5]'(by omega)) tvLLit.c5)) = tmpDef q z 5 (initLMat q) :=
    fun h5 => by rw [ht 5 h5, hps 5 h5, tvLLit_eq]; exact tmpDef_initL_lt7 hq hz h5
  have hc6 : ∀ (h6 : 6 ≤ z), rnd1Fast (Nat.add (tlist[6]'(by omega)) (Nat.mul (pslist[6]'(by omega)) tvLLit.c6)) = tmpDef q z 6 (initLMat q) :=
    fun h6 => by rw [ht 6 h6, hps 6 h6, tvLLit_eq]; exact tmpDef_initL_lt7 hq hz h6
  cases z with
  | zero =>
    rw [list_eq_cons1 pslist (by omega), list_eq_cons1 tlist (by omega)]
    simp only [mkTmpInitL, hc0 (by omega)]; rfl
  | succ z1 => cases z1 with
    | zero =>
      rw [list_eq_cons2 pslist (by omega), list_eq_cons2 tlist (by omega)]
      simp only [mkTmpInitL, hc0 (by omega), hc1 (by omega)]; rfl
    | succ z2 => cases z2 with
      | zero =>
        rw [list_eq_cons3 pslist (by omega), list_eq_cons3 tlist (by omega)]
        simp only [mkTmpInitL, hc0 (by omega), hc1 (by omega), hc2 (by omega)]; rfl
      | succ z3 => cases z3 with
        | zero =>
          rw [list_eq_cons4 pslist (by omega), list_eq_cons4 tlist (by omega)]
          simp only [mkTmpInitL, hc0 (by omega), hc1 (by omega), hc2 (by omega), hc3 (by omega)]; rfl
        | succ z4 => cases z4 with
          | zero =>
            rw [list_eq_cons5 pslist (by omega), list_eq_cons5 tlist (by omega)]
            simp only [mkTmpInitL, hc0 (by omega), hc1 (by omega), hc2 (by omega), hc3 (by omega), hc4 (by omega)]; rfl
          | succ z5 => cases z5 with
            | zero =>
              rw [list_eq_cons6 pslist (by omega), list_eq_cons6 tlist (by omega)]
              simp only [mkTmpInitL, hc0 (by omega), hc1 (by omega), hc2 (by omega), hc3 (by omega), hc4 (by omega), hc5 (by omega)]; rfl
            | succ z6 => cases z6 with
              | zero =>
                rw [list_eq_cons7 pslist (by omega), list_eq_cons7 tlist (by omega)]
                simp only [mkTmpInitL, hc0 (by omega), hc1 (by omega), hc2 (by omega), hc3 (by omega), hc4 (by omega), hc5 (by omega), hc6 (by omega)]; rfl
              | succ n =>
                rw [list_eq_cons7 pslist (by omega), list_eq_cons7 tlist (by omega)]
                simp only [mkTmpInitL]
                rw [hc0 (by omega), hc1 (by omega), hc2 (by omega), hc3 (by omega),
                    hc4 (by omega), hc5 (by omega), hc6 (by omega), unitLit_eq]
                have hrange : List.range (n + 7 + 1) =
                    0 :: 1 :: 2 :: 3 :: 4 :: 5 :: 6 :: (List.range (n + 1)).map (fun i => 7 + i) := by
                  rw [show n + 7 + 1 = 7 + (n + 1) by omega, List.range_add]
                  simp [List.range_succ]
                rw [hrange]
                simp only [List.map_cons, List.map_map, Function.comp_def]
                congr 7
                apply List.ext_getElem
                · simp
                · intro i hi1 hi2
                  simp only [List.getElem_replicate, List.getElem_map, List.getElem_range]
                  exact (tmpDef_initL_ge7 hq hz (by simp at hi1; omega) (by omega)).symm

private theorem mkRowFast_eq {z : Nat} (hz : z ≤ ZC) (tmp : List Nat) (htmp : tmp.length = z + 1) :
    mkRowFast (listGetList2Nat kmFullLit z) tmp =
      let cell (m : Nat) : Nat :=
        if m ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry false z m j * listGetNat tmp j)
        else UNIT
      let c7 :=
        if 7 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), b16Pmf z j * listGetNat tmp j)
        else UNIT
      ⟨cell 0, cell 1, cell 2, cell 3, cell 4, cell 5, cell 6, c7⟩ := by
  have hkmfull : listGetList2Nat kmFullLit z =
      if 7 ≤ z then listGetList2Nat kmLit z ++ [listGetListNat b16PLit z]
      else listGetList2Nat kmLit z := by
    rw [kmFullLit_eq, zcLit_eq]
    exact listGetList2Nat_map_range (ZC + 1) _ (by omega)
  have hdot_km : ∀ m (hm : m ≤ min z 6),
      rnd1Fast (dotNatFast (listGetListNat (listGetList2Nat kmLit z) m) tmp) =
        rnd1 (∑ j ∈ Finset.range (z + 1), kEntry false z m j * listGetNat tmp j) := by
    intro m hm
    rw [rnd1Fast_eq, dotNatFast_eq_sum, kmLit_inner_len hz hm, htmp, min_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjl : j ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [kmLit_eq, buildKFast_entry false hz hm hjl]
  have hdot_bp : 7 ≤ z →
      rnd1Fast (dotNatFast (listGetListNat b16PLit z) tmp) =
        rnd1 (∑ j ∈ Finset.range (z + 1), b16Pmf z j * listGetNat tmp j) := by
    intro h7
    rw [rnd1Fast_eq, dotNatFast_eq_sum, b16PLit_row_length (by unfold ZC Q_CUT at *; omega), htmp]
    have hmin : min (min z ZC + 1) (z + 1) = z + 1 := by omega
    rw [hmin]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjl : j ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [b16PLit_entry (by unfold ZC Q_CUT at *; omega) (by omega)]
  have hlen_km : (listGetList2Nat kmLit z).length = min z 6 + 1 := kmLit_row_len hz
  rw [hkmfull]
  generalize listGetList2Nat kmLit z = kz at hlen_km hdot_km ⊢
  by_cases h7 : 7 ≤ z
  · rw [if_pos h7]
    have hlen7 : kz.length = 7 := by omega
    rcases kz with
      _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | _⟩⟩⟩⟩⟩⟩⟩
    all_goals try (simp at hlen7; done)
    simp only [List.cons_append, List.nil_append, mkRowFast]
    have d0 := hdot_km 0 (by omega); have d1 := hdot_km 1 (by omega)
    have d2 := hdot_km 2 (by omega); have d3 := hdot_km 3 (by omega)
    have d4 := hdot_km 4 (by omega); have d5 := hdot_km 5 (by omega)
    have d6 := hdot_km 6 (by omega); have d7 := hdot_bp h7
    simp only [listGetListNat] at d0 d1 d2 d3 d4 d5 d6
    rw [if_pos (by omega : 0 ≤ z), if_pos (by omega : 1 ≤ z), if_pos (by omega : 2 ≤ z),
        if_pos (by omega : 3 ≤ z), if_pos (by omega : 4 ≤ z), if_pos (by omega : 5 ≤ z),
        if_pos (by omega : 6 ≤ z), if_pos h7, d0, d1, d2, d3, d4, d5, d6, d7]
  · rw [if_neg h7]
    have hz6 : z ≤ 6 := by omega
    interval_cases z
    · rcases kz with _ | ⟨r0, _ | _⟩
      all_goals try (simp at hlen_km; done)
      have d0 := hdot_km 0 (by omega); simp only [listGetListNat] at d0
      dsimp only; rw [mkRowFast, d0, unitLit_eq]; simp
    · rcases kz with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩
      all_goals try (simp at hlen_km; done)
      have d0 := hdot_km 0 (by omega); have d1 := hdot_km 1 (by omega)
      simp only [listGetListNat] at d0 d1
      dsimp only; rw [mkRowFast, d0, d1, unitLit_eq]; simp
    · rcases kz with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | _⟩⟩⟩
      all_goals try (simp at hlen_km; done)
      have d0 := hdot_km 0 (by omega); have d1 := hdot_km 1 (by omega); have d2 := hdot_km 2 (by omega)
      simp only [listGetListNat] at d0 d1 d2
      dsimp only; rw [mkRowFast, d0, d1, d2, unitLit_eq]; simp
    · rcases kz with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | _⟩⟩⟩⟩
      all_goals try (simp at hlen_km; done)
      have d0 := hdot_km 0 (by omega); have d1 := hdot_km 1 (by omega)
      have d2 := hdot_km 2 (by omega); have d3 := hdot_km 3 (by omega)
      simp only [listGetListNat] at d0 d1 d2 d3
      dsimp only; rw [mkRowFast, d0, d1, d2, d3, unitLit_eq]; simp
    · rcases kz with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | _⟩⟩⟩⟩⟩
      all_goals try (simp at hlen_km; done)
      have d0 := hdot_km 0 (by omega); have d1 := hdot_km 1 (by omega)
      have d2 := hdot_km 2 (by omega); have d3 := hdot_km 3 (by omega); have d4 := hdot_km 4 (by omega)
      simp only [listGetListNat] at d0 d1 d2 d3 d4
      dsimp only; rw [mkRowFast, d0, d1, d2, d3, d4, unitLit_eq]; simp
    · rcases kz with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | _⟩⟩⟩⟩⟩⟩
      all_goals try (simp at hlen_km; done)
      have d0 := hdot_km 0 (by omega); have d1 := hdot_km 1 (by omega)
      have d2 := hdot_km 2 (by omega); have d3 := hdot_km 3 (by omega)
      have d4 := hdot_km 4 (by omega); have d5 := hdot_km 5 (by omega)
      simp only [listGetListNat] at d0 d1 d2 d3 d4 d5
      dsimp only; rw [mkRowFast, d0, d1, d2, d3, d4, d5, unitLit_eq]; simp
    · rcases kz with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, _ | _⟩⟩⟩⟩⟩⟩⟩
      all_goals try (simp at hlen_km; done)
      have d0 := hdot_km 0 (by omega); have d1 := hdot_km 1 (by omega)
      have d2 := hdot_km 2 (by omega); have d3 := hdot_km 3 (by omega)
      have d4 := hdot_km 4 (by omega); have d5 := hdot_km 5 (by omega); have d6 := hdot_km 6 (by omega)
      simp only [listGetListNat] at d0 d1 d2 d3 d4 d5 d6
      dsimp only; rw [mkRowFast, d0, d1, d2, d3, d4, d5, d6, unitLit_eq]; simp

private theorem row8_get_diag_lt7 (f : Nat → Nat) (c7 : Nat) {z : Nat} (hz : z ≤ 6) :
    (⟨if 0 ≤ z then f 0 else UNIT, if 1 ≤ z then f 1 else UNIT,
      if 2 ≤ z then f 2 else UNIT, if 3 ≤ z then f 3 else UNIT,
      if 4 ≤ z then f 4 else UNIT, if 5 ≤ z then f 5 else UNIT,
      if 6 ≤ z then f 6 else UNIT, c7⟩ : Row8).get z = f z := by
  interval_cases z <;> simp [Row8.get]

private theorem k0Diag_dot_eq {q z : Nat} (_hq : q ≤ Q_CUT) (hz : z ≤ min q ZC)
    (old : List Row8) :
    rnd1Fast (dotNatFast (listGetListNat k0DiagLit z)
      ((List.range (z + 1)).map (fun j => tmpDef q z j old))) =
      (listGetRow (stepMatDef true q old) z).get z := by
  have hzC : z ≤ ZC := hz.trans (min_le_right _ _)
  have hk0d : listGetListNat k0DiagLit z =
      if 7 ≤ z then listGetListNat b16PLit z else listGetListNat (listGetList2Nat k0Lit z) z := by
    rw [k0DiagLit_eq, zcLit_eq]
    exact listGetListNat_map_range (ZC + 1) _ (by omega)
  have hrow : listGetRow (stepMatDef true q old) z =
      let cell (m : Nat) : Nat :=
        if m ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry true z m j * tmpDef q z j old)
        else UNIT
      let c7 :=
        if 7 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), b16Pmf z j * tmpDef q z j old)
        else UNIT
      ⟨cell 0, cell 1, cell 2, cell 3, cell 4, cell 5, cell 6, c7⟩ := by
    unfold stepMatDef
    exact listGetRow_map_range (min q ZC + 1) _ (by omega)
  rw [hk0d, hrow]
  by_cases h7 : 7 ≤ z
  · rw [if_pos h7]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h7
    rw [Row8.get_ge7]
    dsimp only
    rw [if_pos (by omega), rnd1Fast_eq, dotNatFast_eq_sum,
        b16PLit_row_length (by unfold ZC Q_CUT at *; omega), List.length_map, List.length_range]
    have hmin : min (min (m + 7) ZC + 1) (m + 7 + 1) = m + 7 + 1 := by omega
    rw [hmin]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjl : j ≤ m + 7 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [b16PLit_entry (by unfold ZC Q_CUT at *; omega) (by omega),
        listGetNat_map_range (m + 7 + 1) _ (by omega)]
  · rw [if_neg h7]
    have hget : (let cell (m : Nat) : Nat :=
        if m ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry true z m j * tmpDef q z j old) else UNIT
        let c7 := if 7 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), b16Pmf z j * tmpDef q z j old) else UNIT
        (⟨cell 0, cell 1, cell 2, cell 3, cell 4, cell 5, cell 6, c7⟩ : Row8)).get z =
        rnd1 (∑ j ∈ Finset.range (z + 1), kEntry true z z j * tmpDef q z j old) :=
      row8_get_diag_lt7 (fun m => rnd1 (∑ j ∈ Finset.range (z + 1), kEntry true z m j * tmpDef q z j old)) _ (by omega)
    rw [hget, rnd1Fast_eq, dotNatFast_eq_sum, k0Lit_inner_len hzC (by omega),
        List.length_map, List.length_range, min_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjl : j ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [k0Lit_eq, buildKFast_entry true hzC (by omega) hjl,
        listGetNat_map_range (z + 1) _ (by omega)]

private theorem stepMatKmFast_eq {q : Nat} (hq : q ≤ Q_CUT)
    {old : List Row8} (hlen : old.length = min q ZC + 1) :
    stepMatKmFast q old = stepMatDef false q old := by
  unfold stepMatKmFast
  dsimp only
  rw [minNat_eq, zcLit_eq, qCutLit_eq, dropFast_eq, dropFast_eq]
  have hloop : ∀ (rem z : Nat), z + rem = min q ZC + 1 →
      stepKmLoop (ZC - min q ZC) (toCols8 old) rem z
        (kmFullLit.drop z)
        (b16PRevLit.drop (Q_CUT - q + z))
        (b16TUnitRevLit.drop (Q_CUT - q + z)) =
      (List.range rem).map (fun i =>
        let z' := z + i
        let cell (m : Nat) : Nat :=
          if m ≤ z' then rnd1 (∑ j ∈ Finset.range (z' + 1), kEntry false z' m j * tmpDef q z' j old)
          else UNIT
        let c7 :=
          if 7 ≤ z' then rnd1 (∑ j ∈ Finset.range (z' + 1), b16Pmf z' j * tmpDef q z' j old)
          else UNIT
        ⟨cell 0, cell 1, cell 2, cell 3, cell 4, cell 5, cell 6, c7⟩) := by
    intro rem; induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro z hzsum
      have hz : z ≤ min q ZC := by omega
      have hzC : z ≤ ZC := hz.trans (min_le_right _ _)
      have hkm_lt : z < kmFullLit.length := by rw [kmFullLit_eq, zcLit_eq]; simp; omega
      have hbp_lt : Q_CUT - q + z < b16PRevLit.length := by
        rw [b16PRevLit_eq, List.length_reverse, b16PLit_length]; omega
      have hbt_lt : Q_CUT - q + z < b16TUnitRevLit.length := by
        rw [b16TUnitRevLit_len]; omega
      rw [List.drop_eq_getElem_cons hkm_lt, List.drop_eq_getElem_cons hbp_lt,
          List.drop_eq_getElem_cons hbt_lt]
      simp only [stepKmLoop]
      rw [dropFast_eq, ← listGetList2Nat_eq_getElem kmFullLit z hkm_lt,
          b16PRevLit_get (by omega), b16TUnitRevLit_get (by omega)]
      have hqz : Q_CUT - (Q_CUT - q + z) = q - z := by omega
      rw [hqz, mkTmpRowFast_eq hq hz hlen]
      have htmp_len : ((List.range (z + 1)).map (fun j => tmpDef q z j old)).length = z + 1 := by simp
      rw [mkRowFast_eq hzC _ htmp_len]
      have hhead :
          (let cell (m : Nat) : Nat :=
            if m ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry false z m j * listGetNat ((List.range (z + 1)).map (fun j => tmpDef q z j old)) j)
            else UNIT
           let c7 :=
            if 7 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), b16Pmf z j * listGetNat ((List.range (z + 1)).map (fun j => tmpDef q z j old)) j)
            else UNIT
           ⟨cell 0, cell 1, cell 2, cell 3, cell 4, cell 5, cell 6, c7⟩ : Row8) =
          (let cell (m : Nat) : Nat :=
            if m ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry false z m j * tmpDef q z j old)
            else UNIT
           let c7 :=
            if 7 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), b16Pmf z j * tmpDef q z j old)
            else UNIT
           ⟨cell 0, cell 1, cell 2, cell 3, cell 4, cell 5, cell 6, c7⟩ : Row8) := by
        have hs1 : ∀ m, ∑ j ∈ Finset.range (z + 1), kEntry false z m j *
            listGetNat ((List.range (z + 1)).map (fun j => tmpDef q z j old)) j =
            ∑ j ∈ Finset.range (z + 1), kEntry false z m j * tmpDef q z j old := fun m =>
          Finset.sum_congr rfl fun j hj => by
            rw [listGetNat_map_range (z + 1) _ (Finset.mem_range.mp hj)]
        have hs2 : ∑ j ∈ Finset.range (z + 1), b16Pmf z j *
            listGetNat ((List.range (z + 1)).map (fun j => tmpDef q z j old)) j =
            ∑ j ∈ Finset.range (z + 1), b16Pmf z j * tmpDef q z j old :=
          Finset.sum_congr rfl fun j hj => by
            rw [listGetNat_map_range (z + 1) _ (Finset.mem_range.mp hj)]
        simp only [hs1, hs2]
      rw [hhead]
      have hnext := ih (z + 1) (by omega)
      have hq1 : Q_CUT - q + z + 1 = Q_CUT - q + (z + 1) := by omega
      rw [show Nat.add z 1 = z + 1 from rfl, hq1, hnext, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons ?_ ?_
      · simp only [Nat.add_zero]
      · apply List.map_congr_left
        intro i _; simp only [Function.comp_apply, show z + 1 + i = z + (i + 1) by omega]
  have hmain := hloop (min q ZC + 1) 0 (by omega)
  simp only [List.drop_zero, Nat.add_zero] at hmain
  rw [show Nat.sub ZC (min q ZC) = ZC - min q ZC from rfl,
      show Nat.sub Q_CUT q = Q_CUT - q from rfl,
      show Nat.add (min q ZC) 1 = min q ZC + 1 from rfl, hmain]
  unfold stepMatDef
  apply List.map_congr_left
  intro z _; simp

private theorem stepMatInitLFast_eq {q : Nat} (hq : q ≤ Q_CUT) :
    stepMatInitLFast q = stepMatDef false q (initLMat q) := by
  unfold stepMatInitLFast
  dsimp only
  rw [minNat_eq, zcLit_eq, qCutLit_eq, dropFast_eq, dropFast_eq]
  have hloop : ∀ (rem z : Nat), z + rem = min q ZC + 1 →
      stepInitLLoop (ZC - min q ZC) rem z
        (kmFullLit.drop z)
        (b16PrefSumRevLit.drop (Q_CUT - q + z))
        (b16TUnitRevLit.drop (Q_CUT - q + z)) =
      (List.range rem).map (fun i =>
        let z' := z + i
        let cell (m : Nat) : Nat :=
          if m ≤ z' then rnd1 (∑ j ∈ Finset.range (z' + 1), kEntry false z' m j * tmpDef q z' j (initLMat q))
          else UNIT
        let c7 :=
          if 7 ≤ z' then rnd1 (∑ j ∈ Finset.range (z' + 1), b16Pmf z' j * tmpDef q z' j (initLMat q))
          else UNIT
        ⟨cell 0, cell 1, cell 2, cell 3, cell 4, cell 5, cell 6, c7⟩) := by
    intro rem; induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro z hzsum
      have hz : z ≤ min q ZC := by omega
      have hzC : z ≤ ZC := hz.trans (min_le_right _ _)
      have hkm_lt : z < kmFullLit.length := by rw [kmFullLit_eq, zcLit_eq]; simp; omega
      have hps_lt : Q_CUT - q + z < b16PrefSumRevLit.length := by
        rw [b16PrefSumRevLit_len]; omega
      have hbt_lt : Q_CUT - q + z < b16TUnitRevLit.length := by
        rw [b16TUnitRevLit_len]; omega
      rw [List.drop_eq_getElem_cons hkm_lt, List.drop_eq_getElem_cons hps_lt,
          List.drop_eq_getElem_cons hbt_lt]
      simp only [stepInitLLoop]
      rw [dropFast_eq, dropFast_eq, ← listGetList2Nat_eq_getElem kmFullLit z hkm_lt,
          b16PrefSumRevLit_get (by omega), b16TUnitRevLit_get (by omega)]
      have hqz : Q_CUT - (Q_CUT - q + z) = q - z := by omega
      rw [hqz, mkTmpInitL_eq hq hz]
      have htmp_len : ((List.range (z + 1)).map (fun j => tmpDef q z j (initLMat q))).length = z + 1 := by simp
      rw [mkRowFast_eq hzC _ htmp_len]
      have hs1 : ∀ m, ∑ j ∈ Finset.range (z + 1), kEntry false z m j *
          listGetNat ((List.range (z + 1)).map (fun j => tmpDef q z j (initLMat q))) j =
          ∑ j ∈ Finset.range (z + 1), kEntry false z m j * tmpDef q z j (initLMat q) := fun m =>
        Finset.sum_congr rfl fun j hj => by
          rw [listGetNat_map_range (z + 1) _ (Finset.mem_range.mp hj)]
      have hs2 : ∑ j ∈ Finset.range (z + 1), b16Pmf z j *
          listGetNat ((List.range (z + 1)).map (fun j => tmpDef q z j (initLMat q))) j =
          ∑ j ∈ Finset.range (z + 1), b16Pmf z j * tmpDef q z j (initLMat q) :=
        Finset.sum_congr rfl fun j hj => by
          rw [listGetNat_map_range (z + 1) _ (Finset.mem_range.mp hj)]
      simp only [hs1, hs2]
      have hnext := ih (z + 1) (by omega)
      have hq1 : Q_CUT - q + z + 1 = Q_CUT - q + (z + 1) := by omega
      rw [show Nat.add z 1 = z + 1 from rfl, hq1, hnext, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons ?_ ?_
      · simp only [Nat.add_zero]
      · apply List.map_congr_left
        intro i _; simp only [Function.comp_apply, show z + 1 + i = z + (i + 1) by omega]
  have hmain := hloop (min q ZC + 1) 0 (by omega)
  simp only [List.drop_zero, Nat.add_zero] at hmain
  rw [show Nat.sub ZC (min q ZC) = ZC - min q ZC from rfl,
      show Nat.sub Q_CUT q = Q_CUT - q from rfl,
      show Nat.add (min q ZC) 1 = min q ZC + 1 from rfl, hmain]
  unfold stepMatDef
  apply List.map_congr_left
  intro z _; simp

private theorem p1FullLit_take_eq {q : Nat} (hq : q ≤ Q_CUT) :
    takeFast (Nat.add (minNat q zcLit) 1) p1FullLit = stepMatDef false q (initUnitMat q) := by
  rw [takeFast_eq, minNat_eq, zcLit_eq, show Nat.add (min q ZC) 1 = min q ZC + 1 from rfl]
  rw [p1FullLit_eq, zcLit_eq, unitLit_eq]
  unfold stepMatDef
  rw [← List.map_take, List.take_range]
  have hmin : min (min q ZC + 1) (ZC + 1) = min q ZC + 1 := by omega
  rw [hmin]
  apply List.map_congr_left
  intro z hz_mem
  have hz : z ≤ min q ZC := Nat.lt_succ_iff.mp (List.mem_range.mp hz_mem)
  have hzC : z ≤ ZC := hz.trans (min_le_right _ _)
  have hu_len : (List.replicate (z + 1) UNIT).length = z + 1 := List.length_replicate
  have hu_get : ∀ j (hj : j < z + 1), listGetNat (List.replicate (z + 1) UNIT) j = UNIT := by
    intro j hj
    rw [listGetNat_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
  have hcell : ∀ m (hm6 : m ≤ 6), (if m ≤ z then rnd1 (dotNat (listGetListNat (listGetList2Nat kmLit z) m) (List.replicate (z + 1) UNIT)) else UNIT) =
      (if m ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), kEntry false z m j * tmpDef q z j (initUnitMat q)) else UNIT) := by
    intro m hm6
    split_ifs with hm
    · congr 1
      rw [← dotNatFast_eq, dotNatFast_eq_sum, kmLit_inner_len hzC (by omega), hu_len, min_self]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjl : j ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [kmLit_eq, buildKFast_entry false hzC (by omega) hjl, hu_get j (by omega),
          tmpDef_initUnit_eq hq hz hjl]
    · rfl
  have hc7 : (if 7 ≤ z then rnd1 (dotNat (listGetListNat b16PLit z) (List.replicate (z + 1) UNIT)) else UNIT) =
      (if 7 ≤ z then rnd1 (∑ j ∈ Finset.range (z + 1), b16Pmf z j * tmpDef q z j (initUnitMat q)) else UNIT) := by
    split_ifs with h7
    · congr 1
      rw [← dotNatFast_eq, dotNatFast_eq_sum, b16PLit_row_length (by unfold ZC Q_CUT at *; omega), hu_len]
      have hmin' : min (min z ZC + 1) (z + 1) = z + 1 := by omega
      rw [hmin']
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjl : j ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [b16PLit_entry (by unfold ZC Q_CUT at *; omega) (by omega), hu_get j (by omega),
          tmpDef_initUnit_eq hq hz hjl]
    · rfl
  dsimp only
  rw [hcell 0 (by omega), hcell 1 (by omega), hcell 2 (by omega), hcell 3 (by omega),
      hcell 4 (by omega), hcell 5 (by omega), hcell 6 (by omega), hc7]

private theorem dotRowDiagTail_eq (ps : List Nat) (rs : List Row8) :
    dotRowDiagTail ps rs =
      ∑ i ∈ Finset.range (min ps.length rs.length), listGetNat ps i * (listGetRow rs i).c7 := by
  induction ps generalizing rs with
  | nil => simp [dotRowDiagTail]
  | cons p ps ih =>
    cases rs with
    | nil => simp [dotRowDiagTail]
    | cons r rs =>
      simp only [dotRowDiagTail, List.length_cons]
      have hmin : min (ps.length + 1) (rs.length + 1) = min ps.length rs.length + 1 := by omega
      rw [hmin, Finset.sum_range_succ', ih rs, Nat.add_comm]; rfl

private theorem dotRowDiagFast_eq (bq : List Nat) (mat : List Row8) (hlen : bq.length = mat.length) :
    dotRowDiagFast bq mat =
      ∑ z ∈ Finset.range bq.length, listGetNat bq z * (listGetRow mat z).get z := by
  rcases bq with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, _ | ⟨p6, ps⟩⟩⟩⟩⟩⟩⟩ <;>
    rcases mat with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | ⟨r6, rs⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  · simp [dotRowDiagFast]
  · simp [dotRowDiagFast, listGetNat, listGetRow, Row8.get_0]
  · simp only [dotRowDiagFast, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.zero_add, listGetNat, listGetRow, Row8.get_0, Row8.get_1]
    rfl
  · simp only [dotRowDiagFast, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.zero_add, listGetNat, listGetRow, Row8.get_0, Row8.get_1]
    change p0 * r0.c0 + (p1 * r1.c1 + p2 * r2.c2) = p0 * r0.c0 + p1 * r1.c1 + p2 * r2.c2
    omega
  · simp only [dotRowDiagFast, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.zero_add, listGetNat, listGetRow, Row8.get_0, Row8.get_1]
    change p0 * r0.c0 + (p1 * r1.c1 + (p2 * r2.c2 + p3 * r3.c3)) =
      p0 * r0.c0 + p1 * r1.c1 + p2 * r2.c2 + p3 * r3.c3
    omega
  · simp only [dotRowDiagFast, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.zero_add, listGetNat, listGetRow, Row8.get_0, Row8.get_1]
    change p0 * r0.c0 + (p1 * r1.c1 + (p2 * r2.c2 + (p3 * r3.c3 + p4 * r4.c4))) =
      p0 * r0.c0 + p1 * r1.c1 + p2 * r2.c2 + p3 * r3.c3 + p4 * r4.c4
    omega
  · simp only [dotRowDiagFast, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.sum_range_zero, Nat.zero_add, listGetNat, listGetRow, Row8.get_0, Row8.get_1]
    change p0 * r0.c0 + (p1 * r1.c1 + (p2 * r2.c2 + (p3 * r3.c3 + (p4 * r4.c4 + p5 * r5.c5)))) =
      p0 * r0.c0 + p1 * r1.c1 + p2 * r2.c2 + p3 * r3.c3 + p4 * r4.c4 + p5 * r5.c5
    omega
  · simp only [List.length_cons] at hlen
    have hps_rs : ps.length = rs.length := by omega
    simp only [dotRowDiagFast, dotRowDiagTail_eq, hps_rs, min_self]
    have hsum : ∑ z ∈ Finset.range (rs.length + 7),
        listGetNat (p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: ps) z *
          (listGetRow (r0 :: r1 :: r2 :: r3 :: r4 :: r5 :: r6 :: rs) z).get z =
        p0 * r0.c0 + (p1 * r1.c1 + (p2 * r2.c2 + (p3 * r3.c3 + (p4 * r4.c4 + (p5 * r5.c5 +
          (p6 * r6.c6 + ∑ i ∈ Finset.range rs.length, listGetNat ps i * (listGetRow rs i).c7)))))) := by
      rw [show rs.length + 7 = 7 + rs.length by omega, Finset.sum_range_add]
      have hhead : ∑ z ∈ Finset.range 7,
          listGetNat (p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: ps) z *
            (listGetRow (r0 :: r1 :: r2 :: r3 :: r4 :: r5 :: r6 :: rs) z).get z =
          p0 * r0.c0 + p1 * r1.c1 + p2 * r2.c2 + p3 * r3.c3 + p4 * r4.c4 + p5 * r5.c5 + p6 * r6.c6 := by
        simp [Finset.sum_range_succ, listGetNat, listGetRow,
              Row8.get_0, Row8.get_1, Row8.get_2, Row8.get_3, Row8.get_4, Row8.get_5, Row8.get_6]
      have htail : ∑ i ∈ Finset.range rs.length,
          listGetNat (p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: ps) (7 + i) *
            (listGetRow (r0 :: r1 :: r2 :: r3 :: r4 :: r5 :: r6 :: rs) (7 + i)).get (7 + i) =
          ∑ i ∈ Finset.range rs.length, listGetNat ps i * (listGetRow rs i).c7 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h7 : 7 + i = i + 7 := by omega
        rw [h7]
        simp only [listGetNat, listGetRow, Row8.get_ge7]
      rw [hhead, htail]; omega
    rw [show (p0 :: p1 :: p2 :: p3 :: p4 :: p5 :: p6 :: ps).length = rs.length + 7 by simp [hps_rs]]
    change p0 * r0.c0 + (p1 * r1.c1 + (p2 * r2.c2 + (p3 * r3.c3 + (p4 * r4.c4 + (p5 * r5.c5 +
      (p6 * r6.c6 + ∑ i ∈ Finset.range rs.length, listGetNat ps i * (listGetRow rs i).c7)))))) = _
    exact hsum.symm

private theorem rootProjFast_eq {q : Nat} (hq : q ≤ Q_CUT)
    {mat : List Row8} (hlen : mat.length = min q ZC + 1) :
    rootProjFast q mat = rootProjDef q mat := by
  unfold rootProjFast
  dsimp only
  rw [minNat_eq, zcLit_eq, qCutLit_eq, dropFast_eq, dropFast_eq, dropFast_eq,
      show Nat.sub ZC (min q ZC) = ZC - min q ZC from rfl,
      show Nat.sub Q_CUT q = Q_CUT - q from rfl]
  have hbp_lt : Q_CUT - q < b16PRevLit.length := by
    rw [b16PRevLit_eq, List.length_reverse, b16PLit_length]; omega
  have hbt_lt : Q_CUT - q < b16TUnitRevLit.length := by
    rw [b16TUnitRevLit_len]; omega
  rw [List.drop_eq_getElem_cons hbp_lt, List.drop_eq_getElem_cons hbt_lt]
  simp only [headListNat]
  rw [b16PRevLit_get (by omega), b16TUnitRevLit_get (by omega)]
  have hq' : Q_CUT - (Q_CUT - q) = q := by omega
  rw [hq']
  set tlist := (((listGetListNat b16TLit q).map (· * UNIT)).reverse).drop (ZC - min q ZC)
  have ht0_lt : 0 < tlist.length := by
    simp [tlist, b16TLit_row_length hq]
  have ht_head : headNat tlist = b16Tail q (min q ZC) * UNIT := by
    have h0 := b16TUnitRow_get hq (min_le_right q ZC) (Nat.zero_le (min q ZC))
    rw [Nat.sub_zero] at h0
    rw [list_eq_cons1 tlist (by omega)]
    exact h0
  rw [ht_head, rnd1Fast_eq]
  have hblen : (listGetListNat b16PLit q).length = mat.length := by
    rw [b16PLit_row_length hq, hlen]
  rw [dotRowDiagFast_eq _ _ hblen, b16PLit_row_length hq]
  change rnd1 (b16Tail q (min q ZC) * UNIT +
    ∑ z ∈ Finset.range (min q ZC + 1), listGetNat (listGetListNat b16PLit q) z * (listGetRow mat z).get z) =
    rootProjDef q mat
  unfold rootProjDef
  congr 1; congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  have hzl : z ≤ min q ZC := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
  rw [b16PLit_entry hq hzl]

private theorem rootProjStepK0Fast_eq {q : Nat} (hq : q ≤ Q_CUT)
    {old : List Row8} (hlen : old.length = min q ZC + 1) :
    rootProjStepK0Fast q old = rootProjDef q (stepMatDef true q old) := by
  unfold rootProjStepK0Fast
  dsimp only
  rw [minNat_eq, zcLit_eq, qCutLit_eq, dropFast_eq, dropFast_eq, dropFast_eq,
      show Nat.sub ZC (min q ZC) = ZC - min q ZC from rfl,
      show Nat.sub Q_CUT q = Q_CUT - q from rfl]
  have hbp_lt : Q_CUT - q < b16PRevLit.length := by
    rw [b16PRevLit_eq, List.length_reverse, b16PLit_length]; omega
  have hbt_lt : Q_CUT - q < b16TUnitRevLit.length := by
    rw [b16TUnitRevLit_len]; omega
  have hbp_head : headListNat (b16PRevLit.drop (Q_CUT - q)) = listGetListNat b16PLit q := by
    rw [List.drop_eq_getElem_cons hbp_lt]; simp only [headListNat]
    rw [b16PRevLit_get (by omega), show Q_CUT - (Q_CUT - q) = q by omega]
  have hbt_head : headNat ((headListNat (b16TUnitRevLit.drop (Q_CUT - q))).drop (ZC - min q ZC)) =
      b16Tail q (min q ZC) * UNIT := by
    rw [List.drop_eq_getElem_cons hbt_lt]; simp only [headListNat]
    rw [b16TUnitRevLit_get (by omega), show Q_CUT - (Q_CUT - q) = q by omega]
    set tlist := (((listGetListNat b16TLit q).map (· * UNIT)).reverse).drop (ZC - min q ZC)
    have ht0_lt : 0 < tlist.length := by simp [tlist, b16TLit_row_length hq]
    have h0 := b16TUnitRow_get hq (min_le_right q ZC) (Nat.zero_le (min q ZC))
    rw [Nat.sub_zero] at h0
    rw [list_eq_cons1 tlist (by omega)]
    exact h0
  rw [hbp_head, hbt_head]
  have hloop : ∀ (rem z : Nat), z + rem = min q ZC + 1 →
      rootStepK0Loop (ZC - min q ZC) (toCols8 old) rem z
        ((listGetListNat b16PLit q).drop z)
        (k0DiagLit.drop z)
        (b16PRevLit.drop (Q_CUT - q + z))
        (b16TUnitRevLit.drop (Q_CUT - q + z)) =
      ∑ i ∈ Finset.range rem,
        b16Pmf q (z + i) * (listGetRow (stepMatDef true q old) (z + i)).get (z + i) := by
    intro rem; induction rem with
    | zero => intro _ _; simp [rootStepK0Loop]
    | succ rem ih =>
      intro z hzsum
      have hz : z ≤ min q ZC := by omega
      have hbq_lt : z < (listGetListNat b16PLit q).length := by rw [b16PLit_row_length hq]; omega
      have hkd_lt : z < k0DiagLit.length := by rw [k0DiagLit_eq, zcLit_eq]; simp; omega
      have hbp_lt' : Q_CUT - q + z < b16PRevLit.length := by
        rw [b16PRevLit_eq, List.length_reverse, b16PLit_length]; omega
      have hbt_lt' : Q_CUT - q + z < b16TUnitRevLit.length := by
        rw [b16TUnitRevLit_len]; omega
      rw [List.drop_eq_getElem_cons hbq_lt, List.drop_eq_getElem_cons hkd_lt,
          List.drop_eq_getElem_cons hbp_lt', List.drop_eq_getElem_cons hbt_lt']
      simp only [rootStepK0Loop]
      rw [dropFast_eq, ← listGetNat_eq_getElem _ z hbq_lt, b16PLit_entry hq hz,
          ← listGetListNat_eq_getElem k0DiagLit z hkd_lt,
          b16PRevLit_get (by omega), b16TUnitRevLit_get (by omega)]
      have hqz : Q_CUT - (Q_CUT - q + z) = q - z := by omega
      rw [hqz, mkTmpRowFast_eq hq hz hlen, k0Diag_dot_eq hq hz old]
      have hq1 : Q_CUT - q + z + 1 = Q_CUT - q + (z + 1) := by omega
      rw [show Nat.add z 1 = z + 1 from rfl, hq1, ih (z + 1) (by omega), Finset.sum_range_succ']
      change b16Pmf q z * (listGetRow (stepMatDef true q old) z).get z +
          ∑ i ∈ Finset.range rem, b16Pmf q (z + 1 + i) * (listGetRow (stepMatDef true q old) (z + 1 + i)).get (z + 1 + i) =
        ∑ i ∈ Finset.range rem, b16Pmf q (z + (i + 1)) * (listGetRow (stepMatDef true q old) (z + (i + 1))).get (z + (i + 1)) +
          b16Pmf q (z + 0) * (listGetRow (stepMatDef true q old) (z + 0)).get (z + 0)
      rw [Nat.add_comm, Nat.add_zero]
      refine congrArg (· + _) ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show z + 1 + i = z + (i + 1) by omega]
  have hmain := hloop (min q ZC + 1) 0 (by omega)
  simp only [List.drop_zero, Nat.add_zero, Nat.zero_add] at hmain
  rw [show Nat.add (min q ZC) 1 = min q ZC + 1 from rfl, hmain, rnd1Fast_eq]
  rfl

private theorem stepKmAndRootK0Fast_eq {q : Nat} (hq : q ≤ Q_CUT)
    {old : List Row8} (hlen : old.length = min q ZC + 1) :
    stepKmAndRootK0Fast q old =
      (stepMatDef false q old, rootProjDef q (stepMatDef true q old)) := by
  have hloop : ∀ (rem z : Nat), z + rem = min q ZC + 1 →
      stepKmRootK0Loop (ZC - min q ZC) (toCols8 old) rem z
        (kmFullLit.drop z)
        ((listGetListNat b16PLit q).drop z)
        (k0DiagLit.drop z)
        (b16PRevLit.drop (Q_CUT - q + z))
        (b16TUnitRevLit.drop (Q_CUT - q + z)) =
      (stepKmLoop (ZC - min q ZC) (toCols8 old) rem z
        (kmFullLit.drop z)
        (b16PRevLit.drop (Q_CUT - q + z))
        (b16TUnitRevLit.drop (Q_CUT - q + z)),
       rootStepK0Loop (ZC - min q ZC) (toCols8 old) rem z
        ((listGetListNat b16PLit q).drop z)
        (k0DiagLit.drop z)
        (b16PRevLit.drop (Q_CUT - q + z))
        (b16TUnitRevLit.drop (Q_CUT - q + z))) := by
    intro rem; induction rem with
    | zero => intro _ _; rfl
    | succ rem ih =>
      intro z hzsum
      have hkm_lt : z < kmFullLit.length := by rw [kmFullLit_eq, zcLit_eq]; simp; omega
      have hbq_lt : z < (listGetListNat b16PLit q).length := by rw [b16PLit_row_length hq]; omega
      have hkd_lt : z < k0DiagLit.length := by rw [k0DiagLit_eq, zcLit_eq]; simp; omega
      have hbp_lt : Q_CUT - q + z < b16PRevLit.length := by
        rw [b16PRevLit_eq, List.length_reverse, b16PLit_length]; omega
      have hbt_lt : Q_CUT - q + z < b16TUnitRevLit.length := by
        rw [b16TUnitRevLit_len]; omega
      rw [List.drop_eq_getElem_cons hkm_lt, List.drop_eq_getElem_cons hbq_lt,
          List.drop_eq_getElem_cons hkd_lt, List.drop_eq_getElem_cons hbp_lt,
          List.drop_eq_getElem_cons hbt_lt]
      simp only [stepKmRootK0Loop, stepKmLoop, rootStepK0Loop]
      have hq1 : Q_CUT - q + z + 1 = Q_CUT - q + (z + 1) := by omega
      rw [show Nat.add z 1 = z + 1 from rfl, hq1, ih (z + 1) (by omega)]
  unfold stepKmAndRootK0Fast
  dsimp only
  rw [minNat_eq, zcLit_eq, qCutLit_eq,
      show Nat.sub ZC (min q ZC) = ZC - min q ZC from rfl,
      show Nat.sub Q_CUT q = Q_CUT - q from rfl]
  have hbp_lt : Q_CUT - q < b16PRevLit.length := by
    rw [b16PRevLit_eq, List.length_reverse, b16PLit_length]; omega
  have hbp_head : headListNat (dropFast (Q_CUT - q) b16PRevLit) = listGetListNat b16PLit q := by
    rw [dropFast_eq, List.drop_eq_getElem_cons hbp_lt]; simp only [headListNat]
    rw [b16PRevLit_get (by omega), show Q_CUT - (Q_CUT - q) = q by omega]
  have hm := hloop (min q ZC + 1) 0 (by omega)
  simp only [List.drop_zero, Nat.add_zero] at hm
  rw [dropFast_eq, dropFast_eq, show headListNat (b16PRevLit.drop (Q_CUT - q)) = listGetListNat b16PLit q by
        rw [← dropFast_eq]; exact hbp_head]
  rw [show Nat.add (min q ZC) 1 = min q ZC + 1 from rfl, hm]
  apply Prod.ext
  · have h1 := stepMatKmFast_eq hq hlen
    unfold stepMatKmFast at h1
    dsimp only at h1
    rw [minNat_eq, zcLit_eq, qCutLit_eq, dropFast_eq, dropFast_eq,
        show Nat.sub ZC (min q ZC) = ZC - min q ZC from rfl,
        show Nat.sub Q_CUT q = Q_CUT - q from rfl,
        show Nat.add (min q ZC) 1 = min q ZC + 1 from rfl] at h1
    simpa using h1
  · have h2 := rootProjStepK0Fast_eq hq hlen
    unfold rootProjStepK0Fast at h2
    dsimp only at h2
    simp only [minNat_eq, zcLit_eq, qCutLit_eq, dropFast_eq,
        show Nat.sub ZC (min q ZC) = ZC - min q ZC from rfl,
        show Nat.sub Q_CUT q = Q_CUT - q from rfl,
        show Nat.add (min q ZC) 1 = min q ZC + 1 from rfl] at h2
    rw [show headListNat (b16PRevLit.drop (Q_CUT - q)) = listGetListNat b16PLit q by
          rw [← dropFast_eq]; exact hbp_head] at h2
    simpa [dropFast_eq] using h2

/-! ### 6. Top-Level Equivalence Theorems (`runMainFast_eq`, `runPrefFast_eq`) -/

theorem runMainFast_eq {q : Nat} (hq : q ≤ Q_CUT) :
    runMainFast q =
      [diagVal q 0, diagVal q 4, diagVal q 5, diagVal q 6,
       diagVal q 7, diagVal q 8, diagVal q 9, diagVal q 10] := by
  unfold runMainFast diagVal
  have hm10 : stepMatInitLFast q = diagMat q 10 := by
    rw [stepMatInitLFast_eq hq, diagMat_mid q 10 (by omega) (by omega), diagMat_11]
  have hm9 : stepMatKmFast q (diagMat q 10) = diagMat q 9 := by
    rw [stepMatKmFast_eq hq (diagMat_length q 10 (by omega)), diagMat_mid q 9 (by omega) (by omega)]
  have hm8 : stepMatKmFast q (diagMat q 9) = diagMat q 8 := by
    rw [stepMatKmFast_eq hq (diagMat_length q 9 (by omega)), diagMat_mid q 8 (by omega) (by omega)]
  have hm7 : stepMatKmFast q (diagMat q 8) = diagMat q 7 := by
    rw [stepMatKmFast_eq hq (diagMat_length q 8 (by omega)), diagMat_mid q 7 (by omega) (by omega)]
  have hm6 : stepMatKmFast q (diagMat q 7) = diagMat q 6 := by
    rw [stepMatKmFast_eq hq (diagMat_length q 7 (by omega)), diagMat_mid q 6 (by omega) (by omega)]
  have hm5 : stepMatKmFast q (diagMat q 6) = diagMat q 5 := by
    rw [stepMatKmFast_eq hq (diagMat_length q 6 (by omega)), diagMat_mid q 5 (by omega) (by omega)]
  have hm4 : stepMatKmFast q (diagMat q 5) = diagMat q 4 := by
    rw [stepMatKmFast_eq hq (diagMat_length q 5 (by omega)), diagMat_mid q 4 (by omega) (by omega)]
  have hm3 : stepMatKmFast q (diagMat q 4) = diagMat q 3 := by
    rw [stepMatKmFast_eq hq (diagMat_length q 4 (by omega)), diagMat_mid q 3 (by omega) (by omega)]
  have hm2 : stepMatKmFast q (diagMat q 3) = diagMat q 2 := by
    rw [stepMatKmFast_eq hq (diagMat_length q 3 (by omega)), diagMat_mid q 2 (by omega) (by omega)]
  have hm1 : stepMatKmFast q (diagMat q 2) = diagMat q 1 := by
    rw [stepMatKmFast_eq hq (diagMat_length q 2 (by omega)), diagMat_mid q 1 (by omega) (by omega)]
  have hd0 : rootProjStepK0Fast q (diagMat q 1) = rootProjDef q (diagMat q 0) := by
    rw [rootProjStepK0Fast_eq hq (diagMat_length q 1 (by omega)), diagMat_0]
  dsimp only
  rw [hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hd0,
      rootProjFast_eq hq (diagMat_length q 10 (by omega)),
      rootProjFast_eq hq (diagMat_length q 9 (by omega)),
      rootProjFast_eq hq (diagMat_length q 8 (by omega)),
      rootProjFast_eq hq (diagMat_length q 7 (by omega)),
      rootProjFast_eq hq (diagMat_length q 6 (by omega)),
      rootProjFast_eq hq (diagMat_length q 5 (by omega)),
      rootProjFast_eq hq (diagMat_length q 4 (by omega))]

theorem runPrefFast_eq {q : Nat} (hq : q ≤ Q_CUT) :
    runPrefFast q = [prefVal q 2, prefVal q 3, prefVal q 4, prefVal q 5, prefVal q 6] := by
  unfold runPrefFast prefVal
  have hp1 : takeFast (Nat.add (minNat q zcLit) 1) p1FullLit = prefMat q 1 := by
    rw [p1FullLit_take_eq hq]; rfl
  have hp2 : stepMatKmFast q (prefMat q 1) = prefMat q 2 := by
    rw [stepMatKmFast_eq hq (prefMat_length q 1)]; rfl
  have hp32 : stepKmAndRootK0Fast q (prefMat q 2) =
      (prefMat q 3, rootProjDef q (stepMatDef true q (prefMat q 2))) := by
    rw [stepKmAndRootK0Fast_eq hq (prefMat_length q 2)]; rfl
  have hp43 : stepKmAndRootK0Fast q (prefMat q 3) =
      (prefMat q 4, rootProjDef q (stepMatDef true q (prefMat q 3))) := by
    rw [stepKmAndRootK0Fast_eq hq (prefMat_length q 3)]; rfl
  have hp54 : stepKmAndRootK0Fast q (prefMat q 4) =
      (prefMat q 5, rootProjDef q (stepMatDef true q (prefMat q 4))) := by
    rw [stepKmAndRootK0Fast_eq hq (prefMat_length q 4)]; rfl
  have hp65 : stepKmAndRootK0Fast q (prefMat q 5) =
      (prefMat q 6, rootProjDef q (stepMatDef true q (prefMat q 5))) := by
    rw [stepKmAndRootK0Fast_eq hq (prefMat_length q 5)]; rfl
  have hv6 : rootProjStepK0Fast q (prefMat q 6) = rootProjDef q (stepMatDef true q (prefMat q 6)) :=
    rootProjStepK0Fast_eq hq (prefMat_length q 6)
  dsimp only
  rw [hp1, hp2, hp32, hp43, hp54, hp65, hv6]

end ShrincsGolfCandidate.M167_2832.OccDPFast
