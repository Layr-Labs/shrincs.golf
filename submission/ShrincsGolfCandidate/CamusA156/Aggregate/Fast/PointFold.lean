import ShrincsGolfCandidate.CamusA156.Aggregate.Fast.PointTogether
import ShrincsGolfCandidate.CamusA156.Aggregate.Fast.PointStart

/-!
Kernel evaluation of the point checks. Named recursor branches keep the terms
passed through each recursive call small. Let-bound intermediate products let
the kernel share the arguments without eagerly forcing them through bindN.
Each entry point is definitionally equal to the original on arbitrary inputs.
-/

set_option autoImplicit false
set_option exponentiation.threshold 6000
set_option maxRecDepth 29900
set_option maxHeartbeats 800000
set_option Elab.async false

noncomputable section
namespace FastPoint.Fold
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open ShrincsGolfCandidate.M_06c729b1d916a1af.AggregateRing
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5.AggregateBasis
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5.AggregateMoment
open ShrincsGolfCandidate.M_35c8e49272fde6d5
open ShrincsGolfCandidate.M_fbc3a77d81a3cdbe.AggregateOffers
open ShrincsGolfCandidate.M_ac7a6ce3c51b6faf.AggregateRatesBook
open ShrincsGolfCandidate.M_69c5c9e117fe512c.AggregateFlow (force force_eq invoiceQ lineAt k0 k1 peak exactAt)
open ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard
open ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateGuard
open ShrincsGolfCandidate.M_c41ab0cf0b334f31
open ShrincsGolfCandidate.M_9f3983791676cb13

def evalBChunkNHCase1 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 : Nat) : Nat := Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0

def evalBChunkNHCase2 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 p1 k1 m1 : Nat) : Nat :=
      Nat.add (Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0)
              (Nat.mul (priceAtIdx q z p1 (Nat.add yStep k1)) m1)

def evalBChunkNHCase3 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 : Nat) : Nat :=
      Nat.add (Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z p1 (Nat.add yStep k1)) m1)
               (Nat.mul (priceAtIdx q z p2 (Nat.add yStep k2)) m2))

def evalBChunkNHCase4 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 : Nat) : Nat :=
      Nat.add (Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z p1 (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z p2 (Nat.add yStep k2)) m2)
               (Nat.mul (priceAtIdx q z p3 (Nat.add yStep k3)) m3)))

def evalBChunkNHCase5 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 : Nat) : Nat :=
      Nat.add (Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z p1 (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z p2 (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z p3 (Nat.add yStep k3)) m3)
               (Nat.mul (priceAtIdx q z p4 (Nat.add yStep k4)) m4))))

def evalBChunkNHCase6 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 : Nat) : Nat :=
      Nat.add (Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z p1 (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z p2 (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z p3 (Nat.add yStep k3)) m3)
      (Nat.add (Nat.mul (priceAtIdx q z p4 (Nat.add yStep k4)) m4)
               (Nat.mul (priceAtIdx q z p5 (Nat.add yStep k5)) m5)))))

def evalBChunkNHCase7 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 p6 k6 m6 : Nat) : Nat :=
      Nat.add (Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z p1 (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z p2 (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z p3 (Nat.add yStep k3)) m3)
      (Nat.add (Nat.mul (priceAtIdx q z p4 (Nat.add yStep k4)) m4)
      (Nat.add (Nat.mul (priceAtIdx q z p5 (Nat.add yStep k5)) m5)
               (Nat.mul (priceAtIdx q z p6 (Nat.add yStep k6)) m6))))))

def evalBChunkNHCase8 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 p6 k6 m6 p7 k7 m7 : Nat) (_ : BChunk) (rec : Nat) : Nat :=
      Nat.add (Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z p1 (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z p2 (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z p3 (Nat.add yStep k3)) m3)
      (Nat.add (Nat.mul (priceAtIdx q z p4 (Nat.add yStep k4)) m4)
      (Nat.add (Nat.mul (priceAtIdx q z p5 (Nat.add yStep k5)) m5)
      (Nat.add (Nat.mul (priceAtIdx q z p6 (Nat.add yStep k6)) m6)
      (Nat.add (Nat.mul (priceAtIdx q z p7 (Nat.add yStep k7)) m7) rec)))))))

def evalBChunkNH (q : Stage) (z yStep : Nat) (ch : BChunk) : Nat :=
  BChunk.rec
    0
    (evalBChunkNHCase1 q z yStep)
    (evalBChunkNHCase2 q z yStep)
    (evalBChunkNHCase3 q z yStep)
    (evalBChunkNHCase4 q z yStep)
    (evalBChunkNHCase5 q z yStep)
    (evalBChunkNHCase6 q z yStep)
    (evalBChunkNHCase7 q z yStep)
    (evalBChunkNHCase8 q z yStep)
    ch

def evalBChunkHCase1 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 : Nat) : Nat := Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0

def evalBChunkHCase2 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 p1 k1 m1 : Nat) : Nat :=
      Nat.add (Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0)
              (Nat.mul (priceAtIdx q z (Nat.add p1 3) (Nat.add yStep k1)) m1)

def evalBChunkHCase3 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 : Nat) : Nat :=
      Nat.add (Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p1 3) (Nat.add yStep k1)) m1)
               (Nat.mul (priceAtIdx q z (Nat.add p2 3) (Nat.add yStep k2)) m2))

def evalBChunkHCase4 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 : Nat) : Nat :=
      Nat.add (Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p1 3) (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p2 3) (Nat.add yStep k2)) m2)
               (Nat.mul (priceAtIdx q z (Nat.add p3 3) (Nat.add yStep k3)) m3)))

def evalBChunkHCase5 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 : Nat) : Nat :=
      Nat.add (Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p1 3) (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p2 3) (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p3 3) (Nat.add yStep k3)) m3)
               (Nat.mul (priceAtIdx q z (Nat.add p4 3) (Nat.add yStep k4)) m4))))

def evalBChunkHCase6 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 : Nat) : Nat :=
      Nat.add (Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p1 3) (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p2 3) (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p3 3) (Nat.add yStep k3)) m3)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p4 3) (Nat.add yStep k4)) m4)
               (Nat.mul (priceAtIdx q z (Nat.add p5 3) (Nat.add yStep k5)) m5)))))

def evalBChunkHCase7 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 p6 k6 m6 : Nat) : Nat :=
      Nat.add (Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p1 3) (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p2 3) (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p3 3) (Nat.add yStep k3)) m3)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p4 3) (Nat.add yStep k4)) m4)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p5 3) (Nat.add yStep k5)) m5)
               (Nat.mul (priceAtIdx q z (Nat.add p6 3) (Nat.add yStep k6)) m6))))))

def evalBChunkHCase8 (q : Stage) (z yStep : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 p6 k6 m6 p7 k7 m7 : Nat) (_ : BChunk) (rec : Nat) : Nat :=
      Nat.add (Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p1 3) (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p2 3) (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p3 3) (Nat.add yStep k3)) m3)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p4 3) (Nat.add yStep k4)) m4)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p5 3) (Nat.add yStep k5)) m5)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p6 3) (Nat.add yStep k6)) m6)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p7 3) (Nat.add yStep k7)) m7) rec)))))))

def evalBChunkH (q : Stage) (z yStep : Nat) (ch : BChunk) : Nat :=
  BChunk.rec
    0
    (evalBChunkHCase1 q z yStep)
    (evalBChunkHCase2 q z yStep)
    (evalBChunkHCase3 q z yStep)
    (evalBChunkHCase4 q z yStep)
    (evalBChunkHCase5 q z yStep)
    (evalBChunkHCase6 q z yStep)
    (evalBChunkHCase7 q z yStep)
    (evalBChunkHCase8 q z yStep)
    ch

def evalBChunkHead (q : Stage) (z yStep : Nat) (head : Bool) (ch : BChunk) : Nat :=
  Bool.rec (evalBChunkNH q z yStep ch) (evalBChunkH q z yStep ch) head

def evalStepNH (q : Stage) (z y7 y3 u0 : Nat) (b1NH b2NH : BChunk) : Nat :=
  Nat.add u0 (Nat.add (evalBChunkNH q z y7 b1NH) (evalBChunkNH q z y3 b2NH))

def evalStepH (q : Stage) (z y7 y3 : Nat) (hd : Bool) (b1H b2H : BChunk) : Nat :=
  Nat.add (evalBChunkHead q z y7 hd b1H) (evalBChunkHead q z y3 hd b2H)

def evalRPlanK0 (q : Stage) (z i_row : Nat) (late : Bool) (ugs y7 y3 : Nat) (hd : Bool) (rp : RPlan) : Nat :=
  RPlan.rec
    0
    (fun r u0 f1NH f1H f2NH f2H t1NH t1H t2NH t2H _ rec =>
      let uF := (Nat.add (evalStepNH q z y7 y3 u0 f1NH f2NH) (evalStepH q z y7 y3 hd f1H f2H));
      let uT := (Nat.add (evalStepNH q z y7 y3 0  t1NH t2NH) (evalStepH q z y7 y3 hd t1H t2H));
      Nat.add
        (Nat.add
          (Bool.rec (dotStock (eStockPair q z i_row late ugs r false) uF) 0 (Nat.beq uF 0))
          (Bool.rec (dotStock (eStockPair q z i_row late ugs r true)  uT) 0 (Nat.beq uT 0)))
        rec)
    rp

def evalLocalNH (q : Stage) (z y7 ac0 : Nat) (bNH : BChunk) : Nat :=
  Nat.add ac0 (evalBChunkNH q z y7 bNH)

def dotRSpecK0 (q : Stage) (z i_row : Nat) (late : Bool) (ugs y7 : Nat) (hd : Bool) (rs : RSpec) : Nat :=
  RSpec.rec
    0
    (fun r ac0 bNH bH _ rec =>
      let ac := (Nat.add (evalLocalNH q z y7 ac0 bNH) (evalBChunkHead q z y7 hd bH));
      Nat.add
        (Bool.rec (dotStockAC (eStockPair q z i_row late ugs r false) ac) 0 (Nat.beq ac 0))
        rec)
    rs

def evalLGroupToDW (q : Stage) (z i_row : Nat) (late : Bool) (ugs y7 : Nat) (hd : Bool) (lg : LGroup) : DWList :=
  LGroup.rec
    .nil
    (fun dk rs _ rec =>
      let w := (dotRSpecK0 q z i_row late ugs y7 hd rs);
        Bool.rec (.cons dk w rec) rec (Nat.beq w 0))
    lg

def localCoeffsChunk (q : Stage) (z : Nat)
    (late d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (ugs y7 : Nat) (hd : Bool) : WChunk :=
  dwToWChunk (evalLGroupToDW q z i_row late ugs y7 hd (buildLGroup q d_row i_row k_slice d_inc))

def evalWChunkCase1 (bits : Nat) (rY : Tab Nat) (d_inc : Bool) (pi : Nat)
    (d0 w0 : Nat) : Nat := Nat.mul w0 (eVecDK bits rY d_inc pi d0)

def evalWChunkCase2 (bits : Nat) (rY : Tab Nat) (d_inc : Bool) (pi : Nat)
    (d0 w0 d1 w1 : Nat) : Nat :=
      Nat.add (Nat.mul w0 (eVecDK bits rY d_inc pi d0))
              (Nat.mul w1 (eVecDK bits rY d_inc pi d1))

def evalWChunkCase3 (bits : Nat) (rY : Tab Nat) (d_inc : Bool) (pi : Nat)
    (d0 w0 d1 w1 d2 w2 : Nat) : Nat :=
      Nat.add (Nat.mul w0 (eVecDK bits rY d_inc pi d0))
      (Nat.add (Nat.mul w1 (eVecDK bits rY d_inc pi d1))
               (Nat.mul w2 (eVecDK bits rY d_inc pi d2)))

def evalWChunkCase4 (bits : Nat) (rY : Tab Nat) (d_inc : Bool) (pi : Nat)
    (d0 w0 d1 w1 d2 w2 d3 w3 : Nat) (_ : WChunk) (rec : Nat) : Nat :=
      Nat.add (Nat.mul w0 (eVecDK bits rY d_inc pi d0))
      (Nat.add (Nat.mul w1 (eVecDK bits rY d_inc pi d1))
      (Nat.add (Nat.mul w2 (eVecDK bits rY d_inc pi d2))
      (Nat.add (Nat.mul w3 (eVecDK bits rY d_inc pi d3)) rec)))

def evalWChunk (bits : Nat) (rY : Tab Nat) (d_inc : Bool) (pi : Nat) (wc : WChunk) : Nat :=
  WChunk.rec
    0
    (evalWChunkCase1 bits rY d_inc pi)
    (evalWChunkCase2 bits rY d_inc pi)
    (evalWChunkCase3 bits rY d_inc pi)
    (evalWChunkCase4 bits rY d_inc pi)
    wc

def evalK0Half (q : Stage) (z bits : Nat) (rY : Tab Nat)
    (late d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (ti : Nat) : Nat :=
  let tm   := tagMeta ti
  let ugs0 := Nat.land tm 255
  let ugs  := Bool.rec ugs0 (Nat.land ugs0 15) late
  let hd   := Nat.beq (Nat.land (Nat.shiftRight tm 8) 1) 1
  let pi   := Nat.land (Nat.shiftRight tm 9) 63
  let y    := tagY late d_inc i_row ti
  bindN ugs fun ugs => bindN (Nat.mul y 7) fun y7 => bindN (Nat.mul y 3) fun y3 =>
  force hd fun hd => bindN pi fun pi =>
    Nat.add
      (evalRPlanK0 q z i_row late ugs y7 y3 hd (buildRPlan q bits rY d_row i_row k_slice d_inc))
      (evalWChunk bits rY d_inc pi (localCoeffsChunk q z late d_row i_row k_slice d_inc ugs y7 hd))

def maxYChunkCase1 (q : Stage) (z slot kc : Nat)
    (y0 : Nat) : Nat := priceAtIdx q z slot (Nat.add y0 kc)

def maxYChunkCase2 (q : Stage) (z slot kc : Nat)
    (y0 y1 : Nat) : Nat :=
      Nat.add (priceAtIdx q z slot (Nat.add y0 kc))
        (Nat.sub (priceAtIdx q z slot (Nat.add y1 kc)) (priceAtIdx q z slot (Nat.add y0 kc)))

def maxYChunkCase3 (q : Stage) (z slot kc : Nat)
    (y0 y1 y2 : Nat) : Nat :=
      Nat.add (priceAtIdx q z slot (Nat.add y0 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y1 kc)) (Nat.sub
               (priceAtIdx q z slot (Nat.add y2 kc)) (priceAtIdx q z slot (Nat.add y1 kc))))
        (priceAtIdx q z slot (Nat.add y0 kc)))

def maxYChunkCase4 (q : Stage) (z slot kc : Nat)
    (y0 y1 y2 y3 : Nat) : Nat :=
      Nat.add (priceAtIdx q z slot (Nat.add y0 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y1 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y2 kc)) (Nat.sub
               (priceAtIdx q z slot (Nat.add y3 kc)) (priceAtIdx q z slot (Nat.add y2 kc))))
        (priceAtIdx q z slot (Nat.add y1 kc))))
        (priceAtIdx q z slot (Nat.add y0 kc)))

def maxYChunkCase5 (q : Stage) (z slot kc : Nat)
    (y0 y1 y2 y3 y4 : Nat) : Nat :=
      Nat.add (priceAtIdx q z slot (Nat.add y0 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y1 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y2 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y3 kc)) (Nat.sub
               (priceAtIdx q z slot (Nat.add y4 kc)) (priceAtIdx q z slot (Nat.add y3 kc))))
        (priceAtIdx q z slot (Nat.add y2 kc))))
        (priceAtIdx q z slot (Nat.add y1 kc))))
        (priceAtIdx q z slot (Nat.add y0 kc)))

def maxYChunkCase6 (q : Stage) (z slot kc : Nat)
    (y0 y1 y2 y3 y4 y5 : Nat) : Nat :=
      Nat.add (priceAtIdx q z slot (Nat.add y0 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y1 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y2 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y3 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y4 kc)) (Nat.sub
               (priceAtIdx q z slot (Nat.add y5 kc)) (priceAtIdx q z slot (Nat.add y4 kc))))
        (priceAtIdx q z slot (Nat.add y3 kc))))
        (priceAtIdx q z slot (Nat.add y2 kc))))
        (priceAtIdx q z slot (Nat.add y1 kc))))
        (priceAtIdx q z slot (Nat.add y0 kc)))

def maxYChunkCase7 (q : Stage) (z slot kc : Nat)
    (y0 y1 y2 y3 y4 y5 y6 : Nat) : Nat :=
      Nat.add (priceAtIdx q z slot (Nat.add y0 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y1 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y2 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y3 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y4 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y5 kc)) (Nat.sub
               (priceAtIdx q z slot (Nat.add y6 kc)) (priceAtIdx q z slot (Nat.add y5 kc))))
        (priceAtIdx q z slot (Nat.add y4 kc))))
        (priceAtIdx q z slot (Nat.add y3 kc))))
        (priceAtIdx q z slot (Nat.add y2 kc))))
        (priceAtIdx q z slot (Nat.add y1 kc))))
        (priceAtIdx q z slot (Nat.add y0 kc)))

def maxYChunkCase8 (q : Stage) (z slot kc : Nat)
    (y0 y1 y2 y3 y4 y5 y6 y7 : Nat) (_ : NChunk) (rec : Nat) : Nat :=
      Nat.add (priceAtIdx q z slot (Nat.add y0 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y1 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y2 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y3 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y4 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y5 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y6 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y7 kc)) (Nat.sub
               rec (priceAtIdx q z slot (Nat.add y7 kc))))
        (priceAtIdx q z slot (Nat.add y6 kc))))
        (priceAtIdx q z slot (Nat.add y5 kc))))
        (priceAtIdx q z slot (Nat.add y4 kc))))
        (priceAtIdx q z slot (Nat.add y3 kc))))
        (priceAtIdx q z slot (Nat.add y2 kc))))
        (priceAtIdx q z slot (Nat.add y1 kc))))
        (priceAtIdx q z slot (Nat.add y0 kc)))

def maxYChunk (q : Stage) (z slot kc : Nat) (ch : NChunk) : Nat :=
  NChunk.rec
    0
    (maxYChunkCase1 q z slot kc)
    (maxYChunkCase2 q z slot kc)
    (maxYChunkCase3 q z slot kc)
    (maxYChunkCase4 q z slot kc)
    (maxYChunkCase5 q z slot kc)
    (maxYChunkCase6 q z slot kc)
    (maxYChunkCase7 q z slot kc)
    (maxYChunkCase8 q z slot kc)
    ch

def gPriceMask (q : Stage) (z slot step kc mask : Nat) : Nat :=
  Bool.rec (maxYChunk q z slot kc (maskToYChunk step mask)) 0 (Nat.beq mask 0)

def gPrice (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls p step kc : Nat) : Nat :=
  Bool.rec
    (bindN (obsYMask late d_inc i_row m cls) fun mk =>
      Nat.add 0 (gPriceMask q z p step kc mk))
    (bindN (obsYHMask late d_inc false i_row m cls) fun m0 =>
     bindN (obsYHMask late d_inc true  i_row m cls) fun m1 =>
     bindN (gPriceMask q z p            step kc m0) fun v0 =>
     bindN (gPriceMask q z (Nat.add p 3) step kc m1) fun v1 =>
       maxN v0 v1)
    (Nat.ble 49 p)

def gEvalBChunkCase1 (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls step : Nat)
    (p0 k0 m0 : Nat) : Nat := Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0

def gEvalBChunkCase2 (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls step : Nat)
    (p0 k0 m0 p1 k1 m1 : Nat) : Nat :=
      Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0)
              (Nat.mul (gPrice q z late d_inc i_row m cls p1 step k1) m1)

def gEvalBChunkCase3 (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls step : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 : Nat) : Nat :=
      Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p1 step k1) m1)
               (Nat.mul (gPrice q z late d_inc i_row m cls p2 step k2) m2))

def gEvalBChunkCase4 (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls step : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 : Nat) : Nat :=
      Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p1 step k1) m1)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p2 step k2) m2)
               (Nat.mul (gPrice q z late d_inc i_row m cls p3 step k3) m3)))

def gEvalBChunkCase5 (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls step : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 : Nat) : Nat :=
      Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p1 step k1) m1)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p2 step k2) m2)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p3 step k3) m3)
               (Nat.mul (gPrice q z late d_inc i_row m cls p4 step k4) m4))))

def gEvalBChunkCase6 (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls step : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 : Nat) : Nat :=
      Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p1 step k1) m1)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p2 step k2) m2)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p3 step k3) m3)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p4 step k4) m4)
               (Nat.mul (gPrice q z late d_inc i_row m cls p5 step k5) m5)))))

def gEvalBChunkCase7 (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls step : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 p6 k6 m6 : Nat) : Nat :=
      Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p1 step k1) m1)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p2 step k2) m2)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p3 step k3) m3)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p4 step k4) m4)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p5 step k5) m5)
               (Nat.mul (gPrice q z late d_inc i_row m cls p6 step k6) m6))))))

def gEvalBChunkCase8 (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls step : Nat)
    (p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 p6 k6 m6 p7 k7 m7 : Nat) (_ : BChunk) (rec : Nat) : Nat :=
      Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p1 step k1) m1)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p2 step k2) m2)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p3 step k3) m3)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p4 step k4) m4)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p5 step k5) m5)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p6 step k6) m6)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p7 step k7) m7) rec)))))))

def gEvalBChunk (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls step : Nat) (ch : BChunk) : Nat :=
  BChunk.rec
    0
    (gEvalBChunkCase1 q z late d_inc i_row m cls step)
    (gEvalBChunkCase2 q z late d_inc i_row m cls step)
    (gEvalBChunkCase3 q z late d_inc i_row m cls step)
    (gEvalBChunkCase4 q z late d_inc i_row m cls step)
    (gEvalBChunkCase5 q z late d_inc i_row m cls step)
    (gEvalBChunkCase6 q z late d_inc i_row m cls step)
    (gEvalBChunkCase7 q z late d_inc i_row m cls step)
    (gEvalBChunkCase8 q z late d_inc i_row m cls step)
    ch

def evalRPlanGroup (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls : Nat) (rp : RPlan) : Nat :=
  RPlan.rec
    0
    (fun r u0 f1NH f1H f2NH f2H t1NH t1H t2NH t2H _ rec =>
      let uF := (Nat.add u0
        (Nat.add (gEvalBChunk q z late d_inc i_row m cls 7 f1NH)
        (Nat.add (gEvalBChunk q z late d_inc i_row m cls 7 f1H)
        (Nat.add (gEvalBChunk q z late d_inc i_row m cls 3 f2NH)
                 (gEvalBChunk q z late d_inc i_row m cls 3 f2H)))));
      let uT := (Nat.add (gEvalBChunk q z late d_inc i_row m cls 7 t1NH)
        (Nat.add (gEvalBChunk q z late d_inc i_row m cls 7 t1H)
        (Nat.add (gEvalBChunk q z late d_inc i_row m cls 3 t2NH)
                 (gEvalBChunk q z late d_inc i_row m cls 3 t2H))));
      Nat.add
        (Nat.add
          (Bool.rec (dotStock (gStockPair q z late i_row m cls r false) uF) 0 (Nat.beq uF 0))
          (Bool.rec (dotStock (gStockPair q z late i_row m cls r true)  uT) 0 (Nat.beq uT 0)))
        rec)
    rp

def dotRSpecGroup (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls : Nat) (rs : RSpec) : Nat :=
  RSpec.rec
    0
    (fun r ac0 bNH bH _ rec =>
      let ac := (Nat.add ac0 (Nat.add (gEvalBChunk q z late d_inc i_row m cls 7 bNH)
                                  (gEvalBChunk q z late d_inc i_row m cls 7 bH)));
      Nat.add
        (Bool.rec (dotStockAC (gStockPair q z late i_row m cls r false) ac) 0 (Nat.beq ac 0))
        rec)
    rs

def evalGroupLGroup (q : Stage) (z bits : Nat) (rY : Tab Nat)
    (late d_inc : Bool) (i_row m cls : Nat) (lg : LGroup) : Nat :=
  LGroup.rec
    0
    (fun dk rs _ rec =>
      let wf := (dotRSpecGroup q z late d_inc i_row m cls rs);
      Nat.add
        (Bool.rec (Nat.mul wf (gVecDK bits rY d_inc m cls dk)) 0 (Nat.beq wf 0))
        rec)
    lg

def evalGroupHalf (q : Stage) (z bits : Nat) (rY : Tab Nat)
    (late d_row : Bool) (i_row m k_slice cls : Nat) (d_inc : Bool) : Nat :=
  Nat.add
    (evalRPlanGroup q z late d_inc i_row m cls (buildRPlan q bits rY d_row i_row k_slice d_inc))
    (evalGroupLGroup q z bits rY late d_inc i_row m cls (buildLGroup q d_row i_row k_slice d_inc))

def evalGroupClass (q : Stage) (z bits : Nat) (rY : Tab Nat)
    (late d_row : Bool) (i_row m k_slice cls : Nat) : Nat :=
  Nat.add (evalGroupHalf q z bits rY late d_row i_row m k_slice cls false)
          (evalGroupHalf q z bits rY late d_row i_row m k_slice cls true)

def innerFast (q : Stage) (z bitsY : Nat) (rY : Tab Nat)
    (late d_row : Bool) (i_row m1 m2 ti : Nat) : Nat :=
  Nat.add
    (Nat.add (evalK0Half q z bitsY rY late d_row i_row 0 false ti)
             (evalK0Half q z bitsY rY late d_row i_row 0 true  ti))
    (Nat.add (bindN (tagClass m1 ti) fun c1 => Nat.add 0 (evalGroupClass q z bitsY rY late d_row i_row m1 1 c1))
             (bindN (tagClass m2 ti) fun c2 => Nat.add 0 (evalGroupClass q z bitsY rY late d_row i_row m2 2 c2)))

def box (q : Stage) (bitsY : Nat) (rY : Tab Nat) (bitsZ : Nat) (rZ : Tab Nat)
    (rows ts : List Nat) : Bool :=
  bindN q.z fun z =>
  Bool.rec false
    (force (basis q.w).late fun late =>
     bindN q.plan.medium fun m1 =>
     bindN q.plan.large fun m2 =>
     rows.all fun r =>
       force (Nat.ble 8 r) fun d_row =>
       bindN (Nat.mod r 8) fun i_row =>
       bindN (highN q.b z q.M (Digits.rows bitsY rY) q.a d_row i_row) fun hv =>
       let v := credit hv
       bindN (Nat.mul denomSQ (v .fresh)) fun dv0 =>
       bindN (Nat.mul denomSQ (v .repaired)) fun dv1 =>
       bindN (Nat.mul denomSQ (v .broad)) fun dv2 =>
       bindN (Nat.mul denomSQ (v .compact)) fun dv3 =>
       bindN (Nat.mul denomSQ (v .clean)) fun dv4 =>
       bindN (v .first) fun v5 =>
       bindN (Nat.add (Bool.rec 0 8 d_row) i_row) fun aZ =>
       Bool.rec
         (ts.all fun ti => bindN ti fun ti =>
           bindN (innerFast q z bitsY rY late d_row i_row m1 m2 ti) fun p =>
             Bool.rec false (leZCross bitsZ rZ aZ ti dv0 dv1 dv2 dv3 dv4 v5 p) (Nat.blt p limit))
         (ts.all fun ti => bindN ti fun ti =>
           leZCross bitsZ rZ aZ ti dv0 dv1 dv2 dv3 dv4 v5 0)
         (Nat.ble 7 i_row))
    (Nat.blt z 2048 && Nat.ble 15 bitsY && Nat.ble bitsY 16 &&
     Nat.beq (Nat.land (wordChunk q 0) 4294967295) 0 &&
     Nat.beq q.plan.small 0 &&
     (Nat.beq q.plan.medium 6 || Nat.beq q.plan.medium 20) && Nat.beq q.plan.large 2 &&
     !Nat.beq q.j 0)

-- =========================================================================

theorem box_eq : @box = @FastPoint.box := by rfl

theorem to_checked {q : Stage} {bitsY : Nat} {rY : Tab Nat} {bitsZ : Nat} {rZ : Tab Nat}
    (h : box q bitsY rY bitsZ rZ (List.range 16) (List.range 121) = true) :
    q.checked (Digits.rows bitsY rY) (Digits.rows bitsZ rZ) := by
  rw [box_eq] at h
  exact FastPoint.to_checked h

end FastPoint.Fold

namespace FastPointTogether.Fold
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open ShrincsGolfCandidate.M_06c729b1d916a1af.AggregateRing
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5.AggregateBasis
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5.AggregateMoment
open ShrincsGolfCandidate.M_35c8e49272fde6d5
open ShrincsGolfCandidate.M_fbc3a77d81a3cdbe.AggregateOffers
open ShrincsGolfCandidate.M_ac7a6ce3c51b6faf.AggregateRatesBook
open ShrincsGolfCandidate.M_69c5c9e117fe512c.AggregateFlow (force force_eq invoiceQ lineAt k0 k1 peak exactAt)
open ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard
open ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateGuard
open ShrincsGolfCandidate.M_c41ab0cf0b334f31
open ShrincsGolfCandidate.M_9f3983791676cb13

open FastPoint

def evalK0Half (q : Stage) (z : Nat) (src : Sources)
    (late d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (ti : Nat) : Nat :=
  let tm   := tagMeta ti
  let ugs0 := Nat.land tm 255
  let ugs  := Bool.rec ugs0 (Nat.land ugs0 15) late
  let hd   := Nat.beq (Nat.land (Nat.shiftRight tm 8) 1) 1
  let pi   := Nat.land (Nat.shiftRight tm 9) 63
  let y    := tagY late d_inc i_row ti
  bindN ugs fun ugs => bindN (Nat.mul y 7) fun y7 => bindN (Nat.mul y 3) fun y3 =>
  force hd fun hd => bindN pi fun pi =>
    Nat.add
      (FastPoint.Fold.evalRPlanK0 q z i_row late ugs y7 y3 hd (buildRPlan q src d_row i_row k_slice d_inc))
      (evalWChunk src d_inc pi (FastPoint.Fold.localCoeffsChunk q z late d_row i_row k_slice d_inc ugs y7 hd))

def evalGroupLGroup (q : Stage) (z : Nat) (src : Sources)
    (late d_inc : Bool) (i_row m cls : Nat) (lg : LGroup) : Nat :=
  LGroup.rec
    0
    (fun dk rs _ rec =>
      let wf := (FastPoint.Fold.dotRSpecGroup q z late d_inc i_row m cls rs)
      Nat.add
        (Bool.rec (Nat.mul wf (gVecDK src d_inc m cls dk)) 0 (Nat.beq wf 0))
        rec)
    lg

def evalGroupHalf (q : Stage) (z : Nat) (src : Sources)
    (late d_row : Bool) (i_row m k_slice cls : Nat) (d_inc : Bool) : Nat :=
  Nat.add
    (FastPoint.Fold.evalRPlanGroup q z late d_inc i_row m cls (buildRPlan q src d_row i_row k_slice d_inc))
    (evalGroupLGroup q z src late d_inc i_row m cls (buildLGroup q d_row i_row k_slice d_inc))

def evalGroupClass (q : Stage) (z : Nat) (src : Sources)
    (late d_row : Bool) (i_row m k_slice cls : Nat) : Nat :=
  Nat.add (evalGroupHalf q z src late d_row i_row m k_slice cls false)
          (evalGroupHalf q z src late d_row i_row m k_slice cls true)

def innerFast (q : Stage) (z : Nat) (src : Sources)
    (late d_row : Bool) (i_row m1 m2 ti : Nat) : Nat :=
  Nat.add
    (Nat.add (evalK0Half q z src late d_row i_row 0 false ti)
             (evalK0Half q z src late d_row i_row 0 true  ti))
    (Nat.add (bindN (tagClass m1 ti) fun c1 => Nat.add 0 (evalGroupClass q z src late d_row i_row m1 1 c1))
             (bindN (tagClass m2 ti) fun c2 => Nat.add 0 (evalGroupClass q z src late d_row i_row m2 2 c2)))

def checkRows (q : Stage) (src : Sources) (bitsZ : Nat) (rZ : Tab Nat)
    (rows ts : List Nat) : Bool :=
  bindN q.z fun z =>
  Bool.rec false
    (force (basis q.w).late fun late =>
     bindN q.plan.medium fun m1 =>
     bindN q.plan.large fun m2 =>
     rows.all fun r =>
       force (Nat.ble 8 r) fun d_row =>
       bindN (Nat.mod r 8) fun i_row =>
       bindN (highN q.b z q.M src.cells q.a d_row i_row) fun hv =>
       let v := credit hv
       bindN (Nat.mul denomSQ (v .fresh)) fun dv0 =>
       bindN (Nat.mul denomSQ (v .repaired)) fun dv1 =>
       bindN (Nat.mul denomSQ (v .broad)) fun dv2 =>
       bindN (Nat.mul denomSQ (v .compact)) fun dv3 =>
       bindN (Nat.mul denomSQ (v .clean)) fun dv4 =>
       bindN (v .first) fun v5 =>
       bindN (Nat.add (Bool.rec 0 8 d_row) i_row) fun aZ =>
       Bool.rec
         (ts.all fun ti => bindN ti fun ti =>
           bindN (innerFast q z src late d_row i_row m1 m2 ti) fun p =>
             Bool.rec false (leZCross bitsZ rZ aZ ti dv0 dv1 dv2 dv3 dv4 v5 p) (Nat.blt p limit))
         (ts.all fun ti => bindN ti fun ti =>
           leZCross bitsZ rZ aZ ti dv0 dv1 dv2 dv3 dv4 v5 0)
         (Nat.ble 7 i_row))
    (Nat.blt z 2048 && Nat.ble 15 (min src.bitsX src.bitsY0) && Nat.ble (max src.bitsX src.bitsY0) 16 &&
     Nat.beq (Nat.land (wordChunk q 0) 4294967295) 0 &&
     Nat.beq q.plan.small 0 &&
     (Nat.beq q.plan.medium 6 || Nat.beq q.plan.medium 20) && Nat.beq q.plan.large 2 &&
     !Nat.beq q.j 0)

def box (q : Stage) (bitsX : Nat) (xTab : Tab Nat) (bitsY0 : Nat) (y0Tab : Tab Nat)
    (bitsZ : Nat) (zTab : Tab Nat) (rs ts : List Nat) : Bool :=
  checkRows q ⟨bitsX, xTab, bitsY0, y0Tab⟩ bitsZ zTab rs ts

open ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateGuard.Digits (rows)

theorem box_eq : @box = @FastPointTogether.box := by rfl

theorem to_checked
    {q : Stage} {bitsX bitsY0 bitsZ : Nat} {xTab y0Tab zTab : Tab Nat}
    (h : box q bitsX xTab bitsY0 y0Tab bitsZ zTab
      (List.range 16) (List.range 121) = true) :
    q.checked (together (rows bitsX xTab) (rows bitsY0 y0Tab)) (rows bitsZ zTab) := by
  rw [box_eq] at h
  exact FastPointTogether.to_checked h

end FastPointTogether.Fold

namespace FastPointStart.Fold
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open ShrincsGolfCandidate.M_06c729b1d916a1af.AggregateRing
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5.AggregateBasis
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5.AggregateMoment
open ShrincsGolfCandidate.M_35c8e49272fde6d5
open ShrincsGolfCandidate.M_fbc3a77d81a3cdbe.AggregateOffers
open ShrincsGolfCandidate.M_ac7a6ce3c51b6faf.AggregateRatesBook
open ShrincsGolfCandidate.M_69c5c9e117fe512c.AggregateFlow (force force_eq invoiceQ lineAt k0 k1 peak exactAt)
open ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard
open ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateGuard
open ShrincsGolfCandidate.M_c41ab0cf0b334f31
open ShrincsGolfCandidate.M_9f3983791676cb13

open FastPoint

def evalK0Half (q : Stage) (z : Nat) (src : Cells)
    (late d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (ti : Nat) : Nat :=
  let tm   := tagMeta ti
  let ugs0 := Nat.land tm 255
  let ugs  := Bool.rec ugs0 (Nat.land ugs0 15) late
  let hd   := Nat.beq (Nat.land (Nat.shiftRight tm 8) 1) 1
  let pi   := Nat.land (Nat.shiftRight tm 9) 63
  let y    := tagY late d_inc i_row ti
  bindN ugs fun ugs => bindN (Nat.mul y 7) fun y7 => bindN (Nat.mul y 3) fun y3 =>
  force hd fun hd => bindN pi fun pi =>
    Nat.add
      (FastPoint.Fold.evalRPlanK0 q z i_row late ugs y7 y3 hd (buildRPlan q src d_row i_row k_slice d_inc))
      (evalWChunk src d_inc pi (FastPoint.Fold.localCoeffsChunk q z late d_row i_row k_slice d_inc ugs y7 hd))

def evalGroupLGroup (q : Stage) (z : Nat) (src : Cells)
    (late d_inc : Bool) (i_row m cls : Nat) (lg : LGroup) : Nat :=
  LGroup.rec
    0
    (fun dk rs _ rec =>
      let wf := (FastPoint.Fold.dotRSpecGroup q z late d_inc i_row m cls rs)
      Nat.add
        (Bool.rec (Nat.mul wf (gVecDK src d_inc m cls dk)) 0 (Nat.beq wf 0))
        rec)
    lg

def evalGroupHalf (q : Stage) (z : Nat) (src : Cells)
    (late d_row : Bool) (i_row m k_slice cls : Nat) (d_inc : Bool) : Nat :=
  Nat.add
    (FastPoint.Fold.evalRPlanGroup q z late d_inc i_row m cls (buildRPlan q src d_row i_row k_slice d_inc))
    (evalGroupLGroup q z src late d_inc i_row m cls (buildLGroup q d_row i_row k_slice d_inc))

def innerFast (q : Stage) (z : Nat) (src : Cells)
    (late d : Bool) (i m1 m2 ti : Nat) : Nat :=
  bindN (tagClass m1 ti) fun c1 ↦ bindN (tagClass m2 ti) fun c2 ↦
    Nat.add (Nat.add (evalK0Half q z src late d i 0 false ti)
      (Nat.add (evalGroupHalf q z src late d i m1 1 c1 false)
        (evalGroupHalf q z src late d i m2 2 c2 false)))
      (Nat.mul (Nat.add (exactFirst q z src late d i ti)
        (Nat.add (groupFirst q z src late d i m1 1 c1)
          (groupFirst q z src late d i m2 2 c2))) factor)

def checkRows (q : Stage) (src : Cells) (bitsZ : Nat) (rZ : Tab Nat)
    (rows ts : List Nat) : Bool :=
  bindN q.z fun z =>
  Bool.rec false
    (force (basis q.w).late fun late =>
     bindN q.plan.medium fun m1 =>
     bindN q.plan.large fun m2 =>
     rows.all fun r =>
       force (Nat.ble 8 r) fun d_row =>
       bindN (Nat.mod r 8) fun i_row =>
       bindN (highN q.b z q.M src q.a d_row i_row) fun hv =>
       let v := credit hv
       bindN (Nat.mul denomSQ (v .fresh)) fun dv0 =>
       bindN (Nat.mul denomSQ (v .repaired)) fun dv1 =>
       bindN (Nat.mul denomSQ (v .broad)) fun dv2 =>
       bindN (Nat.mul denomSQ (v .compact)) fun dv3 =>
       bindN (Nat.mul denomSQ (v .clean)) fun dv4 =>
       bindN (v .first) fun v5 =>
       bindN (Nat.add (Bool.rec 0 8 d_row) i_row) fun aZ =>
       Bool.rec
         (ts.all fun ti => bindN ti fun ti =>
           bindN (innerFast q z src late d_row i_row m1 m2 ti) fun p =>
             Bool.rec false (leZCross bitsZ rZ aZ ti dv0 dv1 dv2 dv3 dv4 v5 p) (Nat.blt p limit))
         (ts.all fun ti => bindN ti fun ti =>
           leZCross bitsZ rZ aZ ti dv0 dv1 dv2 dv3 dv4 v5 0)
         (Nat.ble 7 i_row))
    (Nat.blt z 2048 && safe src &&
     Nat.beq (Nat.land (wordChunk q 0) 4294967295) 0 &&
     Nat.beq q.plan.small 0 &&
     (Nat.beq q.plan.medium 6 || Nat.beq q.plan.medium 20) && Nat.beq q.plan.large 2 &&
     Nat.beq q.j 0)

theorem checkRows_eq : @checkRows = @FastPointStart.checkRows := by rfl

theorem to_checked {q : Stage} {src : Cells} {bitsZ : Nat} {zTab : Tab Nat}
    (h : checkRows q src bitsZ zTab (List.range 16) (List.range 121) = true) :
    q.checked src (Digits.rows bitsZ zTab) := by
  rw [checkRows_eq] at h
  exact FastPointStart.to_checked h

end FastPointStart.Fold
end
