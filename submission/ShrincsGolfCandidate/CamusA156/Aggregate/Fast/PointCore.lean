import ShrincsGolfCandidate.CamusA156.Aggregate.Fast.PointCasesShortStart
import ShrincsGolfCandidate.CamusA156.Aggregate.Fast.PointCasesMiddle
import ShrincsGolfCandidate.CamusA156.Aggregate.Fast.PointCasesLate
import ShrincsGolfCandidate.CamusA156.Aggregate.Fast.PointCasesLast

set_option autoImplicit false
set_option maxRecDepth 29900
set_option maxHeartbeats 800000
set_option Elab.async false
noncomputable section
namespace FastPoint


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

namespace Factors
def forKind (w : Kind) : Tab Page :=
  match w with
  | .shortStart => tableshortStart
  | .middle => tablemiddle
  | .late => tablelate
  | .last => tablelast

theorem checked (w : Kind) (d : Bool) (s : Nat) (hs : s ≤ 6) :
    inspectAll (original w) d s =
    inspectAll (selected (forKind w)) d s := by
  cases w
  · exact inspectedshortStart d s hs
  · exact inspectedmiddle d s hs
  · exact inspectedlate d s hs
  · exact inspectedlast d s hs
end Factors

def bucketLen1 (q : Stage) (bits : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (r : Nat) (clear headFlag : Bool) : BChunk :=
  bindN (Nat.add i_row r) fun s =>
    Factors.quickOne (Factors.forKind q.w) q.plan (Factors.input bits rY)
      d_row i_row k_slice d_inc clear headFlag s

theorem checkedBucket1 (q : Stage) (bits : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (r : Nat) (clear headFlag : Bool)
    (hs : i_row + r ≤ 6) :
    bucketLen1 q bits rY d_row i_row k_slice d_inc r clear headFlag =
    mtreeToBChunk (foldBlocksS (Nat.add i_row r) (fun n k t => addBlockLen1 q bits rY d_row i_row k_slice d_inc clear headFlag n k t) .nil) := by
  unfold bucketLen1
  rw [bindN_eq]
  refine Eq.trans (@Factors.one_spec (Factors.forKind q.w) q.w d_row i_row (Nat.add i_row r)
    (Factors.checked q.w d_row (Nat.add i_row r) hs)
    (Nat.le_add_right i_row r) hs q.plan (Factors.input bits rY) k_slice d_inc clear headFlag) ?_
  apply congrArg mtreeToBChunk
  apply congrArg (fun u : Nat → Nat → MTree → MTree => foldBlocksS (Nat.add i_row r) u MTree.nil)
  funext n k t
  dsimp only [Factors.useOne, Factors.insertOne, Factors.via, Factors.input, addBlockLen1]


def bucketLen2 (q : Stage) (bits : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (r : Nat) (clear headFlag : Bool) : BChunk :=
  bindN (Nat.add i_row r) fun s =>
    Factors.quickMany (Factors.forKind q.w) q.plan (Factors.input bits rY)
      d_row i_row k_slice d_inc clear headFlag s

theorem checkedBucket2 (q : Stage) (bits : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (r : Nat) (clear headFlag : Bool)
    (hs : i_row + r ≤ 6) :
    bucketLen2 q bits rY d_row i_row k_slice d_inc r clear headFlag =
    mtreeToBChunk (foldBlocksS (Nat.add i_row r) (fun n k t => addBlockLen2 q bits rY d_row i_row k_slice d_inc clear headFlag n k t) .nil) := by
  unfold bucketLen2
  rw [bindN_eq]
  refine Eq.trans (@Factors.many_spec (Factors.forKind q.w) q.w d_row i_row (Nat.add i_row r)
    (Factors.checked q.w d_row (Nat.add i_row r) hs)
    (Nat.le_add_right i_row r) hs q.plan (Factors.input bits rY) k_slice d_inc clear headFlag) ?_
  apply congrArg mtreeToBChunk
  apply congrArg (fun u : Nat → Nat → MTree → MTree => foldBlocksS (Nat.add i_row r) u MTree.nil)
  funext n k t
  dsimp only [Factors.useMany, Factors.insertMany, Factors.insertManyAux, addBlockLen2Aux, Factors.via, Factors.input, addBlockLen2]


def bchunkIsNil (ch : BChunk) : Bool :=
  BChunk.rec true
    (fun _ _ _ => false) (fun _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ _ _ _ => false)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => false) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => false)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => false)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => false)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => false)
    ch

def addRPlanStep (q : Stage) (bits : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (r : Nat) (rest : RPlan) : RPlan :=
  Bool.rec rest
    (let u0   := bucketLen0 q bits rY d_row i_row k_slice d_inc r
     let f1NH := bucketLen1 q bits rY d_row i_row k_slice d_inc r false false
     let f1H  := bucketLen1 q bits rY d_row i_row k_slice d_inc r false true
     let f2NH := bucketLen2 q bits rY d_row i_row k_slice d_inc r false false
     let f2H  := bucketLen2 q bits rY d_row i_row k_slice d_inc r false true
     let t1NH := bucketLen1 q bits rY d_row i_row k_slice d_inc r true  false
     let t1H  := bucketLen1 q bits rY d_row i_row k_slice d_inc r true  true
     let t2NH := bucketLen2 q bits rY d_row i_row k_slice d_inc r true  false
     let t2H  := bucketLen2 q bits rY d_row i_row k_slice d_inc r true  true
     let empty :=
       Bool.rec false
         (Bool.rec false (Bool.rec false (Bool.rec false (Bool.rec false
           (Bool.rec false (Bool.rec false (Bool.rec false (bchunkIsNil t2H)
             (bchunkIsNil t2NH)) (bchunkIsNil t1H)) (bchunkIsNil t1NH))
           (bchunkIsNil f2H)) (bchunkIsNil f2NH)) (bchunkIsNil f1H)) (bchunkIsNil f1NH))
         (Nat.beq u0 0)
     Bool.rec (.step r u0 f1NH f1H f2NH f2H t1NH t1H t2NH t2H rest) rest empty)
    (Nat.ble (Nat.add i_row r) 6)

def buildRPlan (q : Stage) (bits : Nat) (rY : Tab Nat)
    (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) : RPlan :=
  addRPlanStep q bits rY d_row i_row k_slice d_inc 0
  (addRPlanStep q bits rY d_row i_row k_slice d_inc 1
  (addRPlanStep q bits rY d_row i_row k_slice d_inc 2
  (addRPlanStep q bits rY d_row i_row k_slice d_inc 3
  (addRPlanStep q bits rY d_row i_row k_slice d_inc 4
  (addRPlanStep q bits rY d_row i_row k_slice d_inc 5
  (addRPlanStep q bits rY d_row i_row k_slice d_inc 6 .nil))))))

def evalBChunkNH (q : Stage) (z yStep : Nat) (ch : BChunk) : Nat :=
  BChunk.rec
    0
    (fun p0 k0 m0 => Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0)
    (fun p0 k0 m0 p1 k1 m1 =>
      Nat.add (Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0)
              (Nat.mul (priceAtIdx q z p1 (Nat.add yStep k1)) m1))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 =>
      Nat.add (Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z p1 (Nat.add yStep k1)) m1)
               (Nat.mul (priceAtIdx q z p2 (Nat.add yStep k2)) m2)))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 =>
      Nat.add (Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z p1 (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z p2 (Nat.add yStep k2)) m2)
               (Nat.mul (priceAtIdx q z p3 (Nat.add yStep k3)) m3))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 =>
      Nat.add (Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z p1 (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z p2 (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z p3 (Nat.add yStep k3)) m3)
               (Nat.mul (priceAtIdx q z p4 (Nat.add yStep k4)) m4)))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 =>
      Nat.add (Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z p1 (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z p2 (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z p3 (Nat.add yStep k3)) m3)
      (Nat.add (Nat.mul (priceAtIdx q z p4 (Nat.add yStep k4)) m4)
               (Nat.mul (priceAtIdx q z p5 (Nat.add yStep k5)) m5))))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 p6 k6 m6 =>
      Nat.add (Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z p1 (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z p2 (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z p3 (Nat.add yStep k3)) m3)
      (Nat.add (Nat.mul (priceAtIdx q z p4 (Nat.add yStep k4)) m4)
      (Nat.add (Nat.mul (priceAtIdx q z p5 (Nat.add yStep k5)) m5)
               (Nat.mul (priceAtIdx q z p6 (Nat.add yStep k6)) m6)))))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 p6 k6 m6 p7 k7 m7 _ rec =>
      Nat.add (Nat.mul (priceAtIdx q z p0 (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z p1 (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z p2 (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z p3 (Nat.add yStep k3)) m3)
      (Nat.add (Nat.mul (priceAtIdx q z p4 (Nat.add yStep k4)) m4)
      (Nat.add (Nat.mul (priceAtIdx q z p5 (Nat.add yStep k5)) m5)
      (Nat.add (Nat.mul (priceAtIdx q z p6 (Nat.add yStep k6)) m6)
      (Nat.add (Nat.mul (priceAtIdx q z p7 (Nat.add yStep k7)) m7) rec))))))))
    ch

def evalBChunkH (q : Stage) (z yStep : Nat) (ch : BChunk) : Nat :=
  BChunk.rec
    0
    (fun p0 k0 m0 => Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0)
    (fun p0 k0 m0 p1 k1 m1 =>
      Nat.add (Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0)
              (Nat.mul (priceAtIdx q z (Nat.add p1 3) (Nat.add yStep k1)) m1))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 =>
      Nat.add (Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p1 3) (Nat.add yStep k1)) m1)
               (Nat.mul (priceAtIdx q z (Nat.add p2 3) (Nat.add yStep k2)) m2)))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 =>
      Nat.add (Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p1 3) (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p2 3) (Nat.add yStep k2)) m2)
               (Nat.mul (priceAtIdx q z (Nat.add p3 3) (Nat.add yStep k3)) m3))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 =>
      Nat.add (Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p1 3) (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p2 3) (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p3 3) (Nat.add yStep k3)) m3)
               (Nat.mul (priceAtIdx q z (Nat.add p4 3) (Nat.add yStep k4)) m4)))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 =>
      Nat.add (Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p1 3) (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p2 3) (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p3 3) (Nat.add yStep k3)) m3)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p4 3) (Nat.add yStep k4)) m4)
               (Nat.mul (priceAtIdx q z (Nat.add p5 3) (Nat.add yStep k5)) m5))))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 p6 k6 m6 =>
      Nat.add (Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p1 3) (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p2 3) (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p3 3) (Nat.add yStep k3)) m3)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p4 3) (Nat.add yStep k4)) m4)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p5 3) (Nat.add yStep k5)) m5)
               (Nat.mul (priceAtIdx q z (Nat.add p6 3) (Nat.add yStep k6)) m6)))))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 p6 k6 m6 p7 k7 m7 _ rec =>
      Nat.add (Nat.mul (priceAtIdx q z (Nat.add p0 3) (Nat.add yStep k0)) m0)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p1 3) (Nat.add yStep k1)) m1)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p2 3) (Nat.add yStep k2)) m2)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p3 3) (Nat.add yStep k3)) m3)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p4 3) (Nat.add yStep k4)) m4)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p5 3) (Nat.add yStep k5)) m5)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p6 3) (Nat.add yStep k6)) m6)
      (Nat.add (Nat.mul (priceAtIdx q z (Nat.add p7 3) (Nat.add yStep k7)) m7) rec))))))))
    ch

def evalBChunkHead (q : Stage) (z yStep : Nat) (head : Bool) (ch : BChunk) : Nat :=
  Bool.rec (evalBChunkNH q z yStep ch) (evalBChunkH q z yStep ch) head

def dotStock (st : Nat × Nat) (uac : Nat) : Nat :=
  Prod.rec (fun s1 s2 =>
    Nat.add (Nat.mul s1 (Nat.land uac maskVec))
            (Nat.mul s2 (Nat.shiftRight uac 5760))) st

def dotStockAC (st : Nat × Nat) (ac : Nat) : Nat :=
  Prod.rec (fun s1 s2 =>
    Nat.add (Nat.mul s1 (Nat.land ac mask1024))
            (Nat.mul s2 (Nat.shiftRight ac 1024))) st

def evalStepNH (q : Stage) (z y7 y3 u0 : Nat) (b1NH b2NH : BChunk) : Nat :=
  Nat.add u0 (Nat.add (evalBChunkNH q z y7 b1NH) (evalBChunkNH q z y3 b2NH))

def evalStepH (q : Stage) (z y7 y3 : Nat) (hd : Bool) (b1H b2H : BChunk) : Nat :=
  Nat.add (evalBChunkHead q z y7 hd b1H) (evalBChunkHead q z y3 hd b2H)

def evalRPlanK0 (q : Stage) (z i_row : Nat) (late : Bool) (ugs y7 y3 : Nat) (hd : Bool) (rp : RPlan) : Nat :=
  RPlan.rec
    0
    (fun r u0 f1NH f1H f2NH f2H t1NH t1H t2NH t2H _ rec =>
      bindN (Nat.add (evalStepNH q z y7 y3 u0 f1NH f2NH) (evalStepH q z y7 y3 hd f1H f2H)) fun uF =>
      bindN (Nat.add (evalStepNH q z y7 y3 0  t1NH t2NH) (evalStepH q z y7 y3 hd t1H t2H)) fun uT =>
      Nat.add
        (Nat.add
          (Bool.rec (dotStock (eStockPair q z i_row late ugs r false) uF) 0 (Nat.beq uF 0))
          (Bool.rec (dotStock (eStockPair q z i_row late ugs r true)  uT) 0 (Nat.beq uT 0)))
        rec)
    rp

def addRTree (rv : Nat) (kind : Nat) (p kc ac : Nat) (rt : RTree) : RTree :=
  RTree.rec
    (Bool.rec
      (Bool.rec
        (.node rv 0 0 .nil (addMTreePK p kc ac .nil) .nil .nil)
        (.node rv 0 0 (addMTreePK p kc ac .nil) .nil .nil .nil)
        (Nat.beq kind 1))
      (.node rv (Nat.land ac mask1024) (Nat.shiftRight ac 1024) .nil .nil .nil .nil)
      (Nat.beq kind 0))
    (fun r a0 c0 psNH psH l rT fl fr =>
      Bool.rec
        (Bool.rec (.node r a0 c0 psNH psH l fr) (.node r a0 c0 psNH psH fl rT) (Nat.blt rv r))
        (Bool.rec
          (Bool.rec
            (.node r a0 c0 psNH (addMTreePK p kc ac psH) l rT)
            (.node r a0 c0 (addMTreePK p kc ac psNH) psH l rT)
            (Nat.beq kind 1))
          (.node r (Nat.add a0 (Nat.land ac mask1024)) (Nat.add c0 (Nat.shiftRight ac 1024)) psNH psH l rT)
          (Nat.beq kind 0))
        (Nat.beq rv r))
    rt

def addLTree (dk rv kind p kc ac : Nat) (lt : LTree) : LTree :=
  LTree.rec
    (.node dk (addRTree rv kind p kc ac .nil) .nil .nil)
    (fun k rs l rT fl fr =>
      Bool.rec
        (Bool.rec (.node k rs l fr) (.node k rs fl rT) (Nat.blt dk k))
        (.node k (addRTree rv kind p kc ac rs) l rT)
        (Nat.beq dk k))
    lt

def addBlockLocalLen1 (n k rv kind : Nat) (es : BEntry) (t0 : LTree) : LTree :=
  BEntry.rec
    (fun t => t)
    (fun p _ a c _ ih t =>
      bindN (Nat.add a (Nat.shiftLeft c 1024)) fun ac =>
      let t1 := Bool.rec
        (bindN (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) (Nat.add k 1))) fun dk1 =>
          addLTree dk1 rv kind p 0 ac t) t (Nat.ble 4 (Nat.add k 1))
      let t2 := Bool.rec
        (bindN (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) (Nat.add k 2))) fun dk2 =>
          addLTree dk2 rv kind p 1 ac t1) t1 (Nat.ble 4 (Nat.add k 2))
      let t3 := Bool.rec
        (bindN (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) (Nat.add k 3))) fun dk3 =>
          addLTree dk3 rv kind p 2 ac t2) t2 (Nat.ble 4 (Nat.add k 3))
      ih t3)
    es t0

def flattenRTreeAux (rt : RTree) (acc : RSpec) : RSpec :=
  RTree.rec
    (fun a => a)
    (fun r a0 c0 psNH psH _ _ fl fr a =>
      let rAcc := fr a
      let ac0 := Nat.add (Nat.mul a0 Q192) (Nat.shiftLeft (Nat.mul c0 Q192) 1024)
      fl (.cons r ac0 (mtreeToBChunk psNH) (mtreeToBChunk psH) rAcc))
    rt acc

def flattenLTreeAux (lt : LTree) (acc : LGroup) : LGroup :=
  LTree.rec
    (fun a => a)
    (fun dk rs _ _ fl fr a => fl (.cons dk (flattenRTreeAux rs .nil) (fr a)))
    lt acc

def buildLGroup (q : Stage) (d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) : LGroup :=
  let step (n k : Nat) (t : LTree) : LTree :=
    let s := Nat.add n k
    Bool.rec t
      (bindN (Nat.sub s i_row) fun rv =>
       let bs := blockSplit q.w d_row i_row n k
       let t0 := Bool.rec t
         (let sa := Bool.rec bs.a0F bs.a0T d_inc
          let sc := Bool.rec bs.c0F bs.c0T d_inc
          Bool.rec
            (bindN (Nat.add (Nat.shiftLeft n 2) k) fun dk0 =>
              addLTree dk0 rv 0 0 0 (Nat.add sa (Nat.shiftLeft sc 1024)) t)
            t (Bool.rec false (Nat.beq sc 0) (Nat.beq sa 0)))
         (Nat.beq (sliceOfLen q.plan d_row i_row s 0) k_slice)
       Bool.rec t0
         (Bool.rec t0
           (let eNH : BEntry := Bool.rec bs.e1F_NH bs.e1T_NH d_inc
            let eH  : BEntry := Bool.rec bs.e1F_H  bs.e1T_H  d_inc
            addBlockLocalLen1 n k rv 2 eH (addBlockLocalLen1 n k rv 1 eNH t0))
           (Nat.beq (sliceOfLen q.plan d_row i_row s 1) k_slice))
         (Nat.blt (Nat.add k 1) 4))
      (Nat.ble i_row s)
  let t := step 0 0 (step 1 0 (step 2 0 (step 3 0 (step 4 0 (step 5 0 (step 6 0 .nil))))))
  let t := step 0 1 (step 1 1 (step 2 1 (step 3 1 (step 4 1 (step 5 1 t)))))
  let t := step 0 2 (step 1 2 (step 2 2 (step 3 2 (step 4 2 t))))
  let t := step 0 3 (step 1 3 (step 2 3 (step 3 3 t)))
  flattenLTreeAux t .nil

def evalLocalNH (q : Stage) (z y7 ac0 : Nat) (bNH : BChunk) : Nat :=
  Nat.add ac0 (evalBChunkNH q z y7 bNH)

def dotRSpecK0 (q : Stage) (z i_row : Nat) (late : Bool) (ugs y7 : Nat) (hd : Bool) (rs : RSpec) : Nat :=
  RSpec.rec
    0
    (fun r ac0 bNH bH _ rec =>
      bindN (Nat.add (evalLocalNH q z y7 ac0 bNH) (evalBChunkHead q z y7 hd bH)) fun ac =>
      Nat.add
        (Bool.rec (dotStockAC (eStockPair q z i_row late ugs r false) ac) 0 (Nat.beq ac 0))
        rec)
    rs

def dwToWChunk : DWList → WChunk
  | .nil => .nil
  | .cons d0 w0 .nil => .c1 d0 w0
  | .cons d0 w0 (.cons d1 w1 .nil) => .c2 d0 w0 d1 w1
  | .cons d0 w0 (.cons d1 w1 (.cons d2 w2 .nil)) => .c3 d0 w0 d1 w1 d2 w2
  | .cons d0 w0 (.cons d1 w1 (.cons d2 w2 (.cons d3 w3 r))) => .c4 d0 w0 d1 w1 d2 w2 d3 w3 (dwToWChunk r)

def evalLGroupToDW (q : Stage) (z i_row : Nat) (late : Bool) (ugs y7 : Nat) (hd : Bool) (lg : LGroup) : DWList :=
  LGroup.rec
    .nil
    (fun dk rs _ rec =>
      bindN (dotRSpecK0 q z i_row late ugs y7 hd rs) fun w =>
        Bool.rec (.cons dk w rec) rec (Nat.beq w 0))
    lg

def localCoeffsChunk (q : Stage) (z : Nat)
    (late d_row : Bool) (i_row k_slice : Nat) (d_inc : Bool) (ugs y7 : Nat) (hd : Bool) : WChunk :=
  dwToWChunk (evalLGroupToDW q z i_row late ugs y7 hd (buildLGroup q d_row i_row k_slice d_inc))

def evalWChunk (bits : Nat) (rY : Tab Nat) (d_inc : Bool) (pi : Nat) (wc : WChunk) : Nat :=
  WChunk.rec
    0
    (fun d0 w0 => Nat.mul w0 (eVecDK bits rY d_inc pi d0))
    (fun d0 w0 d1 w1 =>
      Nat.add (Nat.mul w0 (eVecDK bits rY d_inc pi d0))
              (Nat.mul w1 (eVecDK bits rY d_inc pi d1)))
    (fun d0 w0 d1 w1 d2 w2 =>
      Nat.add (Nat.mul w0 (eVecDK bits rY d_inc pi d0))
      (Nat.add (Nat.mul w1 (eVecDK bits rY d_inc pi d1))
               (Nat.mul w2 (eVecDK bits rY d_inc pi d2))))
    (fun d0 w0 d1 w1 d2 w2 d3 w3 _ rec =>
      Nat.add (Nat.mul w0 (eVecDK bits rY d_inc pi d0))
      (Nat.add (Nat.mul w1 (eVecDK bits rY d_inc pi d1))
      (Nat.add (Nat.mul w2 (eVecDK bits rY d_inc pi d2))
      (Nat.add (Nat.mul w3 (eVecDK bits rY d_inc pi d3)) rec))))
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

def expMaskOfChunk (late clear : Bool) (ch : NChunk) : Nat :=
  let bitOf (ti : Nat) : Nat :=
    let tm := tagMeta ti
    let u  := Nat.land tm 7
    let sh := Nat.beq (Nat.land (Nat.shiftRight tm 3) 1) 1
    let g  := Nat.land (Nat.shiftRight tm 4) 15
    let lc := Bool.rec (Bool.rec (Bool.rec (Nat.add g 1) 11 sh) 11 clear) 0 late
    Nat.shiftLeft 1 (Nat.add (Nat.mul u 12) lc)
  NChunk.rec
    0
    (fun x0 => bitOf x0)
    (fun x0 x1 => Nat.lor (bitOf x0) (bitOf x1))
    (fun x0 x1 x2 => Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (bitOf x2)))
    (fun x0 x1 x2 x3 => Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (Nat.lor (bitOf x2) (bitOf x3))))
    (fun x0 x1 x2 x3 x4 => Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (Nat.lor (bitOf x2) (Nat.lor (bitOf x3) (bitOf x4)))))
    (fun x0 x1 x2 x3 x4 x5 => Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (Nat.lor (bitOf x2) (Nat.lor (bitOf x3) (Nat.lor (bitOf x4) (bitOf x5))))))
    (fun x0 x1 x2 x3 x4 x5 x6 => Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (Nat.lor (bitOf x2) (Nat.lor (bitOf x3) (Nat.lor (bitOf x4) (Nat.lor (bitOf x5) (bitOf x6)))))))
    (fun x0 x1 x2 x3 x4 x5 x6 x7 _ rec =>
      Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (Nat.lor (bitOf x2) (Nat.lor (bitOf x3)
      (Nat.lor (bitOf x4) (Nat.lor (bitOf x5) (Nat.lor (bitOf x6) (Nat.lor (bitOf x7) rec))))))))
    ch

def expUList (late clear : Bool) (m cls : Nat) : UList :=
  maskToUList8 1 11 (expMaskOfChunk late clear (poolChunk m cls)) 0 .nil

def maxStockExpLoop (q : Stage) (z i_row r : Nat) (xs : UList) (m1 m2 : Nat) : Nat × Nat :=
  UList.rec
    (fun a b => (a, b))
    (fun code _ ih a b =>
      bindN (Nat.add i_row (Nat.div code 12)) fun iu =>
      bindN (Nat.mod code 12) fun lc =>
      Prod.rec (fun s1 s2 =>
        bindN (maxN a s1) fun a' =>
        bindN (maxN b s2) fun b' =>
          ih a' b') (relPair q z iu lc r))
    xs m1 m2

def gStockPair (q : Stage) (z : Nat) (late : Bool) (i_row m cls r : Nat) (clear : Bool) : Nat × Nat :=
  maxStockExpLoop q z i_row r (expUList late clear m cls) 0 0

def obsYMask (late d_inc : Bool) (i_row m cls : Nat) : Nat :=
  let row := tagYRow d_inc i_row
  let bitOf (ti : Nat) : Nat :=
    let raw := Nat.land (Nat.shiftRight row (Nat.mul ti 6)) 63
    Nat.shiftLeft 1 (Bool.rec raw (Nat.div raw 11) late)
  NChunk.rec
    0
    (fun x0 => bitOf x0)
    (fun x0 x1 => Nat.lor (bitOf x0) (bitOf x1))
    (fun x0 x1 x2 => Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (bitOf x2)))
    (fun x0 x1 x2 x3 => Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (Nat.lor (bitOf x2) (bitOf x3))))
    (fun x0 x1 x2 x3 x4 => Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (Nat.lor (bitOf x2) (Nat.lor (bitOf x3) (bitOf x4)))))
    (fun x0 x1 x2 x3 x4 x5 => Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (Nat.lor (bitOf x2) (Nat.lor (bitOf x3) (Nat.lor (bitOf x4) (bitOf x5))))))
    (fun x0 x1 x2 x3 x4 x5 x6 => Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (Nat.lor (bitOf x2) (Nat.lor (bitOf x3) (Nat.lor (bitOf x4) (Nat.lor (bitOf x5) (bitOf x6)))))))
    (fun x0 x1 x2 x3 x4 x5 x6 x7 _ rec =>
      Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (Nat.lor (bitOf x2) (Nat.lor (bitOf x3)
      (Nat.lor (bitOf x4) (Nat.lor (bitOf x5) (Nat.lor (bitOf x6) (Nat.lor (bitOf x7) rec))))))))
    (poolChunk m cls)

def obsYHMask (late d_inc targetHead : Bool) (i_row m cls : Nat) : Nat :=
  let row := tagYRow d_inc i_row
  let tbit := Bool.rec 0 1 targetHead
  let bitOf (ti : Nat) : Nat :=
    Bool.rec 0
      (let raw := Nat.land (Nat.shiftRight row (Nat.mul ti 6)) 63
       Nat.shiftLeft 1 (Bool.rec raw (Nat.div raw 11) late))
      (Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) tbit)
  NChunk.rec
    0
    (fun x0 => bitOf x0)
    (fun x0 x1 => Nat.lor (bitOf x0) (bitOf x1))
    (fun x0 x1 x2 => Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (bitOf x2)))
    (fun x0 x1 x2 x3 => Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (Nat.lor (bitOf x2) (bitOf x3))))
    (fun x0 x1 x2 x3 x4 => Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (Nat.lor (bitOf x2) (Nat.lor (bitOf x3) (bitOf x4)))))
    (fun x0 x1 x2 x3 x4 x5 => Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (Nat.lor (bitOf x2) (Nat.lor (bitOf x3) (Nat.lor (bitOf x4) (bitOf x5))))))
    (fun x0 x1 x2 x3 x4 x5 x6 => Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (Nat.lor (bitOf x2) (Nat.lor (bitOf x3) (Nat.lor (bitOf x4) (Nat.lor (bitOf x5) (bitOf x6)))))))
    (fun x0 x1 x2 x3 x4 x5 x6 x7 _ rec =>
      Nat.lor (bitOf x0) (Nat.lor (bitOf x1) (Nat.lor (bitOf x2) (Nat.lor (bitOf x3)
      (Nat.lor (bitOf x4) (Nat.lor (bitOf x5) (Nat.lor (bitOf x6) (Nat.lor (bitOf x7) rec))))))))
    (poolChunk m cls)

def maskToYChunk (step mask : Nat) : NChunk :=
  ulistToNChunk (maskToUList8 step 7 mask 0 .nil)

def maxYChunk (q : Stage) (z slot kc : Nat) (ch : NChunk) : Nat :=
  NChunk.rec
    0
    (fun y0 => priceAtIdx q z slot (Nat.add y0 kc))
    (fun y0 y1 =>
      Nat.add (priceAtIdx q z slot (Nat.add y0 kc))
        (Nat.sub (priceAtIdx q z slot (Nat.add y1 kc)) (priceAtIdx q z slot (Nat.add y0 kc))))
    (fun y0 y1 y2 =>
      Nat.add (priceAtIdx q z slot (Nat.add y0 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y1 kc)) (Nat.sub
               (priceAtIdx q z slot (Nat.add y2 kc)) (priceAtIdx q z slot (Nat.add y1 kc))))
        (priceAtIdx q z slot (Nat.add y0 kc))))
    (fun y0 y1 y2 y3 =>
      Nat.add (priceAtIdx q z slot (Nat.add y0 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y1 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y2 kc)) (Nat.sub
               (priceAtIdx q z slot (Nat.add y3 kc)) (priceAtIdx q z slot (Nat.add y2 kc))))
        (priceAtIdx q z slot (Nat.add y1 kc))))
        (priceAtIdx q z slot (Nat.add y0 kc))))
    (fun y0 y1 y2 y3 y4 =>
      Nat.add (priceAtIdx q z slot (Nat.add y0 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y1 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y2 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y3 kc)) (Nat.sub
               (priceAtIdx q z slot (Nat.add y4 kc)) (priceAtIdx q z slot (Nat.add y3 kc))))
        (priceAtIdx q z slot (Nat.add y2 kc))))
        (priceAtIdx q z slot (Nat.add y1 kc))))
        (priceAtIdx q z slot (Nat.add y0 kc))))
    (fun y0 y1 y2 y3 y4 y5 =>
      Nat.add (priceAtIdx q z slot (Nat.add y0 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y1 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y2 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y3 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add y4 kc)) (Nat.sub
               (priceAtIdx q z slot (Nat.add y5 kc)) (priceAtIdx q z slot (Nat.add y4 kc))))
        (priceAtIdx q z slot (Nat.add y3 kc))))
        (priceAtIdx q z slot (Nat.add y2 kc))))
        (priceAtIdx q z slot (Nat.add y1 kc))))
        (priceAtIdx q z slot (Nat.add y0 kc))))
    (fun y0 y1 y2 y3 y4 y5 y6 =>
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
        (priceAtIdx q z slot (Nat.add y0 kc))))
    (fun y0 y1 y2 y3 y4 y5 y6 y7 _ rec =>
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
        (priceAtIdx q z slot (Nat.add y0 kc))))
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

def gEvalBChunk (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls step : Nat) (ch : BChunk) : Nat :=
  BChunk.rec
    0
    (fun p0 k0 m0 => Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0)
    (fun p0 k0 m0 p1 k1 m1 =>
      Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0)
              (Nat.mul (gPrice q z late d_inc i_row m cls p1 step k1) m1))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 =>
      Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p1 step k1) m1)
               (Nat.mul (gPrice q z late d_inc i_row m cls p2 step k2) m2)))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 =>
      Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p1 step k1) m1)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p2 step k2) m2)
               (Nat.mul (gPrice q z late d_inc i_row m cls p3 step k3) m3))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 =>
      Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p1 step k1) m1)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p2 step k2) m2)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p3 step k3) m3)
               (Nat.mul (gPrice q z late d_inc i_row m cls p4 step k4) m4)))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 =>
      Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p1 step k1) m1)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p2 step k2) m2)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p3 step k3) m3)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p4 step k4) m4)
               (Nat.mul (gPrice q z late d_inc i_row m cls p5 step k5) m5))))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 p6 k6 m6 =>
      Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p1 step k1) m1)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p2 step k2) m2)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p3 step k3) m3)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p4 step k4) m4)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p5 step k5) m5)
               (Nat.mul (gPrice q z late d_inc i_row m cls p6 step k6) m6)))))))
    (fun p0 k0 m0 p1 k1 m1 p2 k2 m2 p3 k3 m3 p4 k4 m4 p5 k5 m5 p6 k6 m6 p7 k7 m7 _ rec =>
      Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p0 step k0) m0)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p1 step k1) m1)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p2 step k2) m2)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p3 step k3) m3)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p4 step k4) m4)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p5 step k5) m5)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p6 step k6) m6)
      (Nat.add (Nat.mul (gPrice q z late d_inc i_row m cls p7 step k7) m7) rec))))))))
    ch

def evalRPlanGroup (q : Stage) (z : Nat) (late d_inc : Bool) (i_row m cls : Nat) (rp : RPlan) : Nat :=
  RPlan.rec
    0
    (fun r u0 f1NH f1H f2NH f2H t1NH t1H t2NH t2H _ rec =>
      bindN (Nat.add u0
        (Nat.add (gEvalBChunk q z late d_inc i_row m cls 7 f1NH)
        (Nat.add (gEvalBChunk q z late d_inc i_row m cls 7 f1H)
        (Nat.add (gEvalBChunk q z late d_inc i_row m cls 3 f2NH)
                 (gEvalBChunk q z late d_inc i_row m cls 3 f2H))))) fun uF =>
      bindN (Nat.add (gEvalBChunk q z late d_inc i_row m cls 7 t1NH)
        (Nat.add (gEvalBChunk q z late d_inc i_row m cls 7 t1H)
        (Nat.add (gEvalBChunk q z late d_inc i_row m cls 3 t2NH)
                 (gEvalBChunk q z late d_inc i_row m cls 3 t2H)))) fun uT =>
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
      bindN (Nat.add ac0 (Nat.add (gEvalBChunk q z late d_inc i_row m cls 7 bNH)
                                  (gEvalBChunk q z late d_inc i_row m cls 7 bH))) fun ac =>
      Nat.add
        (Bool.rec (dotStockAC (gStockPair q z late i_row m cls r false) ac) 0 (Nat.beq ac 0))
        rec)
    rs

def evalGroupLGroup (q : Stage) (z bits : Nat) (rY : Tab Nat)
    (late d_inc : Bool) (i_row m cls : Nat) (lg : LGroup) : Nat :=
  LGroup.rec
    0
    (fun dk rs _ rec =>
      bindN (dotRSpecGroup q z late d_inc i_row m cls rs) fun wf =>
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

def leZCross (bitsZ : Nat) (rZ : Tab Nat) (aZ ti : Nat) (dv0 dv1 dv2 dv3 dv4 v5 p : Nat) : Bool :=
  bindN (recAtTag rZ aZ ti) fun rec =>
  Bool.rec false
    (Bool.rec false
      (Bool.rec false
        (Bool.rec false
          (Bool.rec false (Nat.beq v5 0)
            (Nat.ble (Nat.add dv4 (Nat.land (Nat.shiftRight p 3328) mask832)) (Nat.mul denomSQ (expandVal bitsZ (Nat.land (Nat.shiftRight rec 96) mask24)))))
          (Nat.ble (Nat.add dv3 (Nat.land (Nat.shiftRight p 2496) mask832)) (Nat.mul denomSQ (expandVal bitsZ (Nat.land (Nat.shiftRight rec 72) mask24)))))
        (Nat.ble (Nat.add dv2 (Nat.land (Nat.shiftRight p 1664) mask832)) (Nat.mul denomSQ (expandVal bitsZ (Nat.land (Nat.shiftRight rec 48) mask24)))))
      (Nat.ble (Nat.add dv1 (Nat.land (Nat.shiftRight p 832) mask832)) (Nat.mul denomSQ (expandVal bitsZ (Nat.land (Nat.shiftRight rec 24) mask24)))))
    (Nat.ble (Nat.add dv0 (Nat.land p mask832)) (Nat.mul denomSQ (expandVal bitsZ (Nat.land rec mask24))))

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
-- SECTION 3: BASIC ARITHMETIC, `fastTabGet_eq`, & CARRY-FREE `packs` ALGEBRA
-- =========================================================================

theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
theorem nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl

theorem land_two_pow_sub_one (x n : Nat) :
    Nat.land x (Nat.sub (Nat.shiftLeft 1 n) 1) = x % 2 ^ n := by
  change x &&& (1 <<< n - 1) = x % 2 ^ n
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]

theorem land_pow_lit {x m n : Nat} (hm : m = 2 ^ n - 1) :
    Nat.land x m = x % 2 ^ n := by
  change x &&& m = x % 2 ^ n
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]

theorem shiftRight_eq_div (x n : Nat) :
    Nat.shiftRight x n = x / 2 ^ n := by
  change x >>> n = x / 2 ^ n
  exact Nat.shiftRight_eq_div_pow x n

theorem shiftLeft_eq_mul (x n : Nat) :
    Nat.shiftLeft x n = x * 2 ^ n := by
  change x <<< n = x * 2 ^ n
  exact Nat.shiftLeft_eq x n

theorem bool_rec_eq {α : Type} (f t : α) (b : Bool) :
    Bool.rec f t b = if b then t else f := by
  cases b <;> rfl

theorem fastTabGet_eq {α : Type} (t : Tab α) (i : Nat) :
    fastTabGet t i = t.get i := by
  induction t generalizing i with
  | leaf v => rfl
  | node l r ihl ihr =>
    rw [Tab.get.eq_2]
    change Bool.rec (motive := fun _ => α) (fastTabGet r (Nat.shiftRight i 1))
      (fastTabGet l (Nat.shiftRight i 1)) (Nat.beq (Nat.land i 1) 0) = _
    rw [bool_rec_eq, ihl, ihr]

theorem ceil_eq_div (a d : Nat) (hd : 1 ≤ d) :
    ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.ceil a d =
      Nat.div (Nat.add a (Nat.sub d 1)) d := by
  unfold ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.ceil
  change (a + d - 1) / d = (a + (d - 1)) / d
  congr 1; omega

theorem div_le_of_mul_ge {a d c : Nat} (hd : 1 ≤ d) (h : a ≤ d * c) :
    Nat.div (Nat.add a (Nat.sub d 1)) d ≤ c := by
  change (a + (d - 1)) / d ≤ c
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < d), Nat.succ_eq_add_one]
  have h1 : (c + 1) * d = d * c + d := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

theorem ceil_div_le (a d : Nat) (hd : 1 ≤ d) :
    Nat.div (Nat.add a (Nat.sub d 1)) d ≤ a :=
  div_le_of_mul_ge hd (Nat.le_mul_of_pos_left a (by omega))

theorem cross_le_of_mul (v x z : Nat)
    (h : Nat.add (Nat.mul denomSQ v) x ≤ Nat.mul denomSQ z) :
    Nat.add v (invoiceQ x) ≤ z := by
  have hD : 1 ≤ denomSQ := by
    unfold denomSQ S240 Q192
    exact Nat.mul_pos (Nat.two_pow_pos 240) (Nat.two_pow_pos 192)
  change denomSQ * v + x ≤ denomSQ * z at h
  have hvz : v ≤ z := by
    by_contra hlt
    have h1 : denomSQ * (z + 1) ≤ denomSQ * v := Nat.mul_le_mul_left denomSQ (by omega)
    rw [Nat.mul_succ] at h1
    omega
  change v + ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.ceil x denomSQ ≤ z
  rw [ceil_eq_div x denomSQ hD]
  have hle : x ≤ denomSQ * (z - v) := by
    rw [Nat.mul_sub]; omega
  have hdiv := div_le_of_mul_ge hD hle
  omega

/-- Carry-free packed `(a, c)` invariant at bit-shift `S`. -/
def packs (S a c u : Nat) : Prop :=
  u = a + c * 2 ^ S ∧ a < 2 ^ S

theorem packs_zero (S : Nat) : packs S 0 0 0 :=
  ⟨by simp, Nat.two_pow_pos S⟩

theorem packs_pack {S a c : Nat} (ha : a < 2 ^ S) :
    packs S a c (Nat.add a (Nat.shiftLeft c S)) := by
  exact ⟨by rw [nat_add_eq, shiftLeft_eq_mul], ha⟩

theorem packs_add {S a1 c1 u1 a2 c2 u2 : Nat}
    (h1 : packs S a1 c1 u1) (h2 : packs S a2 c2 u2) (hsum : a1 + a2 < 2 ^ S) :
    packs S (a1 + a2) (c1 + c2) (Nat.add u1 u2) := by
  rcases h1 with ⟨rfl, _⟩; rcases h2 with ⟨rfl, _⟩
  refine ⟨?_, hsum⟩
  change (a1 + c1 * 2 ^ S) + (a2 + c2 * 2 ^ S) = (a1 + a2) + (c1 + c2) * 2 ^ S
  rw [Nat.add_mul]; ac_rfl

theorem packs_mul {S p a c u : Nat}
    (h : packs S a c u) (hmul : p * a < 2 ^ S) :
    packs S (p * a) (p * c) (Nat.mul p u) := by
  rcases h with ⟨rfl, _⟩
  refine ⟨?_, hmul⟩
  change p * (a + c * 2 ^ S) = p * a + p * c * 2 ^ S
  rw [Nat.mul_add, Nat.mul_assoc]

theorem packs_dot {S a c u : Nat} (h : packs S a c u) (st : Nat × Nat) :
    Prod.rec (fun s1 s2 =>
      Nat.add (Nat.mul s1 (Nat.land u (Nat.sub (Nat.shiftLeft 1 S) 1)))
              (Nat.mul s2 (Nat.shiftRight u S))) st =
      st.1 * a + st.2 * c := by
  rcases st with ⟨s1, s2⟩
  rcases h with ⟨rfl, ha⟩
  dsimp only
  rw [land_two_pow_sub_one, shiftRight_eq_div]
  have hmod : (a + c * 2 ^ S) % 2 ^ S = a := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have hdiv : (a + c * 2 ^ S) / 2 ^ S = c := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos S), Nat.div_eq_of_lt ha, Nat.zero_add]
  rw [hmod, hdiv]; rfl

-- =========================================================================
-- SECTION 4: STATIC TABLE CERTIFICATIONS (`by decide +kernel`, < 1s)
-- =========================================================================

theorem seesHead_hitTab_check :
    (List.range 52).all (fun p => seesHead (hitTab.get p) == Nat.ble 49 p) = true := by
  decide +kernel

theorem seesHead_hitTab {p : Nat} (hp : p < 52) :
    seesHead (hitTab.get p) = Nat.ble 49 p :=
  eq_of_beq (List.all_eq_true.mp seesHead_hitTab_check p (List.mem_range.mpr hp))

theorem hitLenPacked_check :
    (List.range 52).all (fun p =>
      Nat.beq (Nat.land (Nat.shiftRight hitLenPacked (Nat.mul p 3)) 7) (hitTab.get p).length) = true := by
  decide +kernel

theorem hitLenPacked_eq {p : Nat} (hp : p < 52) :
    Nat.land (Nat.shiftRight hitLenPacked (Nat.mul p 3)) 7 = (hitTab.get p).length :=
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp hitLenPacked_check p (List.mem_range.mpr hp))

theorem hitLen_zero_check :
    (List.range 52).all (fun p => Nat.beq (hitTab.get p).length 0 == Nat.beq p 0) = true := by
  decide +kernel

theorem hitLen_zero_iff {p : Nat} (hp : p < 52) :
    Nat.beq (hitTab.get p).length 0 = Nat.beq p 0 :=
  eq_of_beq (List.all_eq_true.mp hitLen_zero_check p (List.mem_range.mpr hp))

theorem dstTagIdxUpd_check :
    (List.range 121).all (fun ti =>
      (List.range 16).all (fun u =>
        tagTab.get (dstTagIdxUpd u (tagPrefixIdx ti)) == update (tagTab.get ti) u &&
        Nat.blt (dstTagIdxUpd u (tagPrefixIdx ti)) 121)) = true := by
  decide +kernel

theorem dstTagIdxUpd_eq {ti u : Nat} (hti : ti < 121) (hu : u < 16) :
    tagTab.get (dstTagIdxUpd u (tagPrefixIdx ti)) = update (tagTab.get ti) u := by
  have h1 := List.all_eq_true.mp dstTagIdxUpd_check ti (List.mem_range.mpr hti)
  have h2 := List.all_eq_true.mp h1 u (List.mem_range.mpr hu)
  exact eq_of_beq (Bool.and_eq_true _ _ |>.mp h2).1

theorem dstTagIdxUpd_lt {ti u : Nat} (hti : ti < 121) (hu : u < 16) :
    dstTagIdxUpd u (tagPrefixIdx ti) < 121 := by
  have h1 := List.all_eq_true.mp dstTagIdxUpd_check ti (List.mem_range.mpr hti)
  have h2 := List.all_eq_true.mp h1 u (List.mem_range.mpr hu)
  exact Nat.blt_eq.mp (Bool.and_eq_true _ _ |>.mp h2).2

theorem tagToIdx_tagTab_check :
    (List.range 121).all (fun ti => Nat.beq (tagToIdx (tagTab.get ti)) ti) = true := by
  decide +kernel

theorem tagToIdx_tagTab_eq {ti : Nat} (hti : ti < 121) :
    tagToIdx (tagTab.get ti) = ti :=
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp tagToIdx_tagTab_check ti (List.mem_range.mpr hti))

theorem tagMeta_check :
    (List.range 121).all (fun ti =>
      let t := tagTab.get ti
      let tm := tagMeta ti
      let u := firstTwo t
      let sh := decide (t.length < 4)
      let g := if sh then 0 else costly t 2
      let ugs := u + (if sh then 8 else 0) + (g <<< 4)
      let hd := t.head? != some 0
      Nat.beq (Nat.land tm 255) ugs &&
      Nat.beq (Nat.land tm 7) u &&
      (Nat.beq (Nat.land (Nat.shiftRight tm 3) 1) 1 == sh) &&
      Nat.beq (Nat.land (Nat.shiftRight tm 4) 15) g &&
      (Nat.beq (Nat.land (Nat.shiftRight tm 8) 1) 1 == hd) &&
      Nat.beq (Nat.land (Nat.shiftRight tm 9) 63) (tagPrefixIdx ti) &&
      Nat.beq (tagClass 20 ti) (classOf 20 t) &&
      Nat.beq (tagClass 6 ti) (classOf 6 t) &&
      Nat.beq (tagClass 2 ti) (classOf 2 t) &&
      Nat.blt u 7 && Nat.blt g 10) = true := by
  decide +kernel

theorem tagY_check :
    [false, true].all (fun late =>
      [false, true].all (fun d_inc =>
        (List.range 8).all (fun i_row =>
          (List.range 121).all (fun ti =>
            let obs := observation late d_inc i_row (tagTab.get ti)
            Nat.beq (tagY late d_inc i_row ti) obs.1 &&
            Nat.blt (tagY late d_inc i_row ti) 56)))) = true := by
  decide +kernel

theorem tagY_eq (late d_inc : Bool) {i_row ti : Nat} (hi : i_row < 8) (hti : ti < 121) :
    tagY late d_inc i_row ti = (observation late d_inc i_row (tagTab.get ti)).1 := by
  have h1 := List.all_eq_true.mp tagY_check late (by cases late <;> simp)
  have h2 := List.all_eq_true.mp h1 d_inc (by cases d_inc <;> simp)
  have h3 := List.all_eq_true.mp h2 i_row (List.mem_range.mpr hi)
  have h4 := List.all_eq_true.mp h3 ti (List.mem_range.mpr hti)
  exact Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h4).1

theorem tagY_lt (late d_inc : Bool) {i_row ti : Nat} (hi : i_row < 8) (hti : ti < 121) :
    tagY late d_inc i_row ti < 56 := by
  have h1 := List.all_eq_true.mp tagY_check late (by cases late <;> simp)
  have h2 := List.all_eq_true.mp h1 d_inc (by cases d_inc <;> simp)
  have h3 := List.all_eq_true.mp h2 i_row (List.mem_range.mpr hi)
  have h4 := List.all_eq_true.mp h3 ti (List.mem_range.mpr hti)
  exact Nat.blt_eq.mp (Bool.and_eq_true _ _ |>.mp h4).2

def nchunkToList : NChunk → List Nat
  | .nil => []
  | .c1 x0 => [x0]
  | .c2 x0 x1 => [x0, x1]
  | .c3 x0 x1 x2 => [x0, x1, x2]
  | .c4 x0 x1 x2 x3 => [x0, x1, x2, x3]
  | .c5 x0 x1 x2 x3 x4 => [x0, x1, x2, x3, x4]
  | .c6 x0 x1 x2 x3 x4 x5 => [x0, x1, x2, x3, x4, x5]
  | .c7 x0 x1 x2 x3 x4 x5 x6 => [x0, x1, x2, x3, x4, x5, x6]
  | .c8 x0 x1 x2 x3 x4 x5 x6 x7 r => x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: nchunkToList r

theorem poolChunk_check :
    ([2, 6, 20].all fun m =>
      let cap := if m == 2 then 2 else if m == 6 then 14 else 55
      (List.range 121).all (fun ti =>
        let cls := classOf m (tagTab.get ti)
        Nat.blt cls cap &&
        (nchunkToList (poolChunk m cls)).contains ti) &&
      (List.range cap).all (fun cls =>
        (nchunkToList (poolChunk m cls)).all (fun ti =>
          Nat.blt ti 121 && Nat.beq (classOf m (tagTab.get ti)) cls))) = true := by
  decide +kernel

theorem mkey_inj {p1 k1 p2 k2 : Nat} (hp1 : p1 < 52) (hk1 : k1 < 7) (hp2 : p2 < 52) (hk2 : k2 < 7)
    (heq : mkey p1 k1 = mkey p2 k2) : p1 = p2 ∧ k1 = k2 := by
  unfold mkey at heq
  rw [nat_add_eq, nat_add_eq, shiftLeft_eq_mul, shiftLeft_eq_mul,
      show Nat.land (Nat.mul p1 37) 63 = (p1 * 37) % 64 from land_pow_lit (n := 6) rfl,
      show Nat.land (Nat.mul p2 37) 63 = (p2 * 37) % 64 from land_pow_lit (n := 6) rfl] at heq
  have hmod : (p1 * 37) % 64 = (p2 * 37) % 64 := by omega
  have hk : k1 = k2 := by omega
  have hp : p1 = p2 := by
    have h1 : (p1 * 37 * 45) % 64 = (p2 * 37 * 45) % 64 := by
      rw [Nat.mul_mod (p1 * 37), hmod, ← Nat.mul_mod (p2 * 37)]
    have hinv : ∀ p < 64, (p * 37 * 45) % 64 = p := fun p hp => by
      rw [Nat.mul_assoc, show 37 * 45 = 26 * 64 + 1 by decide, Nat.mul_add, Nat.mul_one,
          show p * (26 * 64) = (p * 26) * 64 by ac_rfl, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp]
    rw [hinv p1 (by omega), hinv p2 (by omega)] at h1; exact h1
  exact ⟨hp, hk⟩

theorem exactAt_zero_check :
    (List.range 121).all (fun ti =>
      exactAt 0 (tagTab.get ti) && !exactAt 2 (tagTab.get ti) &&
      !exactAt 6 (tagTab.get ti) && !exactAt 20 (tagTab.get ti)) = true := by
  decide +kernel

def checkEntryNK (nk s x : Nat) : Bool :=
  Nat.beq (Nat.land x 63) nk && Nat.ble (Nat.land (Nat.shiftRight x 6) 7) s

def checkChunk8NK (nk s ch : Nat) : Bool :=
  checkEntryNK nk s ch &&
  checkEntryNK nk s (Nat.shiftRight ch 192) &&
  checkEntryNK nk s (Nat.shiftRight ch 384) &&
  checkEntryNK nk s (Nat.shiftRight ch 576) &&
  checkEntryNK nk s (Nat.shiftRight ch 768) &&
  checkEntryNK nk s (Nat.shiftRight ch 960) &&
  checkEntryNK nk s (Nat.shiftRight ch 1152) &&
  checkEntryNK nk s (Nat.shiftRight ch 1344)

def checkBlockNK (n k wd : Nat) : Bool :=
  let len := Nat.land wd 65535
  let nk := Nat.add n (Nat.shiftLeft k 3)
  let s := Nat.add n k
  Nat.blt len 2048 &&
  Nat.rec
    (fun p =>
      Nat.rec (fun _ => true)
        (fun _ ih pk => checkEntryNK nk s pk && ih (Nat.shiftRight pk 192))
        (Nat.land len 7) p)
    (fun _ ih p =>
      bindN (Nat.land p mask1536) fun ch =>
      checkChunk8NK nk s ch && ih (Nat.shiftRight p 1536))
    (Nat.shiftRight len 3) (Nat.shiftRight wd 16)

theorem blockWord_check :
    ([Kind.last, Kind.shortStart, Kind.middle, Kind.late].all fun w =>
      (List.range 7).all (fun n =>
        (List.range (7 - n)).all (fun k =>
          checkBlockNK n k (blockWord w n k)))) = true := by
  decide +kernel

theorem factTab_eq {n : Nat} (hn : n ≤ 6) : factTab n = natFact n := by
  interval_cases n <;> decide +kernel

theorem combTab_eq {n k : Nat} (hn : n ≤ 6) (hk : k ≤ n) :
    combTab n k = combinations n k := by
  interval_cases n <;> interval_cases k <;> decide +kernel

theorem pow1020_eq {n : Nat} (hn : n ≤ 6) :
    pow1020 n = ShrincsGolfCandidate.M_45ad1de739daae36.AggregateOverflow.scale n := by
  interval_cases n <;> decide +kernel

theorem pow100_eq (d : Nat) : pow100 d = Nat.pow 100 d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +kernel
  | d + 7 => rfl

theorem pow200_eq (d : Nat) : pow200 d = Nat.pow 200 d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +kernel
  | d + 7 => rfl

theorem pow197_eq (d : Nat) : pow197 d = Nat.pow 197 d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide +kernel
  | d + 7 => rfl

theorem fastTilted_eq (n a : Nat) : fastTilted n a = tilted n a := by
  unfold fastTilted tilted
  rw [bool_rec_eq, pow200_eq, pow197_eq]
  by_cases h0 : Nat.beq n 0 = true
  · have hn : n = 0 := Nat.eq_of_beq_eq_true h0
    subst hn; simp only [Nat.beq_refl, if_true]
    unfold ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.ceil
    change a = (1 * a + 1 - 1) / 1; simp
  · rw [if_neg h0]
    have hpos : 1 ≤ Nat.pow 197 n := Nat.pow_pos (by decide)
    rw [ceil_eq_div _ _ hpos]

theorem fastTilted_le (n a : Nat) : fastTilted n a ≤ 2 ^ n * a := by
  rw [fastTilted_eq]; unfold tilted
  have hpos : 1 ≤ Nat.pow 197 n := Nat.pow_pos (by decide)
  rw [ceil_eq_div _ _ hpos]
  apply div_le_of_mul_ge hpos
  have h200 : 200 ^ n ≤ 2 ^ n * 197 ^ n := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide) n
  have h1 : 200 ^ n * a ≤ (2 ^ n * 197 ^ n) * a := Nat.mul_le_mul_right a h200
  have h2 : (2 ^ n * 197 ^ n) * a = 197 ^ n * (2 ^ n * a) := by ac_rfl
  exact h2 ▸ h1

-- =========================================================================
-- SECTION 5: BOOK EVALUATOR EQUIVALENCE & AUTOMATIC `< 2^587` BOUND
-- =========================================================================

theorem evalMonFast_eq (z w : Nat) :
    evalMonFast z w =
      ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.monomial z
        (Nat.land w 31) (Nat.shiftLeft (Nat.shiftRight w 13) (Nat.land (Nat.shiftRight w 5) 255)) := by
  delta evalMonFast ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.monomial
  rw [bindN_eq, bool_rec_eq, pow100_eq]
  by_cases h0 : Nat.beq (Nat.land w 31) 0 = true
  · have hd : Nat.land w 31 = 0 := Nat.eq_of_beq_eq_true h0
    rw [if_pos h0, hd]
    unfold ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.ceil
    change _ = (1 * _ + 1 - 1) / 1; simp
  · rw [if_neg h0]
    have hpos : 1 ≤ Nat.pow 100 (Nat.land w 31) := Nat.pow_pos (by decide)
    rw [ceil_eq_div _ _ hpos]; rfl

theorem evalMonFast_lt {z w : Nat} (hz : z < 2048) (hw : w < 2 ^ 32) :
    evalMonFast z w < 2 ^ 584 := by
  delta evalMonFast
  rw [bindN_eq, bool_rec_eq, pow100_eq]
  have hdeg : Nat.land w 31 < 32 := by
    rw [show Nat.land w 31 = w % 2 ^ 5 from land_pow_lit rfl]; exact Nat.mod_lt w (by decide)
  have hhi : Nat.shiftRight w 13 < 2 ^ 19 := by
    rw [shiftRight_eq_div]
    exact Nat.div_lt_of_lt_mul (by change w < 2 ^ 13 * 2 ^ 19; exact hw)
  have hsh : Nat.land (Nat.shiftRight w 5) 255 ≤ 255 := by
    rw [show Nat.land (Nat.shiftRight w 5) 255 = Nat.shiftRight w 5 % 2 ^ 8 from land_pow_lit rfl]
    exact Nat.le_pred_of_lt (Nat.mod_lt _ (by decide))
  have hval : Nat.shiftLeft (Nat.shiftRight w 13) (Nat.land (Nat.shiftRight w 5) 255) < 2 ^ 274 := by
    rw [shiftLeft_eq_mul]
    have h1 : 2 ^ Nat.land (Nat.shiftRight w 5) 255 ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) hsh
    calc Nat.shiftRight w 13 * 2 ^ Nat.land (Nat.shiftRight w 5) 255
        ≤ Nat.shiftRight w 13 * 2 ^ 255 := Nat.mul_le_mul_left _ h1
      _ < 2 ^ 19 * 2 ^ 255 := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos 255)
      _ = 2 ^ 274 := by rw [← Nat.pow_add]
  by_cases h0 : Nat.beq (Nat.land w 31) 0 = true
  · rw [if_pos h0]; exact Nat.lt_trans hval (Nat.pow_lt_pow_right (by decide) (by decide))
  · rw [if_neg h0]
    have hpos : 1 ≤ Nat.pow 100 (Nat.land w 31) := Nat.pow_pos (by decide)
    -- Keep the denominator when bounding the rounded monomial. This covers
    -- endpoint ticks through 1401 with the original 584-bit result bound.
    let d := Nat.land w 31
    let a := Nat.shiftLeft (Nat.shiftRight w 13) (Nat.land (Nat.shiftRight w 5) 255)
    have hscaled : powZ z d ≤ 100 ^ d * 2 ^ 310 := by
      calc
        powZ z d ≤ (100 * 2 ^ 10) ^ d :=
          Nat.pow_le_pow_left (Nat.le_trans (Nat.le_of_lt hz) (by decide)) d
        _ = 100 ^ d * 2 ^ (10 * d) := by rw [Nat.mul_pow, Nat.pow_mul]
        _ ≤ 100 ^ d * 2 ^ 310 := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by decide) (by unfold d; omega))
    have hnum : Nat.mul (powZ z d) a ≤ 100 ^ d * (2 ^ 310 * a) := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right a hscaled
    refine Nat.lt_of_le_of_lt (div_le_of_mul_ge hpos hnum) ?_
    calc
      2 ^ 310 * a < 2 ^ 310 * 2 ^ 274 := Nat.mul_lt_mul_of_pos_left hval (Nat.two_pow_pos 310)
      _ = 2 ^ 584 := by rw [← Nat.pow_add]

theorem land32_shift_mask256 (s k : Nat) (hk : k < 8) :
    Nat.land (Nat.shiftRight (Nat.land s mask256) (32 * k)) 4294967295 =
      Nat.land (Nat.shiftRight s (32 * k)) 4294967295 := by
  have hm : mask256 = Nat.sub (Nat.shiftLeft 1 256) 1 := rfl
  rw [hm, land_two_pow_sub_one, shiftRight_eq_div, shiftRight_eq_div,
      show Nat.land (s % 2 ^ 256 / 2 ^ (32 * k)) 4294967295 = (s % 2 ^ 256 / 2 ^ (32 * k)) % 2 ^ 32 from land_pow_lit rfl,
      show Nat.land (s / 2 ^ (32 * k)) 4294967295 = (s / 2 ^ (32 * k)) % 2 ^ 32 from land_pow_lit rfl]
  have h256 : 2 ^ 256 = 2 ^ (256 - 32 * k) * 2 ^ (32 * k) := by rw [← Nat.pow_add]; congr 1; omega
  have h32 : 2 ^ (256 - 32 * k) = 2 ^ 32 * 2 ^ (224 - 32 * k) := by rw [← Nat.pow_add]; congr 1; omega
  rw [h256, Nat.mod_mul_left_div_self, h32, Nat.mod_mul_right_mod]

theorem shift_shift (s a b : Nat) :
    Nat.shiftRight (Nat.shiftRight s a) b = Nat.shiftRight s (a + b) := by
  rw [shiftRight_eq_div, shiftRight_eq_div, shiftRight_eq_div, Nat.div_div_eq_div_mul, ← Nat.pow_add]

theorem evalSeriesFast_eq (z s : Nat) :
    evalSeriesFast z (Nat.land s mask256) =
      ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.eval (readSeries 8 s) z := by
  delta evalSeriesFast ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.eval
  unfold ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.total
  have h0 : Nat.land (Nat.land s mask256) 4294967295 = Nat.land s 4294967295 := by
    simpa using land32_shift_mask256 s 0 (by decide)
  have h1 := land32_shift_mask256 s 1 (by decide)
  have h2 := land32_shift_mask256 s 2 (by decide)
  have h3 := land32_shift_mask256 s 3 (by decide)
  have h4 := land32_shift_mask256 s 4 (by decide)
  have h5 := land32_shift_mask256 s 5 (by decide)
  have h6 := land32_shift_mask256 s 6 (by decide)
  have h7 := land32_shift_mask256 s 7 (by decide)
  simp only [bindN_eq, bool_rec_eq, h0, h1, h2, h3, h4, h5, h6, h7]
  unfold readSeries; rw [bindN_eq]; split
  · simp [List.foldr_nil]
  · simp only [List.foldr_cons]; rw [evalMonFast_eq]; congr 1
    unfold readSeries; rw [bindN_eq]; split
    · simp [List.foldr_nil]
    · simp only [List.foldr_cons]; rw [evalMonFast_eq]; congr 1
      rw [shift_shift]; unfold readSeries; rw [bindN_eq]; split
      · simp [List.foldr_nil]
      · simp only [List.foldr_cons]; rw [evalMonFast_eq]; congr 1
        rw [shift_shift]; unfold readSeries; rw [bindN_eq]; split
        · simp [List.foldr_nil]
        · simp only [List.foldr_cons]; rw [evalMonFast_eq]; congr 1
          rw [shift_shift]; unfold readSeries; rw [bindN_eq]; split
          · simp [List.foldr_nil]
          · simp only [List.foldr_cons]; rw [evalMonFast_eq]; congr 1
            rw [shift_shift]; unfold readSeries; rw [bindN_eq]; split
            · simp [List.foldr_nil]
            · simp only [List.foldr_cons]; rw [evalMonFast_eq]; congr 1
              rw [shift_shift]; unfold readSeries; rw [bindN_eq]; split
              · simp [List.foldr_nil]
              · simp only [List.foldr_cons]; rw [evalMonFast_eq]; congr 1
                rw [shift_shift]; unfold readSeries; rw [bindN_eq]; split
                · simp [List.foldr_nil]
                · simp only [List.foldr_cons, readSeries, List.foldr_nil]; rw [evalMonFast_eq]
                  change _ = _ + 0; rw [Nat.add_zero]

theorem add_lt_of_lt {a b B C : Nat} (ha : a < B) (hb : b < C) :
    Nat.add a b < B + C := Nat.add_lt_add ha hb

theorem evalSeriesFast_lt {z s : Nat} (hz : z < 2048) :
    evalSeriesFast z s < 2 ^ 587 := by
  have hm : ∀ x, evalMonFast z (Nat.land x 4294967295) < 2 ^ 584 := fun x =>
    evalMonFast_lt hz (by rw [show Nat.land x 4294967295 = x % 2 ^ 32 from land_pow_lit rfl]; exact Nat.mod_lt x (by decide))
  have hBpos : 0 < 2 ^ 584 := Nat.two_pow_pos 584
  have hstep : ∀ k m a b : Nat, a < 2 ^ 584 → b < k * 2 ^ 584 → k + 1 ≤ m →
      Nat.add a b < m * 2 ^ 584 := by
    intro k m a b ha hb hkm
    have h1 : a + b < (k + 1) * 2 ^ 584 := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (k * 2 ^ 584)]; exact Nat.add_lt_add ha hb
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hkm)
  have h8 : 2 ^ 587 = 8 * 2 ^ 584 := by change 2 ^ 587 = 2 ^ 3 * 2 ^ 584; rw [← Nat.pow_add]
  rw [h8]
  have hbr : ∀ (c : Bool) (k x : Nat), 1 ≤ k → x < k * 2 ^ 584 →
      (if c = true then 0 else x) < k * 2 ^ 584 := by
    intro c k x hk hx; cases c
    · exact hx
    · exact Nat.mul_pos hk hBpos
  delta evalSeriesFast
  simp only [bindN_eq, bool_rec_eq]
  apply hbr _ 8 _ (by decide)
  apply hstep 7 8 _ _ (hm _) _ (by decide)
  apply hbr _ 7 _ (by decide)
  apply hstep 6 7 _ _ (hm _) _ (by decide)
  apply hbr _ 6 _ (by decide)
  apply hstep 5 6 _ _ (hm _) _ (by decide)
  apply hbr _ 5 _ (by decide)
  apply hstep 4 5 _ _ (hm _) _ (by decide)
  apply hbr _ 4 _ (by decide)
  apply hstep 3 4 _ _ (hm _) _ (by decide)
  apply hbr _ 3 _ (by decide)
  apply hstep 2 3 _ _ (hm _) _ (by decide)
  apply hbr _ 2 _ (by decide)
  apply hstep 1 2 _ _ (hm _) _ (by decide)
  apply hbr _ 1 _ (by decide)
  rw [Nat.one_mul]; exact hm _

theorem fastAtPtr_eq (q : Stage) (z p : Nat) (hz0 : Nat.land (wordChunk q 0) 4294967295 = 0) :
    fastAtPtr q z p = Access.atPointer q.f z p := by
  delta fastAtPtr Access.atPointer wordChunk at hz0 ⊢
  rw [fastTabGet_eq] at hz0
  rw [bool_rec_eq, bindN_eq, bindN_eq]
  by_cases h0 : Nat.beq p 0 = true
  · have hp0 : p = 0 := Nat.eq_of_beq_eq_true h0
    subst hp0
    rw [if_pos (Nat.beq_refl 0)]
    have hsh : Nat.shiftRight 0 7 = 0 := rfl
    have hl : Nat.land 0 127 = 0 := rfl
    have hm0 : Nat.mul 32 0 = 0 := rfl
    rw [hsh, hl, hm0]
    have hsr0 : Nat.shiftRight (q.f.words.get 0) 0 = q.f.words.get 0 := by
      rw [shiftRight_eq_div]; simp
    rw [hsr0, bindN_eq]
    unfold readSeries
    rw [bindN_eq, hz0, if_pos (Nat.beq_refl 0)]
    rfl
  · rw [if_neg h0, bindN_eq, fastTabGet_eq, evalSeriesFast_eq]

theorem fastAtPtr_lt {q : Stage} {z p : Nat} (hz : z < 2048) :
    fastAtPtr q z p < 2 ^ 587 := by
  delta fastAtPtr; rw [bool_rec_eq]
  split
  · exact Nat.two_pow_pos 587
  · rw [bindN_eq]; exact evalSeriesFast_lt hz

theorem priceAtIdx_lt {q : Stage} {z slot idx : Nat} (hz : z < 2048) :
    priceAtIdx q z slot idx < 2 ^ 587 := by
  delta priceAtIdx; rw [bindN_eq, bool_rec_eq]
  split
  · exact Nat.two_pow_pos 587
  · rw [nat_add_eq, Nat.zero_add]; exact fastAtPtr_lt hz

theorem mask16_eq : Nat.sub (Nat.shiftLeft 1 16) 1 = 65535 := by decide +kernel

theorem priceAtIdx_eq (q : Stage) (z : Nat) {p : Nat} (hp : p < 52) (y : Nat) (head : Bool)
    {kc : Nat} (hk : kc < 7) (hlen : (hitTab.get p).length ≠ 0)
    (hz0 : Nat.land (wordChunk q 0) 4294967295 = 0) :
    priceAtIdx q z (if Nat.ble 49 p && head then Nat.add p 3 else p)
      (Nat.add (Nat.mul y (if Nat.beq (hitTab.get p).length 1 then 7 else 3)) kc) =
      Access.request q.f z (hitTab.get p) kc (y, head) := by
  have hslot : slot (label (hitTab.get p)) (seesHead (hitTab.get p) && head) =
      if Nat.ble 49 p && head then Nat.add p 3 else p := by
    rw [label_at hp, seesHead_hitTab hp]; unfold slot
    cases Nat.ble 49 p <;> cases head <;> rfl
  have hk7 : Nat.beq kc 7 = false :=
    Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; omega)
  have hlen0 : Nat.beq (hitTab.get p).length 0 = false :=
    Bool.eq_false_iff.mpr (fun h => hlen (Nat.eq_of_beq_eq_true h))
  unfold Access.request Access.value Access.atWord
  rw [bindN_eq, hslot, bindN_eq, bindN_eq, hk7, if_neg Bool.false_ne_true, hlen0, if_neg Bool.false_ne_true,
      bindN_eq, bindN_eq, bindN_eq]
  delta priceAtIdx wordPtr lane
  rw [fastTabGet_eq, mask16_eq, bindN_eq, bool_rec_eq]
  change (if Nat.beq (Nat.land (Nat.shiftRight _ _) 65535) 0 = true then 0 else _) =
    Access.atPointer q.f z (Nat.land (Nat.shiftRight _ _) 65535)
  generalize hptr_def :
    Nat.land (Nat.shiftRight (q.f.pointers.get (if Nat.ble 49 p && head then Nat.add p 3 else p))
      (Nat.mul (Nat.add (Nat.mul y (if Nat.beq (hitTab.get p).length 1 then 7 else 3)) kc) 16)) 65535 = ptr
  by_cases hptr : Nat.beq ptr 0 = true
  · rw [if_pos hptr]
    have hp0 := Nat.eq_of_beq_eq_true hptr
    rw [hp0, ← fastAtPtr_eq q z 0 hz0]; rfl
  · rw [if_neg hptr, nat_add_eq, Nat.zero_add, fastAtPtr_eq q z ptr hz0]

-- =========================================================================
-- SECTION 6: `Digits.rows` DECODER EQUIVALENCE, `< 2^4704` BOUND, `leZCross`
-- =========================================================================

theorem lane_eq_prim (w x i : Nat) :
    lane w x i = Nat.land (Nat.shiftRight x (Nat.mul i w)) (Nat.sub (Nat.shiftLeft 1 w) 1) := rfl

theorem fastEmit_eq (data spec old i : Nat) :
    fastEmit data spec old (Nat.mul i 40) (Nat.mul i 24) = Digits.emit data spec old i := by
  unfold fastEmit Digits.emit
  rw [bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq]
  have hm40 : mask40 = Nat.sub (Nat.shiftLeft 1 40) 1 := rfl
  have hm24 : mask24 = Nat.sub (Nat.shiftLeft 1 24) 1 := rfl
  rw [hm40, hm24]
  rfl

theorem fastRecord_eq (data spec : Nat) :
    fastRecord data spec = Digits.record data spec := by
  unfold fastRecord Digits.record
  rw [bindN_eq, bindN_eq, bindN_eq, bindN_eq]
  rw [bindN_eq, bindN_eq, bindN_eq, bindN_eq]
  change fastEmit data spec (fastEmit data spec (fastEmit data spec (fastEmit data spec
    (fastEmit data spec 0 (Nat.mul 0 40) (Nat.mul 0 24))
    (Nat.mul 1 40) (Nat.mul 1 24)) (Nat.mul 2 40) (Nat.mul 2 24))
    (Nat.mul 3 40) (Nat.mul 3 24)) (Nat.mul 4 40) (Nat.mul 4 24) = _
  rw [fastEmit_eq, fastEmit_eq, fastEmit_eq, fastEmit_eq, fastEmit_eq]

theorem expandVal_eq (bits num : Nat) : expandVal bits num = Digits.expand bits num := by
  delta expandVal Digits.expand
  rw [bool_rec_eq]
  by_cases h0 : Nat.beq num 0 = true
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0, bindN_eq]

theorem caps_u_eq (bits u : Nat) :
    caps (bindN (lane 24 u 0) (Digits.expand bits))
         (bindN (lane 24 u 1) (Digits.expand bits))
         (bindN (lane 24 u 2) (Digits.expand bits))
         (bindN (lane 24 u 3) (Digits.expand bits))
         (bindN (lane 24 u 4) (Digits.expand bits)) =
    caps (expandVal bits (Nat.land u mask24))
         (expandVal bits (Nat.land (Nat.shiftRight u 24) mask24))
         (expandVal bits (Nat.land (Nat.shiftRight u 48) mask24))
         (expandVal bits (Nat.land (Nat.shiftRight u 72) mask24))
         (expandVal bits (Nat.land (Nat.shiftRight u 96) mask24)) := by
  simp only [bindN_eq, expandVal_eq, lane_eq_prim]
  have hm24 : Nat.sub (Nat.shiftLeft 1 24) 1 = mask24 := rfl
  have h0 : Nat.shiftRight u (Nat.mul 0 24) = u := by
    rw [show Nat.mul 0 24 = 0 from rfl, shiftRight_eq_div]; simp
  rw [hm24, h0]

theorem recAtTag_eq (bits : Nat) (r : Tab Nat) (d : Bool) (i : Nat) {ti : Nat} (hti : ti < 121) :
    let u := recAtTag r (Nat.add (Bool.rec 0 8 d) i) ti
    Digits.rows bits r d (tagTab.get ti) i =
      caps (expandVal bits (Nat.land u mask24))
           (expandVal bits (Nat.land (Nat.shiftRight u 24) mask24))
           (expandVal bits (Nat.land (Nat.shiftRight u 48) mask24))
           (expandVal bits (Nat.land (Nat.shiftRight u 72) mask24))
           (expandVal bits (Nat.land (Nat.shiftRight u 96) mask24)) := by
  have hti_back : tagToIdx (tagTab.get ti) = ti := tagToIdx_tagTab_eq hti
  have hm7 : Nat.sub (Nat.shiftLeft 1 7) 1 = 127 := by decide +kernel
  have hm200 : Nat.sub (Nat.shiftLeft 1 200) 1 = mask200 := rfl
  dsimp only
  unfold Digits.rows Digits.get
  rw [bindN_eq, bindN_eq, hti_back, ← bool_rec_eq (f := 0) (t := 8) d]
  have hrow : r.get (Nat.add (Bool.rec 0 8 d) i) = rowWord r (Nat.add (Bool.rec 0 8 d) i) :=
    (fastTabGet_eq r _).symm
  rw [hrow]
  have hrec : Digits.record
        (Nat.land (Nat.shiftRight (rowWord r (Nat.add (Bool.rec 0 8 d) i))
          (Nat.add 1054 (Nat.mul (Nat.land (Nat.shiftRight (rowWord r (Nat.add (Bool.rec 0 8 d) i)) 847) 127)
            (Nat.land (Nat.shiftRight (rowWord r (Nat.add (Bool.rec 0 8 d) i)) (Nat.mul ti 7)) 127))))
          (Nat.sub (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight (rowWord r (Nat.add (Bool.rec 0 8 d) i)) 847) 127)) 1))
        (Nat.land (Nat.shiftRight (rowWord r (Nat.add (Bool.rec 0 8 d) i)) 854) mask200) =
      recAtTag r (Nat.add (Bool.rec 0 8 d) i) ti := by
    unfold recAtTag recAtIdx rowWidth rowSpec
    rw [bindN_eq, show ∀ x, Nat.add 0 x = x from Nat.zero_add, bindN_eq, bindN_eq, fastRecord_eq]
  rw [bindN_eq, bindN_eq, bindN_eq, bindN_eq, bindN_eq]
  have hidx : lane 7 (rowWord r (Nat.add (Bool.rec 0 8 d) i)) ti =
      Nat.land (Nat.shiftRight (rowWord r (Nat.add (Bool.rec 0 8 d) i)) (Nat.mul ti 7)) 127 := by
    rw [lane_eq_prim, hm7]
  rw [hidx, hm200]
  exact (caps_u_eq bits _).trans (by rw [hrec])

theorem expandVal_lt {bits num : Nat} (hb15 : 15 ≤ bits) (hb16 : bits ≤ 16) (hnum : num < 2 ^ 24) :
    expandVal bits num < 2 ^ 528 := by
  delta expandVal; rw [bool_rec_eq]
  split
  · exact Nat.two_pow_pos 528
  · rw [shiftLeft_eq_mul, shiftRight_eq_div, land_two_pow_sub_one, shiftLeft_eq_mul, Nat.one_mul]
    have hrem : num % 2 ^ bits < 2 ^ bits := Nat.mod_lt num (Nat.two_pow_pos bits)
    have hmant : 2 ^ bits + num % 2 ^ bits < 2 ^ 17 := by
      have : 2 ^ bits ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hb16
      have : 2 ^ 16 + 2 ^ 16 = 2 ^ 17 := by decide
      omega
    have hexp : num / 2 ^ bits ≤ 511 := by
      have h1 : num / 2 ^ bits ≤ num / 2 ^ 15 := Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hb15) (by decide)
      have h2 : num / 2 ^ 15 < 2 ^ 9 := Nat.div_lt_of_lt_mul (by change num < 2 ^ 15 * 2 ^ 9; exact hnum)
      omega
    calc (2 ^ bits + num % 2 ^ bits) * 2 ^ (num / 2 ^ bits)
        ≤ (2 ^ bits + num % 2 ^ bits) * 2 ^ 511 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hexp)
      _ < 2 ^ 17 * 2 ^ 511 := Nat.mul_lt_mul_of_pos_right hmant (by decide)
      _ = 2 ^ 528 := by rw [← Nat.pow_add]

theorem encode6_eq (c0 c1 c2 c3 c4 : Nat) :
    encode6 c0 c1 c2 c3 c4 = encode (caps c0 c1 c2 c3 c4) := by
  delta encode6 encode mass caps
  have hb : base = 2 ^ 832 := by
    unfold base size; rw [shiftLeft_eq_mul, Nat.one_mul]
  simp only [shiftLeft_eq_mul, nat_add_eq, hb]
  generalize (2 ^ 832 : Nat) = B
  simp only [Nat.mul_add, Nat.add_mul]
  ac_rfl

theorem encode6_lt {c0 c1 c2 c3 c4 : Nat}
    (h0 : c0 < 2 ^ 560) (h1 : c1 < 2 ^ 560) (h2 : c2 < 2 ^ 560) (h3 : c3 < 2 ^ 560) (h4 : c4 < 2 ^ 560) :
    encode6 c0 c1 c2 c3 c4 < 2 ^ 4723 := by
  delta encode6
  simp only [shiftLeft_eq_mul, nat_add_eq]
  have step : ∀ (c x n m : Nat), n + 832 = m → c < 2 ^ 832 → x < 2 ^ n → c + x * 2 ^ 832 < 2 ^ m := by
    intro c x n m hnm hc hx
    have hle : x ≤ 2 ^ n - 1 := Nat.le_pred_of_lt hx
    have hm := Nat.mul_le_mul_right (2 ^ 832) hle
    have hsum : c + x * 2 ^ 832 < 2 ^ 832 + (2 ^ n - 1) * 2 ^ 832 := Nat.add_lt_add_of_lt_of_le hc hm
    have hpow : 2 ^ 832 + (2 ^ n - 1) * 2 ^ 832 = 2 ^ m := by
      rw [Nat.add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one,
          Nat.sub_add_cancel (Nat.two_pow_pos n), ← Nat.pow_add, hnm]
    exact hpow ▸ hsum
  have hs : c0 + (c1 + (c2 + (c3 + c4))) < 2 ^ 563 := by
    have h34 : c3 + c4 < 2 * 2 ^ 560 := by rw [Nat.two_mul]; exact Nat.add_lt_add h3 h4
    have h234 : c2 + (c3 + c4) < 3 * 2 ^ 560 := by
      have := Nat.add_lt_add h2 h34; rw [Nat.add_comm (2 ^ 560), ← Nat.succ_mul] at this; exact this
    have h1234 : c1 + (c2 + (c3 + c4)) < 4 * 2 ^ 560 := by
      have := Nat.add_lt_add h1 h234; rw [Nat.add_comm (2 ^ 560), ← Nat.succ_mul] at this; exact this
    have h01234 : c0 + (c1 + (c2 + (c3 + c4))) < 5 * 2 ^ 560 := by
      have := Nat.add_lt_add h0 h1234; rw [Nat.add_comm (2 ^ 560), ← Nat.succ_mul] at this; exact this
    have h58 : 5 * 2 ^ 560 ≤ 8 * 2 ^ 560 := Nat.mul_le_mul_right _ (by decide)
    have h8 : 8 * 2 ^ 560 = 2 ^ 563 := by change 2 ^ 3 * 2 ^ 560 = 2 ^ 563; rw [← Nat.pow_add]
    exact Nat.lt_of_lt_of_le h01234 (h8 ▸ h58)
  have h560 : 2 ^ 560 < 2 ^ 832 := Nat.pow_lt_pow_right (by decide) (by decide)
  have p4 := step c4 _ 563  1395 (by decide) (Nat.lt_trans h4 h560) hs
  have p3 := step c3 _ 1395 2227 (by decide) (Nat.lt_trans h3 h560) p4
  have p2 := step c2 _ 2227 3059 (by decide) (Nat.lt_trans h2 h560) p3
  have p1 := step c1 _ 3059 3891 (by decide) (Nat.lt_trans h1 h560) p2
  exact step c0 _ 3891 4723 (by decide) (Nat.lt_trans h0 h560) p1

theorem recToVecNone_lt {bits u k : Nat} (hb15 : 15 ≤ bits) (hb16 : bits ≤ 16) (hk : k ≤ 28) :
    recToVecNone bits u k < 2 ^ 4723 := by
  delta recToVecNone; simp only [bindN_eq]
  have h24 : ∀ x, Nat.land x mask24 < 2 ^ 24 := fun x => by
    rw [show mask24 = Nat.sub (Nat.shiftLeft 1 24) 1 from rfl, land_two_pow_sub_one]; exact Nat.mod_lt x (by decide)
  have he : ∀ x, expandVal bits (Nat.land x mask24) < 2 ^ 528 := fun x => expandVal_lt hb15 hb16 (h24 x)
  have ht : ∀ x, fastTilted k (expandVal bits (Nat.land x mask24)) < 2 ^ 560 := fun x => by
    have h1 := fastTilted_le k (expandVal bits (Nat.land x mask24))
    have h2 : 2 ^ k ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hk
    calc fastTilted k (expandVal bits (Nat.land x mask24))
        ≤ 2 ^ k * expandVal bits (Nat.land x mask24) := h1
      _ ≤ 2 ^ 28 * expandVal bits (Nat.land x mask24) := Nat.mul_le_mul_right _ h2
      _ < 2 ^ 28 * 2 ^ 528 := Nat.mul_lt_mul_of_pos_left (he x) (by decide)
      _ = 2 ^ 556 := by rw [← Nat.pow_add]
      _ < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  have h528 : 2 ^ 528 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  exact encode6_lt (Nat.lt_trans (he _) h528) (Nat.lt_trans (he _) h528) (Nat.lt_trans (he _) h528) (ht _) (ht _)

theorem recToVecPin_lt {bits u p : Nat} (hb15 : 15 ≤ bits) (hb16 : bits ≤ 16) (hp : p ≤ 28) :
    recToVecPin bits u p < 2 ^ 4723 := by
  delta recToVecPin; simp only [bindN_eq]
  have h24 : ∀ x, Nat.land x mask24 < 2 ^ 24 := fun x => by
    rw [show mask24 = Nat.sub (Nat.shiftLeft 1 24) 1 from rfl, land_two_pow_sub_one]; exact Nat.mod_lt x (by decide)
  have he : ∀ x, expandVal bits (Nat.land x mask24) < 2 ^ 528 := fun x => expandVal_lt hb15 hb16 (h24 x)
  have ht : fastTilted p (expandVal bits (Nat.land (Nat.shiftRight u 72) mask24)) < 2 ^ 560 := by
    have h1 := fastTilted_le p (expandVal bits (Nat.land (Nat.shiftRight u 72) mask24))
    have h2 : 2 ^ p ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) hp
    calc _ ≤ 2 ^ p * expandVal bits (Nat.land (Nat.shiftRight u 72) mask24) := h1
      _ ≤ 2 ^ 28 * expandVal bits (Nat.land (Nat.shiftRight u 72) mask24) := Nat.mul_le_mul_right _ h2
      _ < 2 ^ 28 * 2 ^ 528 := Nat.mul_lt_mul_of_pos_left (he _) (by decide)
      _ = 2 ^ 556 := by rw [← Nat.pow_add]
      _ < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  have h528 : 2 ^ 528 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  exact encode6_lt (Nat.lt_trans (he _) h528) (Nat.lt_trans (he _) h528) (Nat.lt_trans (he _) h528) ht ht

theorem recToVecBoth_lt {bits u : Nat} (hb15 : 15 ≤ bits) (hb16 : bits ≤ 16) :
    recToVecBoth bits u < 2 ^ 4723 := by
  delta recToVecBoth; simp only [bindN_eq]
  have h24 : ∀ x, Nat.land x mask24 < 2 ^ 24 := fun x => by
    rw [show mask24 = Nat.sub (Nat.shiftLeft 1 24) 1 from rfl, land_two_pow_sub_one]; exact Nat.mod_lt x (by decide)
  have h1 := expandVal_lt hb15 hb16 (h24 (Nat.shiftRight u 24))
  have h2 := expandVal_lt hb15 hb16 (h24 (Nat.shiftRight u 48))
  have hsum : Nat.add (expandVal bits (Nat.land (Nat.shiftRight u 24) mask24))
                      (expandVal bits (Nat.land (Nat.shiftRight u 48) mask24)) < 2 ^ 560 := by
    rw [nat_add_eq]
    calc expandVal bits (Nat.land (Nat.shiftRight u 24) mask24) + expandVal bits (Nat.land (Nat.shiftRight u 48) mask24)
        < 2 ^ 528 + 2 ^ 528 := Nat.add_lt_add h1 h2
      _ = 2 ^ 529 := by rw [← Nat.two_mul]; change 2 ^ 1 * 2 ^ 528 = 2 ^ 529; rw [← Nat.pow_add]
      _ < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  have h528 : 2 ^ 528 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  exact encode6_lt (Nat.lt_trans h1 h528) hsum (Nat.two_pow_pos 560) (Nat.two_pow_pos 560) (Nat.two_pow_pos 560)

theorem recToVecTop_lt {bits u : Nat} (hb15 : 15 ≤ bits) (hb16 : bits ≤ 16) :
    recToVecTop bits u < 2 ^ 4723 := by
  delta recToVecTop; simp only [bindN_eq]
  have h24 : Nat.land (Nat.shiftRight u 48) mask24 < 2 ^ 24 := by
    rw [show mask24 = Nat.sub (Nat.shiftLeft 1 24) 1 from rfl, land_two_pow_sub_one]; exact Nat.mod_lt _ (by decide)
  have h2 := expandVal_lt hb15 hb16 h24
  have h528 : 2 ^ 528 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  exact encode6_lt (Nat.lt_trans h2 h528) (Nat.two_pow_pos 560) (Nat.two_pow_pos 560) (Nat.two_pow_pos 560) (Nat.two_pow_pos 560)

theorem recToVecCut_lt {bits u : Nat} (hb15 : 15 ≤ bits) (hb16 : bits ≤ 16) :
    recToVecCut bits u < 2 ^ 4723 := by
  delta recToVecCut; simp only [bindN_eq]
  have h24 : ∀ x, Nat.land x mask24 < 2 ^ 24 := fun x => by
    rw [show mask24 = Nat.sub (Nat.shiftLeft 1 24) 1 from rfl, land_two_pow_sub_one]; exact Nat.mod_lt x (by decide)
  have h1 := expandVal_lt hb15 hb16 (h24 (Nat.shiftRight u 24))
  have h2 := expandVal_lt hb15 hb16 (h24 (Nat.shiftRight u 48))
  have hsum : Nat.add (expandVal bits (Nat.land (Nat.shiftRight u 24) mask24))
                      (expandVal bits (Nat.land (Nat.shiftRight u 48) mask24)) < 2 ^ 560 := by
    rw [nat_add_eq]
    calc expandVal bits (Nat.land (Nat.shiftRight u 24) mask24) + expandVal bits (Nat.land (Nat.shiftRight u 48) mask24)
        < 2 ^ 528 + 2 ^ 528 := Nat.add_lt_add h1 h2
      _ = 2 ^ 529 := by rw [← Nat.two_mul]; change 2 ^ 1 * 2 ^ 528 = 2 ^ 529; rw [← Nat.pow_add]
      _ < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  exact encode6_lt hsum hsum (Nat.two_pow_pos 560) (Nat.two_pow_pos 560) (Nat.two_pow_pos 560)

theorem ite_false_eq_true {c b : Bool} (h : (if c = true then b else false) = true) :
    c = true ∧ b = true := by cases c <;> simp_all

theorem leZCross_of_rec (bitsZ rec : Nat) (v : Vector) (p : Nat)
    (h : Bool.rec false
      (Bool.rec false
        (Bool.rec false
          (Bool.rec false
            (Bool.rec false (Nat.beq (v .first) 0)
              (Nat.ble (Nat.add (Nat.mul denomSQ (v .clean)) (Nat.land (Nat.shiftRight p 3328) mask832))
                (Nat.mul denomSQ (expandVal bitsZ (Nat.land (Nat.shiftRight rec 96) mask24)))))
            (Nat.ble (Nat.add (Nat.mul denomSQ (v .compact)) (Nat.land (Nat.shiftRight p 2496) mask832))
              (Nat.mul denomSQ (expandVal bitsZ (Nat.land (Nat.shiftRight rec 72) mask24)))))
          (Nat.ble (Nat.add (Nat.mul denomSQ (v .broad)) (Nat.land (Nat.shiftRight p 1664) mask832))
            (Nat.mul denomSQ (expandVal bitsZ (Nat.land (Nat.shiftRight rec 48) mask24)))))
        (Nat.ble (Nat.add (Nat.mul denomSQ (v .repaired)) (Nat.land (Nat.shiftRight p 832) mask832))
          (Nat.mul denomSQ (expandVal bitsZ (Nat.land (Nat.shiftRight rec 24) mask24)))))
      (Nat.ble (Nat.add (Nat.mul denomSQ (v .fresh)) (Nat.land p mask832))
        (Nat.mul denomSQ (expandVal bitsZ (Nat.land rec mask24)))) = true) :
    leVector (fun k => Nat.add (v k) (invoiceQ (read p k)))
      (caps (expandVal bitsZ (Nat.land rec mask24))
            (expandVal bitsZ (Nat.land (Nat.shiftRight rec 24) mask24))
            (expandVal bitsZ (Nat.land (Nat.shiftRight rec 48) mask24))
            (expandVal bitsZ (Nat.land (Nat.shiftRight rec 72) mask24))
            (expandVal bitsZ (Nat.land (Nat.shiftRight rec 96) mask24))) = true := by
  have hD : 1 ≤ denomSQ := by
    unfold denomSQ S240 Q192
    exact Nat.mul_pos (Nat.two_pow_pos 240) (Nat.two_pow_pos 192)
  have hread : ∀ idx, read p idx = match idx with
    | .fresh => Nat.land p mask832
    | .repaired => Nat.land (Nat.shiftRight p 832) mask832
    | .broad => Nat.land (Nat.shiftRight p 1664) mask832
    | .compact => Nat.land (Nat.shiftRight p 2496) mask832
    | .clean => Nat.land (Nat.shiftRight p 3328) mask832
    | .first => 0 := by
    intro idx
    have hm832 : Nat.sub (Nat.shiftLeft 1 size) 1 = mask832 := rfl
    cases idx with
    | fresh =>
      unfold ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.read caps; dsimp only; rw [lane_eq_prim, hm832]
      rw [show Nat.mul 0 size = 0 from rfl, shiftRight_eq_div, Nat.pow_zero, Nat.div_one]
    | repaired => unfold ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.read caps; dsimp only; rw [lane_eq_prim, hm832]; rfl
    | broad => unfold ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.read caps; dsimp only; rw [lane_eq_prim, hm832]; rfl
    | compact => unfold ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.read caps; dsimp only; rw [lane_eq_prim, hm832]; rfl
    | clean => unfold ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.read caps; dsimp only; rw [lane_eq_prim, hm832]; rfl
    | first => rfl
  simp only [bool_rec_eq] at h
  obtain ⟨h0, h⟩ := ite_false_eq_true h
  obtain ⟨h1, h⟩ := ite_false_eq_true h
  obtain ⟨h2, h⟩ := ite_false_eq_true h
  obtain ⟨h3, h⟩ := ite_false_eq_true h
  obtain ⟨h4, h⟩ := ite_false_eq_true h
  have h5 : v .first = 0 := Nat.eq_of_beq_eq_true h
  unfold leVector
  simp only [Bool.and_eq_true, Nat.ble_eq, hread, caps]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact cross_le_of_mul _ _ _ (Nat.le_of_ble_eq_true h0)
  · exact cross_le_of_mul _ _ _ (Nat.le_of_ble_eq_true h1)
  · exact cross_le_of_mul _ _ _ (Nat.le_of_ble_eq_true h2)
  · exact cross_le_of_mul _ _ _ (Nat.le_of_ble_eq_true h3)
  · exact cross_le_of_mul _ _ _ (Nat.le_of_ble_eq_true h4)
  · rw [h5]; unfold invoiceQ ShrincsGolfCandidate.M_2daee235e8c9e93f.AggregateCoins.ceil
    change 0 + (0 + denomSQ - 1) / denomSQ ≤ 0
    have : (0 + denomSQ - 1) / denomSQ = 0 := Nat.div_eq_of_lt (by omega)
    omega

theorem leZCross_sound (bitsZ : Nat) (rZ : Tab Nat) (d_row : Bool) (i_row : Nat)
    {ti : Nat} (hti : ti < 121) (v : Vector) (p : Nat)
    (h : leZCross bitsZ rZ (Nat.add (Bool.rec 0 8 d_row) i_row) ti
      (Nat.mul denomSQ (v .fresh)) (Nat.mul denomSQ (v .repaired))
      (Nat.mul denomSQ (v .broad)) (Nat.mul denomSQ (v .compact))
      (Nat.mul denomSQ (v .clean)) (v .first) p = true) :
    leVector (fun k => Nat.add (v k) (invoiceQ (read p k)))
      (Digits.rows bitsZ rZ d_row (tagTab.get ti) i_row) = true := by
  have h1 := recAtTag_eq bitsZ rZ d_row i_row hti
  dsimp only at h1
  rw [h1]
  unfold leZCross at h
  rw [bindN_eq] at h
  generalize recAtTag rZ (Nat.add (Bool.rec 0 8 d_row) i_row) ti = rec at h ⊢
  exact leZCross_of_rec bitsZ rec v p h

-- =========================================================================
-- SECTION 7: BITMASKS, POOLS, `gPrice`, `eStockPair`/`gStockPair`, `gRec`, `recToVec*`
-- =========================================================================

def ulistToList : UList → List Nat
  | .nil => []
  | .cons x r => x :: ulistToList r

theorem ulistToNChunk_toList (u : UList) : nchunkToList (ulistToNChunk u) = ulistToList u := by
  match u with
  | .nil => rfl
  | .cons _ .nil => rfl
  | .cons _ (.cons _ .nil) => rfl
  | .cons _ (.cons _ (.cons _ .nil)) => rfl
  | .cons _ (.cons _ (.cons _ (.cons _ .nil))) => rfl
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))) => rfl
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))) => rfl
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))))) => rfl
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ r))))))) =>
    simp only [ulistToNChunk, nchunkToList, ulistToList, ulistToNChunk_toList r]

theorem byte_bit_check :
    (List.range 256).all (fun b =>
      (List.range 8).all (fun j =>
        Nat.beq (Nat.land b (Nat.shiftLeft 1 j)) (Nat.shiftLeft 1 j) == b.testBit j)) = true := by
  decide +kernel

theorem byte_bit_eq {b j : Nat} (hb : b < 256) (hj : j < 8) :
    Nat.beq (Nat.land b (Nat.shiftLeft 1 j)) (Nat.shiftLeft 1 j) = b.testBit j := by
  have h1 := List.all_eq_true.mp byte_bit_check b (List.mem_range.mpr hb)
  exact eq_of_beq (List.all_eq_true.mp h1 j (List.mem_range.mpr hj))

theorem stepPush_mem (c : Bool) (v : Nat) (acc : UList) (z : Nat) :
    z ∈ ulistToList (Bool.rec acc (bindN v fun ys => .cons ys acc) c) ↔
      (c = true ∧ z = v) ∨ z ∈ ulistToList acc := by
  cases c <;> simp [bindN_eq, ulistToList]

theorem pushByte_mem {step yv b : Nat} (hb : b < 256) (acc : UList) (z : Nat) :
    z ∈ ulistToList (pushByte step yv b acc) ↔
      (∃ j < 8, b.testBit j = true ∧ z = (yv + j) * step) ∨ z ∈ ulistToList acc := by
  unfold pushByte
  simp only [stepPush_mem, nat_add_eq, nat_mul_eq]
  have h0 := byte_bit_eq hb (j := 0) (by decide)
  have h1 := byte_bit_eq hb (j := 1) (by decide)
  have h2 := byte_bit_eq hb (j := 2) (by decide)
  have h3 := byte_bit_eq hb (j := 3) (by decide)
  have h4 := byte_bit_eq hb (j := 4) (by decide)
  have h5 := byte_bit_eq hb (j := 5) (by decide)
  have h6 := byte_bit_eq hb (j := 6) (by decide)
  have h7 := byte_bit_eq hb (j := 7) (by decide)
  change ((Nat.beq (Nat.land b (Nat.shiftLeft 1 7)) (Nat.shiftLeft 1 7) = true ∧ z = (yv + 7) * step) ∨
          (Nat.beq (Nat.land b (Nat.shiftLeft 1 6)) (Nat.shiftLeft 1 6) = true ∧ z = (yv + 6) * step) ∨
          (Nat.beq (Nat.land b (Nat.shiftLeft 1 5)) (Nat.shiftLeft 1 5) = true ∧ z = (yv + 5) * step) ∨
          (Nat.beq (Nat.land b (Nat.shiftLeft 1 4)) (Nat.shiftLeft 1 4) = true ∧ z = (yv + 4) * step) ∨
          (Nat.beq (Nat.land b (Nat.shiftLeft 1 3)) (Nat.shiftLeft 1 3) = true ∧ z = (yv + 3) * step) ∨
          (Nat.beq (Nat.land b (Nat.shiftLeft 1 2)) (Nat.shiftLeft 1 2) = true ∧ z = (yv + 2) * step) ∨
          (Nat.beq (Nat.land b (Nat.shiftLeft 1 1)) (Nat.shiftLeft 1 1) = true ∧ z = (yv + 1) * step) ∨
          (Nat.beq (Nat.land b (Nat.shiftLeft 1 0)) (Nat.shiftLeft 1 0) = true ∧ z = yv * step) ∨
          z ∈ ulistToList acc) ↔ _
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  constructor
  · intro h
    rcases h with ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | ⟨ht, rfl⟩ | hacc
    · exact Or.inl ⟨7, by decide, ht, rfl⟩
    · exact Or.inl ⟨6, by decide, ht, rfl⟩
    · exact Or.inl ⟨5, by decide, ht, rfl⟩
    · exact Or.inl ⟨4, by decide, ht, rfl⟩
    · exact Or.inl ⟨3, by decide, ht, rfl⟩
    · exact Or.inl ⟨2, by decide, ht, rfl⟩
    · exact Or.inl ⟨1, by decide, ht, rfl⟩
    · exact Or.inl ⟨0, by decide, ht, by simp⟩
    · exact Or.inr hacc
  · intro h
    rcases h with ⟨j, hj, ht, rfl⟩ | hacc
    · interval_cases j
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, by simp⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩))
      · exact Or.inr (Or.inl ⟨ht, rfl⟩)
      · exact Or.inl ⟨ht, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hacc)))))))

theorem testBit_split8 (mask j : Nat) :
    mask.testBit j = if j < 8 then (Nat.land mask 255).testBit j else (Nat.shiftRight mask 8).testBit (j - 8) := by
  have hm : Nat.land mask 255 = mask % 2 ^ 8 := land_pow_lit (n := 8) rfl
  by_cases hj : j < 8
  · rw [if_pos hj, hm, Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and]
  · rw [if_neg hj]
    change mask.testBit j = (mask >>> 8).testBit (j - 8)
    rw [Nat.testBit_shiftRight, show 8 + (j - 8) = j by omega]

theorem maskToUList8_mem (step bytes mask y : Nat) (acc : UList)
    (hmk : mask < 2 ^ (8 * bytes)) (z : Nat) :
    z ∈ ulistToList (maskToUList8 step bytes mask y acc) ↔
      (∃ j, mask.testBit j = true ∧ z = (y + j) * step) ∨ z ∈ ulistToList acc := by
  induction bytes generalizing mask y acc with
  | zero =>
    have hm0 : mask = 0 := by simp at hmk; omega
    subst hm0
    simp [maskToUList8]
  | succ bytes ih =>
    unfold maskToUList8
    dsimp only
    rw [bool_rec_eq]
    by_cases h0 : Nat.beq mask 0 = true
    · have hm0 : mask = 0 := Nat.eq_of_beq_eq_true h0
      subst hm0; simp [Nat.beq_refl]
    · rw [if_neg h0, bindN_eq, bindN_eq, bindN_eq, bool_rec_eq]
      have hb_lt : Nat.land mask 255 < 256 := by
        rw [show Nat.land mask 255 = mask % 2 ^ 8 from land_pow_lit rfl]
        exact Nat.mod_lt mask (by decide)
      have hm2_lt : Nat.shiftRight mask 8 < 2 ^ (8 * bytes) := by
        rw [shiftRight_eq_div]
        apply Nat.div_lt_of_lt_mul
        have hpow : 2 ^ 8 * 2 ^ (8 * bytes) = 2 ^ (8 * (bytes + 1)) := by
          rw [← Nat.pow_add]; congr 1; omega
        exact hpow ▸ hmk
      have hrec : ∀ acc',
          z ∈ ulistToList (maskToUList8 step bytes (Nat.shiftRight mask 8) (Nat.add y 8) acc') ↔
            (∃ j, (Nat.shiftRight mask 8).testBit j = true ∧ z = (y + 8 + j) * step) ∨ z ∈ ulistToList acc' :=
        fun acc' => ih (Nat.shiftRight mask 8) (Nat.add y 8) acc' hm2_lt
      change z ∈ ulistToList (if Nat.beq (Nat.land mask 255) 0 = true
        then maskToUList8 step bytes (Nat.shiftRight mask 8) (Nat.add y 8) acc
        else maskToUList8 step bytes (Nat.shiftRight mask 8) (Nat.add y 8) (pushByte step y (Nat.land mask 255) acc)) ↔ _
      have hstep : z ∈ ulistToList (if Nat.beq (Nat.land mask 255) 0 = true
        then maskToUList8 step bytes (Nat.shiftRight mask 8) (Nat.add y 8) acc
        else maskToUList8 step bytes (Nat.shiftRight mask 8) (Nat.add y 8) (pushByte step y (Nat.land mask 255) acc)) ↔
          (∃ j, (Nat.shiftRight mask 8).testBit j = true ∧ z = (y + 8 + j) * step) ∨
          (∃ j < 8, (Nat.land mask 255).testBit j = true ∧ z = (y + j) * step) ∨
          z ∈ ulistToList acc := by
        by_cases hb0 : Nat.beq (Nat.land mask 255) 0 = true
        · rw [if_pos hb0, hrec acc]
          have hbz : Nat.land mask 255 = 0 := Nat.eq_of_beq_eq_true hb0
          rw [hbz]; simp
        · rw [if_neg hb0, hrec _, pushByte_mem hb_lt]
      rw [hstep]
      constructor
      · intro h
        rcases h with ⟨j, ht, rfl⟩ | ⟨j, hj, ht, rfl⟩ | hacc
        · refine Or.inl ⟨8 + j, ?_, by congr 1; omega⟩
          rw [testBit_split8, if_neg (by omega), show 8 + j - 8 = j by omega]; exact ht
        · refine Or.inl ⟨j, ?_, rfl⟩
          rw [testBit_split8, if_pos hj]; exact ht
        · exact Or.inr hacc
      · intro h
        rcases h with ⟨j, ht, rfl⟩ | hacc
        · rw [testBit_split8] at ht
          by_cases hj : j < 8
          · rw [if_pos hj] at ht; exact Or.inr (Or.inl ⟨j, hj, ht, rfl⟩)
          · rw [if_neg hj] at ht
            exact Or.inl ⟨j - 8, ht, by congr 1; omega⟩
        · exact Or.inr (Or.inr hacc)

theorem maskToYChunk_mem {step mask : Nat} (hmk : mask < 2 ^ 56) (z : Nat) :
    z ∈ nchunkToList (maskToYChunk step mask) ↔ ∃ j, mask.testBit j = true ∧ z = j * step := by
  unfold maskToYChunk
  rw [ulistToNChunk_toList, maskToUList8_mem step 7 mask 0 .nil hmk z]
  simp [ulistToList]

def lorChunk (f : Nat → Nat) (ch : NChunk) : Nat :=
  NChunk.rec
    0
    (fun x0 => f x0)
    (fun x0 x1 => Nat.lor (f x0) (f x1))
    (fun x0 x1 x2 => Nat.lor (f x0) (Nat.lor (f x1) (f x2)))
    (fun x0 x1 x2 x3 => Nat.lor (f x0) (Nat.lor (f x1) (Nat.lor (f x2) (f x3))))
    (fun x0 x1 x2 x3 x4 => Nat.lor (f x0) (Nat.lor (f x1) (Nat.lor (f x2) (Nat.lor (f x3) (f x4)))))
    (fun x0 x1 x2 x3 x4 x5 => Nat.lor (f x0) (Nat.lor (f x1) (Nat.lor (f x2) (Nat.lor (f x3) (Nat.lor (f x4) (f x5))))))
    (fun x0 x1 x2 x3 x4 x5 x6 => Nat.lor (f x0) (Nat.lor (f x1) (Nat.lor (f x2) (Nat.lor (f x3) (Nat.lor (f x4) (Nat.lor (f x5) (f x6)))))))
    (fun x0 x1 x2 x3 x4 x5 x6 x7 _ rec =>
      Nat.lor (f x0) (Nat.lor (f x1) (Nat.lor (f x2) (Nat.lor (f x3)
      (Nat.lor (f x4) (Nat.lor (f x5) (Nat.lor (f x6) (Nat.lor (f x7) rec))))))))
    ch

theorem nat_lor_testBit (a b k : Nat) :
    (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) := by
  change (a ||| b).testBit k = _; exact Nat.testBit_or a b k

theorem nat_lor_lt {a b B : Nat} (ha : a < 2 ^ B) (hb : b < 2 ^ B) :
    Nat.lor a b < 2 ^ B := Nat.or_lt_two_pow ha hb

theorem lorChunk_testBit (f : Nat → Nat) (ch : NChunk) (k : Nat) :
    (lorChunk f ch).testBit k = true ↔ ∃ x ∈ nchunkToList ch, (f x).testBit k = true := by
  induction ch with
  | nil => simp [lorChunk, nchunkToList]
  | c1 x0 => simp [lorChunk, nchunkToList]
  | c2 x0 x1 => simp [lorChunk, nchunkToList, nat_lor_testBit]
  | c3 x0 x1 x2 => simp [lorChunk, nchunkToList, nat_lor_testBit]
  | c4 x0 x1 x2 x3 => simp [lorChunk, nchunkToList, nat_lor_testBit]
  | c5 x0 x1 x2 x3 x4 => simp [lorChunk, nchunkToList, nat_lor_testBit]
  | c6 x0 x1 x2 x3 x4 x5 => simp [lorChunk, nchunkToList, nat_lor_testBit]
  | c7 x0 x1 x2 x3 x4 x5 x6 => simp [lorChunk, nchunkToList, nat_lor_testBit]
  | c8 x0 x1 x2 x3 x4 x5 x6 x7 r ih =>
    change (Nat.lor (f x0) (Nat.lor (f x1) (Nat.lor (f x2) (Nat.lor (f x3)
      (Nat.lor (f x4) (Nat.lor (f x5) (Nat.lor (f x6) (Nat.lor (f x7) (lorChunk f r))))))))).testBit k = true ↔ _
    simp only [nchunkToList, nat_lor_testBit, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, ih]

theorem lorChunk_lt (f : Nat → Nat) (ch : NChunk) (B : Nat)
    (hf : ∀ x ∈ nchunkToList ch, f x < 2 ^ B) : lorChunk f ch < 2 ^ B := by
  induction ch with
  | nil => exact Nat.two_pow_pos B
  | c1 x0 => exact hf x0 (by simp [nchunkToList])
  | c2 x0 x1 => exact nat_lor_lt (hf x0 (by simp [nchunkToList])) (hf x1 (by simp [nchunkToList]))
  | c3 x0 x1 x2 =>
    exact nat_lor_lt (hf x0 (by simp [nchunkToList])) (nat_lor_lt (hf x1 (by simp [nchunkToList])) (hf x2 (by simp [nchunkToList])))
  | c4 x0 x1 x2 x3 =>
    exact nat_lor_lt (hf x0 (by simp [nchunkToList])) (nat_lor_lt (hf x1 (by simp [nchunkToList]))
      (nat_lor_lt (hf x2 (by simp [nchunkToList])) (hf x3 (by simp [nchunkToList]))))
  | c5 x0 x1 x2 x3 x4 =>
    exact nat_lor_lt (hf x0 (by simp [nchunkToList])) (nat_lor_lt (hf x1 (by simp [nchunkToList]))
      (nat_lor_lt (hf x2 (by simp [nchunkToList])) (nat_lor_lt (hf x3 (by simp [nchunkToList])) (hf x4 (by simp [nchunkToList])))))
  | c6 x0 x1 x2 x3 x4 x5 =>
    exact nat_lor_lt (hf x0 (by simp [nchunkToList])) (nat_lor_lt (hf x1 (by simp [nchunkToList]))
      (nat_lor_lt (hf x2 (by simp [nchunkToList])) (nat_lor_lt (hf x3 (by simp [nchunkToList]))
      (nat_lor_lt (hf x4 (by simp [nchunkToList])) (hf x5 (by simp [nchunkToList]))))))
  | c7 x0 x1 x2 x3 x4 x5 x6 =>
    exact nat_lor_lt (hf x0 (by simp [nchunkToList])) (nat_lor_lt (hf x1 (by simp [nchunkToList]))
      (nat_lor_lt (hf x2 (by simp [nchunkToList])) (nat_lor_lt (hf x3 (by simp [nchunkToList]))
      (nat_lor_lt (hf x4 (by simp [nchunkToList])) (nat_lor_lt (hf x5 (by simp [nchunkToList])) (hf x6 (by simp [nchunkToList])))))))
  | c8 x0 x1 x2 x3 x4 x5 x6 x7 r ih =>
    exact nat_lor_lt (hf x0 (by simp [nchunkToList])) (nat_lor_lt (hf x1 (by simp [nchunkToList]))
      (nat_lor_lt (hf x2 (by simp [nchunkToList])) (nat_lor_lt (hf x3 (by simp [nchunkToList]))
      (nat_lor_lt (hf x4 (by simp [nchunkToList])) (nat_lor_lt (hf x5 (by simp [nchunkToList]))
      (nat_lor_lt (hf x6 (by simp [nchunkToList])) (nat_lor_lt (hf x7 (by simp [nchunkToList]))
        (ih (fun x hx => hf x (by simp [nchunkToList, hx]))))))))))

theorem shiftLeft1_testBit (a k : Nat) :
    (Nat.shiftLeft 1 a).testBit k = decide (a = k) := by
  rw [shiftLeft_eq_mul, Nat.one_mul, Nat.testBit_two_pow]

theorem shiftLeft1_lt {a B : Nat} (h : a < B) :
    Nat.shiftLeft 1 a < 2 ^ B := by
  rw [shiftLeft_eq_mul, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) h

def poolCap (m : Nat) : Nat := if m = 2 then 2 else if m = 6 then 14 else 55

theorem classOf_lt_poolCap {m ti : Nat} (hm : m = 2 ∨ m = 6 ∨ m = 20) (hti : ti < 121) :
    classOf m (tagTab.get ti) < poolCap m := by
  have hm_mem : m ∈ ([2, 6, 20] : List Nat) := by rcases hm with rfl | rfl | rfl <;> simp
  have h1 := List.all_eq_true.mp poolChunk_check m hm_mem
  have h2 := (Bool.and_eq_true _ _ |>.mp h1).1
  have h3 := List.all_eq_true.mp h2 ti (List.mem_range.mpr hti)
  have hlt := Nat.blt_eq.mp (Bool.and_eq_true _ _ |>.mp h3).1
  rcases hm with rfl | rfl | rfl <;> simpa [poolCap] using hlt

theorem mem_poolChunk_iff {m cls ti : Nat} (hm : m = 2 ∨ m = 6 ∨ m = 20) (hc : cls < poolCap m) :
    ti ∈ nchunkToList (poolChunk m cls) ↔ ti < 121 ∧ classOf m (tagTab.get ti) = cls := by
  have hm_mem : m ∈ ([2, 6, 20] : List Nat) := by rcases hm with rfl | rfl | rfl <;> simp
  have h1 := List.all_eq_true.mp poolChunk_check m hm_mem
  have hcap : (if (m == 2) = true then 2 else if (m == 6) = true then 14 else 55) = poolCap m := by
    rcases hm with rfl | rfl | rfl <;> rfl
  constructor
  · intro hmem
    have h2 := (Bool.and_eq_true _ _ |>.mp h1).2
    have h3 := List.all_eq_true.mp h2 cls (List.mem_range.mpr (hcap ▸ hc))
    have h4 := List.all_eq_true.mp h3 ti hmem
    exact ⟨Nat.blt_eq.mp (Bool.and_eq_true _ _ |>.mp h4).1,
           Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h4).2⟩
  · rintro ⟨hti, hcls⟩
    have h2 := (Bool.and_eq_true _ _ |>.mp h1).1
    have h3 := List.all_eq_true.mp h2 ti (List.mem_range.mpr hti)
    have hcont := (Bool.and_eq_true _ _ |>.mp h3).2
    rw [hcls] at hcont
    exact List.contains_iff_mem.mp hcont

theorem mem_pool_iff {m cls : Nat} (hm : m = 2 ∨ m = 6 ∨ m = 20) (hc : cls < poolCap m) (t : Tag) :
    t ∈ pool m cls ↔ ∃ ti ∈ nchunkToList (poolChunk m cls), tagTab.get ti = t := by
  unfold pool
  rw [List.mem_filter, tags_eq_range_map, List.mem_map]
  constructor
  · rintro ⟨⟨ti, hti_mem, hti_eq⟩, hcls⟩
    have hti : ti < 121 := List.mem_range.mp hti_mem
    have htag : tagTab.get ti = t := by rw [tagTab_get ti hti]; exact hti_eq
    refine ⟨ti, (mem_poolChunk_iff hm hc).mpr ⟨hti, ?_⟩, htag⟩
    rw [htag]; exact Nat.eq_of_beq_eq_true hcls
  · rintro ⟨ti, hmem, rfl⟩
    obtain ⟨hti, hcls⟩ := (mem_poolChunk_iff hm hc).mp hmem
    exact ⟨⟨ti, List.mem_range.mpr hti, (tagTab_get ti hti).symm⟩, by rw [hcls]; exact Nat.beq_refl _⟩

theorem maxN_eq_max (a b : Nat) : maxN a b = max a b := by
  unfold maxN; rw [bool_rec_eq]
  by_cases h : Nat.ble a b = true
  · have hle : a ≤ b := Nat.le_of_ble_eq_true h
    rw [if_pos h, Nat.max_eq_right hle]
  · have hgt : b < a := by
      have := Nat.not_le.mp (fun hle => h (Nat.ble_eq_true_of_le hle)); exact this
    rw [if_neg h, Nat.max_eq_left (Nat.le_of_lt hgt)]

theorem peak_eq_max (a b : Nat) : peak a b = max a b := by
  unfold peak; change (a - b) + b = max a b; omega

theorem add_sub_eq_max (a b : Nat) : Nat.add a (Nat.sub b a) = max a b := by
  change a + (b - a) = max a b; omega

theorem add_sub_max (a b : Nat) : a + (b - a) = max a b := by omega

theorem largest_nil {α : Type} (f : α → Nat) :
    largest ([] : List α) f = 0 := rfl

theorem largest_cons {α : Type} (a : α) (as : List α) (f : α → Nat) :
    largest (a :: as) f = max (f a) (largest as f) := by
  unfold largest; rw [List.foldr_cons, peak_eq_max]

theorem largest_le_iff {α : Type} {xs : List α} {f : α → Nat} {B : Nat} :
    largest xs f ≤ B ↔ ∀ x ∈ xs, f x ≤ B := by
  induction xs with
  | nil => simp [largest]
  | cons a as ih =>
    rw [largest_cons, Nat.max_le, ih]
    simp only [List.mem_cons, forall_eq_or_imp]

theorem largest_lt_of_lt {α : Type} {xs : List α} {f : α → Nat} {B : Nat}
    (hB : 0 < B) (hf : ∀ x ∈ xs, f x < B) : largest xs f < B := by
  induction xs with
  | nil => exact hB
  | cons a as ih =>
    rw [largest_cons]
    exact Nat.max_lt.mpr ⟨hf a (by simp), ih (fun x hx => hf x (by simp [hx]))⟩

theorem largest_eq_of_iff {α β : Type} {xs : List α} {ys : List β} {f : α → Nat} {g : β → Nat}
    (h1 : ∀ x ∈ xs, ∃ y ∈ ys, f x = g y) (h2 : ∀ y ∈ ys, ∃ x ∈ xs, g y = f x) :
    largest xs f = largest ys g := by
  apply Nat.le_antisymm
  · exact largest_le_iff.mpr fun x hx => by
      obtain ⟨y, hy, heq⟩ := h1 x hx; rw [heq]; exact below_largest hy g
  · exact largest_le_iff.mpr fun y hy => by
      obtain ⟨x, hx, heq⟩ := h2 y hy; rw [heq]; exact below_largest hx f

theorem merge_eq_largest (ts : List Tag) (f : Tag → Nat) :
    ShrincsGolfCandidate.M_69c5c9e117fe512c.AggregateFlow.merge ts f = largest ts f := rfl

theorem maxYChunk_eq (q : Stage) (z slot kc : Nat) (ch : NChunk) :
    maxYChunk q z slot kc ch = largest (nchunkToList ch) (fun y => priceAtIdx q z slot (Nat.add y kc)) := by
  induction ch with
  | nil => rfl
  | c1 x0 => simp [maxYChunk, nchunkToList, largest_cons, largest_nil]
  | c2 x0 x1 => simp [maxYChunk, nchunkToList, largest_cons, largest_nil, add_sub_max]
  | c3 x0 x1 x2 => simp [maxYChunk, nchunkToList, largest_cons, largest_nil, add_sub_max]
  | c4 x0 x1 x2 x3 => simp [maxYChunk, nchunkToList, largest_cons, largest_nil, add_sub_max]
  | c5 x0 x1 x2 x3 x4 => simp [maxYChunk, nchunkToList, largest_cons, largest_nil, add_sub_max]
  | c6 x0 x1 x2 x3 x4 x5 => simp [maxYChunk, nchunkToList, largest_cons, largest_nil, add_sub_max]
  | c7 x0 x1 x2 x3 x4 x5 x6 => simp [maxYChunk, nchunkToList, largest_cons, largest_nil, add_sub_max]
  | c8 x0 x1 x2 x3 x4 x5 x6 x7 r ih =>
    change Nat.add (priceAtIdx q z slot (Nat.add x0 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add x1 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add x2 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add x3 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add x4 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add x5 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add x6 kc)) (Nat.sub
      (Nat.add (priceAtIdx q z slot (Nat.add x7 kc)) (Nat.sub
        (maxYChunk q z slot kc r) (priceAtIdx q z slot (Nat.add x7 kc))))
        (priceAtIdx q z slot (Nat.add x6 kc))))
        (priceAtIdx q z slot (Nat.add x5 kc))))
        (priceAtIdx q z slot (Nat.add x4 kc))))
        (priceAtIdx q z slot (Nat.add x3 kc))))
        (priceAtIdx q z slot (Nat.add x2 kc))))
        (priceAtIdx q z slot (Nat.add x1 kc))))
        (priceAtIdx q z slot (Nat.add x0 kc))) = _
    simp only [nchunkToList, largest_cons, add_sub_eq_max, ih]

theorem gPriceMask_lt {q : Stage} {z slot step kc mask : Nat} (hz : z < 2048) :
    gPriceMask q z slot step kc mask < 2 ^ 587 := by
  unfold gPriceMask; rw [bool_rec_eq]; split
  · exact Nat.two_pow_pos 587
  · rw [maxYChunk_eq]; exact largest_lt_of_lt (Nat.two_pow_pos 587) (fun _ _ => priceAtIdx_lt hz)

theorem gPrice_lt {q : Stage} {z : Nat} (hz : z < 2048)
    (late d_inc : Bool) (i_row m cls p step kc : Nat) :
    gPrice q z late d_inc i_row m cls p step kc < 2 ^ 587 := by
  unfold gPrice; rw [bool_rec_eq]; split
  · simp only [bindN_eq, maxN_eq_max]
    exact Nat.max_lt.mpr ⟨gPriceMask_lt hz, gPriceMask_lt hz⟩
  · rw [bindN_eq, nat_add_eq, Nat.zero_add]; exact gPriceMask_lt hz

theorem tagMeta_specs {ti : Nat} (hti : ti < 121) :
    let t := tagTab.get ti
    let tm := tagMeta ti
    let u := firstTwo t
    let sh := decide (t.length < 4)
    let g := if sh then 0 else costly t 2
    Nat.land tm 255 = u + (if sh then 8 else 0) + (g <<< 4) ∧
    Nat.land tm 7 = u ∧
    Nat.beq (Nat.land (Nat.shiftRight tm 3) 1) 1 = sh ∧
    Nat.land (Nat.shiftRight tm 4) 15 = g ∧
    Nat.beq (Nat.land (Nat.shiftRight tm 8) 1) 1 = (t.head? != some 0) ∧
    Nat.land (Nat.shiftRight tm 9) 63 = tagPrefixIdx ti ∧
    tagClass 20 ti = classOf 20 t ∧
    tagClass 6 ti = classOf 6 t ∧
    tagClass 2 ti = classOf 2 t ∧
    u < 7 ∧ g < 10 := by
  have h := List.all_eq_true.mp tagMeta_check ti (List.mem_range.mpr hti)
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1.1.1.1,
         Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1.1.1.2,
         eq_of_beq h.1.1.1.1.1.1.1.1.2,
         Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1.2,
         eq_of_beq h.1.1.1.1.1.1.2,
         Nat.eq_of_beq_eq_true h.1.1.1.1.1.2,
         Nat.eq_of_beq_eq_true h.1.1.1.1.2,
         Nat.eq_of_beq_eq_true h.1.1.1.2,
         Nat.eq_of_beq_eq_true h.1.1.2,
         Nat.blt_eq.mp h.1.2,
         Nat.blt_eq.mp h.2⟩

theorem relPair_optCode_eq (q : Stage) (z i_row : Nat) (late clear : Bool) {ti : Nat} (hti : ti < 121) (r : Nat) :
    let tm := tagMeta ti
    let u  := Nat.land tm 7
    let sh := Nat.beq (Nat.land (Nat.shiftRight tm 3) 1) 1
    let g  := Nat.land (Nat.shiftRight tm 4) 15
    let lc := Bool.rec (Bool.rec (Bool.rec (Nat.add g 1) 11 sh) 11 clear) 0 late
    relPair q z (Nat.add i_row u) lc r = resources q.b z late (tagTab.get ti) i_row r clear := by
  have hs := tagMeta_specs hti
  obtain ⟨_, hu, hsh, hg, _, _, _, _, _, _, hg10⟩ := hs
  dsimp only
  rw [hu, hsh, hg]
  unfold relPair resources AggregateFalling.limit
  cases late with
  | true =>
    simp only [bool_rec_eq, if_true, Nat.beq_refl]
  | false =>
    cases clear with
    | true =>
      have hlen : ((tagTab.get ti).take 2).length < 4 := by
        have := List.length_take_le 2 (tagTab.get ti); omega
      simp only [Bool.false_eq_true, if_true, if_false, hlen,
                 show Nat.beq 11 0 = false from rfl, show Nat.beq 11 11 = true from rfl]
    | false =>
      by_cases hlt : (tagTab.get ti).length < 4
      · simp only [Bool.false_eq_true, if_false, if_true, decide_eq_true hlt, hlt]
        rfl
      · have hdec : decide ((tagTab.get ti).length < 4) = false := decide_eq_false hlt
        rw [hdec] at hg10 ⊢
        simp only [Bool.false_eq_true, if_false, hlt] at hg10 ⊢
        have hb0 : Nat.beq (Nat.add (costly (tagTab.get ti) 2) 1) 0 = false :=
          Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; change costly (tagTab.get ti) 2 + 1 = 0 at this; omega)
        have hb11 : Nat.beq (Nat.add (costly (tagTab.get ti) 2) 1) 11 = false :=
          Bool.eq_false_iff.mpr (fun h => by have := Nat.eq_of_beq_eq_true h; change costly (tagTab.get ti) 2 + 1 = 11 at this; omega)
        change release q.b z _ (Bool.rec (Bool.rec (some (Nat.sub (Nat.add (costly (tagTab.get ti) 2) 1) 1)) none
          (Nat.beq (Nat.add (costly (tagTab.get ti) 2) 1) 11)) (some 0)
          (Nat.beq (Nat.add (costly (tagTab.get ti) 2) 1) 0)) r = _
        rw [hb0, hb11]
        have hsub : Nat.sub (Nat.add (costly (tagTab.get ti) 2) 1) 1 = costly (tagTab.get ti) 2 := by
          change costly (tagTab.get ti) 2 + 1 - 1 = _; omega
        change release q.b z _ (some (Nat.sub (Nat.add (costly (tagTab.get ti) 2) 1) 1)) r = _
        rw [hsub]

theorem eStockPair_eq (q : Stage) (z i_row : Nat) (late : Bool) {ti : Nat} (hti : ti < 121) (r : Nat) (clear : Bool) :
    let ugs0 := Nat.land (tagMeta ti) 255
    let ugs  := Bool.rec ugs0 (Nat.land ugs0 15) late
    eStockPair q z i_row late ugs r clear = resources q.b z late (tagTab.get ti) i_row r clear := by
  have hs := tagMeta_specs hti
  obtain ⟨hugs, hu, hsh, hg, _, _, _, _, _, hu7, hg10⟩ := hs
  dsimp only
  have hu_eq : Nat.land (Bool.rec (Nat.land (tagMeta ti) 255) (Nat.land (Nat.land (tagMeta ti) 255) 15) late) 7 =
      Nat.land (tagMeta ti) 7 := by
    rw [hugs, bool_rec_eq]
    cases late
    · simp only [Bool.false_eq_true, if_false]
      rw [show Nat.land _ 7 = _ % 2 ^ 3 from land_pow_lit rfl, hu, Nat.shiftLeft_eq]
      by_cases hlt : (tagTab.get ti).length < 4 <;> simp [hlt] <;> omega
    · simp only [if_true]
      rw [show Nat.land _ 15 = _ % 2 ^ 4 from land_pow_lit rfl,
          show Nat.land _ 7 = _ % 2 ^ 3 from land_pow_lit rfl, hu, Nat.shiftLeft_eq]
      by_cases hlt : (tagTab.get ti).length < 4 <;> simp [hlt] <;> omega
  have hsh_eq : Nat.beq (Nat.land (Nat.shiftRight (Nat.land (tagMeta ti) 255) 3) 1) 1 =
      Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 3) 1) 1 := by
    rw [hugs, hsh, shiftRight_eq_div, show Nat.land _ 1 = _ % 2 ^ 1 from land_pow_lit rfl, Nat.shiftLeft_eq]
    by_cases hlt : (tagTab.get ti).length < 4
    · simp only [hlt, decide_true, if_true, Nat.add_zero]
      have h1 : (firstTwo (tagTab.get ti) + 8) / 8 % 2 = 1 := by omega
      change Nat.beq ((firstTwo (tagTab.get ti) + 8) / 8 % 2) 1 = true
      rw [h1]; rfl
    · simp only [hlt, decide_false, Bool.false_eq_true, if_false, Nat.add_zero]
      have h0 : (firstTwo (tagTab.get ti) + costly (tagTab.get ti) 2 * 16) / 8 % 2 = 0 := by omega
      change Nat.beq ((firstTwo (tagTab.get ti) + costly (tagTab.get ti) 2 * 16) / 8 % 2) 1 = false
      rw [h0]; rfl
  have hg_eq : Nat.shiftRight (Nat.land (tagMeta ti) 255) 4 = Nat.land (Nat.shiftRight (tagMeta ti) 4) 15 := by
    rw [hugs, hg, shiftRight_eq_div, Nat.shiftLeft_eq]
    by_cases hlt : (tagTab.get ti).length < 4 <;> simp [hlt] <;> omega
  unfold eStockPair
  rw [bindN_eq, bindN_eq, hu_eq]
  cases late with
  | true =>
    simpa [bool_rec_eq] using relPair_optCode_eq q z i_row true clear hti r
  | false =>
    dsimp only [bool_rec_eq]
    rw [hsh_eq, hg_eq]
    simpa [bool_rec_eq] using relPair_optCode_eq q z i_row false clear hti r

theorem maxStockExpLoop_eq (q : Stage) (z i_row r : Nat) (xs : UList) (m1 m2 : Nat) :
    maxStockExpLoop q z i_row r xs m1 m2 =
      (max m1 (largest (ulistToList xs) (fun code => (relPair q z (Nat.add i_row (Nat.div code 12)) (Nat.mod code 12) r).1)),
       max m2 (largest (ulistToList xs) (fun code => (relPair q z (Nat.add i_row (Nat.div code 12)) (Nat.mod code 12) r).2))) := by
  induction xs generalizing m1 m2 with
  | nil => simp [maxStockExpLoop, ulistToList, largest]
  | cons code rest ih =>
    change Prod.rec (motive := fun _ => Nat × Nat) (fun s1 s2 =>
      bindN (maxN m1 s1) fun a' => bindN (maxN m2 s2) fun b' =>
        maxStockExpLoop q z i_row r rest a' b')
      (relPair q z (Nat.add i_row (Nat.div code 12)) (Nat.mod code 12) r) = _
    simp only [bindN_eq, maxN_eq_max]
    rw [ih]
    simp only [ulistToList, largest_cons]
    congr 1 <;> rw [Nat.max_assoc]

theorem gStockPair_eq (q : Stage) (z : Nat) (late : Bool) (i_row m cls r : Nat) (clear : Bool)
    (hm : m = 2 ∨ m = 6 ∨ m = 20) (hc : cls < poolCap m) (Y : Cells) :
    gStockPair q z late i_row m cls r clear =
      (combine q.b z late q.f Y (pool m cls)).stock i_row r clear := by
  unfold gStockPair expUList
  rw [maxStockExpLoop_eq]
  simp only [Nat.zero_max]
  have hbit_lt : ∀ ti ∈ nchunkToList (poolChunk m cls),
      let tm := tagMeta ti
      let u := Nat.land tm 7
      let sh := Nat.beq (Nat.land (Nat.shiftRight tm 3) 1) 1
      let g := Nat.land (Nat.shiftRight tm 4) 15
      let lc := Bool.rec (Bool.rec (Bool.rec (Nat.add g 1) 11 sh) 11 clear) 0 late
      Nat.shiftLeft 1 (Nat.add (Nat.mul u 12) lc) < 2 ^ 88 := by
    intro ti hti_mem
    have hti : ti < 121 := ((mem_poolChunk_iff hm hc).mp hti_mem).1
    obtain ⟨_, hu, hsh, hg, _, _, _, _, _, hu7, hg10⟩ := tagMeta_specs hti
    dsimp only
    apply shiftLeft1_lt
    rw [hu, hsh, hg, nat_add_eq, nat_mul_eq]
    by_cases hlt : (tagTab.get ti).length < 4
    · simp only [hlt, decide_true, if_true] at hg10 ⊢
      cases late <;> cases clear <;> simp [bool_rec_eq] <;> omega
    · simp only [hlt, decide_false, Bool.false_eq_true, if_false] at hg10 ⊢
      cases late <;> cases clear <;> simp [bool_rec_eq] <;> omega
  have hmask_lt : expMaskOfChunk late clear (poolChunk m cls) < 2 ^ (8 * 11) := by
    exact lorChunk_lt _ (poolChunk m cls) 88 hbit_lt
  have hmem : ∀ code, code ∈ ulistToList (maskToUList8 1 11 (expMaskOfChunk late clear (poolChunk m cls)) 0 .nil) ↔
      ∃ ti ∈ nchunkToList (poolChunk m cls),
        let tm := tagMeta ti
        let u := Nat.land tm 7
        let sh := Nat.beq (Nat.land (Nat.shiftRight tm 3) 1) 1
        let g := Nat.land (Nat.shiftRight tm 4) 15
        let lc := Bool.rec (Bool.rec (Bool.rec (Nat.add g 1) 11 sh) 11 clear) 0 late
        Nat.add (Nat.mul u 12) lc = code := by
    intro code
    rw [maskToUList8_mem 1 11 _ 0 .nil hmask_lt code]
    simp only [ulistToList, List.not_mem_nil, or_false, Nat.zero_add, Nat.mul_one]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨ti, hti, htb⟩ := (lorChunk_testBit _ (poolChunk m cls) code).mp hj
      rw [shiftLeft1_testBit, decide_eq_true_eq] at htb
      exact ⟨ti, hti, htb⟩
    · rintro ⟨ti, hti, rfl⟩
      refine ⟨_, (lorChunk_testBit _ (poolChunk m cls) _).mpr ⟨ti, hti, ?_⟩, rfl⟩
      rw [shiftLeft1_testBit]; simp
  have hcode_rel : ∀ ti ∈ nchunkToList (poolChunk m cls),
      let tm := tagMeta ti
      let u := Nat.land tm 7
      let sh := Nat.beq (Nat.land (Nat.shiftRight tm 3) 1) 1
      let g := Nat.land (Nat.shiftRight tm 4) 15
      let lc := Bool.rec (Bool.rec (Bool.rec (Nat.add g 1) 11 sh) 11 clear) 0 late
      let code := Nat.add (Nat.mul u 12) lc
      relPair q z (Nat.add i_row (Nat.div code 12)) (Nat.mod code 12) r =
        resources q.b z late (tagTab.get ti) i_row r clear := by
    intro ti hti_mem
    have hti : ti < 121 := ((mem_poolChunk_iff hm hc).mp hti_mem).1
    obtain ⟨_, hu, hsh, hg, _, _, _, _, _, _, hg10⟩ := tagMeta_specs hti
    dsimp only
    set lc : Nat := Bool.rec (Bool.rec (Bool.rec (Nat.add (Nat.land (Nat.shiftRight (tagMeta ti) 4) 15) 1) 11
        (Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 3) 1) 1)) 11 clear) 0 late
    have hlc_lt : lc < 12 := by
      dsimp only [lc]; rw [hsh, hg]
      by_cases hlt : (tagTab.get ti).length < 4
      · simp only [hlt, decide_true, if_true] at hg10 ⊢
        cases late <;> cases clear <;> simp
      · simp only [hlt, decide_false, Bool.false_eq_true, if_false] at hg10 ⊢
        cases late <;> cases clear <;> simp <;> omega
    have hdiv : Nat.div (Nat.add (Nat.mul (Nat.land (tagMeta ti) 7) 12) lc) 12 = Nat.land (tagMeta ti) 7 := by
      change (Nat.land (tagMeta ti) 7 * 12 + lc) / 12 = _
      rw [Nat.mul_comm (Nat.land (tagMeta ti) 7) 12, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hlc_lt, Nat.add_zero]
    have hmod : Nat.mod (Nat.add (Nat.mul (Nat.land (tagMeta ti) 7) 12) lc) 12 = lc := by
      change (Nat.land (tagMeta ti) 7 * 12 + lc) % 12 = _
      rw [Nat.mul_comm (Nat.land (tagMeta ti) 7) 12, Nat.mul_add_mod, Nat.mod_eq_of_lt hlc_lt]
    rw [hdiv, hmod]
    exact relPair_optCode_eq q z i_row late clear hti r
  unfold combine; dsimp only; rw [merge_eq_largest, merge_eq_largest]
  congr 1
  · apply largest_eq_of_iff
    · intro code hcode
      obtain ⟨ti, hti, rfl⟩ := (hmem code).mp hcode
      exact ⟨tagTab.get ti, (mem_pool_iff hm hc _).mpr ⟨ti, hti, rfl⟩, congrArg Prod.fst (hcode_rel ti hti)⟩
    · intro t ht
      obtain ⟨ti, hti, rfl⟩ := (mem_pool_iff hm hc t).mp ht
      exact ⟨_, (hmem _).mpr ⟨ti, hti, rfl⟩, (congrArg Prod.fst (hcode_rel ti hti)).symm⟩
  · apply largest_eq_of_iff
    · intro code hcode
      obtain ⟨ti, hti, rfl⟩ := (hmem code).mp hcode
      exact ⟨tagTab.get ti, (mem_pool_iff hm hc _).mpr ⟨ti, hti, rfl⟩, congrArg Prod.snd (hcode_rel ti hti)⟩
    · intro t ht
      obtain ⟨ti, hti, rfl⟩ := (mem_pool_iff hm hc t).mp ht
      exact ⟨_, (hmem _).mpr ⟨ti, hti, rfl⟩, (congrArg Prod.snd (hcode_rel ti hti)).symm⟩

theorem gPriceMask_eq_largest (q : Stage) (z slot step kc mask : Nat) (hmk : mask < 2 ^ 56) :
    gPriceMask q z slot step kc mask =
      largest (nchunkToList (maskToYChunk step mask)) (fun y => priceAtIdx q z slot (Nat.add y kc)) := by
  unfold gPriceMask; rw [bool_rec_eq]
  by_cases h0 : Nat.beq mask 0 = true
  · rw [if_pos h0]
    have hm0 : mask = 0 := Nat.eq_of_beq_eq_true h0
    subst hm0
    have hnil : nchunkToList (maskToYChunk step 0) = [] := by
      cases hc : nchunkToList (maskToYChunk step 0) with
      | nil => rfl
      | cons a as =>
        have hmem : a ∈ nchunkToList (maskToYChunk step 0) := by rw [hc]; simp
        obtain ⟨j, hj, _⟩ := (maskToYChunk_mem (step := step) (by decide) a).mp hmem
        simp at hj
    rw [hnil]; rfl
  · rw [if_neg h0, maxYChunk_eq]

theorem gPrice_eq (q : Stage) (z : Nat) (late d_inc : Bool) {i_row m cls p kc : Nat}
    (hi : i_row < 8) (hm : m = 2 ∨ m = 6 ∨ m = 20) (hc : cls < poolCap m)
    (hp : p < 52) (hk : kc < 7) (hlen : (hitTab.get p).length ≠ 0)
    (hz0 : Nat.land (wordChunk q 0) 4294967295 = 0) (Y : Cells) :
    gPrice q z late d_inc i_row m cls p (if Nat.beq (hitTab.get p).length 1 then 7 else 3) kc =
      (combine q.b z late q.f Y (pool m cls)).cost d_inc i_row (hitTab.get p) kc := by
  set step := if Nat.beq (hitTab.get p).length 1 then 7 else 3
  have hobs : ∀ ti, ti < 121 →
      observation late d_inc i_row (tagTab.get ti) =
        (tagY late d_inc i_row ti, Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) 1) := by
    intro ti hti
    have h1 := tagY_eq late d_inc hi hti
    have h2 := (tagMeta_specs hti).2.2.2.2.1
    cases hobs_eq : observation late d_inc i_row (tagTab.get ti) with
    | mk ox oh =>
      rw [hobs_eq] at h1
      have hoh : oh = ((tagTab.get ti).head? != some 0) := by
        unfold observation at hobs_eq
        rw [bindN_eq, force_eq] at hobs_eq
        injection hobs_eq with _ h2'
        exact h2'.symm
      rw [h1, h2, hoh]
  have hrhs : (combine q.b z late q.f Y (pool m cls)).cost d_inc i_row (hitTab.get p) kc =
      largest (nchunkToList (poolChunk m cls)) (fun ti =>
        priceAtIdx q z (if Nat.ble 49 p && Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) 1 then Nat.add p 3 else p)
          (Nat.add (Nat.mul (tagY late d_inc i_row ti) step) kc)) := by
    unfold combine; dsimp only
    apply largest_eq_of_iff
    · intro ob hob
      have hob' := List.mem_eraseDups.mp hob
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hob'
      obtain ⟨ti, hti_mem, rfl⟩ := (mem_pool_iff hm hc t).mp ht
      have hti : ti < 121 := ((mem_poolChunk_iff hm hc).mp hti_mem).1
      refine ⟨ti, hti_mem, ?_⟩
      rw [← Access.request_ok, hobs ti hti, ← priceAtIdx_eq q z hp _ _ hk hlen hz0]
    · intro ti hti_mem
      have hti : ti < 121 := ((mem_poolChunk_iff hm hc).mp hti_mem).1
      have ht : tagTab.get ti ∈ pool m cls := (mem_pool_iff hm hc _).mpr ⟨ti, hti_mem, rfl⟩
      refine ⟨observation late d_inc i_row (tagTab.get ti),
              List.mem_eraseDups.mpr (List.mem_map_of_mem ht), ?_⟩
      rw [← Access.request_ok, hobs ti hti, ← priceAtIdx_eq q z hp _ _ hk hlen hz0]
  rw [hrhs]
  unfold gPrice; rw [bool_rec_eq]
  by_cases hp49 : Nat.ble 49 p = true
  · rw [if_pos hp49, bindN_eq, bindN_eq, bindN_eq, bindN_eq, maxN_eq_max]
    have hlt0 : obsYHMask late d_inc false i_row m cls < 2 ^ 56 := by
      apply lorChunk_lt; intro ti hti_mem
      have hti : ti < 121 := ((mem_poolChunk_iff hm hc).mp hti_mem).1
      rw [bool_rec_eq]; split
      · exact shiftLeft1_lt (tagY_lt late d_inc hi hti)
      · exact Nat.two_pow_pos 56
    have hlt1 : obsYHMask late d_inc true i_row m cls < 2 ^ 56 := by
      apply lorChunk_lt; intro ti hti_mem
      have hti : ti < 121 := ((mem_poolChunk_iff hm hc).mp hti_mem).1
      rw [bool_rec_eq]; split
      · exact shiftLeft1_lt (tagY_lt late d_inc hi hti)
      · exact Nat.two_pow_pos 56
    rw [gPriceMask_eq_largest _ _ _ _ _ _ hlt0, gPriceMask_eq_largest _ _ _ _ _ _ hlt1]
    have hm0_iff : ∀ y, y ∈ nchunkToList (maskToYChunk step (obsYHMask late d_inc false i_row m cls)) ↔
        ∃ ti ∈ nchunkToList (poolChunk m cls),
          Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) 1 = false ∧
          y = Nat.mul (tagY late d_inc i_row ti) step := by
      intro y
      rw [maskToYChunk_mem hlt0 y]
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨ti, hti, htb⟩ := (lorChunk_testBit _ (poolChunk m cls) j).mp hj
        rw [bool_rec_eq] at htb
        by_cases hhd : Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) 0 = true
        · rw [if_pos hhd, shiftLeft1_testBit, decide_eq_true_eq] at htb
          have hhd0 := Nat.eq_of_beq_eq_true hhd
          exact ⟨ti, hti, by rw [hhd0]; rfl, by rw [← htb]; rfl⟩
        · rw [if_neg hhd] at htb; simp at htb
      · rintro ⟨ti, hti, hhd, rfl⟩
        have hhd0 : Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) 0 = true := by
          have hl : Nat.land (Nat.shiftRight (tagMeta ti) 8) 1 < 2 := by
            rw [show Nat.land _ 1 = _ % 2 ^ 1 from land_pow_lit rfl]; exact Nat.mod_lt _ (by decide)
          have hne : Nat.land (Nat.shiftRight (tagMeta ti) 8) 1 ≠ 1 :=
            fun he => by rw [he] at hhd; cases hhd
          have hz : Nat.land (Nat.shiftRight (tagMeta ti) 8) 1 = 0 := by omega
          rw [hz]; rfl
        refine ⟨tagY late d_inc i_row ti, (lorChunk_testBit _ (poolChunk m cls) _).mpr ⟨ti, hti, ?_⟩, rfl⟩
        rw [bool_rec_eq, if_pos hhd0, shiftLeft1_testBit]; simp [tagY]
    have hm1_iff : ∀ y, y ∈ nchunkToList (maskToYChunk step (obsYHMask late d_inc true i_row m cls)) ↔
        ∃ ti ∈ nchunkToList (poolChunk m cls),
          Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) 1 = true ∧
          y = Nat.mul (tagY late d_inc i_row ti) step := by
      intro y
      rw [maskToYChunk_mem hlt1 y]
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨ti, hti, htb⟩ := (lorChunk_testBit _ (poolChunk m cls) j).mp hj
        rw [bool_rec_eq] at htb
        by_cases hhd : Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) 1 = true
        · rw [if_pos hhd, shiftLeft1_testBit, decide_eq_true_eq] at htb
          exact ⟨ti, hti, hhd, by rw [← htb]; rfl⟩
        · rw [if_neg hhd] at htb; simp at htb
      · rintro ⟨ti, hti, hhd, rfl⟩
        refine ⟨tagY late d_inc i_row ti, (lorChunk_testBit _ (poolChunk m cls) _).mpr ⟨ti, hti, ?_⟩, rfl⟩
        rw [bool_rec_eq, if_pos hhd, shiftLeft1_testBit]; simp [tagY]
    apply Nat.le_antisymm
    · apply Nat.max_le.mpr; constructor
      · exact largest_le_iff.mpr fun y hy => by
          obtain ⟨ti, hti, hhd, rfl⟩ := (hm0_iff y).mp hy
          have h := below_largest hti (fun ti =>
            priceAtIdx q z (if Nat.ble 49 p && Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) 1 then Nat.add p 3 else p)
              (Nat.add (Nat.mul (tagY late d_inc i_row ti) step) kc))
          have hslot_eq : (if Nat.ble 49 p && Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) 1 then Nat.add p 3 else p) = p := by
            rw [hp49, hhd]; rfl
          rwa [hslot_eq] at h
      · exact largest_le_iff.mpr fun y hy => by
          obtain ⟨ti, hti, hhd, rfl⟩ := (hm1_iff y).mp hy
          have h := below_largest hti (fun ti =>
            priceAtIdx q z (if Nat.ble 49 p && Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) 1 then Nat.add p 3 else p)
              (Nat.add (Nat.mul (tagY late d_inc i_row ti) step) kc))
          have hslot_eq : (if Nat.ble 49 p && Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) 1 then Nat.add p 3 else p) = Nat.add p 3 := by
            rw [hp49, hhd]; rfl
          rwa [hslot_eq] at h
    · exact largest_le_iff.mpr fun ti hti => by
        cases hhd : Nat.beq (Nat.land (Nat.shiftRight (tagMeta ti) 8) 1) 1
        · simp only [hp49, Bool.true_and, Bool.false_eq_true, if_false]
          exact Nat.le_trans (below_largest ((hm0_iff _).mpr ⟨ti, hti, hhd, rfl⟩)
            (fun y => priceAtIdx q z p (Nat.add y kc))) (Nat.le_max_left _ _)
        · simp only [hp49, Bool.true_and, if_true]
          exact Nat.le_trans (below_largest ((hm1_iff _).mpr ⟨ti, hti, hhd, rfl⟩)
            (fun y => priceAtIdx q z (Nat.add p 3) (Nat.add y kc))) (Nat.le_max_right _ _)
  · rw [if_neg hp49, bindN_eq, nat_add_eq, Nat.zero_add]
    have hp49f : Nat.ble 49 p = false := Bool.eq_false_iff.mpr hp49
    have hlt : obsYMask late d_inc i_row m cls < 2 ^ 56 := by
      apply lorChunk_lt; intro ti hti_mem
      have hti : ti < 121 := ((mem_poolChunk_iff hm hc).mp hti_mem).1
      exact shiftLeft1_lt (tagY_lt late d_inc hi hti)
    rw [gPriceMask_eq_largest _ _ _ _ _ _ hlt]
    apply largest_eq_of_iff
    · intro y hy
      obtain ⟨j, hj, rfl⟩ := (maskToYChunk_mem hlt y).mp hy
      obtain ⟨ti, hti, htb⟩ := (lorChunk_testBit _ (poolChunk m cls) j).mp hj
      rw [shiftLeft1_testBit, decide_eq_true_eq] at htb
      refine ⟨ti, hti, ?_⟩
      simp only [hp49f, Bool.false_and, Bool.false_eq_true, if_false]
      rw [← htb]; rfl
    · intro ti hti
      refine ⟨Nat.mul (tagY late d_inc i_row ti) step, (maskToYChunk_mem hlt _).mpr
        ⟨tagY late d_inc i_row ti, (lorChunk_testBit _ (poolChunk m cls) _).mpr ⟨ti, hti, ?_⟩, rfl⟩, ?_⟩
      · rw [shiftLeft1_testBit]; simp [tagY]
      · simp only [hp49f, Bool.false_and, Bool.false_eq_true, if_false]

theorem expandVal_mono {bits a b : Nat} (h : a ≤ b) :
    expandVal bits a ≤ expandVal bits b := by
  unfold expandVal; rw [bool_rec_eq, bool_rec_eq]
  by_cases ha0 : Nat.beq a 0 = true
  · rw [if_pos ha0]; exact Nat.zero_le _
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun he => ha0 (by rw [he]; rfl))
    have hb0 : Nat.beq b 0 = false := Bool.eq_false_iff.mpr (fun he => by have := Nat.eq_of_beq_eq_true he; omega)
    rw [if_neg ha0, if_neg (by rw [hb0]; exact Bool.false_ne_true)]
    rw [land_two_pow_sub_one, land_two_pow_sub_one]
    simp only [shiftLeft_eq_mul, shiftRight_eq_div, nat_add_eq, Nat.one_mul]
    have hdiv : a / 2 ^ bits ≤ b / 2 ^ bits := Nat.div_le_div_right h
    by_cases heq : a / 2 ^ bits = b / 2 ^ bits
    · rw [heq]
      have hmod : a % 2 ^ bits ≤ b % 2 ^ bits := by
        have ha_eq := Nat.div_add_mod a (2 ^ bits)
        have hb_eq := Nat.div_add_mod b (2 ^ bits)
        rw [heq] at ha_eq; omega
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hmod _)
    · have hlt : a / 2 ^ bits + 1 ≤ b / 2 ^ bits := by omega
      have hrem : a % 2 ^ bits < 2 ^ bits := Nat.mod_lt a (Nat.two_pow_pos bits)
      have h1 : (2 ^ bits + a % 2 ^ bits) * 2 ^ (a / 2 ^ bits) ≤ 2 ^ (bits + 1) * 2 ^ (a / 2 ^ bits) := by
        apply Nat.mul_le_mul_right
        rw [Nat.pow_succ, Nat.mul_two]; omega
      have h2 : 2 ^ (bits + 1) * 2 ^ (a / 2 ^ bits) = 2 ^ bits * 2 ^ (a / 2 ^ bits + 1) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      have h3 : 2 ^ bits * 2 ^ (a / 2 ^ bits + 1) ≤ (2 ^ bits + b % 2 ^ bits) * 2 ^ (b / 2 ^ bits) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right (by decide) hlt)
      exact Nat.le_trans h1 (h2 ▸ h3)

theorem expandVal_max (bits a b : Nat) :
    expandVal bits (max a b) = max (expandVal bits a) (expandVal bits b) := by
  by_cases h : a ≤ b
  · rw [Nat.max_eq_right h, Nat.max_eq_right (expandVal_mono h)]
  · have h' : b ≤ a := by omega
    rw [Nat.max_eq_left h', Nat.max_eq_left (expandVal_mono h')]

theorem expandVal_largest {α : Type} (bits : Nat) (xs : List α) (f : α → Nat) :
    expandVal bits (largest xs f) = largest xs (fun x => expandVal bits (f x)) := by
  induction xs with
  | nil => unfold largest expandVal; simp [bool_rec_eq]
  | cons a as ih =>
    rw [largest_cons, largest_cons, expandVal_max, ih]

def lane24 (u j : Nat) : Nat := Nat.land (Nat.shiftRight u (24 * j)) mask24

theorem lane24_lt (u j : Nat) : lane24 u j < 2 ^ 24 := by
  unfold lane24; rw [show mask24 = Nat.sub (Nat.shiftLeft 1 24) 1 from rfl, land_two_pow_sub_one]
  exact Nat.mod_lt _ (by decide)

theorem pack5_lane24 {m0 m1 m2 m3 m4 : Nat}
    (h0 : m0 < 2 ^ 24) (h1 : m1 < 2 ^ 24) (h2 : m2 < 2 ^ 24) (h3 : m3 < 2 ^ 24) (h4 : m4 < 2 ^ 24) :
    let w := Nat.add m0 (Nat.shiftLeft (Nat.add m1 (Nat.shiftLeft (Nat.add m2 (Nat.shiftLeft (Nat.add m3 (Nat.shiftLeft m4 24)) 24)) 24)) 24)
    lane24 w 0 = m0 ∧ lane24 w 1 = m1 ∧ lane24 w 2 = m2 ∧ lane24 w 3 = m3 ∧ lane24 w 4 = m4 := by
  have hhd : ∀ a b : Nat, a < 2 ^ 24 → (a + b * 2 ^ 24) % 2 ^ 24 = a := fun a b ha => by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have htl : ∀ a b : Nat, a < 2 ^ 24 → (a + b * 2 ^ 24) / 2 ^ 24 = b := fun a b ha => by
    rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt ha, Nat.zero_add]
  have hshift : ∀ x k : Nat, Nat.shiftRight x (24 * (k + 1)) = Nat.shiftRight (Nat.shiftRight x 24) (24 * k) := fun x k => by
    rw [shift_shift]; congr 1; omega
  have hsr24 : ∀ a b : Nat, a < 2 ^ 24 → Nat.shiftRight (Nat.add a (Nat.shiftLeft b 24)) 24 = b := fun a b ha => by
    rw [nat_add_eq, shiftLeft_eq_mul, shiftRight_eq_div]; exact htl a b ha
  have hl0 : ∀ a b : Nat, a < 2 ^ 24 → lane24 (Nat.add a (Nat.shiftLeft b 24)) 0 = a := fun a b ha => by
    unfold lane24; rw [show mask24 = Nat.sub (Nat.shiftLeft 1 24) 1 from rfl, land_two_pow_sub_one,
      shiftRight_eq_div, Nat.mul_zero, Nat.pow_zero, Nat.div_one, nat_add_eq, shiftLeft_eq_mul]
    exact hhd a b ha
  have hlS : ∀ a b k : Nat, a < 2 ^ 24 → lane24 (Nat.add a (Nat.shiftLeft b 24)) (k + 1) = lane24 b k := fun a b k ha => by
    unfold lane24; rw [hshift, hsr24 a b ha]
  refine ⟨hl0 _ _ h0, ?_, ?_, ?_, ?_⟩
  · rw [hlS _ _ 0 h0, hl0 _ _ h1]
  · rw [hlS _ _ 1 h0, hlS _ _ 0 h1, hl0 _ _ h2]
  · rw [hlS _ _ 2 h0, hlS _ _ 1 h1, hlS _ _ 0 h2, hl0 _ _ h3]
  · rw [hlS _ _ 3 h0, hlS _ _ 2 h1, hlS _ _ 1 h2, hlS _ _ 0 h3]
    unfold lane24; rw [show mask24 = Nat.sub (Nat.shiftLeft 1 24) 1 from rfl, land_two_pow_sub_one,
      shiftRight_eq_div, Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt h4]

theorem max5Rec_lane24 (u v : Nat) {j : Nat} (hj : j < 5) :
    lane24 (max5Rec u v) j = max (lane24 u j) (lane24 v j) := by
  unfold max5Rec
  have hlt : ∀ k, maxN (lane24 u k) (lane24 v k) < 2 ^ 24 := fun k => by
    rw [maxN_eq_max]; exact Nat.max_lt.mpr ⟨lane24_lt u k, lane24_lt v k⟩
  have h0 : Nat.land u mask24 = lane24 u 0 := by unfold lane24; rw [Nat.mul_zero, shiftRight_eq_div, Nat.pow_zero, Nat.div_one]
  have h0v : Nat.land v mask24 = lane24 v 0 := by unfold lane24; rw [Nat.mul_zero, shiftRight_eq_div, Nat.pow_zero, Nat.div_one]
  have hp := pack5_lane24 (hlt 0) (hlt 1) (hlt 2) (hlt 3) (hlt 4)
  dsimp only at hp
  rw [h0, h0v]
  interval_cases j
  · simpa [maxN_eq_max, lane24] using hp.1
  · simpa [maxN_eq_max, lane24] using hp.2.1
  · simpa [maxN_eq_max, lane24] using hp.2.2.1
  · simpa [maxN_eq_max, lane24] using hp.2.2.2.1
  · simpa [maxN_eq_max, lane24] using hp.2.2.2.2

theorem maxRecChunk_lane24 (r : Tab Nat) (a : Nat) (ch : NChunk) (acc : Nat) {j : Nat} (hj : j < 5) :
    lane24 (maxRecChunk r a ch acc) j =
      max (lane24 acc j) (largest (nchunkToList ch) (fun di => lane24 (recAtTag r a di) j)) := by
  have hm : ∀ u v, lane24 (max5Rec u v) j = max (lane24 u j) (lane24 v j) := fun u v => max5Rec_lane24 u v hj
  induction ch generalizing acc with
  | nil => simp [maxRecChunk, nchunkToList, largest_nil]
  | c1 d0 =>
    change lane24 (max5Rec acc (recAtTag r a d0)) j = _
    simp only [hm, nchunkToList, largest_cons, largest_nil, Nat.max_zero]
  | c2 d0 d1 =>
    change lane24 (bindN (max5Rec acc (recAtTag r a d0)) fun a1 => max5Rec a1 (recAtTag r a d1)) j = _
    simp only [bindN_eq, hm, nchunkToList, largest_cons, largest_nil, Nat.max_zero, Nat.max_assoc]
  | c3 d0 d1 d2 =>
    change lane24 (bindN (max5Rec acc (recAtTag r a d0)) fun a1 =>
      bindN (max5Rec a1 (recAtTag r a d1)) fun a2 => max5Rec a2 (recAtTag r a d2)) j = _
    simp only [bindN_eq, hm, nchunkToList, largest_cons, largest_nil, Nat.max_zero, Nat.max_assoc]
  | c4 d0 d1 d2 d3 =>
    change lane24 (bindN (max5Rec acc (recAtTag r a d0)) fun a1 =>
      bindN (max5Rec a1 (recAtTag r a d1)) fun a2 =>
      bindN (max5Rec a2 (recAtTag r a d2)) fun a3 => max5Rec a3 (recAtTag r a d3)) j = _
    simp only [bindN_eq, hm, nchunkToList, largest_cons, largest_nil, Nat.max_zero, Nat.max_assoc]
  | c5 d0 d1 d2 d3 d4 =>
    change lane24 (bindN (max5Rec acc (recAtTag r a d0)) fun a1 =>
      bindN (max5Rec a1 (recAtTag r a d1)) fun a2 =>
      bindN (max5Rec a2 (recAtTag r a d2)) fun a3 =>
      bindN (max5Rec a3 (recAtTag r a d3)) fun a4 => max5Rec a4 (recAtTag r a d4)) j = _
    simp only [bindN_eq, hm, nchunkToList, largest_cons, largest_nil, Nat.max_zero, Nat.max_assoc]
  | c6 d0 d1 d2 d3 d4 d5 =>
    change lane24 (bindN (max5Rec acc (recAtTag r a d0)) fun a1 =>
      bindN (max5Rec a1 (recAtTag r a d1)) fun a2 =>
      bindN (max5Rec a2 (recAtTag r a d2)) fun a3 =>
      bindN (max5Rec a3 (recAtTag r a d3)) fun a4 =>
      bindN (max5Rec a4 (recAtTag r a d4)) fun a5 => max5Rec a5 (recAtTag r a d5)) j = _
    simp only [bindN_eq, hm, nchunkToList, largest_cons, largest_nil, Nat.max_zero, Nat.max_assoc]
  | c7 d0 d1 d2 d3 d4 d5 d6 =>
    change lane24 (bindN (max5Rec acc (recAtTag r a d0)) fun a1 =>
      bindN (max5Rec a1 (recAtTag r a d1)) fun a2 =>
      bindN (max5Rec a2 (recAtTag r a d2)) fun a3 =>
      bindN (max5Rec a3 (recAtTag r a d3)) fun a4 =>
      bindN (max5Rec a4 (recAtTag r a d4)) fun a5 =>
      bindN (max5Rec a5 (recAtTag r a d5)) fun a6 => max5Rec a6 (recAtTag r a d6)) j = _
    simp only [bindN_eq, hm, nchunkToList, largest_cons, largest_nil, Nat.max_zero, Nat.max_assoc]
  | c8 d0 d1 d2 d3 d4 d5 d6 d7 rest ih =>
    change lane24 (bindN (max5Rec acc (recAtTag r a d0)) fun a1 =>
      bindN (max5Rec a1 (recAtTag r a d1)) fun a2 =>
      bindN (max5Rec a2 (recAtTag r a d2)) fun a3 =>
      bindN (max5Rec a3 (recAtTag r a d3)) fun a4 =>
      bindN (max5Rec a4 (recAtTag r a d4)) fun a5 =>
      bindN (max5Rec a5 (recAtTag r a d5)) fun a6 =>
      bindN (max5Rec a6 (recAtTag r a d6)) fun a7 =>
      bindN (max5Rec a7 (recAtTag r a d7)) fun a8 => maxRecChunk r a rest a8) j = _
    simp only [bindN_eq]
    rw [ih]
    simp only [hm, nchunkToList, largest_cons, Nat.max_assoc]

theorem caps_lane24_eq (bits u : Nat) (p : Slot) :
    caps (expandVal bits (Nat.land u mask24))
         (expandVal bits (Nat.land (Nat.shiftRight u 24) mask24))
         (expandVal bits (Nat.land (Nat.shiftRight u 48) mask24))
         (expandVal bits (Nat.land (Nat.shiftRight u 72) mask24))
         (expandVal bits (Nat.land (Nat.shiftRight u 96) mask24)) p =
      match p with
      | .fresh => expandVal bits (lane24 u 0)
      | .repaired => expandVal bits (lane24 u 1)
      | .broad => expandVal bits (lane24 u 2)
      | .compact => expandVal bits (lane24 u 3)
      | .clean => expandVal bits (lane24 u 4)
      | .first => 0 := by
  have h0 : Nat.land u mask24 = lane24 u 0 := by
    unfold lane24; rw [Nat.mul_zero, shiftRight_eq_div, Nat.pow_zero, Nat.div_one]
  cases p <;> simp [caps, lane24, h0]

theorem gRec_eq_after (bits : Nat) (rY : Tab Nat) (d : Bool) {n m cls k : Nat}
    (hm : m = 2 ∨ m = 6 ∨ m = 20) (hc : cls < poolCap m)
    (hne : ∃ ti0, ti0 ∈ nchunkToList (poolChunk m cls)) (hk : k < 16) :
    let u := gRec rY (Nat.add (Bool.rec 0 8 d) n) m cls k
    caps (expandVal bits (Nat.land u mask24))
         (expandVal bits (Nat.land (Nat.shiftRight u 24) mask24))
         (expandVal bits (Nat.land (Nat.shiftRight u 48) mask24))
         (expandVal bits (Nat.land (Nat.shiftRight u 72) mask24))
         (expandVal bits (Nat.land (Nat.shiftRight u 96) mask24)) =
      fun p => largest (following (pool m cls) k) (fun t => Digits.rows bits rY d t n p) := by
  have hfollow_iff : ∀ u, u ∈ following (pool m cls) k ↔
      ∃ ti ∈ nchunkToList (poolChunk m cls), update (tagTab.get ti) k = u := by
    intro u; unfold following imageOf; rw [bindN_eq, List.mem_eraseDups, List.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨ti, hti, rfl⟩ := (mem_pool_iff hm hc t).mp ht
      exact ⟨ti, hti, (collapse_ok _ k).symm⟩
    · rintro ⟨ti, hti, rfl⟩
      exact ⟨tagTab.get ti, (mem_pool_iff hm hc _).mpr ⟨ti, hti, rfl⟩, collapse_ok _ k⟩
  have hlane_row : ∀ ti, ti < 121 → ∀ p,
      Digits.rows bits rY d (tagTab.get ti) n p =
        match p with
        | .fresh => expandVal bits (lane24 (recAtTag rY (Nat.add (Bool.rec 0 8 d) n) ti) 0)
        | .repaired => expandVal bits (lane24 (recAtTag rY (Nat.add (Bool.rec 0 8 d) n) ti) 1)
        | .broad => expandVal bits (lane24 (recAtTag rY (Nat.add (Bool.rec 0 8 d) n) ti) 2)
        | .compact => expandVal bits (lane24 (recAtTag rY (Nat.add (Bool.rec 0 8 d) n) ti) 3)
        | .clean => expandVal bits (lane24 (recAtTag rY (Nat.add (Bool.rec 0 8 d) n) ti) 4)
        | .first => 0 := by
    intro ti hti p
    have h1 := recAtTag_eq bits rY d n hti
    dsimp only at h1
    rw [h1, caps_lane24_eq]
  dsimp only
  funext p
  unfold gRec; rw [bool_rec_eq]
  by_cases hk4 : Nat.ble 4 k = true
  · rw [if_pos hk4, nat_add_eq, Nat.zero_add]
    have hupd0 : ∀ ti, ti < 121 → update (tagTab.get ti) k = tagTab.get 0 := by
      intro ti hti
      rw [← dstTagIdxUpd_eq hti hk]; unfold dstTagIdxUpd; rw [bool_rec_eq, if_pos hk4]
    have hl0 : largest (following (pool m cls) k) (fun t => Digits.rows bits rY d t n p) =
        Digits.rows bits rY d (tagTab.get 0) n p := by
      obtain ⟨ti0, hti0⟩ := hne
      have hti0_lt : ti0 < 121 := ((mem_poolChunk_iff hm hc).mp hti0).1
      apply Nat.le_antisymm
      · exact largest_le_iff.mpr fun t ht => by
          obtain ⟨ti, hti_m, rfl⟩ := (hfollow_iff t).mp ht
          rw [hupd0 ti ((mem_poolChunk_iff hm hc).mp hti_m).1]
      · have h0mem : tagTab.get 0 ∈ following (pool m cls) k :=
          (hfollow_iff _).mpr ⟨ti0, hti0, hupd0 ti0 hti0_lt⟩
        exact below_largest h0mem (fun t => Digits.rows bits rY d t n p)
    rw [hl0, recAtTag_eq bits rY d n (by decide)]
  · rw [if_neg hk4]
    have hmk_lt : followMaskOfChunk k (poolChunk m cls) < 2 ^ (8 * 16) := by
      apply lorChunk_lt; intro ti hti_mem
      have hti : ti < 121 := ((mem_poolChunk_iff hm hc).mp hti_mem).1
      rw [(tagMeta_specs hti).2.2.2.2.2.1]
      exact shiftLeft1_lt (Nat.lt_trans (dstTagIdxUpd_lt hti hk) (by decide))
    have hfc_iff : ∀ di, di ∈ nchunkToList (followChunk m cls k) ↔
        ∃ ti ∈ nchunkToList (poolChunk m cls), dstTagIdxUpd k (tagPrefixIdx ti) = di := by
      intro di; unfold followChunk
      rw [ulistToNChunk_toList, maskToUList8_mem 1 16 _ 0 .nil hmk_lt di]
      simp only [ulistToList, List.not_mem_nil, or_false, Nat.zero_add, Nat.mul_one]
      constructor
      · rintro ⟨j, hj, rfl⟩
        obtain ⟨ti, hti, htb⟩ := (lorChunk_testBit _ (poolChunk m cls) di).mp hj
        have hti_lt : ti < 121 := ((mem_poolChunk_iff hm hc).mp hti).1
        rw [(tagMeta_specs hti_lt).2.2.2.2.2.1, shiftLeft1_testBit, decide_eq_true_eq] at htb
        exact ⟨ti, hti, htb⟩
      · rintro ⟨ti, hti, rfl⟩
        have hti_lt : ti < 121 := ((mem_poolChunk_iff hm hc).mp hti).1
        refine ⟨_, (lorChunk_testBit _ (poolChunk m cls) _).mpr ⟨ti, hti, ?_⟩, rfl⟩
        rw [(tagMeta_specs hti_lt).2.2.2.2.2.1, shiftLeft1_testBit]; simp
    have hlane_eq : ∀ j, j < 5 →
        expandVal bits (lane24 (maxRecChunk rY (Nat.add (Bool.rec 0 8 d) n) (followChunk m cls k) 0) j) =
          largest (followChunk m cls k |> nchunkToList) (fun di => expandVal bits (lane24 (recAtTag rY (Nat.add (Bool.rec 0 8 d) n) di) j)) := by
      intro j hj
      rw [maxRecChunk_lane24 _ _ _ _ hj]
      have hz : lane24 0 j = 0 := by unfold lane24; rw [shiftRight_eq_div, Nat.zero_div]; rfl
      rw [hz, Nat.zero_max, expandVal_largest]
    have hmatch_lane : ∀ j, j < 5 →
        largest (nchunkToList (followChunk m cls k)) (fun di => expandVal bits (lane24 (recAtTag rY (Nat.add (Bool.rec 0 8 d) n) di) j)) =
          largest (following (pool m cls) k) (fun t =>
            expandVal bits (lane24 (recAtTag rY (Nat.add (Bool.rec 0 8 d) n) (tagToIdx t)) j)) := by
      intro j _
      apply largest_eq_of_iff
      · intro di hdi
        obtain ⟨ti, hti, rfl⟩ := (hfc_iff di).mp hdi
        have hti_lt : ti < 121 := ((mem_poolChunk_iff hm hc).mp hti).1
        refine ⟨update (tagTab.get ti) k, (hfollow_iff _).mpr ⟨ti, hti, rfl⟩, ?_⟩
        rw [← dstTagIdxUpd_eq hti_lt hk, tagToIdx_tagTab_eq (dstTagIdxUpd_lt hti_lt hk)]
      · intro t ht
        obtain ⟨ti, hti, rfl⟩ := (hfollow_iff t).mp ht
        have hti_lt : ti < 121 := ((mem_poolChunk_iff hm hc).mp hti).1
        refine ⟨dstTagIdxUpd k (tagPrefixIdx ti), (hfc_iff _).mpr ⟨ti, hti, rfl⟩, ?_⟩
        rw [← dstTagIdxUpd_eq hti_lt hk, tagToIdx_tagTab_eq (dstTagIdxUpd_lt hti_lt hk)]
    have hrow_of_f : ∀ t ∈ following (pool m cls) k,
        tagToIdx t < 121 ∧ tagTab.get (tagToIdx t) = t := by
      intro t ht
      obtain ⟨ti, hti, rfl⟩ := (hfollow_iff t).mp ht
      have hti_lt : ti < 121 := ((mem_poolChunk_iff hm hc).mp hti).1
      rw [← dstTagIdxUpd_eq hti_lt hk, tagToIdx_tagTab_eq (dstTagIdxUpd_lt hti_lt hk)]
      exact ⟨dstTagIdxUpd_lt hti_lt hk, rfl⟩
    rw [caps_lane24_eq]
    cases p with
    | fresh =>
      rw [hlane_eq 0 (by decide), hmatch_lane 0 (by decide)]
      apply largest_eq_of_iff
      · intro t ht; refine ⟨t, ht, ?_⟩; have ⟨hlt, hget⟩ := hrow_of_f t ht; have := hlane_row (tagToIdx t) hlt .fresh; rw [hget] at this; exact this.symm
      · intro t ht; refine ⟨t, ht, ?_⟩; have ⟨hlt, hget⟩ := hrow_of_f t ht; have := hlane_row (tagToIdx t) hlt .fresh; rw [hget] at this; exact this
    | repaired =>
      rw [hlane_eq 1 (by decide), hmatch_lane 1 (by decide)]
      apply largest_eq_of_iff
      · intro t ht; refine ⟨t, ht, ?_⟩; have ⟨hlt, hget⟩ := hrow_of_f t ht; have := hlane_row (tagToIdx t) hlt .repaired; rw [hget] at this; exact this.symm
      · intro t ht; refine ⟨t, ht, ?_⟩; have ⟨hlt, hget⟩ := hrow_of_f t ht; have := hlane_row (tagToIdx t) hlt .repaired; rw [hget] at this; exact this
    | broad =>
      rw [hlane_eq 2 (by decide), hmatch_lane 2 (by decide)]
      apply largest_eq_of_iff
      · intro t ht; refine ⟨t, ht, ?_⟩; have ⟨hlt, hget⟩ := hrow_of_f t ht; have := hlane_row (tagToIdx t) hlt .broad; rw [hget] at this; exact this.symm
      · intro t ht; refine ⟨t, ht, ?_⟩; have ⟨hlt, hget⟩ := hrow_of_f t ht; have := hlane_row (tagToIdx t) hlt .broad; rw [hget] at this; exact this
    | compact =>
      rw [hlane_eq 3 (by decide), hmatch_lane 3 (by decide)]
      apply largest_eq_of_iff
      · intro t ht; refine ⟨t, ht, ?_⟩; have ⟨hlt, hget⟩ := hrow_of_f t ht; have := hlane_row (tagToIdx t) hlt .compact; rw [hget] at this; exact this.symm
      · intro t ht; refine ⟨t, ht, ?_⟩; have ⟨hlt, hget⟩ := hrow_of_f t ht; have := hlane_row (tagToIdx t) hlt .compact; rw [hget] at this; exact this
    | clean =>
      rw [hlane_eq 4 (by decide), hmatch_lane 4 (by decide)]
      apply largest_eq_of_iff
      · intro t ht; refine ⟨t, ht, ?_⟩; have ⟨hlt, hget⟩ := hrow_of_f t ht; have := hlane_row (tagToIdx t) hlt .clean; rw [hget] at this; exact this.symm
      · intro t ht; refine ⟨t, ht, ?_⟩; have ⟨hlt, hget⟩ := hrow_of_f t ht; have := hlane_row (tagToIdx t) hlt .clean; rw [hget] at this; exact this
    | first =>
      symm; apply Nat.eq_zero_of_le_zero; apply largest_le_iff.mpr; intro t ht
      have ⟨hlt, hget⟩ := hrow_of_f t ht; have := hlane_row (tagToIdx t) hlt .first; rw [hget] at this; rw [this]

theorem recToVecNone_eq (bits u j h k : Nat) (hj : j ≠ 0) :
    let v := caps (expandVal bits (Nat.land u mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 24) mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 48) mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 72) mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 96) mask24))
    recToVecNone bits u k = encode (transfer j h k 0 0 v) := by
  dsimp only
  unfold recToVecNone transfer addFirst
  simp only [bindN_eq, hj, false_and, if_false, caps, nat_add_eq, Nat.add_zero, fastTilted_eq, encode6_eq]

theorem recToVecPin_eq (bits u j h k pin : Nat) (hj : j ≠ 0) :
    let v := caps (expandVal bits (Nat.land u mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 24) mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 48) mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 72) mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 96) mask24))
    recToVecPin bits u (Nat.add k pin) = encode (transfer j h k 1 pin v) := by
  dsimp only
  unfold recToVecPin transfer addFirst
  simp only [bindN_eq, hj, false_and, if_false, caps, nat_add_eq, Nat.add_zero, fastTilted_eq, encode6_eq]

theorem recToVecBoth_eq (bits u j h k pin : Nat) (hj : j ≠ 0) :
    let v := caps (expandVal bits (Nat.land u mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 24) mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 48) mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 72) mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 96) mask24))
    recToVecBoth bits u = encode (transfer j h k 2 pin v) := by
  dsimp only
  unfold recToVecBoth transfer addFirst
  simp only [bindN_eq, hj, false_and, if_false, caps, nat_add_eq, Nat.add_zero, encode6_eq]

theorem recToVecTop_eq (bits u : Nat) :
    let v := caps (expandVal bits (Nat.land u mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 24) mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 48) mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 72) mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 96) mask24))
    recToVecTop bits u = extra 2 v := by
  dsimp only
  unfold recToVecTop extra
  simp only [bindN_eq, if_true, caps, encode6_eq]

theorem recToVecCut_eq (bits u j h k pin : Nat) (hj : j ≠ 0) :
    let v := caps (expandVal bits (Nat.land u mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 24) mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 48) mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 72) mask24))
                  (expandVal bits (Nat.land (Nat.shiftRight u 96) mask24))
    recToVecCut bits u = encode (transfer j h k 3 pin v) := by
  dsimp only
  unfold recToVecCut transfer addFirst
  simp only [bindN_eq, hj, false_and, if_false, caps, nat_add_eq, Nat.add_zero, encode6_eq]

theorem eVecDK_eq (bits : Nat) (rY : Tab Nat) (d_inc : Bool) {ti n u j h : Nat}
    (hti : ti < 121) (hn : n < 8) (hu : u < 4) (hj : j ≠ 0) :
    eVecDK bits rY d_inc (tagPrefixIdx ti) (Nat.add (Nat.shiftLeft n 2) u) =
      encode (transfer j h u 0 0 (Digits.rows bits rY d_inc (update (tagTab.get ti) u) n)) ∧
    eVecDK bits rY d_inc (tagPrefixIdx ti) (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) u)) =
      encode (transfer j h u 1 0 (Digits.rows bits rY d_inc (update (tagTab.get ti) u) n)) := by
  have hu16 : u < 16 := by omega
  have hlt := dstTagIdxUpd_lt hti hu16
  have heq := dstTagIdxUpd_eq hti hu16
  have hd0 : Nat.land (Nat.shiftRight (Nat.add (Nat.shiftLeft n 2) u) 2) 7 = n ∧
             Nat.land (Nat.add (Nat.shiftLeft n 2) u) 3 = u ∧
             Nat.shiftRight (Nat.add (Nat.shiftLeft n 2) u) 5 = 0 := by
    rw [nat_add_eq, shiftLeft_eq_mul, shiftRight_eq_div, shiftRight_eq_div,
        show Nat.land _ 7 = _ % 2 ^ 3 from land_pow_lit rfl,
        show Nat.land _ 3 = _ % 2 ^ 2 from land_pow_lit rfl]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hd1 : Nat.land (Nat.shiftRight (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) u)) 2) 7 = n ∧
             Nat.land (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) u)) 3 = u ∧
             Nat.shiftRight (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) u)) 5 = 1 := by
    rw [nat_add_eq, nat_add_eq, shiftLeft_eq_mul, shiftRight_eq_div, shiftRight_eq_div,
        show Nat.land _ 7 = _ % 2 ^ 3 from land_pow_lit rfl,
        show Nat.land _ 3 = _ % 2 ^ 2 from land_pow_lit rfl]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  constructor
  · unfold eVecDK
    rw [bindN_eq, bindN_eq, bindN_eq, bindN_eq, hd0.1, hd0.2.1, hd0.2.2,
        bool_rec_eq, if_pos (Nat.beq_refl 0), nat_add_eq, Nat.zero_add]
    rw [← heq, recAtTag_eq bits rY d_inc n hlt]
    exact recToVecNone_eq bits _ j h u hj
  · unfold eVecDK
    rw [bindN_eq, bindN_eq, bindN_eq, bindN_eq, hd1.1, hd1.2.1, hd1.2.2,
        bool_rec_eq, if_neg (show Nat.beq 1 0 ≠ true from by decide), nat_add_eq, Nat.zero_add]
    rw [← heq, recAtTag_eq bits rY d_inc n hlt]
    simpa only [nat_add_eq, Nat.add_zero] using recToVecPin_eq bits _ j h u 0 hj

theorem gVecDK_eq (bits : Nat) (rY : Tab Nat) (d_inc : Bool) {m cls n u j h : Nat}
    (hm : m = 2 ∨ m = 6 ∨ m = 20) (hc : cls < poolCap m)
    (hne : ∃ ti0, ti0 ∈ nchunkToList (poolChunk m cls))
    (hn : n < 8) (hu : u < 4) (hj : j ≠ 0) :
    let v : Vector := fun p => largest (following (pool m cls) u) (fun t => Digits.rows bits rY d_inc t n p)
    gVecDK bits rY d_inc m cls (Nat.add (Nat.shiftLeft n 2) u) = encode (transfer j h u 0 0 v) ∧
    gVecDK bits rY d_inc m cls (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) u)) = encode (transfer j h u 1 0 v) := by
  have hu16 : u < 16 := by omega
  have hd0 : Nat.land (Nat.shiftRight (Nat.add (Nat.shiftLeft n 2) u) 2) 7 = n ∧
             Nat.land (Nat.add (Nat.shiftLeft n 2) u) 3 = u ∧
             Nat.shiftRight (Nat.add (Nat.shiftLeft n 2) u) 5 = 0 := by
    rw [nat_add_eq, shiftLeft_eq_mul, shiftRight_eq_div, shiftRight_eq_div,
        show Nat.land _ 7 = _ % 2 ^ 3 from land_pow_lit rfl,
        show Nat.land _ 3 = _ % 2 ^ 2 from land_pow_lit rfl]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  have hd1 : Nat.land (Nat.shiftRight (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) u)) 2) 7 = n ∧
             Nat.land (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) u)) 3 = u ∧
             Nat.shiftRight (Nat.add 32 (Nat.add (Nat.shiftLeft n 2) u)) 5 = 1 := by
    rw [nat_add_eq, nat_add_eq, shiftLeft_eq_mul, shiftRight_eq_div, shiftRight_eq_div,
        show Nat.land _ 7 = _ % 2 ^ 3 from land_pow_lit rfl,
        show Nat.land _ 3 = _ % 2 ^ 2 from land_pow_lit rfl]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  dsimp only
  have hgr := gRec_eq_after bits rY d_inc (n := n) (k := u) hm hc hne hu16
  dsimp only at hgr
  constructor
  · unfold gVecDK
    rw [bindN_eq, bindN_eq, bindN_eq, hd0.1, hd0.2.1, hd0.2.2,
        bool_rec_eq, if_pos (Nat.beq_refl 0), nat_add_eq, Nat.zero_add]
    rw [← hgr]
    exact recToVecNone_eq bits _ j h u hj
  · unfold gVecDK
    rw [bindN_eq, bindN_eq, bindN_eq, hd1.1, hd1.2.1, hd1.2.2,
        bool_rec_eq, if_neg (show Nat.beq 1 0 ≠ true from by decide), nat_add_eq, Nat.zero_add]
    rw [← hgr]
    simpa only [nat_add_eq, Nat.add_zero] using recToVecPin_eq bits _ j h u 0 hj

-- =========================================================================

end FastPoint
end
