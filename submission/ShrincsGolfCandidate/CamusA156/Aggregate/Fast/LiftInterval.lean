import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.PrefixBooks

/-!
The series reader uses the primitive natural-number recursor with a function
accumulator. It agrees with the original general and specialized evaluators
at every argument, including truncated series and zero operands.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 29900
set_option Elab.async false
noncomputable section
namespace ShrincsGolfCandidate.M_f1081aec281dd4d5.PackedLossV3.Series
open ShrincsGolfCandidate.M_ac7a6ce3c51b6faf
open ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong
open AggregateGeometry
open A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window A156.RowsClosed.WindowGeom
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowGeom A156.RowsClosed.BridgeStrip
open A156.RowsClosed.WindowSound4 A156.RowsClosed.Calendar8.Fast.Pack
open ShrincsGolfCandidate.M_b380035546dec2a5 ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open AggregateCurve AggregateRatesBook AggregateDemand

def passN {α : Type} (x : Nat) (f : Nat → α) : α := f x
theorem passN_eq : @passN = @bindN := by funext α x f; exact (bindN_eq x f).symm

def withPrefix2 (x0 x1 : ChargeT) (k : Prefix2 → Bool) : Bool :=
  passN (divQ192 (Nat.mul x0.c.broad x1.c.broad)) fun pref =>
  passN (Nat.mul x0.tot x1.tot) fun comp =>
  passN (divQ192 (Nat.add (Nat.mul x0.c.remaining x1.tot) (Nat.mul x0.c.broad x1.c.remaining))) fun wide =>
  k ⟨pref, Nat.mul x0.c.direct x1.c.direct, comp, wide⟩

theorem withPrefix2_eq : withPrefix2 = PackedLossV3.withPrefix2 := by
  unfold withPrefix2 PackedLossV3.withPrefix2
  simp only [passN_eq]

def series (x n p : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih y =>
      let w := Nat.land y 4294967295
      Bool.rec
        (Nat.add (Nat.shiftLeft (Nat.mul (Nat.pow x (Nat.land w 31)) (Nat.shiftRight w 13))
          (Nat.land (Nat.shiftRight w 5) 255)) (ih (Nat.shiftRight y 32))) 0 (Nat.beq w 0))
    n p

def evalPtrV3 (x : Nat) (f : Book) (m256 p : Nat) : Nat :=
  series x 8 (getZ f m256 p)

theorem series_eq (x n p : Nat) :
    series x n p = quoteAtG x n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [quoteAtG, bindN_eq]
    change (let w := Nat.land p 4294967295;
        Bool.rec (motive := fun _ => Nat)
          (Nat.add (Nat.shiftLeft (Nat.mul (Nat.pow x (Nat.land w 31)) (Nat.shiftRight w 13))
            (Nat.land (Nat.shiftRight w 5) 255)) (series x n (Nat.shiftRight p 32))) 0 (Nat.beq w 0)) = _
    dsimp only
    rw [ih]
    cases Nat.beq (Nat.land p 4294967295) 0 <;> rfl

theorem evalPtrV3_eq : evalPtrV3 = PackedLossV3.evalPtrV3 := by
  funext x f m256 p
  unfold evalPtrV3 PackedLossV3.evalPtrV3
  simp only [bindN_eq, series_eq, quoteAtG_eq]
  match x with
  | 0 => exact (quoteAt0_eq _ _).symm
  | 1 => exact (quoteAt1_eq _ _).symm
  | 2 => exact (quoteAt2_eq _ _).symm
  | 4 => exact (quoteAt4_eq _ _).symm
  | 8 => exact (quoteAt8_eq _ _).symm
  | 3 | 5 | 6 | 7 | _ + 9 => rfl

def checkPtrV3 (x : Nat) (f : Book) (m256 req p : Nat) : Bool :=
  Bool.rec
    (bindN p fun idx =>
      Bool.rec (Nat.ble req (evalPtrV3 x f m256 idx)) true (Nat.ble req (term0 f idx)))
    true (Nat.beq req 0)

theorem checkPtrV3_eq : checkPtrV3 = PackedLossV3.checkPtrV3 := by
  funext x f m256 req p
  unfold checkPtrV3 PackedLossV3.checkPtrV3
  simp only [bindN_eq, evalPtrV3_eq]
  cases Nat.beq req 0 <;> cases Nat.ble req (term0 f p) <;> rfl

def check2W (x : Nat) (f : Book) (m256 w k3 : Nat) (p2 : Prefix2) : Bool :=
  match Nat.ble p2.pref (Nat.add (divQ192 p2.compact) p2.wide) with
  | true =>
    checkPtrV3 x f m256 p2.pref (Nat.land (Nat.shiftRight w (Nat.mul 16 (Nat.add k3 2))) 65535)
  | false =>
    passN p2.direct fun d1 =>
    passN (Nat.land (Nat.shiftRight w (Nat.mul 16 k3)) 281474976710655) fun u =>
    checkPtrV3 x f m256 (divQ192 d1) (Nat.land u 65535) &&
    checkPtrV3 x f m256 (divQ192 (Nat.sub p2.compact d1)) (Nat.land (Nat.shiftRight u 16) 65535) &&
    checkPtrV3 x f m256 p2.wide (Nat.shiftRight u 32)

theorem check2W_eq : check2W = PackedLossV3.check2W := by
  unfold check2W PackedLossV3.check2W
  simp only [passN_eq, checkPtrV3_eq]
  rfl

def check3Body (x : Nat) (f : Book) (m256 w k3 pref d1 comp wide : Nat) : Bool :=
  match Nat.ble pref (Nat.add (divQ384 comp) wide) with
  | true =>
    checkPtrV3 x f m256 pref (Nat.land (Nat.shiftRight w (Nat.mul 16 (Nat.add k3 2))) 65535)
  | false =>
    passN d1 fun d1 =>
    passN (Nat.land (Nat.shiftRight w (Nat.mul 16 k3)) 281474976710655) fun u =>
    checkPtrV3 x f m256 (divQ384 d1) (Nat.land u 65535) &&
    checkPtrV3 x f m256 (divQ384 (Nat.sub comp d1)) (Nat.land (Nat.shiftRight u 16) 65535) &&
    checkPtrV3 x f m256 wide (Nat.shiftRight u 32)

theorem check3Body_eq : check3Body = PackedLossV3.check3Body := by
  unfold check3Body PackedLossV3.check3Body
  simp only [passN_eq, checkPtrV3_eq]
  rfl

def check3W (x : Nat) (f : Book) (m256 w k3 : Nat) (p2 : Prefix2) (x2 : ChargeT) : Bool :=
  passN (divQ192 (Nat.mul p2.pref x2.c.broad)) fun pref =>
  passN (divQ192 (Nat.add (Nat.mul p2.wide x2.tot) (Nat.mul p2.pref x2.c.remaining))) fun wide =>
  passN (Nat.mul p2.compact x2.tot) fun comp =>
  check3Body x f m256 w k3 pref (Nat.mul p2.direct x2.c.direct) comp wide

theorem check3W_eq : check3W = PackedLossV3.check3W := by
  unfold check3W PackedLossV3.check3W
  simp only [passN_eq, check3Body_eq]

def offerW3 (x : Nat) (f : Book) (m256 m112 w k7 : Nat) (b : SingletonBill) (altW : Nat) (alt : Bool) : Bool :=
  match alt with
  | true =>
    passN (Nat.land (Nat.shiftRight w (Nat.mul 16 (Nat.add k7 5))) 4294967295) fun u =>
    checkPtrV3 x f m256 altW (Nat.land u 65535) &&
    checkPtrV3 x f m256 altW (Nat.shiftRight u 16)
  | false =>
    passN (Nat.land (Nat.shiftRight w (Nat.mul 16 k7)) m112) fun u =>
    checkPtrV3 x f m256 b.one (Nat.land u 65535) &&
    checkPtrV3 x f m256 b.two (Nat.land (Nat.shiftRight u 16) 65535) &&
    checkPtrV3 x f m256 b.three (Nat.land (Nat.shiftRight u 32) 65535) &&
    (match b.keep with
     | true =>
       checkPtrV3 x f m256 b.rem (Nat.land (Nat.shiftRight u 48) 65535) &&
       checkPtrV3 x f m256 b.deep (Nat.land (Nat.shiftRight u 64) 65535)
     | false =>
       checkPtrV3 x f m256 b.rem (Nat.land (Nat.shiftRight u 80) 65535) &&
       checkPtrV3 x f m256 b.deep (Nat.shiftRight u 96))

theorem offerW3_eq : offerW3 = PackedLossV3.offerW3 := by
  unfold offerW3 PackedLossV3.offerW3
  simp only [passN_eq, checkPtrV3_eq]
  rfl

def checkSingleV3 (q x : Nat) (f : Book) (m256 m112 w k7 h m mode off all altVal : Nat)
    (ds : DaySlotV3) (fine : Bool) : Bool :=
  let b := mkSingleBillV3 ds.c1 ds.c21 ds.c221 ds.c2221 ds.c2222 ds.pr all altVal ds.e h m mode off fine
  offerW3 x f m256 m112 w k7 b all (chooseWide all b.total h m ds.e q)

theorem checkSingleV3_eq : checkSingleV3 = PackedLossV3.checkSingleV3 := by
  unfold checkSingleV3 PackedLossV3.checkSingleV3
  simp only [offerW3_eq]

def checkSingles01 (q x : Nat) (f : Book) (m256 m112 k7 h m : Nat)
    (wd0 wd1 : WideDayV3) (ds0 ds1 : DaySlotV3) : Bool :=
  let fine0 := Nat.ble ds0.e 35
  let fine1 := Nat.ble ds1.e 35
  checkSingleV3 q x f m256 m112 (f.pointers.get 1) k7 h m 0 0 wd0.w0 ds0.alt0 ds0 fine0 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 2) k7 h m 0 0 wd0.w0 ds0.alt0 ds0 false &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 16) k7 h m 1 0 wd0.w1 ds0.alt1 ds0 fine0 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 17) k7 h m 1 0 wd0.w1 ds0.alt1 ds0 false &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 26) k7 h m 2 0 wd0.w2 ds0.alt2 ds0 fine0 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 27) k7 h m 2 0 wd0.w2 ds0.alt2 ds0 false &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 36) k7 h m 0 1 wd1.w0 ds1.alt0 ds1 fine1 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 37) k7 h m 0 1 wd1.w0 ds1.alt0 ds1 false &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 41) k7 h m 1 1 wd1.w1 ds1.alt1 ds1 fine1 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 42) k7 h m 1 1 wd1.w1 ds1.alt1 ds1 false &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 45) k7 h m 2 1 wd1.w2 ds1.alt2 ds1 fine1 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 46) k7 h m 2 1 wd1.w2 ds1.alt2 ds1 false

theorem checkSingles01_eq : checkSingles01 = PackedLossV3.checkSingles01 := by
  unfold checkSingles01 PackedLossV3.checkSingles01
  simp only [checkSingleV3_eq]

def checkSingles2 (q x : Nat) (f : Book) (m256 m112 k7 h m : Nat)
    (wd2 : WideDayV3) (ds2 : DaySlotV3) : Bool :=
  let fine2 := Nat.ble ds2.e 35
  checkSingleV3 q x f m256 m112 (f.pointers.get 49) k7 h m 0 2 wd2.w0 ds2.alt0 ds2 fine2 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 52) k7 h m 0 2 wd2.w0 ds2.alt0 ds2 false &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 50) k7 h m 1 2 wd2.w1 ds2.alt1 ds2 fine2 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 53) k7 h m 1 2 wd2.w1 ds2.alt1 ds2 false &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 51) k7 h m 2 2 wd2.w2 ds2.alt2 ds2 fine2 &&
  checkSingleV3 q x f m256 m112 (f.pointers.get 54) k7 h m 2 2 wd2.w2 ds2.alt2 ds2 false

theorem checkSingles2_eq : checkSingles2 = PackedLossV3.checkSingles2 := by
  unfold checkSingles2 PackedLossV3.checkSingles2
  simp only [checkSingleV3_eq]

def checkPairs01AndTriples (x : Nat) (f : Book) (m256 k3 : Nat) (use2 : Bool)
    (ds0 ds1 ds2 : DaySlotV3) : Bool :=
  (withPrefix2 ds0.pw0 ds1.pw0 fun p2 =>
    check2W x f m256 (f.pointers.get 6) k3 p2 &&
    match use2 with
    | false => true
    | true =>
      check3W x f m256 (f.pointers.get 3) k3 p2 ds2.pw0 &&
      check3W x f m256 (f.pointers.get 4) k3 p2 ds2.pw1 &&
      check3W x f m256 (f.pointers.get 5) k3 p2 ds2.pw2) &&
  (withPrefix2 ds0.pw0 ds1.pw1 fun p2 =>
    check2W x f m256 (f.pointers.get 9) k3 p2 &&
    match use2 with
    | false => true
    | true =>
      check3W x f m256 (f.pointers.get 7) k3 p2 ds2.pw0 &&
      check3W x f m256 (f.pointers.get 8) k3 p2 ds2.pw1) &&
  (withPrefix2 ds0.pw0 ds1.pw2 fun p2 =>
    check2W x f m256 (f.pointers.get 12) k3 p2 &&
    match use2 with
    | false => true
    | true =>
      check3W x f m256 (f.pointers.get 10) k3 p2 ds2.pw0 &&
      check3W x f m256 (f.pointers.get 11) k3 p2 ds2.pw2) &&
  (withPrefix2 ds0.pw1 ds1.pw0 fun p2 =>
    check2W x f m256 (f.pointers.get 20) k3 p2 &&
    match use2 with
    | false => true
    | true =>
      check3W x f m256 (f.pointers.get 18) k3 p2 ds2.pw0 &&
      check3W x f m256 (f.pointers.get 19) k3 p2 ds2.pw1) &&
  (withPrefix2 ds0.pw1 ds1.pw1 fun p2 =>
    check2W x f m256 (f.pointers.get 23) k3 p2 &&
    match use2 with
    | false => true
    | true =>
      check3W x f m256 (f.pointers.get 21) k3 p2 ds2.pw0 &&
      check3W x f m256 (f.pointers.get 22) k3 p2 ds2.pw1) &&
  (withPrefix2 ds0.pw2 ds1.pw0 fun p2 =>
    check2W x f m256 (f.pointers.get 30) k3 p2 &&
    match use2 with
    | false => true
    | true =>
      check3W x f m256 (f.pointers.get 28) k3 p2 ds2.pw0 &&
      check3W x f m256 (f.pointers.get 29) k3 p2 ds2.pw2) &&
  (withPrefix2 ds0.pw2 ds1.pw2 fun p2 =>
    check2W x f m256 (f.pointers.get 33) k3 p2 &&
    match use2 with
    | false => true
    | true =>
      check3W x f m256 (f.pointers.get 31) k3 p2 ds2.pw0 &&
      check3W x f m256 (f.pointers.get 32) k3 p2 ds2.pw2)

theorem checkPairs01AndTriples_eq : checkPairs01AndTriples = PackedLossV3.checkPairs01AndTriples := by
  unfold checkPairs01AndTriples PackedLossV3.checkPairs01AndTriples
  simp only [withPrefix2_eq, check2W_eq, check3W_eq]
  rfl

def checkPairs0212 (x : Nat) (f : Book) (m256 k3 : Nat) (ds0 ds1 ds2 : DaySlotV3) : Bool :=
  withPrefix2 ds0.pw0 ds2.pw0 (check2W x f m256 (f.pointers.get 13) k3) &&
  withPrefix2 ds0.pw0 ds2.pw1 (check2W x f m256 (f.pointers.get 14) k3) &&
  withPrefix2 ds0.pw0 ds2.pw2 (check2W x f m256 (f.pointers.get 15) k3) &&
  withPrefix2 ds0.pw1 ds2.pw0 (check2W x f m256 (f.pointers.get 24) k3) &&
  withPrefix2 ds0.pw1 ds2.pw1 (check2W x f m256 (f.pointers.get 25) k3) &&
  withPrefix2 ds0.pw2 ds2.pw0 (check2W x f m256 (f.pointers.get 34) k3) &&
  withPrefix2 ds0.pw2 ds2.pw2 (check2W x f m256 (f.pointers.get 35) k3) &&
  withPrefix2 ds1.pw0 ds2.pw0 (check2W x f m256 (f.pointers.get 38) k3) &&
  withPrefix2 ds1.pw0 ds2.pw1 (check2W x f m256 (f.pointers.get 39) k3) &&
  withPrefix2 ds1.pw0 ds2.pw2 (check2W x f m256 (f.pointers.get 40) k3) &&
  withPrefix2 ds1.pw1 ds2.pw0 (check2W x f m256 (f.pointers.get 43) k3) &&
  withPrefix2 ds1.pw1 ds2.pw1 (check2W x f m256 (f.pointers.get 44) k3) &&
  withPrefix2 ds1.pw2 ds2.pw0 (check2W x f m256 (f.pointers.get 47) k3) &&
  withPrefix2 ds1.pw2 ds2.pw2 (check2W x f m256 (f.pointers.get 48) k3)

theorem checkPairs0212_eq : checkPairs0212 = PackedLossV3.checkPairs0212 := by
  unfold checkPairs0212 PackedLossV3.checkPairs0212
  simp only [withPrefix2_eq, check2W_eq]

def testAtA3 (pb : AggregateDemand.Field) (x : Nat) (f : Book)
    (m256 m112 d m : Nat) (qLe79 use2 same01 : Bool) (dn0 dn1 dn2 : DayNeeds)
    (wd0 wd1 wd2 : WideDayV3) (a : Nat) : Bool :=
  bindN (fmin m (hFromSlot m a)) fun h =>
  bindN (Nat.add (Nat.mul d 11) a) fun slotIdx =>
  bindN (Nat.mul slotIdx 3) fun k3 =>
  bindN (Nat.mul slotIdx 7) fun k7 =>
  let row := mkPinRow m h
  let ds0 := mkDaySlotV3 pb qLe79 dn0 wd0 m h row
  let ds1 := match same01 with | true => ds0 | false => mkDaySlotV3 pb qLe79 dn1 wd1 m h row
  let ds2 := match use2 with | true => mkDaySlotV3 pb qLe79 dn2 wd2 m h row | false => ds1
  checkSingles01 pb.q x f m256 m112 k7 h m wd0 wd1 ds0 ds1 &&
  checkPairs01AndTriples x f m256 k3 use2 ds0 ds1 ds2 &&
  (match use2 with
   | false => true
   | true =>
     checkSingles2 pb.q x f m256 m112 k7 h m wd2 ds2 &&
     checkPairs0212 x f m256 k3 ds0 ds1 ds2)

theorem testAtA3_eq : testAtA3 = PackedLossV3.testAtA3 := by
  unfold testAtA3 PackedLossV3.testAtA3
  simp only [checkSingles01_eq, checkSingles2_eq, checkPairs01AndTriples_eq, checkPairs0212_eq]
  rfl

def testAtD3 (pb : AggregateDemand.Field) (x : Nat) (f : Book)
    (m256 m112 e0 e1 e2 : Nat) (qLe79 use2 same01 : Bool) (dn0 dn1 dn2 : DayNeeds) (d : Nat) : Bool :=
  bindN (fmax 2 (Nat.sub pb.q d)) fun m =>
  let wd0 := mkWideDayV3 pb.broad e0 m
  let wd1 := match same01 with | true => wd0 | false => mkWideDayV3 pb.broad e1 m
  let wd2 := match use2 with | true => mkWideDayV3 pb.broad e2 m | false => wd1
  (List.range 11).all (testAtA3 pb x f m256 m112 d m qLe79 use2 same01 dn0 dn1 dn2 wd0 wd1 wd2)

theorem testAtD3_eq : testAtD3 = PackedLossV3.testAtD3 := by
  unfold testAtD3 PackedLossV3.testAtD3
  simp only [testAtA3_eq]
  rfl

def testAtK3 (D : AggregateDemand.Geometry) (b : AggregateMoment.Band) (f : Book)
    (m256 m112 mask64 e0 e1 e2 : Nat) (use2 same01 : Bool) (ds : List Nat) (k : Nat) : Bool :=
  bindN (max 5 k) fun q =>
  bindN (Nat.sub q b.shift) fun x =>
  let pb := D q
  match Nat.ble 5 pb.q with
  | false => false
  | true =>
    let qLe79 := Nat.ble pb.q 79
    let qLe35 := Nat.ble pb.q 35
    let c64 := packCaps64 pb.q 64
    let c128 := packCaps64 pb.q 128
    let c256 := packCaps64 pb.q 256
    let dn0 := mkDayNeeds pb.q e0 mask64 c64 c128 c256 qLe35
    let dn1 := match same01 with | true => dn0 | false => mkDayNeeds pb.q e1 mask64 c64 c128 c256 qLe35
    let dn2 := match use2 with | true => mkDayNeeds pb.q e2 mask64 c64 c128 c256 qLe35 | false => dn1
    ds.all (testAtD3 pb x f m256 m112 e0 e1 e2 qLe79 use2 same01 dn0 dn1 dn2)

theorem testAtK3_eq : testAtK3 = PackedLossV3.testAtK3 := by
  unfold testAtK3 PackedLossV3.testAtK3
  simp only [testAtD3_eq]
  rfl

def testBookV3 (D : AggregateDemand.Geometry) (b : AggregateMoment.Band) (j : Nat) (f : Book)
    (ds : List Nat) (qs : List Nat) : Bool :=
  bindN (Nat.sub (Nat.shiftLeft 1 256) 1) fun m256 =>
  bindN (Nat.sub (Nat.shiftLeft 1 112) 1) fun m112 =>
  bindN (Nat.sub (Nat.shiftLeft 1 64) 1) fun mask64 =>
  bindN (Nat.sub j 1) fun e0 =>
  bindN j fun e1 =>
  bindN (Nat.add j 1) fun e2 =>
  let use2 := !Nat.beq j 36
  let same01 := Nat.beq j 0
  qs.all (testAtK3 D b f m256 m112 mask64 e0 e1 e2 use2 same01 ds)

theorem testBookV3_eq : testBookV3 = PackedLossV3.testBookV3 := by
  unfold testBookV3 PackedLossV3.testBookV3
  simp only [testAtK3_eq]

end ShrincsGolfCandidate.M_f1081aec281dd4d5.PackedLossV3.Series
end
