import ShrincsGolfCandidate.CamusA156.Aggregate.Fast.GridRead

/-! The loops below use primitive recursors and preserve the public tests pointwise. -/
set_option autoImplicit false
set_option maxRecDepth 29900
set_option maxHeartbeats 800000
set_option Elab.async false

noncomputable section
namespace ShrincsGolfCandidate.M_f1081aec281dd4d5
open ShrincsGolfCandidate.M_ac7a6ce3c51b6faf
open ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong
open AggregateGeometry
open A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window A156.RowsClosed.WindowGeom

namespace FastGridFarV2.Read.Loop
open A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open AggregateGeometry.Far (Pairing expected)
open GridRead

private def inner2Step (fc : FarContext) (needH : Tab (Tab Nat)) (i j worst : Nat)
    (rem : Nat) (next : Nat → Nat → Nat) (paid best : Nat) : Nat :=
    match Nat.ble best paid with
    | true => best
    | false =>
      match Nat.ble best worst with
      | true => best
      | false =>
        let u := Nat.sub 3 rem
        let needW := fetch needH u
        let fp := pairU fc needW u i j
        let best' := smaller best (Nat.add paid fp)
        bindN best' fun best' =>
        match Nat.ble best' worst with
        | true => best'
        | false =>
          match Nat.blt u 3 && Nat.blt paid best' with
          | true =>
            let r1 := match Nat.blt 0 i with
              | true => bindN (Nat.sub i 1) fun i1 => Nat.mul i (pairU fc needW u i1 j)
              | false => 0
            let r2 := match Nat.blt 0 j with
              | true => bindN (Nat.sub j 1) fun j1 => Nat.mul j (pairU fc needW u i j1)
              | false => 0
            let paid' := Nat.add paid (Nat.mul (Nat.shiftLeft 4 u) (Nat.add r1 r2))
            bindN paid' fun paid' =>
            next paid' best'
          | false =>
            next paid best'

def inner2 (fc : FarContext) (needH : Tab (Tab Nat)) (i j worst : Nat)
    (r paid best : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ best => best)
    (inner2Step fc needH i j worst) r paid best

theorem inner2_eq : inner2 = Read.inner2 := by
  funext fc needH i j worst r paid best
  induction r generalizing paid best with
  | zero => rfl
  | succ r ih =>
    have eq : inner2 fc needH i j worst r = Read.inner2 fc needH i j worst r := by
      funext paid best
      exact ih paid best
    change inner2Step fc needH i j worst r (inner2 fc needH i j worst r) paid best = _
    rw [eq]
    conv => rhs; rw [Read.inner2]
    rfl

private def goFarStep (fc : FarContext) (needH : Tab (Tab Nat)) (m den one loW hiW : Nat)
    (i : Nat) (_ : List Nat) (next : Bool → Bool) (found : Bool) : Bool :=
  match found with
  | true =>
    bindN i fun i =>
    bindN (Nat.sub m i) fun j =>
    bindN (Nat.sub den (Nat.mul (fetch fc.pow1019 i) (fetch fc.pow1018 j))) fun init =>
    match Nat.ble (inner2 fc needH i j hiW 4 init one) hiW with
    | true => next true
    | false => false
  | false =>
    bindN i fun i =>
    bindN (Nat.sub m i) fun j =>
    bindN (Nat.sub den (Nat.mul (fetch fc.pow1019 i) (fetch fc.pow1018 j))) fun init =>
    bindN (inner2 fc needH i j loW 4 init one) fun v =>
    match Nat.ble v loW with
    | true => next false
    | false =>
      match Nat.ble v hiW with
      | true => next true
      | false => false

def goFar (fc : FarContext) (needH : Tab (Tab Nat)) (m den one loW hiW : Nat)
    (found : Bool) (xs : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool → Bool) (fun b => b)
    (goFarStep fc needH m den one loW hiW) xs found

theorem goFar_eq : goFar = Read.goFar := by
  funext fc needH m den one loW hiW found xs
  induction xs generalizing found with
  | nil => rfl
  | cons i xs ih =>
    have eq : (fun found => goFar fc needH m den one loW hiW found xs) = (fun found => Read.goFar fc needH m den one loW hiW found xs) := by
      funext found
      exact ih found
    change goFarStep fc needH m den one loW hiW i xs ((fun found => goFar fc needH m den one loW hiW found xs)) found = _
    rw [eq]
    cases found <;> conv => rhs; rw [Read.goFar]
    all_goals unfold goFarStep; simp only [inner2_eq]; rfl

def checkBest (fc : FarContext) (e m cap exp : Nat) : Bool :=
  match Nat.beq cap 0 with
  | true => Nat.beq exp 0
  | false =>
    match Nat.ble exp cap with
    | false => false
    | true =>
      let h := Nat.sub 28 e
      let den := fetch fc.pow1020 m
      bindN den fun den =>
      match Nat.blt 0 den with
      | false => false
      | true =>
        let one := readBits fc.L fc.laneMask 2048 8 fc.far256 m (fetch fc.need256 h)
        bindN one fun one =>
        let hiW := Nat.div (Nat.mul exp den) Q192
        let loW := match Nat.beq exp 0 with
          | true => 0
          | false => Nat.div (Nat.mul (Nat.sub exp 1) den) Q192
        bindN hiW fun hiW => bindN loW fun loW =>
        let needH := fetch fc.needFar h
        match Nat.blt exp cap && Nat.blt hiW one with
        | false =>
          match Nat.beq exp 0 with
          | true => true
          | false =>
            (peakOrder m).any fun i =>
              bindN i fun i =>
              bindN (Nat.sub m i) fun j =>
              bindN (Nat.sub den (Nat.mul (fetch fc.pow1019 i) (fetch fc.pow1018 j))) fun init =>
              Nat.blt loW (inner2 fc needH i j loW 4 init one)
        | true =>
          goFar fc needH m den one loW hiW (Nat.beq exp 0) (peakOrder m)

theorem checkBest_eq : checkBest = Read.checkBest := by
  unfold checkBest Read.checkBest
  simp only [inner2_eq, goFar_eq]
  rfl

noncomputable def checkEntry (tb : FarContext) (late : Tab Nat) (mask : Nat) (t : Pairing)
    (es : List Nat) : Bool :=
  bindN t.1 fun q =>
  let fc := tb.retarget q
  let expChunk := splitChunk 200 4 (mkMasks 200 4) t.2
  es.all fun e => (List.range 5).all fun d =>
    bindN (Nat.add (Nat.mul 5 e) d) fun idx =>
    bindN (match Nat.blt idx 256 with
      | true => getBits 200 mask 4 expChunk idx
      | false => lane 200 t.2 idx) fun exp =>
    bindN (fmax 2 (Nat.sub q d)) fun m =>
    match Nat.blt e 28 with
    | true => checkBest fc e m (fc.wide256Fast e m) exp
    | false => Nat.beq (getWideLate late mask e m false) exp

theorem checkEntry_eq : checkEntry = Read.checkEntry := by
  unfold checkEntry Read.checkEntry
  simp only [checkBest_eq]
  rfl

noncomputable def test (hi : Nat) (ts : List Pairing) (es : List Nat) : Bool :=
  let tb := buildFarBase hi
  let lc := splitChunk 200 7 (mkMasks 200 7) wideLatePack
  bindN (Nat.sub (Nat.shiftLeft 1 200) 1) fun mask =>
  ts.all fun t => checkEntry tb lc mask t es

theorem test_eq : test = Read.test := by
  unfold test Read.test
  simp only [checkEntry_eq]

theorem original_eq : test = FastGridFarV2.test := test_eq.trans Read.test_eq

end FastGridFarV2.Read.Loop

namespace FastGridIndexV2.Read.Loop
open A156.RowsClosed.Calendar8.Grid A156.RowsClosed.WindowGeom A156.RowsClosed.Window
open AggregateGeometry.Side (Triple expected)
open GridRead

private def ownGoUpper0Step (tc : TwoContext) (i j k di v mvi T : Nat)
    (p : Nat × Nat) (_ : List (Nat × Nat)) (next : Nat → Nat → List (Nat × Nat)) (best mb : Nat) : List (Nat × Nat) :=
  let w := p.1
  let cap := p.2
  match Nat.ble (Nat.mul mb (liftMass tc v cap)) T with
  | true => next best mb
  | false =>
    let best' := match Nat.blt 0 w && Nat.blt 0 best with
      | true =>
        let pts := match Nat.ble k 1024 with
          | true => getBits tc.L tc.laneMask 7 (fetch (fetch tc.ptsTab0 i) w) k
          | false => 0
        fmin best (fdivCeil (Nat.mul Q192 pts) (Nat.mul di (fetch tc.pow3 w)))
      | false => best
    bindN best' fun best' =>
    match Nat.beq best' best with
    | true => (best, cap) :: next best mb
    | false =>
      let mb' := liftMass tc best' j
      bindN mb' fun mb' =>
      match Nat.ble (Nat.mul mb' mvi) T with
      | true => []
      | false =>
        match Nat.ble (Nat.mul mb' (liftMass tc v cap)) T with
        | true => next best' mb'
        | false => (best', cap) :: next best' mb'

def ownGoUpper0 (tc : TwoContext) (i j k di v mvi T : Nat)
    (best mb : Nat) (xs : List (Nat × Nat)) : List (Nat × Nat) :=
  List.rec (motive := fun _ => Nat → Nat → List (Nat × Nat)) (fun _ _ => [])
    (ownGoUpper0Step tc i j k di v mvi T) xs best mb

theorem ownGoUpper0_eq : ownGoUpper0 = Read.ownGoUpper0 := by
  funext tc i j k di v mvi T best mb xs
  induction xs generalizing best mb with
  | nil => rfl
  | cons p xs ih =>
    have eq : (fun best mb => ownGoUpper0 tc i j k di v mvi T best mb xs) = (fun best mb => Read.ownGoUpper0 tc i j k di v mvi T best mb xs) := by
      funext best mb
      exact ih best mb
    change ownGoUpper0Step tc i j k di v mvi T p xs ((fun best mb => ownGoUpper0 tc i j k di v mvi T best mb xs)) best mb = _
    rw [eq]
    cases p
    conv => rhs; rw [Read.ownGoUpper0]
    rfl

private def ownGoCheck1Step (tc : TwoContext) (j l dj : Nat) (xs' : List (Nat × Nat)) (T : Nat)
    (p : Nat × Nat) (_ : List (Nat × Nat)) (next : Nat → Bool) (best : Nat) : Bool :=
  let w := p.1
  let cap := p.2
  match checkXsAgainst tc xs' cap best T with
  | true => next best
  | false =>
    let best' := match Nat.blt 0 w && Nat.blt 0 best with
      | true =>
        let pts := match Nat.ble l 1024 with
          | true => getBits tc.L tc.laneMask 7 (fetch (fetch tc.ptsTab1 j) w) l
          | false => 0
        fmin best (fdivCeil (Nat.mul Q192 pts) (Nat.mul dj (fetch tc.pow2 w)))
      | false => best
    bindN best' fun best' =>
    match Nat.beq best' best with
    | true => false
    | false =>
      match checkXsAgainst tc xs' cap best' T with
      | false => false
      | true =>
        match checkXsAgainst tc xs' j best' T with
        | true => true
        | false => next best'

def ownGoCheck1 (tc : TwoContext) (j l dj : Nat) (xs' : List (Nat × Nat)) (T : Nat)
    (best : Nat) (xs : List (Nat × Nat)) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (ownGoCheck1Step tc j l dj xs' T) xs best

theorem ownGoCheck1_eq : ownGoCheck1 = Read.ownGoCheck1 := by
  funext tc j l dj xs' T best xs
  induction xs generalizing best with
  | nil => rfl
  | cons p xs ih =>
    have eq : (fun best => ownGoCheck1 tc j l dj xs' T best xs) = (fun best => Read.ownGoCheck1 tc j l dj xs' T best xs) := by
      funext best
      exact ih best
    change ownGoCheck1Step tc j l dj xs' T p xs ((fun best => ownGoCheck1 tc j l dj xs' T best xs)) best = _
    rw [eq]
    cases p
    conv => rhs; rw [Read.ownGoCheck1]
    rfl

def stepCheckUpper (tc : TwoContext) (need : Tab Nat) (m T i : Nat) : Bool :=
  bindN i fun i =>
  bindN (Nat.sub m i) fun j =>
  bindN (fetch need (Nat.sub tc.q j)) fun k =>
  bindN (fetch need (Nat.sub tc.q i)) fun l =>
  let di := fetch tc.pow1020 i
  let dj := fetch tc.pow1020 j
  let s0 := match Nat.ble k 1024 with
    | true => getBits tc.L tc.laneMask 7 (fetch tc.strongChunk0 i) k
    | false => 0
  let s1 := match Nat.ble l 1024 with
    | true => getBits tc.L tc.laneMask 7 (fetch tc.strongChunk1 j) l
    | false => 0
  bindN (fdivCeil (Nat.mul Q192 s0) di) fun u =>
  bindN (fdivCeil (Nat.mul Q192 s1) dj) fun v =>
  match Nat.ble u Q192 && Nat.ble v Q192 with
  | false => false
  | true =>
    let mu := liftMass tc u j
    let mvi := liftMass tc v i
    bindN mu fun mu =>
    bindN mvi fun mvi =>
    match Nat.ble (Nat.mul mu mvi) T with
    | true => true
    | false =>
      let xs' := ownGoUpper0 tc i j k di v mvi T u mu (twosideBands i)
      match xs' with
      | [] => true
      | _ => ownGoCheck1 tc j l dj xs' T v (twosideBands j)

theorem stepCheckUpper_eq : stepCheckUpper = Read.stepCheckUpper := by
  unfold stepCheckUpper Read.stepCheckUpper
  simp only [ownGoUpper0_eq, ownGoCheck1_eq]
  rfl

private def goSideStep (tc : TwoContext) (need : Tab Nat) (m L T : Nat)
    (i : Nat) (_ : List Nat) (next : Bool → Bool) (found : Bool) : Bool :=
  match found with
  | true =>
    stepCheckUpper tc need m T i && next true
  | false =>
    bindN i fun i =>
    bindN (Nat.sub m i) fun j =>
    bindN (fetch need (Nat.sub tc.q j)) fun k =>
    bindN (fetch need (Nat.sub tc.q i)) fun l =>
    let di := fetch tc.pow1020 i
    let dj := fetch tc.pow1020 j
    let s0 := match Nat.ble k 1024 with
      | true => getBits tc.L tc.laneMask 7 (fetch tc.strongChunk0 i) k
      | false => 0
    let s1 := match Nat.ble l 1024 with
      | true => getBits tc.L tc.laneMask 7 (fetch tc.strongChunk1 j) l
      | false => 0
    bindN (fdivCeil (Nat.mul Q192 s0) di) fun u =>
    bindN (fdivCeil (Nat.mul Q192 s1) dj) fun v =>
    match Nat.ble u Q192 && Nat.ble v Q192 with
    | false => false
    | true =>
      match Nat.ble (Nat.mul (liftMass tc u j) (liftMass tc v i)) L with
      | true => next false
      | false =>
        let xs := tc.ownGo 0 i k di u (twosideBands i)
        let ys := tc.ownGo 1 j l dj v (twosideBands j)
        let best := xs.foldl (fun z (x, a) =>
          ys.foldl (fun z (y, b) =>
            increase z (Nat.mul (liftMass tc x b) (liftMass tc y a))) z) L
        bindN best fun best =>
        match Nat.ble best L with
        | true => next false
        | false =>
          match Nat.ble best T with
          | true => next true
          | false => false

def goSide (tc : TwoContext) (need : Tab Nat) (m L T : Nat)
    (found : Bool) (xs : List Nat) : Bool :=
  List.rec (motive := fun _ => Bool → Bool) (fun b => b)
    (goSideStep tc need m L T) xs found

theorem goSide_eq : goSide = Read.goSide := by
  funext tc need m L T found xs
  induction xs generalizing found with
  | nil => rfl
  | cons i xs ih =>
    have eq : (fun found => goSide tc need m L T found xs) = (fun found => Read.goSide tc need m L T found xs) := by
      funext found
      exact ih found
    change goSideStep tc need m L T i xs ((fun found => goSide tc need m L T found xs)) found = _
    rw [eq]
    cases found <;> conv => rhs; rw [Read.goSide]
    all_goals unfold goSideStep; simp only [stepCheckUpper_eq] <;> rfl

def checkJoint (tc : TwoContext) (e m z2 exp : Nat) : Bool :=
  match Nat.ble exp z2 with
  | false => false
  | true =>
    let need := fetch tc.need128 (Nat.sub 28 e)
    let T := Nat.mul Q192 exp
    let L := match Nat.beq exp 0 with
      | true => 0
      | false => Nat.mul Q192 (Nat.sub exp 1)
    bindN T fun T => bindN L fun L =>
    match Nat.beq exp z2 with
    | true =>
      match Nat.beq exp 0 with
      | true => true
      | false =>
        (peakOrder m).any (stepExceeds tc need m L)
    | false =>
      goSide tc need m L T (Nat.beq exp 0) (peakOrder m)

theorem checkJoint_eq : checkJoint = Read.checkJoint := by
  unfold checkJoint Read.checkJoint
  simp only [goSide_eq]
  rfl

noncomputable def checkEntry (hi : Nat) (tb : TwoContext) (late : Tab Nat) (mask : Nat) (t : Triple)
    (es : List Nat) : Bool :=
  bindN t.1 fun q =>
  let tc := tb.retarget q
  let wfChunk := splitChunk 200 4 (mkMasks 200 4) t.2.1
  let expChunk := splitChunk 200 4 (mkMasks 200 4) t.2.2
  es.all fun e => (List.range 5).all fun d =>
    bindN (Nat.add (Nat.mul 5 e) d) fun idx =>
    bindN (match Nat.blt idx 256 with
      | true => getBits 200 mask 4 expChunk idx
      | false => lane 200 t.2.2 idx) fun exp =>
    bindN (fmax 2 (Nat.sub q d)) fun m =>
    let zF := getBits 200 mask 4 wfChunk idx
    match Nat.blt e 28 with
    | true =>
      match Nat.ble m hi with
      | true => checkJoint tc e m (fmin zF (tc.wide384Fast e m)) exp
      | false => Nat.beq (tc.twosideMinFast e m (fmin zF (tc.wide384Fast e m))) exp
    | false => Nat.beq (fmin zF (getWideLate late mask e m true)) exp

theorem checkEntry_eq : checkEntry = Read.checkEntry := by
  unfold checkEntry Read.checkEntry
  simp only [checkJoint_eq]
  rfl

noncomputable def test (hi : Nat) (ts : List Triple) (es : List Nat) : Bool :=
  match Nat.blt hi 128 with
  | false => AggregateGeometry.Side.strip hi ts es
  | true =>
    let tb := buildTwoBase hi
    let lc := splitChunk 200 7 (mkMasks 200 7) wideLatePack
    bindN (Nat.sub (Nat.shiftLeft 1 200) 1) fun mask =>
    ts.all fun t => checkEntry hi tb lc mask t es

theorem test_eq : test = Read.test := by
  unfold test Read.test
  simp only [checkEntry_eq]
  rfl

theorem original_eq : test = FastGridIndexV2.test := test_eq.trans Read.test_eq

end FastGridIndexV2.Read.Loop

end ShrincsGolfCandidate.M_f1081aec281dd4d5
