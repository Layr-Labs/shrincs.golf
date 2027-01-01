import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.PrefixBooks

/-!
Use the primitive recursors for table and chunk lookup during grid checks.
The three lookup laws hold for every input, including malformed trees.
The public tests use the same checks and bounds as the original grid tests.
-/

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

namespace GridRead
def fetch {α : Type} (t : Tab α) (i : Nat) : α :=
  Tab.rec
    (fun v _ => v)
    (fun _ _ fl fr idx =>
      Bool.rec (fr (Nat.shiftRight idx 1)) (fl (Nat.shiftRight idx 1)) (Nat.beq (Nat.land idx 1) 0))
    t i

def getBits := getChunkAux

def readBits (L mask top d : Nat) (tab : Tab (Tab Nat)) (n k : Nat) : Nat :=
  Bool.rec 0 (getBits L mask d (fetch tab n) k) (Nat.ble k top)


theorem fetch_eq : @fetch = @Tab.get := by
  funext α t i
  induction t generalizing i with
  | leaf v => rfl
  | node l r ihl ihr =>
    rw [Tab.get.eq_2]
    change Bool.rec (motive := fun _ => α) (fetch r (Nat.shiftRight i 1))
      (fetch l (Nat.shiftRight i 1)) (Nat.beq (Nat.land i 1) 0) = _
    rw [ihl, ihr]
    cases Nat.beq (Nat.land i 1) 0 <;> rfl

theorem getBits_eq : getBits = getChunkAux := rfl

theorem readBits_eq : readBits = readFarChunk := by
  funext L mask top d tab n k
  unfold readBits readFarChunk
  rw [getBits_eq, fetch_eq]
  cases Nat.ble k top <;> rfl

end GridRead

namespace FastGridFarV2.Read
open A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open AggregateGeometry.Far (Pairing expected)
open GridRead

def pairU (fc : FarContext) (needW : Tab Nat) (u i j : Nat) : Nat :=
  bindN (fetch needW (Nat.sub fc.q j)) fun ka =>
  bindN (fetch needW (Nat.sub fc.q i)) fun kb =>
  match u with
  | 0 => Nat.mul (readBits fc.L fc.laneMask 512 6 fc.far64_0 i ka)
                 (readBits fc.L fc.laneMask 512 6 fc.far64_1 j kb)
  | 1 => Nat.mul (readBits fc.L fc.laneMask 768 6 fc.far96_0 i ka)
                 (readBits fc.L fc.laneMask 768 6 fc.far96_1 j kb)
  | 2 => Nat.mul (readBits fc.L fc.laneMask 896 6 fc.far112_0 i ka)
                 (readBits fc.L fc.laneMask 896 6 fc.far112_1 j kb)
  | _ => Nat.mul (readBits fc.L fc.laneMask 960 6 fc.far120_0 i ka)
                 (readBits fc.L fc.laneMask 960 6 fc.far120_1 j kb)

theorem pairU_eq : pairU = FastGridFarV2.pairU := by
  unfold pairU FastGridFarV2.pairU
  simp only [fetch_eq, readBits_eq]
  rfl

def inner2 (fc : FarContext) (needH : Tab (Tab Nat)) (i j worst : Nat) :
    Nat → Nat → Nat → Nat
  | 0, _, best => best
  | rem + 1, paid, best =>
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
            inner2 fc needH i j worst rem paid' best'
          | false =>
            inner2 fc needH i j worst rem paid best'

theorem inner2_eq : inner2 = FastGridFarV2.inner2 := by
  funext fc needH i j worst rem paid best
  induction rem generalizing paid best with
  | zero => rfl
  | succ r ih =>
    simp only [inner2, FastGridFarV2.inner2, fetch_eq, pairU_eq, ih]
    rfl

def goFar (fc : FarContext) (needH : Tab (Tab Nat)) (m den one loW hiW : Nat) :
    Bool → List Nat → Bool
  | found, [] => found
  | true, i :: rest =>
    bindN i fun i =>
    bindN (Nat.sub m i) fun j =>
    bindN (Nat.sub den (Nat.mul (fetch fc.pow1019 i) (fetch fc.pow1018 j))) fun init =>
    match Nat.ble (inner2 fc needH i j hiW 4 init one) hiW with
    | true => goFar fc needH m den one loW hiW true rest
    | false => false
  | false, i :: rest =>
    bindN i fun i =>
    bindN (Nat.sub m i) fun j =>
    bindN (Nat.sub den (Nat.mul (fetch fc.pow1019 i) (fetch fc.pow1018 j))) fun init =>
    bindN (inner2 fc needH i j loW 4 init one) fun v =>
    match Nat.ble v loW with
    | true => goFar fc needH m den one loW hiW false rest
    | false =>
      match Nat.ble v hiW with
      | true => goFar fc needH m den one loW hiW true rest
      | false => false

theorem goFar_eq : goFar = FastGridFarV2.goFar := by
  funext fc needH m den one loW hiW found xs
  induction xs generalizing found with
  | nil => rfl
  | cons p ps ih =>
    cases found <;> simp only [goFar, FastGridFarV2.goFar, fetch_eq, inner2_eq, ih] <;> rfl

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

theorem checkBest_eq : checkBest = FastGridFarV2.checkBest := by
  unfold checkBest FastGridFarV2.checkBest
  simp only [fetch_eq, readBits_eq, inner2_eq, goFar_eq]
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

theorem checkEntry_eq : checkEntry = FastGridFarV2.checkEntry := by
  unfold checkEntry FastGridFarV2.checkEntry
  simp only [getBits_eq, checkBest_eq]
  rfl

noncomputable def test (hi : Nat) (ts : List Pairing) (es : List Nat) : Bool :=
  let tb := buildFarBase hi
  let lc := splitChunk 200 7 (mkMasks 200 7) wideLatePack
  bindN (Nat.sub (Nat.shiftLeft 1 200) 1) fun mask =>
  ts.all fun t => checkEntry tb lc mask t es

theorem test_eq : test = FastGridFarV2.test := by
  unfold test FastGridFarV2.test
  simp only [checkEntry_eq]

end FastGridFarV2.Read

namespace FastGridIndexV2.Read
open A156.RowsClosed.Calendar8.Grid A156.RowsClosed.WindowGeom A156.RowsClosed.Window
open AggregateGeometry.Side (Triple expected)
open GridRead

def liftMass (tc : TwoContext) (x n : Nat) : Nat :=
  match Nat.beq n 0 with
  | true => x
  | false =>
    match Nat.beq x Q192 with
    | true => Q192
    | false =>
      bindN (fetch tc.pow1018 n) fun a =>
      bindN (fetch tc.pow1020 n) fun b =>
      Nat.div (Nat.add (Nat.mul x a) (liftConst a b)) b

theorem liftMass_eq : liftMass = FastGridIndexV2.liftMass := by
  unfold liftMass FastGridIndexV2.liftMass
  simp only [fetch_eq]
  rfl

def ownGoUpper0 (tc : TwoContext) (i j k di v mvi T : Nat) :
    Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | _, _, [] => []
  | best, mb, (w, cap) :: rest =>
    match Nat.ble (Nat.mul mb (liftMass tc v cap)) T with
    | true => ownGoUpper0 tc i j k di v mvi T best mb rest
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
      | true => (best, cap) :: ownGoUpper0 tc i j k di v mvi T best mb rest
      | false =>
        let mb' := liftMass tc best' j
        bindN mb' fun mb' =>
        match Nat.ble (Nat.mul mb' mvi) T with
        | true => []
        | false =>
          match Nat.ble (Nat.mul mb' (liftMass tc v cap)) T with
          | true => ownGoUpper0 tc i j k di v mvi T best' mb' rest
          | false => (best', cap) :: ownGoUpper0 tc i j k di v mvi T best' mb' rest

theorem ownGoUpper0_eq : ownGoUpper0 = FastGridIndexV2.ownGoUpper0 := by
  funext tc i j k di v mvi T best mb xs
  induction xs generalizing best mb with
  | nil => rfl
  | cons p ps ih =>
    cases p
    simp only [ownGoUpper0, FastGridIndexV2.ownGoUpper0, fetch_eq, getBits_eq, liftMass_eq, ih]
    rfl

def checkXsAgainst (tc : TwoContext) (xs' : List (Nat × Nat)) (cap y T : Nat) : Bool :=
  xs'.all fun (x, a) => Nat.ble (Nat.mul (liftMass tc x cap) (liftMass tc y a)) T

theorem checkXsAgainst_eq : checkXsAgainst = FastGridIndexV2.checkXsAgainst := by
  unfold checkXsAgainst FastGridIndexV2.checkXsAgainst
  simp only [liftMass_eq]

def ownGoCheck1 (tc : TwoContext) (j l dj : Nat) (xs' : List (Nat × Nat)) (T : Nat) :
    Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | best, (w, cap) :: rest =>
    match checkXsAgainst tc xs' cap best T with
    | true => ownGoCheck1 tc j l dj xs' T best rest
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
          | false => ownGoCheck1 tc j l dj xs' T best' rest

theorem ownGoCheck1_eq : ownGoCheck1 = FastGridIndexV2.ownGoCheck1 := by
  funext tc j l dj xs T best ys
  induction ys generalizing best with
  | nil => rfl
  | cons p ps ih =>
    cases p
    simp only [ownGoCheck1, FastGridIndexV2.ownGoCheck1, fetch_eq, getBits_eq, checkXsAgainst_eq, ih]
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

theorem stepCheckUpper_eq : stepCheckUpper = FastGridIndexV2.stepCheckUpper := by
  unfold stepCheckUpper FastGridIndexV2.stepCheckUpper
  simp only [fetch_eq, getBits_eq, liftMass_eq, ownGoUpper0_eq, ownGoCheck1_eq]
  rfl

def stepExceeds (tc : TwoContext) (need : Tab Nat) (m L i : Nat) : Bool :=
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
  match Nat.ble (Nat.mul (liftMass tc u j) (liftMass tc v i)) L with
  | true => false
  | false =>
    let xs := tc.ownGo 0 i k di u (twosideBands i)
    let ys := tc.ownGo 1 j l dj v (twosideBands j)
    xs.any fun (x, a) =>
      ys.any fun (y, b) => Nat.blt L (Nat.mul (liftMass tc x b) (liftMass tc y a))

theorem stepExceeds_eq : stepExceeds = FastGridIndexV2.stepExceeds := by
  unfold stepExceeds FastGridIndexV2.stepExceeds
  simp only [fetch_eq, getBits_eq, liftMass_eq]
  rfl

def goSide (tc : TwoContext) (need : Tab Nat) (m L T : Nat) : Bool → List Nat → Bool
  | found, [] => found
  | true, i :: rest =>
    stepCheckUpper tc need m T i && goSide tc need m L T true rest
  | false, i :: rest =>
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
      | true => goSide tc need m L T false rest
      | false =>
        let xs := tc.ownGo 0 i k di u (twosideBands i)
        let ys := tc.ownGo 1 j l dj v (twosideBands j)
        let best := xs.foldl (fun z (x, a) =>
          ys.foldl (fun z (y, b) =>
            increase z (Nat.mul (liftMass tc x b) (liftMass tc y a))) z) L
        bindN best fun best =>
        match Nat.ble best L with
        | true => goSide tc need m L T false rest
        | false =>
          match Nat.ble best T with
          | true => goSide tc need m L T true rest
          | false => false

theorem goSide_eq : goSide = FastGridIndexV2.goSide := by
  funext tc need m L T found xs
  induction xs generalizing found with
  | nil => rfl
  | cons p ps ih =>
    cases found <;> simp only [goSide, FastGridIndexV2.goSide, fetch_eq, getBits_eq, liftMass_eq, stepCheckUpper_eq, ih]
    rfl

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
        -- We also verify `u, v ≤ Q192` isn't needed for lower bound! Wait: `twosideStep_eq_stepVal`
        -- needs `u, v ≤ Q192` for the `cap ≤ z` skip? NO: `twosideStep` ONLY uses `stepVal ≤ boost u j * boost v i`
        -- when `boost u j * boost v i ≤ z`, which can ONLY happen if `z` ALREADY exceeded `L`?
        -- WAIT: for soundness of `exp == z2`, we only need `L < z_actual`!
        -- In `twosideMinFast`, `z_actual ≥ L + 1` whenever `∃ i, L < stepVal i` AND no prior step skipped falsely!
        -- Wait: `stepVal` IS ALWAYS `≤ tc.boost u j * tc.boost v i` when `u, v ≤ Q192`.
        -- Wait: we only need `stepVal ≤ tc.boost u j * tc.boost v i` at the witness `i` itself!
        -- If `L < stepVal i`, and at step `i` in `foldl`, either `z_before > L` ALREADY (done!),
        -- or `z_before ≤ L < stepVal i ≤ tc.boost u j * tc.boost v i` (so `z_before` does NOT skip `i`!).
        -- Checking `u ≤ Q192 && v ≤ Q192` inside `stepExceeds`? Actually if `boost u j * boost v i ≤ L`,
        -- `stepExceeds` ALREADY returns `false`! So if `stepExceeds` returns `true`, we ALREADY know
        -- `L < liftMass u j * liftMass v i = tc.boost u j * tc.boost v i`! So `z_before ≤ L` NEVER skips `i`!!
        (peakOrder m).any (stepExceeds tc need m L)
    | false =>
      goSide tc need m L T (Nat.beq exp 0) (peakOrder m)

theorem checkJoint_eq : checkJoint = FastGridIndexV2.checkJoint := by
  unfold checkJoint FastGridIndexV2.checkJoint
  simp only [fetch_eq, stepExceeds_eq, goSide_eq]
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

theorem checkEntry_eq : checkEntry = FastGridIndexV2.checkEntry := by
  unfold checkEntry FastGridIndexV2.checkEntry
  simp only [getBits_eq, checkJoint_eq]
  rfl

noncomputable def test (hi : Nat) (ts : List Triple) (es : List Nat) : Bool :=
  match Nat.blt hi 128 with
  | false => AggregateGeometry.Side.strip hi ts es
  | true =>
    let tb := buildTwoBase hi
    let lc := splitChunk 200 7 (mkMasks 200 7) wideLatePack
    bindN (Nat.sub (Nat.shiftLeft 1 200) 1) fun mask =>
    ts.all fun t => checkEntry hi tb lc mask t es

theorem test_eq : test = FastGridIndexV2.test := by
  unfold test FastGridIndexV2.test
  simp only [checkEntry_eq]
  rfl

end FastGridIndexV2.Read

end ShrincsGolfCandidate.M_f1081aec281dd4d5
end
