-- 2026-12-18, Kasimir. Opening and initial shared-order proofs.
import ShrincsGolfCandidate.Match.CodeWHighBroad

-- 2026-12-18, Kasimir. Check the three opening tables independently.
-- Adapted from CodeWHighBatch and CodeWHighBroad in PR 1008, originally by PiHiker
-- adapting matejbester PR 974.
namespace Pair54.Row.Live.High.Cache.Paired.PathBands
open Flow Pack
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

/-- Propose one vector per pair of owner and visitor counts at round
zero or one. The other axis of the free draws is packed in blocks of n+1. -/
def proposeHead (q book : Nat) (v : Rows) : Rows := Id.run do
  let mask := 2^256-1
  let ones := (Array.range ((q+2)^2/4+1)).map fun n => (2^(448*(n+1))-1)/(2^448-1)
  let round (s n z : Nat) := ((z+(2^s-1)*ones[n]!) >>> s) &&& (mask*ones[n]!)
  let rate := propose book 1
  let v := v.toArray
  let t := if book == 0 then 4 else 2
  let cutoff := if book == 0 then 18 else 12
  let size := if book == 0 then 15 else 12
  let mut back := #[]
  for i in [:q+1] do
    let mut low := (Array.range (q-i+1)).map fun b =>
      (v[i+b]!)[if i+b ≤ size then i else 0]!
    let mut col := Array.replicate (q-i+1) 0
    for h in [:q-i+1] do
      let mut x := low[0]!
      for o in [:q-i-h+1] do
        let n := h+o
        let mut y := col[n]!
        for j in [:q-i-n+1] do
          y := y + (((x >>> (448*j)) &&& mask) <<< (448*(h+(n+1)*j)))
        col := col.set! n y
        x := round 4 (q-i-n-1) ((16-t)*x+t*(x >>> 448))
      for b in [:q-i-h] do
        let prev := low[b]!
        low := low.set! b (round 4 (q-i-h-b-1) ((16-t)*prev+(t-1)*(prev >>> 448)+low[b+1]!))
    back := back.push col
  let mut out := #[]
  for m in [:q+1] do
    let n := q-m
    let mut f := (Array.range (m+1)).map fun i => (back[i]!)[n]!
    let bits := 448*(n+1)
    if m > cutoff then
      for d in [:m] do
        for i in [:m-d] do
          let x := f[i]!
          f := f.set! i (round 4 ((n+1)*(m-d-i)-1) ((16-t)*x+(t-1)*(x >>> bits)+f[i+1]!))
      out := out.push (if m < 16 then 0 :: List.replicate m f[0]! else [f[0]!])
    else
      let mut row := #[]
      for a in [:m+1] do
        let cs := (rate[m]!)[a]!
        let mut x := 0
        for i in [:m+1] do
          for j in [:m-i+1] do
            x := x + ((cs >>> (177*slot m i j)) % 2^177)*((f[i]! >>> (bits*j)) % 2^bits)
        row := row.push (if a == 0 && m < 16 then 0 else round 176 n x)
      out := out.push row.toList
  return out.toList

def atDepth (q : Nat) : Maker.Mat := Id.run do
  let books := #[Maker.coeff 8 0, Maker.coeff 9 0]
  let mut v := Maker.initialTable q 1
  -- Local.last retains the unit bound outside the certified guard table.
  for a in [29:q+1] do
    v := v.set! a ((Array.range (q-a+1)).map fun b => 2^248 * Maker.repAt (q-(a+b)))
  for _ in [:6] do
    v := Maker.proposal q 1 books v
  return v

def whole (q : Nat) : Lean.Elab.Command.CommandElabM Unit := do
  let v := atDepth q
  let tab := (List.range (q+1)).map fun m =>
    (List.range (if m ≤ 12 then m+1 else 1)).map fun a => (v[a]!)[m-a]!
  Split.proofTable `middle52 tab
  for (n,r,b) in [(`nh,`nr,1),(`sh,`sr,2),(`wh,`wr,3)] do
    let h := proposeHead q b tab
    Split.proofTable n h
    Split.proofTable r (proposeHead q 0 h)

run_cmd whole 52

noncomputable section

def broadAt (tab : Rows) : V := fun a b =>
  force (Nat.add a b) fun m => entry tab m (cond (Nat.ble m 15) a 0)

def finalPrice (q U : ℕ) (tab : Rows) :=
  launch q (weights U) (Pack.step q 0 start1 (broadAt tab))


def middleAt (tab : Rows) : V := fun a b =>
  force (Nat.add a b) fun m => entry tab m (cond (Nat.ble m 12) a 0)

def band (u v : V) (l r : ℕ) :=
  scan (r-l) fun d => force (Nat.add l d) fun m =>
    scan (Nat.add m 1) fun a => force (Nat.sub m a) fun b => Nat.beq (u a b) (v a b)

def Agrees (u v : V) (l r : ℕ) :=
  ∀ a b, l ≤ a+b → a+b < r → u a b = v a b

variable {q d i U n l r k : ℕ} {u v : V} {tab head topTab : Rows}
theorem agree (h : band u v l r = true) : Agrees u v l r := by
  intro a b lo hi
  unfold band at h
  have row := scanned h (show a+b-l < r-l by omega)
  simp only [Radix.force_eq,Nat.add_eq,Nat.sub_eq,Nat.add_sub_of_le lo] at row
  have eq := scanned (m := a+b+1) row (show a < a+b+1 by omega)
  simp only [Nat.beq_eq,Nat.add_sub_cancel_left] at eq
  exact eq

theorem Agrees.join (a : Agrees u v l k) (b : Agrees u v k r) : Agrees u v l r := by
  intro i j lo hi
  by_cases cut : i+j < k
  · exact a i j lo cut
  · exact b i j (by omega) hi

theorem Agrees.apply {L : ℕ} {f : Up.Table} (h : Agrees u v 0 (q+1))
    (base : FitsAt q L u f) : FitsAt q L v f := by
  intro a b e hi
  rw [← h a b (by omega) (by omega)]
  exact base a b e hi

def rootAt (tab : Rows) : V := fun a b =>
  force (Nat.add a b) fun m => entry tab m (cond (Nat.ble m 18) a 0)

/-- Once m exceeds twelve, all three first-round books drop the
local test. Share the free draws and compare just the stored outputs. -/
theorem reuse {t t' : Rows} {f : V}
    (a : Agrees (Pack.step q 1 t f) u 0 r) (sameTail : Agrees u v 13 r)
    (b : Agrees (Pack.step q 1 t' f) v 0 13) :
    Agrees (Pack.step q 1 t' f) v 0 r := by
  intro i j lo hi
  by_cases small : i+j < 13
  · exact b i j lo small
  have off : Nat.ble (i+j) (Local.cutoff 1) = false := by
    change Nat.ble (i+j) 12 = false
    cases e : Nat.ble (i+j) 12
    · rfl
    rw [Nat.ble_eq] at e
    omega
  rw [← sameTail i j (by omega) hi,← a i j lo hi]
  simp only [Pack.step,Radix.force_eq,Nat.add_eq,off,cond_false]

theorem n1b0 : Agrees (Pack.step 52 1 (grid 16 1 false) (middleAt middle52)) (broadAt nh) 0 19 :=
  agree (by decide +kernel)
theorem n1b19 : Agrees (Pack.step 52 1 (grid 16 1 false) (middleAt middle52)) (broadAt nh) 19 29 :=
  agree (by decide +kernel)
theorem n1b29 : Agrees (Pack.step 52 1 (grid 16 1 false) (middleAt middle52)) (broadAt nh) 29 36 :=
  agree (by decide +kernel)
theorem n1b36 : Agrees (Pack.step 52 1 (grid 16 1 false) (middleAt middle52)) (broadAt nh) 36 42 :=
  agree (by decide +kernel)
theorem n1b42 : Agrees (Pack.step 52 1 (grid 16 1 false) (middleAt middle52)) (broadAt nh) 42 47 :=
  agree (by decide +kernel)
theorem n1b47 : Agrees (Pack.step 52 1 (grid 16 1 false) (middleAt middle52)) (broadAt nh) 47 53 :=
  agree (by decide +kernel)
theorem n1all : Agrees (Pack.step 52 1 (grid 16 1 false) (middleAt middle52)) (broadAt nh) 0 53 :=
  (((((n1b0.join n1b19).join n1b29).join n1b36).join n1b42).join n1b47)

theorem s1all : Agrees (Pack.step 52 1 (grid 16 1 true) (middleAt middle52)) (broadAt sh) 0 53 :=
  reuse n1all (agree (by decide +kernel)) (agree (by decide +kernel))

theorem w1all : Agrees (Pack.step 52 1 (grid 32 1 false) (middleAt middle52)) (broadAt wh) 0 53 :=
  reuse n1all (agree (by decide +kernel)) (agree (by decide +kernel))

theorem n0b0 : Agrees (Pack.step 52 0 start1 (broadAt nh)) (rootAt nr) 0 19 :=
  agree (by decide +kernel)
theorem n0b19 : Agrees (Pack.step 52 0 start1 (broadAt nh)) (rootAt nr) 19 29 :=
  agree (by decide +kernel)
theorem n0b29 : Agrees (Pack.step 52 0 start1 (broadAt nh)) (rootAt nr) 29 36 :=
  agree (by decide +kernel)
theorem n0b36 : Agrees (Pack.step 52 0 start1 (broadAt nh)) (rootAt nr) 36 42 :=
  agree (by decide +kernel)
theorem n0b42 : Agrees (Pack.step 52 0 start1 (broadAt nh)) (rootAt nr) 42 47 :=
  agree (by decide +kernel)
theorem n0b47 : Agrees (Pack.step 52 0 start1 (broadAt nh)) (rootAt nr) 47 53 :=
  agree (by decide +kernel)
theorem n0all : Agrees (Pack.step 52 0 start1 (broadAt nh)) (rootAt nr) 0 53 :=
  (((((n0b0.join n0b19).join n0b29).join n0b36).join n0b42).join n0b47)

theorem s0b0 : Agrees (Pack.step 52 0 start1 (broadAt sh)) (rootAt sr) 0 19 :=
  agree (by decide +kernel)
theorem s0b19 : Agrees (Pack.step 52 0 start1 (broadAt sh)) (rootAt sr) 19 29 :=
  agree (by decide +kernel)
theorem s0b29 : Agrees (Pack.step 52 0 start1 (broadAt sh)) (rootAt sr) 29 36 :=
  agree (by decide +kernel)
theorem s0b36 : Agrees (Pack.step 52 0 start1 (broadAt sh)) (rootAt sr) 36 42 :=
  agree (by decide +kernel)
theorem s0b42 : Agrees (Pack.step 52 0 start1 (broadAt sh)) (rootAt sr) 42 47 :=
  agree (by decide +kernel)
theorem s0b47 : Agrees (Pack.step 52 0 start1 (broadAt sh)) (rootAt sr) 47 53 :=
  agree (by decide +kernel)
theorem s0all : Agrees (Pack.step 52 0 start1 (broadAt sh)) (rootAt sr) 0 53 :=
  (((((s0b0.join s0b19).join s0b29).join s0b36).join s0b42).join s0b47)

theorem w0b0 : Agrees (Pack.step 52 0 start1 (broadAt wh)) (rootAt wr) 0 19 :=
  agree (by decide +kernel)
theorem w0b19 : Agrees (Pack.step 52 0 start1 (broadAt wh)) (rootAt wr) 19 29 :=
  agree (by decide +kernel)
theorem w0b29 : Agrees (Pack.step 52 0 start1 (broadAt wh)) (rootAt wr) 29 36 :=
  agree (by decide +kernel)
theorem w0b36 : Agrees (Pack.step 52 0 start1 (broadAt wh)) (rootAt wr) 36 42 :=
  agree (by decide +kernel)
theorem w0b42 : Agrees (Pack.step 52 0 start1 (broadAt wh)) (rootAt wr) 42 47 :=
  agree (by decide +kernel)
theorem w0b47 : Agrees (Pack.step 52 0 start1 (broadAt wh)) (rootAt wr) 47 53 :=
  agree (by decide +kernel)
theorem w0all : Agrees (Pack.step 52 0 start1 (broadAt wh)) (rootAt wr) 0 53 :=
  (((((w0b0.join w0b19).join w0b29).join w0b36).join w0b42).join w0b47)

theorem c1wr : launch 52 (weights 32) (rootAt wr) ≤ 638698227173135551712796107377757 * 2^48 := by decide +kernel
theorem c0nr : launch 52 (weights 16) (rootAt nr) ≤ 2942191245686342755226419804602509 * 2^48 := by decide +kernel
theorem c0sr : launch 52 (weights 16) (rootAt sr) ≤ 2942191245686342755226419804602509 * 2^48 := by decide +kernel
theorem c2wr : launch 52 (weights 64) (rootAt wr) ≤ 227691006679565948336612560415874 * 2^48 := by decide +kernel

theorem checkpoint (good : FitsAt q (lim 12) (middleAt tab) (scalar q 1 6)) (z : Bool)
    (first : Agrees (Pack.step q 1 (grid U 1 z) (middleAt tab)) (broadAt head) 0 (q+1))
    (last : Agrees (Pack.step q 0 start1 (broadAt head)) (rootAt topTab) 0 (q+1)) :
    startValue U q 1 z = launch q (weights U) (rootAt topTab) := by
  have bd : bounded 1 (grid U 1 z) = true := by
    unfold grid
    split
    · cases z
      exacts [bound_raw1,bound_syn1]
    · exact bound_broad1
  have b := first.apply (step_ok (by decide : (1 : Fin 15).val ≤ 2) bd (by decide : 12 < 14) good)
  have f := last.apply (step_ok (by decide : (0 : Fin 15).val ≤ 2) bound_start1 (by decide : 13 < 14) b)
  have hw : weights U 0+weights U 1+weights U 2+weights U 3 = 64 := by
    unfold weights; split_ifs <;> decide
  rw [startValue,← heads_eq (Or.inl rfl : 1 = 1 ∨ 1 = 2),← roll_eq]
  exact (start_ok f _ hw (show 0+0+0+q ≤ q by omega)).read.symm

end
end Pair54.Row.Live.High.Cache.Paired.PathBands

-- 2026-12-18, Kasimir. Apply the split-load endpoint checks to the
-- exact common paired means for all three owner counts.
namespace Pair54.Row.Live.High.Cache.Paired.PathBands
open Flow Pack
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

theorem upper_from_prices {U q n : ℕ} (hu : Lane.Route U)
    (a : startValue U q 1 true ≤ n * 2^48)
    (b : startValue U q 1 false ≤ n * 2^48) :
    pairedMean U q 1 ≤ Loss.units 200 n := by
  refine le_trans (pairedMean_le hu (.inl rfl)) ((estimate_le (.inl rfl)).trans ?_)
  have one (s : Bool) (bound : startValue U q 1 s ≤ n * 2^48) :
      seed U (Up.read (heads U q 1 s)) q 0 ≤ Loss.units 200 n := by
    refine le_trans (Up.start_ok U (heads U q 1 s) q 0) ?_
    change Up.units (startValue U q 1 s) ≤ _
    rw [Up.units,Loss.units]
    refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity)) ?_
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show 248 = 200 + 48 by rfl,
      pow_add,mul_div_mul_right _ _ (by positivity)]
  unfold average
  linarith only [one true a, one false b]

def full52 := FitsAt 52 (lim 12) (middleAt middle52) (scalar 52 1 6)

theorem price0 (good : full52) :
    pairedMean 16 52 1 ≤ Loss.units 200 2942191245686342755226419804602509 := by
  refine upper_from_prices (by simp [Lane.Route]) ?_ ?_
  · exact (checkpoint good true (U := 16) s1all s0all).le.trans c0sr
  · exact (checkpoint good false (U := 16) n1all n0all).le.trans c0nr

theorem price1 (good : full52) :
    pairedMean 32 52 1 ≤ Loss.units 200 638698227173135551712796107377757 := by
  refine upper_from_prices (by simp [Lane.Route]) ?_ ?_
  · exact (checkpoint good true (U := 32) w1all w0all).le.trans c1wr
  · exact (checkpoint good false (U := 32) w1all w0all).le.trans c1wr

theorem price2 (good : full52) :
    pairedMean 64 52 1 ≤ Loss.units 200 227691006679565948336612560415874 := by
  refine upper_from_prices (by simp [Lane.Route]) ?_ ?_
  · exact (checkpoint good true (U := 64) w1all w0all).le.trans c2wr
  · exact (checkpoint good false (U := 64) w1all w0all).le.trans c2wr

end
end Pair54.Row.Live.High.Cache.Paired.PathBands

-- 2026-12-18, Kasimir. Store an odd half-row before computing its even predecessor.
-- The finite scans and packed readout adapt CodeWHighBatch and CodeWHighPack,
-- by PiHiker following matejbester PR 974.
namespace Pair54.Row.Live.High.Cache.Paired.Relay
open Flow Pack
open Up (Table ceilQ)
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

def smallRows (w : Array Maker.Mat) : Rows :=
  (List.range 13).map fun m =>
    (List.range (m+1)).flatMap fun x =>
      (List.range (m+1-x)).map fun y => ((w[x]!)[x+y]!)[m-(x+y)]!

def wideRows (v : Array ℕ) : Rows := v.toList.map fun x => [x]

def rows (q : Nat) (v : Maker.Mat) : Rows :=
  (List.range (q+1)).map fun m =>
    (List.range (if m ≤ 12 then m+1 else 1)).map fun a => (v[a]!)[m-a]!

def relayAt (q d : Nat) : Lean.Elab.Command.CommandElabM Unit := do
  let books := #[Maker.coeff 8 0, Maker.coeff 9 0]
  let mut v := Maker.initialTable q 1
  for a in [29:q+1] do
    v := v.set! a ((Array.range (q-a+1)).map fun b => 2^248 * Maker.repAt (q-(a+b)))
  Split.proofTable `tab0 (v.toList.map Array.toList)
  for i in [:d] do
    let bg := Maker.backgroundAt q v
    let free := Maker.free q bg
    Split.proofTable (Lean.Name.mkSimple s!"roll{i+1}") (wideRows free)
    for (p,n) in books.toList.zip ["a", "b"] do
      let w := (Array.range 13).map (Maker.odd q p.2 bg free)
      Split.proofTable (Lean.Name.mkSimple s!"{n}{i+1}") (smallRows w)
    v := Maker.proposal q 1 books v
    Split.proofTable (Lean.Name.mkSimple s!"tab{i+1}") (rows q v)

noncomputable section

def middleAt (tab : Rows) : V := fun a b =>
  force (Nat.add a b) fun m => entry tab m (cond (Nat.ble m 12) a 0)

def front (u : Rows) (x : ℕ) : V := fun a b =>
  force (Nat.add a b) fun m => entry u m (slot m x (Nat.sub a x))

def rest (q : ℕ) (v : V) (m : ℕ) :=
  force (Nat.sub q m) fun n => freeAt 3 1 n m (Pack.back q 3 1 v n) m 0

def half (q : ℕ) (T : Rows) (v : V) (u z : Rows) (x : ℕ) : V := fun a b =>
  force (Nat.add a b) fun m => cond (Nat.ble m 12)
    (cond (Nat.ble x a) (front u x a b) (oddStep q T v x a b)) (entry z m 0)

def before (q : ℕ) (w : ℕ → V) (z : Rows) : V := fun a b =>
  force (Nat.add a b) fun m => cond (Nat.ble m 12) (fair q w a b) (entry z m 0)

def even (q : ℕ) (T : Rows) (w : ℕ → V) (z : Rows) : V := fun a b =>
  cond (Nat.beq a 0 && Nat.ble (Nat.add b 1) 8) 0 <|
    force (Nat.add a b) fun m => force (Nat.sub q m) fun n =>
      cond (Nat.ble m 12) (splitDot q n m (entry T m a) w)
        (rest q (before q w z) m)

def pair (q : ℕ) (v : V) (aTab bTab z : Rows) : V := fun a b =>
  rd 1 (Nat.sub q (Nat.add a b)) (Nat.add
    (even q frontA (half q rearA v aTab z) z a b)
    (even q frontB (half q rearB v bTab z) z a b))

def low (q : ℕ) (T : Rows) (v : V) (u : Rows) :=
  scan 13 fun m => scan (m+1) fun a => force (m-a) fun b =>
    scan (a+1) fun x => Nat.beq (oddStep q T v x a b) (front u x a b)

def high (q : ℕ) (v : V) (z : Rows) (l r : ℕ) :=
  scan (r-l) fun d => force (Nat.add l d) fun m =>
    Nat.beq (rest q v m) (entry z m 0)

def AgreesHigh (q : ℕ) (v : V) (z : Rows) (l r : ℕ) :=
  ∀ m, l ≤ m → m < r → rest q v m = entry z m 0

variable {q l r k d e x a b : ℕ} {u z T U : Rows} {v : V} {f : Table}

theorem hi (h : high q v z l r = true) : AgreesHigh q v z l r := by
  intro m lo up
  unfold high at h
  have g := scanned h (show m-l < r-l by omega)
  simp only [Radix.force_eq,Nat.add_eq,Nat.add_sub_of_le lo,Nat.beq_eq] at g
  exact g

theorem AgreesHigh.join (p : AgreesHigh q v z l k) (t : AgreesHigh q v z k r) :
    AgreesHigh q v z l r := by
  intro m lo up
  by_cases cut : m < k
  · exact p m lo cut
  · exact t m (by omega) up

theorem front_eq (h : low q T v u = true) (hle : a+b ≤ 12) (hx : x ≤ a) :
    oddStep q T v x a b = front u x a b := by
  unfold low at h
  have g := scanned h (show a+b < 13 by omega)
  have row := scanned g (show a < a+b+1 by omega)
  rw [Radix.force_eq,Nat.add_sub_cancel_left] at row
  have g1 := scanned row (show x < a+1 by omega)
  exact Nat.eq_of_beq_eq_true g1

theorem half_eq (h : low q T v u = true) (g : AgreesHigh q v z 13 (q+1))
    (hle : a+b ≤ q) : half q T v u z x a b = oddStep q T v x a b := by
  simp only [half,Radix.force_eq,Nat.add_eq,Bool.cond_eq_ite,Nat.ble_eq]
  by_cases small : a+b ≤ 12
  · rw [if_pos small]
    split
    next hx => exact (front_eq h small hx).symm
    next => rfl
  · rw [if_neg small,← g (a+b) (by omega) (by omega)]
    have stop : (Nat.beq a 0 && Nat.ble (b+1) 8) = false := by
      by_cases ha : a = 0
      · cases hb : Nat.ble (b+1) 8
        · simp
        · rw [Nat.ble_eq] at hb
          omega
      · simp [ha]
    simp only [oddStep,rest,Radix.force_eq,Nat.add_eq,Nat.sub_eq,stop,if_neg (by decide : ¬ false = true),
      Bool.cond_eq_ite,Nat.ble_eq,if_neg small]

theorem fullAverage (hm : 13 ≤ a+b) (d x : ℕ) :
    averageAt a b e (oddValue q T f) d x = freeValue (a+b) (q-(a+b)) e f := by
  induction d generalizing x with
  | zero =>
    have stop : (Nat.beq a 0 && Nat.ble (b+1) 8) = false := by
      by_cases ha : a = 0
      · cases hb : Nat.ble (b+1) 8
        · simp
        · rw [Nat.ble_eq] at hb
          omega
      · simp [ha]
    change oddValue q T f x a b e = _
    simp only [oddValue,stop,if_neg (by decide : ¬ false = true),Bool.cond_eq_ite,Nat.ble_eq,
      if_neg (show ¬a+b ≤ 12 by omega)]
  | succ d ih =>
    change ceilQ (averageAt a b e (oddValue q T f) d x + averageAt a b e (oddValue q T f) d (x+1)) 2 = _
    rw [ih,ih]
    unfold ceilQ
    omega

theorem readBefore (hl : l < 14) (base : FitsAt q (lim l) v f) (ht : padded T = true)
    (h : low q T v u = true) (g : AgreesHigh q v z 13 (q+1)) :
    FitsAt q (lim (l+1)) (before q (half q T v u z) z) (fairValue (oddValue q T f)) := by
  intro a b e he
  simp only [before,Radix.force_eq,Nat.add_eq,Bool.cond_eq_ite,Nat.ble_eq]
  by_cases small : a+b ≤ 12
  · rw [if_pos small]
    suffices p : ∀ d x, toss a b (half q T v u z) q d x = toss a b (oddStep q T v) q d x by
      change Enc _ (toss a b (half q T v u z) q a 0) _ _
      rw [p]
      exact readFair hl base ht a b e he
    intro d
    induction d with
    | zero => intro x; exact half_eq h g (by omega)
    | succ d ih =>
      intro x
      simp only [toss,Radix.force_eq] at ih ⊢
      rw [ih,ih]
  · rw [if_neg small,← g (a+b) (by omega) (by omega),fairValue,fullAverage (by omega)]
    simp only [rest,Radix.force_eq,Nat.sub_eq]
    exact readFree hl base (by omega) (by omega)

set_option maxRecDepth 96000 in
theorem readSide (hl : l+1 < 14) (base : FitsAt q (lim l) v f)
    (ht : padded T = true) (hu : bounded 1 U = true)
    (h : low q T v u = true) (g : AgreesHigh q v z 13 (q+1)) :
    FitsAt q (lim (l+2)) (even q U (half q T v u z) z) (blockValue q f U T) := by
  have hw : ∀ i ≤ 12, FitsAt q (lim (l+1)) (half q T v u z i) (oddValue q T f i) := by
    intro i hi a b e he
    rw [half_eq h g (by omega)]
    exact readOdd (by omega) base ht (.inl hi) he
  intro a b e he
  have ha : (a+b) + (q-(a+b)) ≤ q := by omega
  have hn : e ≤ q-(a+b) := by omega
  exact gateEnc (u := splitDot q (q-(a+b)) (a+b) (entry U (a+b) a) (half q T v u z))
    (x := splitValue (q-(a+b)) (a+b) (entry U (a+b) a) (oddValue q T f) e)
    (Nat.beq a 0 && Nat.ble (b+1) 8) (a+b)
    (fun s => readSplit hl hw ha hn s (row_upper hu s))
    (readFree hl (readBefore (by omega) base ht h g) ha hn)

theorem readRelay {aa bb : Rows} (hl : l+1 < 14) (base : FitsAt q (lim l) v f)
    (ha : low q rearA v aa = true) (hb : low q rearB v bb = true)
    (g : AgreesHigh q v z 13 (q+1)) :
    FitsAt q (lim (l+2)) (pair q v aa bb z) (pairValue q 1 f) := by
  intro a b e he
  exact avgRead (small_lim (show l+2 ≤ 14 by omega))
    (readSide hl base paddedA checkedA.boundF ha g a b e he)
    (readSide hl base paddedB checkedB.boundF hb g a b e he)
    (show e ≤ q-(a+b) by omega)
end
end Pair54.Row.Live.High.Cache.Paired.Relay

-- 2026-12-18, Kasimir. Check one pair of the high-load route.
-- the split column lemma comes from CodeWHighBatch by PiHiker
-- adapting matejbester PR 974.
namespace Pair54.Row.Live.High.Cache.Paired.PathPass
open Flow Pack Relay
set_option Elab.async false
set_option maxHeartbeats 96000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 100000

noncomputable section
def band (u v : V) (l r : ℕ) :=
  scan (r-l) fun d => force (Nat.add l d) fun m =>
    scan (Nat.add m 1) fun a => force (Nat.sub m a) fun b => Nat.beq (u a b) (v a b)

def Agrees (u v : V) (l r : ℕ) :=
  ∀ a b, l ≤ a+b → a+b < r → u a b = v a b

variable {q d i U n l r k : ℕ} {u v : V} {tab head topTab : Rows}
theorem agree (h : band u v l r = true) : Agrees u v l r := by
  intro a b lo hi
  unfold band at h
  have row := scanned h (show a+b-l < r-l by omega)
  simp only [Radix.force_eq,Nat.add_eq,Nat.sub_eq,Nat.add_sub_of_le lo] at row
  have eq := scanned (m := a+b+1) row (show a < a+b+1 by omega)
  simp only [Nat.beq_eq,Nat.add_sub_cancel_left] at eq
  exact eq

theorem Agrees.join (a : Agrees u v l k) (b : Agrees u v k r) : Agrees u v l r := by
  intro i j lo hi
  by_cases cut : i+j < k
  · exact a i j lo cut
  · exact b i j (by omega) hi

theorem Agrees.apply {L : ℕ} {f : Up.Table} (h : Agrees u v 0 (q+1))
    (base : FitsAt q L u f) : FitsAt q L v f := by
  intro a b e hi
  rw [← h a b (by omega) (by omega)]
  exact base a b e hi


def Ready (q d : ℕ) (v : V) := FitsAt q (lim (2*d)) v (scalar q 1 d)

theorem start (q : ℕ) : Ready q 0 (Pack.layers q 1 0) :=
  layers_ok (d := 0) (.inl rfl) (by decide)


theorem pass {aa bb roll : Rows} (h : Ready q d u) (hd : d < 6)
    (pa : Relay.low q rearA u aa = true) (pb : Relay.low q rearB u bb = true)
    (ph : AgreesHigh q u roll 13 (q+1))
    (p : Agrees (pair q u aa bb roll) v 0 (q+1)) :
    Ready q (d+1) v := by
  rw [Ready,Nat.mul_succ,scalar]
  exact p.apply (readRelay (l := 2*d) (by omega) h pa pb ph)

run_cmd relayAt 52 1
theorem init0 : sameAt 52 (Pack.layers 52 1 0) tab0 = true := by decide +kernel
theorem init : Ready 52 0 (saved 52 tab0) := by
  rw [← start_saved init0]
  exact readSteps (.inl rfl) (by decide)
theorem ca1 : Relay.low 52 rearA (saved 52 tab0) a1 = true := by decide +kernel
theorem cb1 : Relay.low 52 rearB (saved 52 tab0) b1 = true := by decide +kernel
theorem upper1a13 : AgreesHigh 52 (saved 52 tab0) roll1 13 24 := hi (by decide +kernel)
theorem upper1a24 : AgreesHigh 52 (saved 52 tab0) roll1 24 34 := hi (by decide +kernel)
theorem upper1a34 : AgreesHigh 52 (saved 52 tab0) roll1 34 44 := hi (by decide +kernel)
theorem upper1a44 : AgreesHigh 52 (saved 52 tab0) roll1 44 53 := hi (by decide +kernel)
theorem scan1a0 : Agrees (pair 52 (saved 52 tab0) a1 b1 roll1) (middleAt tab1) 0 4 := agree (by decide +kernel)
theorem scan1a4 : Agrees (pair 52 (saved 52 tab0) a1 b1 roll1) (middleAt tab1) 4 7 := agree (by decide +kernel)
theorem scan1a7 : Agrees (pair 52 (saved 52 tab0) a1 b1 roll1) (middleAt tab1) 7 9 := agree (by decide +kernel)
theorem scan1a9 : Agrees (pair 52 (saved 52 tab0) a1 b1 roll1) (middleAt tab1) 9 11 := agree (by decide +kernel)
theorem scan1a11 : Agrees (pair 52 (saved 52 tab0) a1 b1 roll1) (middleAt tab1) 11 12 := agree (by decide +kernel)
theorem scan1a12 : Agrees (pair 52 (saved 52 tab0) a1 b1 roll1) (middleAt tab1) 12 13 := agree (by decide +kernel)
theorem scan1a13 : Agrees (pair 52 (saved 52 tab0) a1 b1 roll1) (middleAt tab1) 13 20 := agree (by decide +kernel)
theorem scan1a20 : Agrees (pair 52 (saved 52 tab0) a1 b1 roll1) (middleAt tab1) 20 28 := agree (by decide +kernel)
theorem scan1a28 : Agrees (pair 52 (saved 52 tab0) a1 b1 roll1) (middleAt tab1) 28 36 := agree (by decide +kernel)
theorem scan1a36 : Agrees (pair 52 (saved 52 tab0) a1 b1 roll1) (middleAt tab1) 36 44 := agree (by decide +kernel)
theorem scan1a44 : Agrees (pair 52 (saved 52 tab0) a1 b1 roll1) (middleAt tab1) 44 53 := agree (by decide +kernel)
theorem step1 : Ready 52 1 (middleAt tab1) :=
  pass init (by decide) ca1 cb1 (((upper1a13.join upper1a24).join upper1a34).join upper1a44) ((((((((((scan1a0.join scan1a4).join scan1a7).join scan1a9).join scan1a11).join scan1a12).join scan1a13).join scan1a20).join scan1a28).join scan1a36).join scan1a44)
end
end Pair54.Row.Live.High.Cache.Paired.PathPass
