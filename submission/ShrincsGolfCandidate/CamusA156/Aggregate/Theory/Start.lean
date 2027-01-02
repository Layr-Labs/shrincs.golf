import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.MomentBasis
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingEnvelope
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingPayment
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GrowthRates
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Falling
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Offers
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RootPop
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.CurveGrade
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingStrong
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.PanelBase
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.PanelG16
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.PanelG32
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.PanelG64
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Late
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.TerminalWindow
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Overflow
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.StepNodes
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Coins
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.FlowSplit
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.FlowDays
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GateTables
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GuardBlend
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.AssemblyCaps
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.JoinAll
import ShrincsGolfCandidate.CamusA156.Aggregate.Grid.Band6

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_9f3983791676cb13
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_06c729b1d916a1af
open ShrincsGolfCandidate.M_8aa3fc03c80e7213
open ShrincsGolfCandidate.M_2a1f8d09c5435983
open ShrincsGolfCandidate.M_35c8e49272fde6d5
open ShrincsGolfCandidate.M_fbc3a77d81a3cdbe
open ShrincsGolfCandidate.M_fb8cd8213a763849
open ShrincsGolfCandidate.M_b380035546dec2a5
open ShrincsGolfCandidate.M_a291259801c79503
open ShrincsGolfCandidate.M_d5e4191c638e09e0
open ShrincsGolfCandidate.M_f036f3a7685add3e
open ShrincsGolfCandidate.M_8a4e1aa34c73ca93
open ShrincsGolfCandidate.M_624253bdba3d15b5

open ShrincsGolfCandidate.M_e6561a166a4c7055
open ShrincsGolfCandidate.M_ac7a6ce3c51b6faf

open ShrincsGolfCandidate.M_45ad1de739daae36
open ShrincsGolfCandidate.M_5a0a278e1fc7e1e1

open ShrincsGolfCandidate.M_2daee235e8c9e93f
open ShrincsGolfCandidate.M_69c5c9e117fe512c
open ShrincsGolfCandidate.M_2f1a4316edc8af63

open ShrincsGolfCandidate.M_75ff112a10769850
open ShrincsGolfCandidate.M_0ac9c06207527726
open ShrincsGolfCandidate.M_e838ddc691ddff54
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateStart
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateFlow (force force_eq invoiceQ)

open ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateGuard ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateGuard.Forget

def choose (a : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom) : Bool := !a.d
def bill (P : Frame) (n h k role pin : Nat) :=
  encode (transfer 0 h k role pin (P.after false n (Nat.add k pin)))
def plain (P : Frame) (n h k : Nat) := bill P n h k 0 0
def jump (P : Frame) (n h k b : Nat) :=
  encode (transfer 0 h k 1 b (P.after false n (Nat.add k 4)))
def base (F : Frame) (n h role : Nat) :=
  encode (transfer 0 h 0 role 0 (F.after false n 4))
def turn (F : Frame) (i n h : Nat) (hs : List Hit) (a b : Nat) :=
  Nat.add (scaleIf (F.cost false i hs a) (base F n h 2))
    (scaleIf (F.cost false i hs b) (Visit.top F false n))
def send (F P : Frame) (i n k h : Nat) (hs : List Hit) (a b : Nat) :=
  scaleIf (F.cost false i hs a) (bill P n h k 1 b)
def charge (F P : Frame) : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom → Nat
  | ⟨i,n,k,h,l,a,c,_,hs⟩ =>
    let w := fun v => weight (F.stock i l v) a c
    match hs.length with
    | 0 => Nat.mul (w false) (scaleIf (F.cost false i hs 0) (plain P n h k))
    | 1 =>
      let s := send F P i n k h hs
      let r := turn F i n h hs
      Nat.add (Nat.mul (w false) (Nat.add (s 0 1) (Nat.add (s 1 2) (Nat.add (s 2 3) (r 3 4)))))
              (Nat.mul (w true) (r 5 6))
    | len+2 =>
      let v := F.cost false i hs
      let u := jump P n h k
      Nat.add (Nat.mul (w false) (Nat.add (scaleIf (v 0) (u (2*(len+2)))) (scaleIf (v 1) (u (3*(len+2))))))
              (Nat.mul (w true) (scaleIf (v 2) (base F n h 3)))

def start (q : Stage) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i m k : Nat) :=
  let xs := (program q.plan q.w d i k).filter choose
  if AggregateFlow.exactAt m t then
    bindN (firstTwo t) fun u =>
    force (decide (t.length < 4)) fun sh =>
    bindN (if sh then 0 else costly t 2) fun g =>
    force (t.head? != some 0) fun head =>
    Short.retain t fun v =>
      let F := resetView q.b q.z false q.f Y 0 u 0 g sh head
      let P := Access.single q.b q.z false q.f Y v
      total xs (charge F P)
  else
    bindN (classOf m t) fun a =>
      let F := Access.group q.b q.z false q.f Y (pool m a)
      total xs (charge F F)

/-- The restriction comes directly from the opening guard. All surviving
profiles read cost only at false. This is why no price information for
other observations is needed in the specialized opening calculation. -/
theorem charge_eq (F P E : Frame)
    (stock : F.stock = E.stock) (cost : F.cost false = E.cost false)
    (baseEq : ∀ n, F.after false n 4 = E.after false n 4)
    (next : P.after = E.after)
    (a : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom) (ha : choose a) :
    charge F P a = walk E 0 a := by
  cases a with
  | mk i n k h r a c d hs =>
    simp [choose] at ha
    subst d
    delta walk
    dsimp only
    rw [if_pos (Or.inr rfl)]
    simp only [charge]
    match hlen : hs.length with
    | 0 =>
      delta plain bill
      simp only [stock,cost,next]
      rfl
    | 1 =>
      delta send turn base bill Visit.top
      simp only [stock,cost,next,baseEq]
      rfl
    | _+2 =>
      delta jump base
      simp only [stock,cost,next,baseEq]
      rfl

theorem tally (F P E : Frame) (xs : List ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom)
    (stock : F.stock = E.stock) (cost : F.cost false = E.cost false)
    (baseEq : ∀ n, F.after false n 4 = E.after false n 4)
    (next : P.after = E.after) :
    total (xs.filter choose) (charge F P) = total xs (walk E 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : choose a
    · simp only [List.filter_cons,h,if_true]
      change charge _ _ a + AggregateCoins.total _ _ = walk _ _ a + AggregateCoins.total _ _
      rw [charge_eq F P E stock cost baseEq next a h,ih]
    · simp only [List.filter_cons,h,Bool.false_eq_true,if_false]
      have hz : walk E 0 a = 0 := by
        cases a with
        | mk i n k h' r a c d hs =>
          simp [choose] at h
          subst d
          rfl
      change _ = walk E 0 a + AggregateCoins.total _ _
      rw [hz,Nat.zero_add,ih]

theorem opening (q : Stage) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i m k : Nat)
    (hj : q.j = 0) (he : (basis q.w).late = false) :
    start q Y d t i m k = Access.path q.plan q.b q.z q.j q.f Y q.w d t i m k := by
  delta Access.path Access.run start
  simp only [hj,he,Nat.beq_refl,if_true]
  split
  · simp only [bindN_eq,force_eq,Short.retain_eq]
    have h := key_eq q.b q.z false q.f Y t
    apply tally
    · have e := congrArg Frame.stock h
      exact e
    · have e := congrArg (fun w => w.cost false) h
      exact e
    · intro n
      rfl
    · funext d n k
      simp only [Access.single,bindN_eq,update,List.take_take,Nat.min_self]
  · simp only [bindN_eq]
    exact tally _ _ _ _ rfl rfl (fun _ => rfl) rfl

def path (q : Stage) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i m k : Nat) :=
  if Nat.beq q.j 0 && !(basis q.w).late then
    start q Y d t i m k
  else Access.path q.plan q.b q.z q.j q.f Y q.w d t i m k

theorem path_eq (q : Stage) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i m k : Nat) :
    path q Y d t i m k = Access.path q.plan q.b q.z q.j q.f Y q.w d t i m k := by
  unfold path
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    exact opening q Y d t i m k (Nat.eq_of_beq_eq_true h.1) (by simpa using h.2)
  rfl

def inner (q : Stage) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i : Nat) :=
  let go := path q Y d t i
  Nat.add (go q.plan.small 0) (Nat.add (go q.plan.medium 1) (go q.plan.large 2))

def accept (q : Stage) (Y Z : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i : Nat) : Bool :=
  let v := credit (highN q.b q.z q.M Y q.a d i)
  if Nat.ble 7 i then leVector v (Z d t i) else
    bindN (inner q Y d t i) fun p =>
      Nat.blt p limit && leVector (fun k => Nat.add (v k) (invoiceQ (read p k))) (Z d t i)

def box (q : Stage) (Y Z : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (rows ts : List Nat) :=
  rows.all fun r =>
    force (Nat.ble 8 r) fun d =>
    bindN (Nat.mod r 8) fun i =>
      ts.all fun ti => bindN ti fun ti => accept q Y Z d (tagTab.get ti) i

variable {q : Stage} {Y Z : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells} {r s t u : List Nat}

theorem box_eq : box q Y Z r t = q.rectangle Y Z r t := by
  delta Stage.rectangle Stage.checkAt Stage.accept ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.inner
  simp only [box,force_eq,bindN_eq,accept,inner,path_eq,Access.path_eq]

theorem carry (h : Verify.box q Y Z r t) : box q Y Z r t := by
  rw [box_eq,← Verify.box_eq]
  exact h

theorem rows (h : box q Y Z r t) (g : box q Y Z s t) : box q Y Z (r++s) t := by
  rw [box_eq] at *
  exact vertical h g

theorem columns (h : box q Y Z r t) (g : box q Y Z r u) : box q Y Z r (t++u) := by
  rw [box_eq] at *
  exact horizontal h g

theorem check (h : box q Y Z r (List.range 121)) (hr : r = List.range 16) : q.checked Y Z := by
  rw [box_eq,hr] at h
  exact from_rectangle h

end AggregateStart
end

end ShrincsGolfCandidate.M_9f3983791676cb13
