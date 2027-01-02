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
import ShrincsGolfCandidate.CamusA156.Aggregate.Grid.Band6
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Start

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_c41ab0cf0b334f31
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
namespace AggregateVanish
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateFlow (force force_eq invoiceQ)

open ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateGuard ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateGuard.Forget

/-- Short histories select slot 10 for every loss. If the first five
prices for one hit (first two for several hits) vanish there, only
reset terms can be charged. The test reads the supplied book itself. -/
def zeros (f : Book) (z : Nat) (hs : List Hit) (a : Nat) (h : Bool) (m : Nat) : Bool :=
  let p := fun k => Access.request f z hs k (Nat.add (Nat.mul a 11) 10,h)
  Nat.beq (p 0) 0 && Nat.beq (p 1) 0 && (Nat.beq m 2 ||
    (Nat.beq (p 2) 0 && (Nat.beq (p 3) 0 && Nat.beq (p 4) 0)))

def universal (f : Book) (z : Nat) (hs : List Hit) (m : Nat) :=
  (List.range 5).all fun a =>
    bindN a fun a => zeros f z hs a false m && zeros f z hs a true m

def zeroLine (F : Frame) : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom → Nat
  | ⟨i,n,_,_,r,a,c,d,hs⟩ =>
    let w := weight (F.stock i r true) a c
    match hs.length with
    | 0 => 0
    | 1 => Nat.mul w (Visit.reset F i n d hs 5 6)
    | _+2 => Nat.mul w (scaleIf (F.cost d i hs 2) (Visit.cut F d n))

def prune (f : Book) (z : Nat) (a : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom) :=
  match a.hs.length with
  | 0 => false
  | 1 => universal f z a.hs 5
  | _+2 => universal f z a.hs 2

/-- The reduced subtotal needs just the first two sums and the head flag. -/
def subtotal (b : Band) (z : Nat) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (t : Tag) (xs : List ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom) :=
  bindN (t.take 1).sum fun x =>
  bindN (firstTwo t) fun u =>
  force (t.head? != some 0) fun head =>
    total xs (zeroLine (resetView b z false f Y x u 0 0 true head))

variable {b : Band} {z : Nat} {f : Book} {Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells} {t : Tag} {hs : List Hit}

theorem atObs {m : Nat} (h : universal f z hs m) (a : Nat) (ha : a < 5) (v : Bool) :
    zeros f z hs a v m := by
  unfold universal at h
  have g := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  rw [bindN_eq,Bool.and_eq_true] at g
  cases v
  · exact g.1
  · exact g.2

theorem charges (b : Band) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) {m : Nat} (ht : t.length < 4)
    (h : universal f z hs m) (d : Bool) (i : Nat) :
    let p := (Access.single b z false f Y t).cost d i hs
    p 0 = 0 ∧ p 1 = 0 ∧ (m = 2 ∨ (p 2 = 0 ∧ (p 3 = 0 ∧ p 4 = 0))) := by
  have hl : loss d i t < 5 := Nat.lt_succ_of_le (Nat.min_le_left _ _)
  have hh := atObs h _ hl (t.head? != some 0)
  simp only [zeros, Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at hh
  delta Access.single observation AggregateRatesBook.hot
  simp only [force_eq,bindN_eq,Bool.false_eq_true,if_false,ht,if_true]
  exact ⟨hh.1.1,hh.1.2,hh.2⟩

theorem noLeft (F : Frame) (i n k : Nat) (d : Bool) (hs : List Hit) (w : Bool → Nat)
    (h0 : F.cost d i hs 0 = 0) (h1 : F.cost d i hs 1 = 0)
    (h2 : F.cost d i hs 2 = 0) (h3 : F.cost d i hs 3 = 0)
    (h4 : F.cost d i hs 4 = 0) :
    Nat.mul (w true) (Visit.reset (blank F) i n d hs 5 6) = Visit.pay F i n k d hs w 1 := by
  delta Visit.pay Visit.send Visit.reset
  simp only [h0,h1,h2,h3,h4,scaleIf_eq,
    Nat.mul_eq,Nat.add_eq,Nat.zero_mul,Nat.add_zero,Nat.mul_zero,Nat.zero_add]
  rfl

theorem noJump (F : Frame) (i n k : Nat) (d : Bool) (hs : List Hit) (w : Bool → Nat)
    (h0 : F.cost d i hs 0 = 0) (h1 : F.cost d i hs 1 = 0) (l : Nat) :
    Nat.mul (w true) (scaleIf (F.cost d i hs 2) (Visit.cut (blank F) d n)) =
      Visit.pay F i n k d hs w (l+2) := by
  delta Visit.pay Visit.jump
  simp only [h0,h1,scaleIf_eq,Nat.mul_eq,Nat.add_eq,
    Nat.zero_mul,Nat.add_zero,Nat.mul_zero,Nat.zero_add]
  rfl

theorem oneLine (b : Band) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (ht : t.length < 4) (a : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom) (ha : prune f z a) :
    let F := Access.single b z false f Y t
    zeroLine (blank F) a = Visit.visit F a := by
  cases a with
  | mk i n k x r u v d hs =>
    simp only [prune] at ha
    delta Visit.visit
    simp only [zeroLine]
    match hlen : hs.length with
    | 0 => simp [hlen] at ha
    | 1 =>
      rw [hlen] at ha
      have hh := charges b Y (m:=5) ht ha d i
      obtain ⟨h0,h1,h2⟩ := hh
      obtain ⟨h2,h3,h4⟩ := h2.resolve_left (by decide)
      exact noLeft _ _ n k _ _ (fun c => weight ((Access.single b z false f Y t).stock i r c) u v)
        h0 h1 h2 h3 h4
    | l+2 =>
      rw [hlen] at ha
      obtain ⟨h0,h1,_⟩ := charges b Y (m:=2) ht ha d i
      exact noJump _ _ n k _ _ (fun c => weight ((Access.single b z false f Y t).stock i r c) u v)
        h0 h1 l

theorem subtotal_eq (b : Band) (z : Nat) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (t : Tag)
    (ht : t.length < 4) (xs : List ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom) :
    subtotal b z f Y t xs =
      total xs (zeroLine (blank (Access.single b z false f Y t))) := by
  have h := key_eq b z false f Y t
  simp only [ht,decide_true,Bool.or_true,if_true] at h
  simp only [subtotal,force_eq,bindN_eq,h]

theorem splitEarly (b : Band) (z : Nat) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (t : Tag)
    (ht : t.length < 4) (xs : List ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom) :
    let F := Access.single b z false f Y t
    Nat.add (subtotal b z f Y t (xs.filter (prune f z)))
      (total (xs.filter fun a => !prune f z a) (Visit.visit F)) = total xs (Visit.visit F) := by
  rw [subtotal_eq b z f Y t ht]
  let F := Access.single b z false f Y t
  change total _ (zeroLine (blank F)) + total _ (Visit.visit F) = total _ (Visit.visit F)
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : prune f z a
    · simp only [List.filter_cons,ha,Bool.not_true,Bool.false_eq_true,if_true,if_false]
      have hp : zeroLine (blank F) a = Visit.visit F a := oneLine b Y ht a ha
      change zeroLine (blank F) a + AggregateCoins.total _ _ + AggregateCoins.total _ _ = Visit.visit F a + AggregateCoins.total _ _
      rw [hp,Nat.add_assoc,ih]
    · have he := Bool.eq_false_iff.mpr ha
      simp only [List.filter_cons,he,Bool.not_false,Bool.false_eq_true,if_true,if_false]
      change AggregateCoins.total _ _ + (Visit.visit F a + AggregateCoins.total _ _) = Visit.visit F a + AggregateCoins.total _ _
      rw [Nat.add_left_comm,ih]

/-- If any price test fails, its atom stays in the original sum. -/
def step (q : Stage) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i m k : Nat) :=
  if !(Nat.beq q.j 0) && AggregateFlow.exactAt m t &&
      !(basis q.w).late && Nat.ble t.length 3 then
    let xs := program q.plan q.w d i k
    let cheap := prune q.f q.z
    Nat.add (subtotal q.b q.z q.f Y t (xs.filter cheap))
      (total (xs.filter (fun a => !(cheap a))) (Visit.visit (Access.single q.b q.z false q.f Y t)))
  else Forget.localPath q Y d t i m k

theorem step_eq (q : Stage) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i m k : Nat) :
    step q Y d t i m k = Access.path q.plan q.b q.z q.j q.f Y q.w d t i m k := by
  unfold step
  split
  · rename_i h
    simp only [Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨⟨⟨hn,hex⟩,hlt⟩,ht⟩ := h
    delta Access.path Access.run
    have hl : (basis q.w).late = false := by simpa using hlt
    have hz : Nat.beq q.j 0 = false := by simpa using hn
    simp only [hex,hl,hz,Bool.false_eq_true,if_true,if_false]
    exact splitEarly q.b q.z q.f Y t (by omega) _
  · exact Forget.localPath_eq q Y d t i m k
def inner (q : Stage) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i : Nat) :=
  let go := step q Y d t i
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
  simp only [box,force_eq,bindN_eq,accept,inner,step_eq,Access.path_eq]

theorem carry (h : Forget.box q Y Z r t) : box q Y Z r t := by
  rw [box_eq,← Forget.box_eq]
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

end AggregateVanish
end

end ShrincsGolfCandidate.M_c41ab0cf0b334f31
