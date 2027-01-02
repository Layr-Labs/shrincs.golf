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
import ShrincsGolfCandidate.CamusText.Tables

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_e838ddc691ddff54
open ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong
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
-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 25000

noncomputable section
namespace AggregateGuard.Digits
open ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard (caps Vector Cells)
open A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open AggregateRing

/-- The candidate is arbitrary. Soundness is always about the decoded
natural numbers. A row has up to 121 distinct records. Each component
may be specified by its difference from an earlier component. -/
noncomputable def emit (data spec old i : Nat) : Nat :=
  bindN (lane 40 spec i) fun m =>
  bindN (Nat.land m 127) fun offset =>
  bindN (Nat.land (Nat.shiftRight m 7) 31) fun width =>
  bindN (Nat.land (Nat.shiftRight m 12) 33554431) fun init =>
  bindN (lane 24 old (Nat.shiftRight m 37)) fun prev =>
  bindN (Nat.land (Nat.shiftRight data offset) (Nat.sub (Nat.shiftLeft 1 width) 1)) fun step =>
  bindN (Nat.sub (Nat.add (Nat.add prev init) step) 16777216) fun price =>
    Nat.add old (Nat.shiftLeft price (Nat.mul i 24))

noncomputable def record (data spec : Nat) : Nat :=
  let go := emit data spec
  bindN (go 0 0) fun a =>
  bindN (go a 1) fun b =>
  bindN (go b 2) fun c =>
  bindN (go c 3) fun d => go d 4

noncomputable def expand (bits num : Nat) : Nat :=
  if Nat.beq num 0 then 0 else
    bindN (Nat.shiftLeft 1 bits) fun lead =>
    Nat.shiftLeft (Nat.add lead (Nat.land num (Nat.sub lead 1))) (Nat.shiftRight num bits)

noncomputable def get (bits row ti : Nat) : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Vector :=
  bindN (lane 7 row ti) fun index =>
  bindN (Nat.land (Nat.shiftRight row 847) 127) fun width =>
  bindN (Nat.land (Nat.shiftRight row 854) (Nat.sub (Nat.shiftLeft 1 200) 1)) fun spec =>
  bindN (Nat.land (Nat.shiftRight row (Nat.add 1054 (Nat.mul width index)))
    (Nat.sub (Nat.shiftLeft 1 width) 1)) fun data =>
  bindN (record data spec) fun u =>
    let val := fun k => bindN (lane 24 u k) (expand bits)
    caps (val 0) (val 1) (val 2) (val 3) (val 4)

noncomputable def rows (bits : Nat) (r : Tab Nat) : Cells :=
  fun d t i => bindN (Nat.add (if d then 8 else 0) i) fun a =>
    bindN (tagToIdx t) fun ti => get bits (r.get a) ti

end AggregateGuard.Digits
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

noncomputable section
namespace AggregateAssembly
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.RootCharge (rootFee)
open AggregateRing AggregateMoment AggregateOffers AggregateRatesBook AggregateCoins
open AggregateRing.Strong (scheme)
open AggregateFinalWindow (finalDates fixed)
open AggregateCurve (along)
open AggregateGuard (Point Cells Stage Task input rates)

noncomputable def earlyDates := [0,3,6,9,12,15,18,21,24,27]
abbrev Family := Band → Nat → Book

noncomputable def table (F : Family) (b : Band) (j : Nat) :=
  if 30 ≤ j then fixed b.start j else F b j

noncomputable def entries (F : Family) (b : Band) := input b (table F b)

noncomputable def Quoted (b : Band) (G : Nat → Book) :=
  ∀ j ∈ earlyDates,
    Proper ((G j).tariff b) ∧
    (∀ u : Owner, Sufficient b (kind (width u) j) j ((G j).tariff b)) ∧
    AggregateModel.DebtFits b j (along (G j).prior b)

noncomputable def Fits (F : Family) := ∀ d ∈ scheme, Quoted d.band (F d.band)

theorem dates_split {j : Nat} (hj : j ∈ dates) :
    (j ∈ earlyDates ∧ ¬30 ≤ j ∧ (basis (kind 32 j)).late = false) ∨
    (j ∈ finalDates ∧ 30 ≤ j ∧ (basis (kind 32 j)).late = true) := by
  change j ∈ [36,33,30,27,24,21,18,15,12,9,6,3,0] at hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem sound {F : Family} (hf : Fits F) (hl : AggregateLate.Valid AggregateLate.shared)
    (d : AggregateRing.Plan) (hd : d ∈ scheme) : Valid d.band rootFee (entries F d.band) := by
  have good (j : Nat) (hj : j ∈ dates) :
      Proper ((entries F d.band).tariff j) ∧
      (∀ u : Owner, Sufficient d.band (kind (width u) j) j ((entries F d.band).tariff j)) ∧
      AggregateModel.DebtFits d.band j ((entries F d.band).prior j) := by
    delta entries input table
    dsimp only
    rcases dates_split hj with ⟨hm,hj,he⟩ | ⟨hm,hj,he⟩
    · rw [if_neg hj,he]
      exact hf d hd j hm
    · rw [if_pos hj,he]
      exact AggregateFinalWindow.finished hl hd hm
  exact ⟨AggregateTerminal.sound hd,fun j hj => (good j hj).1,
    fun u j hj => (good j hj).2.1 u,fun j hj => (good j hj).2.2⟩

noncomputable def task (F : Family) (b : Band) (v : Point) (p : AggregateGuard.Plan) : Task :=
  ⟨b,table F b,v,AggregateTables.fees b,p⟩

theorem valid (F : Family) {d : AggregateRing.Plan} (hd : d ∈ scheme)
    (v : Point) (p : AggregateGuard.Plan) : (task F d.band v p).Valid := by
  refine ⟨?_,AggregateTables.verified hd⟩
  change ceiling d.band ≤ 79
  simp only [scheme,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

noncomputable def finish (b : Band) (v : Point) : Stage :=
  ⟨⟨0,0,0,7,7,0,0⟩,b,.last,AggregateTables.fees b .last,v.tick,36,fixed b.start 36⟩

theorem charge (F : Family) {d : AggregateRing.Plan} (hd : d ∈ scheme)
    (v : Point) (p : AggregateGuard.Plan) (Y : AggregateGuard.Cells) (u : Nat)
    (h : (task F d.band v p).Ready 11 Y) (hu : (finish d.band v).bill Y u) :
    Pays (Task.due d.band v (rated (model (entries F))))
      (AggregateCoins.ceil (Nat.mul (bandNumerator d.band) u) 1000) :=
  Task.receipt (valid F hd v p) h hu (entries F) rfl

theorem enough {F : Family} (hf : Fits F) (hl : AggregateLate.Valid AggregateLate.shared)
    {u : Nat} (h : Pays (AggregateGuard.bill (rated (model (entries F)))) u)
    (ht : AggregateGuard.budget u) :
    AggregateRing.estimate Word.verified rootFee .strong ≤ Tier.strong.alloc :=
  AggregateGuard.sufficient (sound hf hl) h ht
end AggregateAssembly
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 29900
set_option exponentiation.threshold 5500
set_option Elab.async false
noncomputable section

namespace AggregateCaps
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid A156.RowsClosed.Window
open A156.RowsClosed.RootCharge (rootFee)
open AggregateAssembly AggregateRing.Strong AggregateCoins AggregateMoment
open AggregateGuard (Point Task points)
open AggregateGuard.Digits (rows)
open AggregateOffers (model rated bandNumerator)
theorem in0 : block0 ∈ scheme := by simp only [scheme,List.mem_cons,List.not_mem_nil,or_false]; exact Or.inl True.intro
theorem in1 : block1 ∈ scheme := by simp only [scheme,List.mem_cons,List.not_mem_nil,or_false]; exact Or.inr (Or.inl True.intro)
theorem in2 : block2 ∈ scheme := by simp only [scheme,List.mem_cons,List.not_mem_nil,or_false]; exact Or.inr (Or.inr (Or.inl True.intro))
theorem in3 : block3 ∈ scheme := by simp only [scheme,List.mem_cons,List.not_mem_nil,or_false]; exact Or.inr (Or.inr (Or.inr (Or.inl True.intro)))
theorem in4 : block4 ∈ scheme := by simp only [scheme,List.mem_cons,List.not_mem_nil,or_false]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro))))
theorem in5 : block5 ∈ scheme := by simp only [scheme,List.mem_cons,List.not_mem_nil,or_false]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl True.intro)))))
theorem in6 : block6 ∈ scheme := by simp only [scheme,List.mem_cons,List.not_mem_nil,or_false]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (True.intro))))))

noncomputable def v0 : Point := (points block0).getD 1 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan0 : AggregateGuard.Plan := ⟨0,20,2,1,3,1,2⟩
noncomputable def t0 (F : Family) := task F band0 v0 plan0

noncomputable def v1 : Point := (points block0).getD 2 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan1 : AggregateGuard.Plan := ⟨0,20,2,2,4,1,2⟩
noncomputable def t1 (F : Family) := task F band0 v1 plan1

noncomputable def v2 : Point := (points block0).getD 0 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan2 : AggregateGuard.Plan := ⟨0,6,2,3,4,1,2⟩
noncomputable def t2 (F : Family) := task F band0 v2 plan2

noncomputable def v3 : Point := (points block1).getD 1 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan3 : AggregateGuard.Plan := ⟨0,6,2,3,5,1,2⟩
noncomputable def t3 (F : Family) := task F band1 v3 plan3

noncomputable def v4 : Point := (points block1).getD 2 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan4 : AggregateGuard.Plan := ⟨0,6,2,4,5,1,2⟩
noncomputable def t4 (F : Family) := task F band1 v4 plan4

noncomputable def v5 : Point := (points block1).getD 3 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan5 : AggregateGuard.Plan := ⟨0,6,2,3,5,1,2⟩
noncomputable def t5 (F : Family) := task F band1 v5 plan5

noncomputable def v6 : Point := (points block1).getD 0 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan6 : AggregateGuard.Plan := ⟨0,6,2,4,5,1,2⟩
noncomputable def t6 (F : Family) := task F band1 v6 plan6

noncomputable def v7 : Point := (points block2).getD 1 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan7 : AggregateGuard.Plan := ⟨0,6,2,4,5,1,2⟩
noncomputable def t7 (F : Family) := task F band2 v7 plan7

noncomputable def v8 : Point := (points block2).getD 2 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan8 : AggregateGuard.Plan := ⟨0,6,2,4,6,1,2⟩
noncomputable def t8 (F : Family) := task F band2 v8 plan8

noncomputable def v9 : Point := (points block2).getD 3 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan9 : AggregateGuard.Plan := ⟨0,6,2,4,6,1,2⟩
noncomputable def t9 (F : Family) := task F band2 v9 plan9

noncomputable def v10 : Point := (points block2).getD 4 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan10 : AggregateGuard.Plan := ⟨0,6,2,4,6,1,2⟩
noncomputable def t10 (F : Family) := task F band2 v10 plan10

noncomputable def v11 : Point := (points block2).getD 0 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan11 : AggregateGuard.Plan := ⟨0,6,2,4,5,1,2⟩
noncomputable def t11 (F : Family) := task F band2 v11 plan11

noncomputable def v12 : Point := (points block3).getD 1 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan12 : AggregateGuard.Plan := ⟨0,6,2,4,5,1,2⟩
noncomputable def t12 (F : Family) := task F band3 v12 plan12

noncomputable def v13 : Point := (points block3).getD 2 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan13 : AggregateGuard.Plan := ⟨0,6,2,4,5,1,2⟩
noncomputable def t13 (F : Family) := task F band3 v13 plan13

noncomputable def v14 : Point := (points block3).getD 3 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan14 : AggregateGuard.Plan := ⟨0,6,2,4,5,1,2⟩
noncomputable def t14 (F : Family) := task F band3 v14 plan14

noncomputable def v15 : Point := (points block3).getD 4 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan15 : AggregateGuard.Plan := ⟨0,6,2,4,5,1,2⟩
noncomputable def t15 (F : Family) := task F band3 v15 plan15

noncomputable def v16 : Point := (points block3).getD 0 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan16 : AggregateGuard.Plan := ⟨0,6,2,3,5,1,2⟩
noncomputable def t16 (F : Family) := task F band3 v16 plan16

noncomputable def v17 : Point := (points block4).getD 1 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan17 : AggregateGuard.Plan := ⟨0,6,2,3,5,1,2⟩
noncomputable def t17 (F : Family) := task F band4 v17 plan17

noncomputable def v18 : Point := (points block4).getD 2 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan18 : AggregateGuard.Plan := ⟨0,6,2,3,5,1,2⟩
noncomputable def t18 (F : Family) := task F band4 v18 plan18

noncomputable def v19 : Point := (points block4).getD 3 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan19 : AggregateGuard.Plan := ⟨0,6,2,3,5,1,2⟩
noncomputable def t19 (F : Family) := task F band4 v19 plan19

noncomputable def v20 : Point := (points block4).getD 0 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan20 : AggregateGuard.Plan := ⟨0,6,2,3,4,1,2⟩
noncomputable def t20 (F : Family) := task F band4 v20 plan20

noncomputable def v21 : Point := (points block5).getD 1 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan21 : AggregateGuard.Plan := ⟨0,6,2,3,4,1,2⟩
noncomputable def t21 (F : Family) := task F band5 v21 plan21

noncomputable def v22 : Point := (points block5).getD 2 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan22 : AggregateGuard.Plan := ⟨0,6,2,3,4,1,2⟩
noncomputable def t22 (F : Family) := task F band5 v22 plan22

noncomputable def v23 : Point := (points block5).getD 0 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan23 : AggregateGuard.Plan := ⟨0,6,2,2,4,1,1⟩
noncomputable def t23 (F : Family) := task F band5 v23 plan23

noncomputable def v24 : Point := (points block6).getD 1 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan24 : AggregateGuard.Plan := ⟨0,6,2,2,4,1,2⟩
noncomputable def t24 (F : Family) := task F band6 v24 plan24

noncomputable def v25 : Point := (points block6).getD 2 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan25 : AggregateGuard.Plan := ⟨0,6,2,2,4,1,2⟩
noncomputable def t25 (F : Family) := task F band6 v25 plan25

noncomputable def v26 : Point := (points block6).getD 0 ⟨0,fun _ => 0,fun _ => 0⟩
noncomputable def plan26 : AggregateGuard.Plan := ⟨0,6,2,1,3,1,2⟩
noncomputable def t26 (F : Family) := task F band6 v26 plan26

end AggregateCaps
end

open ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard
-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateGuard.Visit
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateFlow (force force_eq invoiceQ)

/-- After the two opening calculations the value of first has
disappeared. A reset needs only the middle two coordinates. -/
noncomputable def none (F : Frame) (d : Bool) (n k : Nat) :=
  encode (transfer 1 0 k 0 0 (F.after d n k))

noncomputable def pin (F : Frame) (d : Bool) (n k u : Nat) :=
  let v := F.after d n k
  let a := v .repaired
  let x := tilted u (v .compact)
  encode (caps a a (v .broad) x x)

noncomputable def both (F : Frame) (d : Bool) (n : Nat) :=
  let v := F.after d n 4
  let a := v .repaired
  encode (caps a (Nat.add a (v .broad)) 0 0 0)

noncomputable def top (F : Frame) (d : Bool) (n : Nat) :=
  extra 2 (F.after d n 4)

noncomputable def cut (F : Frame) (d : Bool) (n : Nat) :=
  let v := F.after d n 4
  let a := Nat.add (v .repaired) (v .broad)
  encode (caps a a 0 0 0)

noncomputable def send (F : Frame) (i n k : Nat) (d : Bool) (hs : List Hit) (a b : Nat) :=
  scaleIf (F.cost d i hs a) (bindN (Nat.add k b) fun u => pin F d n u u)

noncomputable def reset (F : Frame) (i n : Nat) (d : Bool) (hs : List Hit) (a b : Nat) :=
  Nat.add (scaleIf (F.cost d i hs a) (both F d n))
    (scaleIf (F.cost d i hs b) (top F d n))

noncomputable def jump (F : Frame) (i n k : Nat) (d : Bool) (hs : List Hit) (a b : Nat) :=
  scaleIf (F.cost d i hs a) (bindN (Nat.add k b) fun u => pin F d n (Nat.add k 4) u)

noncomputable def pay (F : Frame) (i n k : Nat) (d : Bool) (hs : List Hit) (w : Bool → Nat) : Nat → Nat
  | 0 => Nat.mul (w false) (scaleIf (F.cost d i hs 0) (none F d n k))
  | 1 =>
    let s := send F i n k d hs
    let r := reset F i n d hs
    Nat.add (Nat.mul (w false) (Nat.add (s 0 1) (Nat.add (s 1 2) (Nat.add (s 2 3) (r 3 4)))))
            (Nat.mul (w true) (r 5 6))
  | l+2 =>
    let u := jump F i n k d hs
    Nat.add (Nat.mul (w false) (Nat.add (u 0 (2*(l+2))) (u 1 (3*(l+2)))))
            (Nat.mul (w true) (scaleIf (F.cost d i hs 2) (cut F d n)))

noncomputable def visit (F : Frame) : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom → Nat
  | ⟨i,n,k,_,r,a,c,d,hs⟩ =>
    pay F i n k d hs (fun u => weight (F.stock i r u) a c) hs.length

noncomputable def path (s : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Plan) (b : Band) (z j : Nat) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (w : Kind)
    (d : Bool) (t : Tag) (i m k : Nat) :=
  run b z (basis w).late f Y m t fun F =>
    total (program s w d i k) (if Nat.beq j 0 then walk F j else visit F)

theorem pay_eq (F : Frame) (i n k h j : Nat) (d : Bool) (hs : List Hit)
    (w : Bool → Nat) (l : Nat) (hj : j ≠ 0) :
    pay F i n k d hs w l = grouped (sparse F j i n k h d hs) w l := by
  cases j with
  | zero => contradiction
  | succ j =>
    match l with
    | 0 | 1 | _+2 => rfl

theorem visit_eq (F : Frame) (j : Nat) (hj : j ≠ 0) (a : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom) :
    visit F a = walk F j a := by
  cases a with
  | mk i n k h r a c d hs =>
    delta visit walk
    dsimp only
    rw [if_pos (Or.inl hj)]
    exact pay_eq F i n k h j d hs _ _ hj

theorem path_eq (s : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Plan) (b : Band) (z j : Nat) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (w : Kind)
    (d : Bool) (t : Tag) (i m k : Nat) :
    path s b z j f Y w d t i m k = ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.path s b z j f Y w d t i m k := by
  have aux (F : Frame) : (if Nat.beq j 0 then walk F j else visit F) = walk F j := by
    split
    · rfl
    next he =>
      exact funext (visit_eq F j (fun h => he (by rw [h]; rfl)))
  delta path ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.path
  simp only [aux]

end AggregateGuard.Visit
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateGuard.Access
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateFlow (force force_eq invoiceQ)

/-- Factor the projections before evaluating the polynomial. The same
coefficient vector has one price for every use at this point. -/
noncomputable def atPointer (f : Book) (z p : Nat) :=
  bindN (f.words.get (Nat.shiftRight p 7)) fun v =>
  bindN (Nat.shiftRight v (Nat.mul 32 (Nat.land p 127))) fun s =>
    AggregateCoins.eval (readSeries 8 s) z

noncomputable def atWord (f : Book) (z w i : Nat) :=
  bindN (lane 16 w i) (atPointer f z)

noncomputable def value (f : Book) (z row len a k : Nat) :=
  if Nat.beq k 7 then 0 else if Nat.beq len 0 then AggregateCoins.eval [(0,Q192)] z else
  bindN (f.pointers.get row) fun w =>
    bindN (Nat.add (Nat.mul a (if Nat.beq len 1 then 7 else 3)) k) (atWord f z w)

noncomputable def request (f : Book) (z : Nat) (hs : List Hit) (k : Nat) (a : Nat × Bool) :=
  bindN (slot (label hs) (seesHead hs && a.2)) fun row =>
  bindN hs.length fun len =>
  bindN a.1 fun obs => value f z row len obs k

theorem request_ok (f : Book) (z : Nat) (hs : List Hit) (k : Nat) (a : Nat × Bool) :
    request f z hs k a = ask f z hs k a := by
  delta ask lookup Book.series
  simp only [request,value,atWord,atPointer,bindN_eq]
  split
  · rfl
  split
  · rfl
  rw [show Nat.add (Nat.mul 0 11) a.1 = a.1 from Nat.zero_add _]

noncomputable def exposure (late c : Bool) (t : Tag) :=
  bindN (firstTwo t) fun i => (i,AggregateFalling.limit late (if c then t.take 2 else t))

noncomputable def supply (b : Band) (z i r : Nat) (a : Nat × Option Nat) :=
  bindN (Nat.add i a.1) fun x => release b z x a.2 r

noncomputable def inventory (b : Band) (z : Nat) (late : Bool) (ts : List Tag) (i r : Nat) (c : Bool) :=
  let l := imageOf ts (exposure late c)
  (largest l fun a => (supply b z i r a).1,largest l fun a => (supply b z i r a).2)

noncomputable def single (b : Band) (z : Nat) (late : Bool) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (t : Tag) : Frame :=
  ⟨resources b z late t,
    fun d i hs k => request f z hs k (observation late d i t),
    fun d n k => bindN (collapse k) fun k => Y d (update t k) n⟩

noncomputable def group (b : Band) (z : Nat) (late : Bool) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (ts : List Tag) : Frame :=
  ⟨inventory b z late ts,
    fun d i hs k => largest (imageOf ts (observation late d i)) (request f z hs k),
    fun d n k p => bindN (collapse k) fun k => largest (following ts k) fun u => Y d u n p⟩

noncomputable def run (b : Band) (z : Nat) (late : Bool) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (m : Nat)
    (t : Tag) (task : Frame → Nat) :=
  if AggregateFlow.exactAt m t then task (single b z late f Y t)
  else bindN (classOf m t) fun a => task (group b z late f Y (pool m a))

noncomputable def path (s : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Plan) (b : Band) (z j : Nat) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (w : Kind)
    (d : Bool) (t : Tag) (i m k : Nat) :=
  run b z (basis w).late f Y m t fun F =>
    total (program s w d i k) (if Nat.beq j 0 then walk F j else Visit.visit F)

theorem cap {α : Type} {xs : List α} {f : α → Nat} {n : Nat}
    (h : ∀ a ∈ xs, f a ≤ n) : largest xs f ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at h
    have hu := ih h.2
    change f a - largest xs f + largest xs f ≤ n
    omega

theorem project {α β : Type} [BEq β] [LawfulBEq β] (ts : List α) (f : α → β) (g : β → Nat) :
    largest (imageOf ts f) g = largest ts (fun t => g (f t)) := by
  apply Nat.le_antisymm
  · apply cap
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp ha)
    exact below_largest hb (fun t => g (f t))
  apply cap
  exact fun _ ht => below_image ht f g

theorem inventory_eq (b : Band) (z : Nat) (late : Bool) (ts : List Tag)
    (i r : Nat) (c : Bool) :
    inventory b z late ts i r c =
      (AggregateFlow.merge ts fun t => (resources b z late t i r c).1,
       AggregateFlow.merge ts fun t => (resources b z late t i r c).2) := by
  simp only [inventory,project,exposure,supply,bindN_eq]
  rfl

theorem collapse_twice (k : Nat) : collapse (collapse k) = collapse k := by
  unfold collapse
  split
  · rfl
  next h =>
    split
    · rfl
    next => rfl

theorem group_eq (b : Band) (z : Nat) (late : Bool) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (ts : List Tag) :
    group b z late f Y ts = combine b z late f Y ts := by
  have hr : request f z = ask f z := by
    funext hs k u
    exact request_ok ..
  have hi := funext (fun i => funext (fun r => funext (inventory_eq b z late ts i r)))
  delta group combine following
  simp only [hi,hr,bindN_eq,collapse_twice]

theorem single_eq (b : Band) (z : Nat) (late : Bool) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (t : Tag) :
    single b z late f Y t = exactFrame b z late f Y t := by
  delta exactFrame
  simp only [single,bindN_eq,collapse_ok,request_ok,← ask_eq]

theorem path_eq (s : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Plan) (b : Band) (z j : Nat) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (w : Kind)
    (d : Bool) (t : Tag) (i m k : Nat) :
    path s b z j f Y w d t i m k = ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.path s b z j f Y w d t i m k := by
  rw [← Visit.path_eq]
  delta Visit.path ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.run
  simp only [path,run,group_eq,single_eq]

end AggregateGuard.Access
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateGuard.Verify
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateFlow (force force_eq invoiceQ)

noncomputable def inner (q : Stage) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i : Nat) :=
  let go := Access.path q.plan q.b q.z q.j q.f Y q.w d t i
  Nat.add (go q.plan.small 0) (Nat.add (go q.plan.medium 1) (go q.plan.large 2))

noncomputable def accept (q : Stage) (Y Z : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i : Nat) : Bool :=
  let v := credit (highN q.b q.z q.M Y q.a d i)
  if Nat.ble 7 i then leVector v (Z d t i) else
    bindN (inner q Y d t i) fun p =>
      Nat.blt p limit && leVector (fun k => Nat.add (v k) (invoiceQ (read p k))) (Z d t i)

noncomputable def box (q : Stage) (Y Z : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (rows ts : List Nat) :=
  rows.all fun r =>
    force (Nat.ble 8 r) fun d =>
    bindN (Nat.mod r 8) fun i =>
      ts.all fun ti => bindN ti fun ti => accept q Y Z d (tagTab.get ti) i

variable {q : Stage} {Y Z : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells} {r s t u : List Nat}

theorem box_eq : box q Y Z r t = q.rectangle Y Z r t := by
  delta Stage.rectangle Stage.checkAt Stage.accept ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.inner
  simp only [box,force_eq,bindN_eq,accept,inner,Access.path_eq]

theorem rows (h : box q Y Z r t) (g : box q Y Z s t) : box q Y Z (r++s) t := by
  rw [box_eq] at *
  exact vertical h g

theorem columns (h : box q Y Z r t) (g : box q Y Z r u) : box q Y Z r (t++u) := by
  rw [box_eq] at *
  exact horizontal h g

theorem check (h : box q Y Z r (List.range 121)) (hr : r = List.range 16) : q.checked Y Z := by
  rw [box_eq,hr] at h
  exact from_rectangle h

end AggregateGuard.Verify
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateGuard.Forget
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateFlow (force force_eq invoiceQ)

/-- A profile forgets the history if every possible continuation resets. -/
noncomputable def resetP (a : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom) :=
  Nat.ble 2 a.hs.length || Nat.ble 4 (Nat.add a.k a.hs.length)

noncomputable def resetView (b : Band) (z : Nat) (late : Bool) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells)
    (x u h g : Nat) (sh head : Bool) : Frame :=
  ⟨fun i r c => bindN (Nat.add i u) fun v =>
      release b z v (if late then some 0 else if c || sh then none else some g) r,
    fun d i hs k =>
      let delta := min 4 (i+(if d then x else u))
      let y := if late then delta else Nat.add (Nat.mul delta 11) (if sh then 10 else if d then h else g)
      Access.request f z hs k (y,head),
    fun d n _ => Y d [] n⟩
noncomputable def cached (b : Band) (z : Nat) (late : Bool) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (t : Tag) (xs : List ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom) :=
  bindN (t.take 1).sum fun x =>
  bindN (firstTwo t) fun u =>
  force (decide (t.length < 4)) fun sh =>
  bindN (if late || sh then 0 else costly t 1) fun h =>
  bindN (if late || sh then 0 else costly t 2) fun g =>
  force (t.head? != some 0) fun head =>
    total xs (Visit.visit (resetView b z late f Y x u h g sh head))

noncomputable def blank (F : Frame) : Frame := ⟨F.stock,F.cost,fun d n _ => F.after d n 4⟩

theorem key_eq (b : Band) (z : Nat) (late : Bool) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (t : Tag) :
    resetView b z late f Y (t.take 1).sum (firstTwo t)
      (if late || decide (t.length < 4) then 0 else costly t 1)
      (if late || decide (t.length < 4) then 0 else costly t 2)
      (decide (t.length < 4)) (t.head? != some 0) =
    blank (Access.single b z late f Y t) := by
  unfold resetView blank Access.single
  congr 1
  · funext i r c
    have ht : min 2 t.length < 4 := by omega
    delta resources AggregateFalling.limit
    cases late <;> cases c <;> by_cases h : t.length < 4 <;>
      simp [bindN_eq,ht,h]
  · funext d i hs k
    delta observation loss AggregateRatesBook.hot firstTwo
    cases late <;> cases d <;> by_cases h : t.length < 4 <;>
      simp [bindN_eq,force_eq,h]

theorem cached_eq (b : Band) (z : Nat) (late : Bool) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (t : Tag)
    (xs : List ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom) : cached b z late f Y t xs =
      total xs (Visit.visit (blank (Access.single b z late f Y t))) := by
  simp only [cached,bindN_eq,force_eq,key_eq]

theorem single_ge (b : Band) (z : Nat) (late : Bool) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (t : Tag)
    (d : Bool) (n k : Nat) (h : 4 ≤ k) :
    (Access.single b z late f Y t).after d n k =
    (Access.single b z late f Y t).after d n 4 := by
  simp only [Access.single,bindN_eq,collapse_ok]
  simp [update,h]

theorem pay_eq (F : Frame) (hf : ∀ d n k, 4 ≤ k → F.after d n k = F.after d n 4)
    (i n k : Nat) (d : Bool) (hs : List Hit) (w : Bool → Nat) (l : Nat)
    (h : 2 ≤ l ∨ 4 ≤ k+l) :
    Visit.pay (blank F) i n k d hs w l = Visit.pay F i n k d hs w l := by
  match l with
  | 0 =>
    have hk : 4 ≤ k := by omega
    delta Visit.pay Visit.none
    simp only [blank,hf d n k hk]
  | 1 =>
    have hx (i : Nat) (hi : 1 ≤ i) : 4 ≤ Nat.add k i := by change 4 ≤ k+i; omega
    delta Visit.pay Visit.send Visit.reset Visit.pin Visit.both Visit.top
    simp only [blank,bindN_eq,
      hf d n _ (hx 1 (by decide)),hf d n _ (hx 2 (by decide)),hf d n _ (hx 3 (by decide))]
  | l+2 =>
    have hk : 4 ≤ Nat.add k 4 := Nat.le_add_left _ _
    delta Visit.pay Visit.jump Visit.pin Visit.cut
    simp only [blank,hf d n _ hk]

theorem same (F : Frame) (hf : ∀ d n k, 4 ≤ k → F.after d n k = F.after d n 4)
    (a : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom) (h : resetP a) : Visit.visit (blank F) a = Visit.visit F a := by
  cases a with
  | mk i n k x r u v d hs =>
    simp [resetP] at h
    exact pay_eq F hf i n k d hs (fun t => weight (F.stock i r t) u v) _ h

theorem split_sum (F : Frame) (hf : ∀ d n k, 4 ≤ k → F.after d n k = F.after d n 4)
    (xs : List ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Atom) :
    Nat.add (total (xs.filter resetP) (Visit.visit (blank F)))
      (total (xs.filter fun a => !resetP a) (Visit.visit F)) = total xs (Visit.visit F) := by
  change AggregateCoins.total _ _ + AggregateCoins.total _ _ = _
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ha : resetP a
    · simp only [List.filter_cons,ha,Bool.not_true,Bool.false_eq_true,if_true,if_false]
      change Visit.visit (blank F) a + AggregateCoins.total _ _ + AggregateCoins.total _ _ = Visit.visit F a + AggregateCoins.total _ _
      rw [same F hf a ha,Nat.add_assoc,ih]
    · have he := Bool.eq_false_iff.mpr ha
      simp only [List.filter_cons,he,Bool.not_false,Bool.false_eq_true,if_true,if_false]
      change AggregateCoins.total _ _ + (Visit.visit F a + AggregateCoins.total _ _) = Visit.visit F a + AggregateCoins.total _ _
      rw [Nat.add_left_comm,ih]

noncomputable def localPath (q : Stage) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i m k : Nat) :=
  if Nat.beq q.j 0 then Access.path q.plan q.b q.z q.j q.f Y q.w d t i m k else
  let xs := program q.plan q.w d i k
  let late := (basis q.w).late
  if AggregateFlow.exactAt m t then
    Nat.add (cached q.b q.z late q.f Y t (xs.filter resetP))
      (total (xs.filter (fun a => !(resetP a))) (Visit.visit (Access.single q.b q.z late q.f Y t)))
  else
    bindN (classOf m t) fun a => total xs (Visit.visit (Access.group q.b q.z late q.f Y (pool m a)))

theorem localPath_eq (q : Stage) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i m k : Nat) :
    localPath q Y d t i m k = Access.path q.plan q.b q.z q.j q.f Y q.w d t i m k := by
  unfold localPath
  split
  · rfl
  next hn =>
    delta Access.path Access.run
    simp only [if_neg hn,cached_eq]
    split
    · exact split_sum _ (single_ge q.b q.z (basis q.w).late q.f Y t) _
    rfl

noncomputable def inner (q : Stage) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i : Nat) :=
  let go := localPath q Y d t i
  Nat.add (go q.plan.small 0) (Nat.add (go q.plan.medium 1) (go q.plan.large 2))

noncomputable def accept (q : Stage) (Y Z : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i : Nat) : Bool :=
  let v := credit (highN q.b q.z q.M Y q.a d i)
  if Nat.ble 7 i then leVector v (Z d t i) else
    bindN (inner q Y d t i) fun p =>
      Nat.blt p limit && leVector (fun k => Nat.add (v k) (invoiceQ (read p k))) (Z d t i)

noncomputable def box (q : Stage) (Y Z : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (rows ts : List Nat) :=
  rows.all fun r =>
    force (Nat.ble 8 r) fun d =>
    bindN (Nat.mod r 8) fun i =>
      ts.all fun ti => bindN ti fun ti => accept q Y Z d (tagTab.get ti) i

variable {q : Stage} {Y Z : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells} {r s t u : List Nat}

theorem box_eq : box q Y Z r t = q.rectangle Y Z r t := by
  delta Stage.rectangle Stage.checkAt Stage.accept ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.inner
  simp only [box,force_eq,bindN_eq,accept,inner,localPath_eq,Access.path_eq]

theorem rows (h : box q Y Z r t) (g : box q Y Z s t) : box q Y Z (r++s) t := by
  rw [box_eq] at *
  exact vertical h g

theorem columns (h : box q Y Z r t) (g : box q Y Z r u) : box q Y Z r (t++u) := by
  rw [box_eq] at *
  exact horizontal h g

theorem check (h : box q Y Z r (List.range 121)) (hr : r = List.range 16) : q.checked Y Z := by
  rw [box_eq,hr] at h
  exact from_rectangle h

end AggregateGuard.Forget
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
noncomputable section
namespace AggregateGuard.Short
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.WindowSound4 (Hit)
open AggregateRing AggregateMoment AggregateCoins AggregateOffers AggregateRatesBook
open AggregateFlow (force force_eq invoiceQ)

/-- Force the retained entries before evaluating the continuation. -/
noncomputable def retain (t : Tag) (f : Tag → Nat) : Nat :=
  match t with
  | [] => f []
  | [x] => bindN x fun x => f [x]
  | [x,y] => bindN x fun x => bindN y fun y => f [x,y]
  | x::y::z::_ => bindN x fun x => bindN y fun y => bindN z fun z => f [x,y,z]

theorem retain_eq (t : Tag) (f : Tag → Nat) : retain t f = f (t.take 3) := by
  match t with
  | [] | [_] | [_,_] | _::_::_::_ => simp only [retain,bindN_eq]; rfl

theorem prefix_eq (b : Band) (z : Nat) (f : Book) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (t : Tag) :
    Access.single b z true f Y (t.take 3) = Access.single b z true f Y t := by
  have hh : (t.take 3).head? = t.head? := by cases t <;> rfl
  delta Access.single
  congr 1
  · funext i r d
    delta resources firstTwo AggregateFalling.limit
    simp [List.take_take]
  · funext d i hs k
    delta observation loss
    cases d <;> simp [hh,List.take_take]
  · funext d n k
    delta update
    simp [bindN_eq,List.take_take]

noncomputable def reduced (q : Stage) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i m k : Nat) :=
  let late := (basis q.w).late
  if late && AggregateFlow.exactAt m t then
    retain t fun u =>
      total (program q.plan q.w d i k)
        (if Nat.beq q.j 0 then walk (Access.single q.b q.z true q.f Y u) q.j
          else Visit.visit (Access.single q.b q.z true q.f Y u))
  else Access.path q.plan q.b q.z q.j q.f Y q.w d t i m k

theorem reduced_eq (q : Stage) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i m k : Nat) :
    reduced q Y d t i m k = Access.path q.plan q.b q.z q.j q.f Y q.w d t i m k := by
  unfold reduced
  dsimp only
  split
  next h =>
    obtain ⟨hl,he⟩ := Bool.and_eq_true_iff.mp h
    delta Access.path Access.run
    simp only [retain_eq,prefix_eq,he,hl,if_true]
  · rfl

noncomputable def inner (q : Stage) (Y : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i : Nat) :=
  let go := reduced q Y d t i
  Nat.add (go q.plan.small 0) (Nat.add (go q.plan.medium 1) (go q.plan.large 2))

noncomputable def accept (q : Stage) (Y Z : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (d : Bool) (t : Tag) (i : Nat) : Bool :=
  let v := credit (highN q.b q.z q.M Y q.a d i)
  if Nat.ble 7 i then leVector v (Z d t i) else
    bindN (inner q Y d t i) fun p =>
      Nat.blt p limit && leVector (fun k => Nat.add (v k) (invoiceQ (read p k))) (Z d t i)

noncomputable def box (q : Stage) (Y Z : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells) (rows ts : List Nat) :=
  rows.all fun r =>
    force (Nat.ble 8 r) fun d =>
    bindN (Nat.mod r 8) fun i =>
      ts.all fun ti => bindN ti fun ti => accept q Y Z d (tagTab.get ti) i

variable {q : Stage} {Y Z : ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.Cells} {r s t u : List Nat}

theorem box_eq : box q Y Z r t = q.rectangle Y Z r t := by
  delta Stage.rectangle Stage.checkAt Stage.accept ShrincsGolfCandidate.M_0ac9c06207527726.AggregateGuard.inner
  simp only [box,force_eq,bindN_eq,accept,inner,reduced_eq,Access.path_eq]

theorem rows (h : box q Y Z r t) (g : box q Y Z s t) : box q Y Z (r++s) t := by
  rw [box_eq] at *
  exact vertical h g

theorem columns (h : box q Y Z r t) (g : box q Y Z r u) : box q Y Z r (t++u) := by
  rw [box_eq] at *
  exact horizontal h g

theorem check (h : box q Y Z r (List.range 121)) (hr : r = List.range 16) : q.checked Y Z := by
  rw [box_eq,hr] at h
  exact from_rectangle h

end AggregateGuard.Short
end

-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
noncomputable section
namespace AggregateHistory
open A156.RowsClosed.Calendar8.Grid

/-- Equal history partitions use the same map of indices. The entire
decoded continuation remains subject to the original inequalities. -/
noncomputable def patterns : Tab Nat := Tab.ofList 0 5 camusNats% 6750 "n0ss&0@%(3iVNTlw$J!N#SI;V$K9^QtdEYQDv.x&]3hnGrf*zf,[jZ:n3+Ea9G[S)N%V=YB%];7HsJ(]l%ft4lBdhi2g>i[A[5#P3*_k1hKq5^JoDQnlCD9!Ttk)!cpzObQe&w]FCA0T?qG(:kuV<f7VWrRe0OZ(?@+LxoJ<kpILsk%!5cosEyib.qunDnc;,9i=4X[A^ESUb^^3@rVEP^w:E^n4N,xpN&z41jj|k>Y^YE^;BbGwIGrnuxSvIckG@rbz<gxG)>aFRBKoJuX+w=:X4N+|vQX&1(0,oQTlpgFiWfsEvsjWn<M@c7TOa2]?pq39=t3%CMUDLAz.N^8aZ]LnO+VLp@g3GV<ng]YzwH,J1r|Wkw#[x*GeBHXGXUgX89c7|zr_2R!v@y(q[AF2k1l9wD,0FZKHzQUbav8mtD.htm[Q,u,;#^da=*JnT9p>K$Zm*?QqMdJ&F]kJ>sD@)=;!<>aApH+AA_Sb7<|8FPb@Td).Ev>4N7BDV$ns9M$9Em<QdZ,BJgzZok1Om^2Oi8!@a0[$Ahc:eo)ie7IgRmDU9QbP>,&3@<?yOxfO#uS;;N<nbOiZ<hgD[wqg>D9D*hkb*x2S3l^SQGrTWN]D+a2l>8|b5%hS1WV<ZU6(vI?z]Ekd<gxd6HnY+kgM8]Lc#hp5SCLZ(YH^]H=S=+9(5e7p[<qyOlEZJAt]CGma@D+5nD?8LJOt.@F_BE,Hu[566fL_vUR%tb$jcx04Zogu@iu1c?7=zx)W#T^82,4HC6CA*EUxNX_$xUn9V3328055U%Uu?KlSh+jLC=a+wXqxnhGukM)bq_Sg,(^*5$qdV@XcxAo@R6qF_.EXKCPLy.<g+6JwjB;e@LiIoq3c4RNg#ZubQ%5:RFS19?8da9ceTclxzTcM_T&%?rW&L.!DfsD)bP+a[z1u.#beK6ncmeW1KKX2[?4]G5]zoa+qc=XUQ5<O@lk+tS>+o?i%4ZW36rMAfJ>>Uf%7wA7p@>Wqe%.rhBT;,<xlr=X7#Tw9(IATQzH0)7Syi25:gqX4lXK!<:d5W&g_,>fM7=)I!Ql@nXt0cOqsOpEi4(PIWGMVBC:;&5)Sr$6$7jXGVPLPkY#1lpW!;pOkDMhrE930lAHfUSw&5?]IH@j4|rX5w!X7(R;FP!Oe2TwqjB1^x8gdI9wHEa:Iuq6L$wO$K%Z,&ly)eFfQfYewcCqpl0Lm8YZAmoeq_VaS<)tDS0vW:972xn&s2wv7IR(<Kl!NJHIr:GoOXqXVG**lDxqcmPx_8%Lf?A#M>*D$d,$|(q7SFc3*S#?sHHX&?[<&^ko7!J)q+>zhL_cl0d]+@HZ&O_xeCg]6c+QO]%5TsPPtfW0Gih4AnAIbYZOIaPs26aCXDDsv1]t@FG*H%Vl1vK%#NCb+$P7?p+RtB?c%X@oX&Pv7uY#n$v;jHjm>kpJ6JW?N>7tusfZ4K^![Sf@y+Z2n0ZGzeAWm]Oev>z>u%uLea0t#)<thtRU#PahaiL,+)m#PmBO&317c?JhZ5Pyw<Cfk;|x2Da8N7XYC8S0)d^cLxiwDbL,409t#r;g=_poY<O^[2]^?uLeS)Gr]Oe[D%:Pz8AGQ7AHlz&B$8|#&C92oov(hRdBQK6]4YH^<daQ5!CR>)."

noncomputable def tagged (key payload : Nat) : Nat :=
  Nat.add (patterns.get key) (Nat.shiftLeft payload 847)

end AggregateHistory
end

end ShrincsGolfCandidate.M_e838ddc691ddff54
