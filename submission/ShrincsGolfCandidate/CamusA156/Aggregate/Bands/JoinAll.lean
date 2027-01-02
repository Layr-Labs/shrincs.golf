import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band0
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band1
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band2
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band3
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band4
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band5
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band6
import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.AssemblyCaps
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingStrong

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
structure Certificates (F : Family) : Prop where
  p0 : (t0 F).Ready 11 price0
  p1 : (t1 F).Ready 11 price1
  p2 : (t2 F).Ready 11 price2
  p3 : (t3 F).Ready 11 price3
  p4 : (t4 F).Ready 11 price4
  p5 : (t5 F).Ready 11 price5
  p6 : (t6 F).Ready 11 price6
  p7 : (t7 F).Ready 11 price7
  p8 : (t8 F).Ready 11 price8
  p9 : (t9 F).Ready 11 price9
  p10 : (t10 F).Ready 11 price10
  p11 : (t11 F).Ready 11 price11
  p12 : (t12 F).Ready 11 price12
  p13 : (t13 F).Ready 11 price13
  p14 : (t14 F).Ready 11 price14
  p15 : (t15 F).Ready 11 price15
  p16 : (t16 F).Ready 11 price16
  p17 : (t17 F).Ready 11 price17
  p18 : (t18 F).Ready 11 price18
  p19 : (t19 F).Ready 11 price19
  p20 : (t20 F).Ready 11 price20
  p21 : (t21 F).Ready 11 price21
  p22 : (t22 F).Ready 11 price22
  p23 : (t23 F).Ready 11 price23
  p24 : (t24 F).Ready 11 price24
  p25 : (t25 F).Ready 11 price25
  p26 : (t26 F).Ready 11 price26

theorem unfoldNodes (f : Band → Point → Rat) :
    collect scheme (fun d => collect (points d) (f d.band)) =
    (HAdd.hAdd (HAdd.hAdd (f band0 v2) (HAdd.hAdd (f band0 v0) (HAdd.hAdd (f band0 v1) 0))) (HAdd.hAdd (HAdd.hAdd (f band1 v6) (HAdd.hAdd (f band1 v3) (HAdd.hAdd (f band1 v4) (HAdd.hAdd (f band1 v5) 0)))) (HAdd.hAdd (HAdd.hAdd (f band2 v11) (HAdd.hAdd (f band2 v7) (HAdd.hAdd (f band2 v8) (HAdd.hAdd (f band2 v9) (HAdd.hAdd (f band2 v10) 0))))) (HAdd.hAdd (HAdd.hAdd (f band3 v16) (HAdd.hAdd (f band3 v12) (HAdd.hAdd (f band3 v13) (HAdd.hAdd (f band3 v14) (HAdd.hAdd (f band3 v15) 0))))) (HAdd.hAdd (HAdd.hAdd (f band4 v20) (HAdd.hAdd (f band4 v17) (HAdd.hAdd (f band4 v18) (HAdd.hAdd (f band4 v19) 0)))) (HAdd.hAdd (HAdd.hAdd (f band5 v23) (HAdd.hAdd (f band5 v21) (HAdd.hAdd (f band5 v22) 0))) (HAdd.hAdd (HAdd.hAdd (f band6 v26) (HAdd.hAdd (f band6 v24) (HAdd.hAdd (f band6 v25) 0))) 0))))))) := by rfl

noncomputable def amountDue : Nat :=
  (Nat.add (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band0) cap2) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band0) cap0) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band0) cap1) 1000) 0))) 
  (Nat.add (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band1) cap6) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band1) cap3) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band1) cap4) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band1) cap5) 1000) 0)))) 
  (Nat.add (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band2) cap11) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band2) cap7) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band2) cap8) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band2) cap9) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band2) cap10) 1000) 0))))) 
  (Nat.add (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band3) cap16) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band3) cap12) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band3) cap13) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band3) cap14) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band3) cap15) 1000) 0))))) 
  (Nat.add (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band4) cap20) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band4) cap17) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band4) cap18) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band4) cap19) 1000) 0)))) 
  (Nat.add (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band5) cap23) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band5) cap21) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band5) cap22) 1000) 0))) 
  (Nat.add (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band6) cap26) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band6) cap24) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band6) cap25) 1000) 0))) 0)))))))

theorem single_total :
    amountDue = 480664760443889419928093979553665367388273927962178801516 ∧
    amount Q192 amountDue + AggregateDual.tailBill .strong ≤ (7716 / 100000 : Rat) ∧
    (7716 / 100000 : Rat) * AggregateChange.factor + AggregateChange.slack ≤ 32485 / 100000 :=
  by decide +kernel

theorem budget_ok : AggregateGuard.budget amountDue := by
  unfold AggregateGuard.budget
  decide +kernel

theorem payment_ok (F : Family) (h : Certificates F) :
    Pays (AggregateGuard.bill (rated (model (entries F)))) amountDue := by
  have e := unfoldNodes (fun b v => Task.due b v (rated (model (entries F))))
  unfold AggregateGuard.bill
  rw [e]
  exact (Pays.add (Pays.add (AggregateAssembly.charge F in0 v2 plan2 price2 cap2 h.p2 last2) (Pays.add (AggregateAssembly.charge F in0 v0 plan0 price0 cap0 h.p0 last0) (Pays.add (AggregateAssembly.charge F in0 v1 plan1 price1 cap1 h.p1 last1) AggregateCoins.zero))) (Pays.add (Pays.add (AggregateAssembly.charge F in1 v6 plan6 price6 cap6 h.p6 last6) (Pays.add (AggregateAssembly.charge F in1 v3 plan3 price3 cap3 h.p3 last3) (Pays.add (AggregateAssembly.charge F in1 v4 plan4 price4 cap4 h.p4 last4) (Pays.add (AggregateAssembly.charge F in1 v5 plan5 price5 cap5 h.p5 last5) AggregateCoins.zero)))) (Pays.add (Pays.add (AggregateAssembly.charge F in2 v11 plan11 price11 cap11 h.p11 last11) (Pays.add (AggregateAssembly.charge F in2 v7 plan7 price7 cap7 h.p7 last7) (Pays.add (AggregateAssembly.charge F in2 v8 plan8 price8 cap8 h.p8 last8) (Pays.add (AggregateAssembly.charge F in2 v9 plan9 price9 cap9 h.p9 last9) (Pays.add (AggregateAssembly.charge F in2 v10 plan10 price10 cap10 h.p10 last10) AggregateCoins.zero))))) (Pays.add (Pays.add (AggregateAssembly.charge F in3 v16 plan16 price16 cap16 h.p16 last16) (Pays.add (AggregateAssembly.charge F in3 v12 plan12 price12 cap12 h.p12 last12) (Pays.add (AggregateAssembly.charge F in3 v13 plan13 price13 cap13 h.p13 last13) (Pays.add (AggregateAssembly.charge F in3 v14 plan14 price14 cap14 h.p14 last14) (Pays.add (AggregateAssembly.charge F in3 v15 plan15 price15 cap15 h.p15 last15) AggregateCoins.zero))))) (Pays.add (Pays.add (AggregateAssembly.charge F in4 v20 plan20 price20 cap20 h.p20 last20) (Pays.add (AggregateAssembly.charge F in4 v17 plan17 price17 cap17 h.p17 last17) (Pays.add (AggregateAssembly.charge F in4 v18 plan18 price18 cap18 h.p18 last18) (Pays.add (AggregateAssembly.charge F in4 v19 plan19 price19 cap19 h.p19 last19) AggregateCoins.zero)))) (Pays.add (Pays.add (AggregateAssembly.charge F in5 v23 plan23 price23 cap23 h.p23 last23) (Pays.add (AggregateAssembly.charge F in5 v21 plan21 price21 cap21 h.p21 last21) (Pays.add (AggregateAssembly.charge F in5 v22 plan22 price22 cap22 h.p22 last22) AggregateCoins.zero))) (Pays.add (Pays.add (AggregateAssembly.charge F in6 v26 plan26 price26 cap26 h.p26 last26) (Pays.add (AggregateAssembly.charge F in6 v24 plan24 price24 cap24 h.p24 last24) (Pays.add (AggregateAssembly.charge F in6 v25 plan25 price25 cap25 h.p25 last25) AggregateCoins.zero))) AggregateCoins.zero)))))))

theorem close (F : Family) (h : Certificates F) (hf : AggregateAssembly.Fits F)
    (hl : AggregateLate.Valid AggregateLate.shared) :
    AggregateRing.estimate Word.verified rootFee .strong ≤ Tier.strong.alloc :=
  AggregateAssembly.enough hf hl (payment_ok F h) budget_ok

end AggregateCaps
end
-- SPDX-License-Identifier: Apache-2.0
set_option autoImplicit false
set_option maxRecDepth 29900
set_option maxHeartbeats 1800000
noncomputable section

namespace AggregateReceipts
open AggregateRatesBook AggregateMoment AggregateAssembly AggregateCaps
open AggregateRing.Strong

abbrev Component := Nat → Book

noncomputable def select (a b c d e f g : Component) : Family :=
  fun h => match h.start with
  | 0 => a
  | 10 => b
  | 17 => c
  | 28 => d
  | 40 => e
  | 54 => f
  | _ => g

theorem join {a b c d e f g : Component}
    (h0 : Quoted band0 a)
    (h1 : Quoted band1 b)
    (h2 : Quoted band2 c)
    (h3 : Quoted band3 d)
    (h4 : Quoted band4 e)
    (h5 : Quoted band5 f)
    (h6 : Quoted band6 g)
    (z0 : (t0 (fun _ => a)).Ready 11 price0)
    (z1 : (t1 (fun _ => a)).Ready 11 price1)
    (z2 : (t2 (fun _ => a)).Ready 11 price2)
    (z3 : (t3 (fun _ => b)).Ready 11 price3)
    (z4 : (t4 (fun _ => b)).Ready 11 price4)
    (z5 : (t5 (fun _ => b)).Ready 11 price5)
    (z6 : (t6 (fun _ => b)).Ready 11 price6)
    (z7 : (t7 (fun _ => c)).Ready 11 price7)
    (z8 : (t8 (fun _ => c)).Ready 11 price8)
    (z9 : (t9 (fun _ => c)).Ready 11 price9)
    (z10 : (t10 (fun _ => c)).Ready 11 price10)
    (z11 : (t11 (fun _ => c)).Ready 11 price11)
    (z12 : (t12 (fun _ => d)).Ready 11 price12)
    (z13 : (t13 (fun _ => d)).Ready 11 price13)
    (z14 : (t14 (fun _ => d)).Ready 11 price14)
    (z15 : (t15 (fun _ => d)).Ready 11 price15)
    (z16 : (t16 (fun _ => d)).Ready 11 price16)
    (z17 : (t17 (fun _ => e)).Ready 11 price17)
    (z18 : (t18 (fun _ => e)).Ready 11 price18)
    (z19 : (t19 (fun _ => e)).Ready 11 price19)
    (z20 : (t20 (fun _ => e)).Ready 11 price20)
    (z21 : (t21 (fun _ => f)).Ready 11 price21)
    (z22 : (t22 (fun _ => f)).Ready 11 price22)
    (z23 : (t23 (fun _ => f)).Ready 11 price23)
    (z24 : (t24 (fun _ => g)).Ready 11 price24)
    (z25 : (t25 (fun _ => g)).Ready 11 price25)
    (z26 : (t26 (fun _ => g)).Ready 11 price26)
    : ∃ F : Family, Fits F ∧ Certificates F := by
  let F := select a b c d e f g
  refine ⟨F,?_,?_⟩
  · intro d hd
    delta scheme at hd
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  exact ⟨z0,z1,z2,z3,z4,z5,z6,z7,z8,z9,z10,z11,z12,z13,z14,z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26⟩

end AggregateReceipts
end

end ShrincsGolfCandidate.M_e838ddc691ddff54

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace FrozenAggregate.Step1820

theorem applyStep
    (d1 : (∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
    ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band0 a ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t0 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price0 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t1 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price1 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t2 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price2))
    (d2 : (∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
    ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band1 a ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t3 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price3 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t4 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price4 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t5 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price5 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t6 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price6))
    (d3 : (∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
    ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band2 a ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t7 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price7 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t8 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price8 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t9 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price9 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t10 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price10 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t11 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price11))
    (d4 : (∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
    ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band3 a ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t12 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price12 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t13 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price13 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t14 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price14 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t15 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price15 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t16 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price16))
    (d5 : (∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
    ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band4 a ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t17 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price17 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t18 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price18 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t19 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price19 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t20 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price20))
    (d6 : (∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
    ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band5 a ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t21 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price21 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t22 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price22 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t23 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price23))
    (d7 : (∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
    ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band6 a ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t24 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price24 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t25 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price25 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t26 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price26)) :
    ∃ F : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Family, ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Fits F ∧ ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.Certificates F :=
  by
    have region0 := @d1; have region1 := @d2; have region2 := @d3; have region3 := @d4; have region4 := @d5; have region5 := @d6; have region6 := @d7
    exact (
  by
    obtain ⟨a0,h0,z0,z1,z2⟩ := region0
    obtain ⟨a1,h1,z3,z4,z5,z6⟩ := region1
    obtain ⟨a2,h2,z7,z8,z9,z10,z11⟩ := region2
    obtain ⟨a3,h3,z12,z13,z14,z15,z16⟩ := region3
    obtain ⟨a4,h4,z17,z18,z19,z20⟩ := region4
    obtain ⟨a5,h5,z21,z22,z23⟩ := region5
    obtain ⟨a6,h6,z24,z25,z26⟩ := region6
    exact ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.join
      (h0 := h0) (h1 := h1) (h2 := h2) (h3 := h3) (h4 := h4) (h5 := h5) (h6 := h6)
      z0 z1 z2
      z3 z4 z5 z6
      z7 z8 z9 z10 z11
      z12 z13 z14 z15 z16
      z17 z18 z19 z20
      z21 z22 z23
      z24 z25 z26
  )

end FrozenAggregate.Step1820
