import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.AssemblyCaps
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingStrong
import ShrincsGolfCandidate.CamusA156.Aggregate.Grid.Band6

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
