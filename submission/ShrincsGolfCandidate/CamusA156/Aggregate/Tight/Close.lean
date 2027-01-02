import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.TightGuard
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band4
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band5
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band6
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point00R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point01R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point02R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point03R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point04R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point05R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point06R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point07R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point08R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point09R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point10R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point11R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point12R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point13R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point14R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point15R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Tight.Point16R33

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 29900

noncomputable section
namespace TightAggregate
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1 A156.RowsClosed.RootCharge
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_06c729b1d916a1af
open ShrincsGolfCandidate.M_8aa3fc03c80e7213
open ShrincsGolfCandidate.M_fbc3a77d81a3cdbe
open ShrincsGolfCandidate.M_a291259801c79503
open ShrincsGolfCandidate.M_e6561a166a4c7055
open ShrincsGolfCandidate.M_ac7a6ce3c51b6faf
open ShrincsGolfCandidate.M_2daee235e8c9e93f
open ShrincsGolfCandidate.M_0ac9c06207527726
open ShrincsGolfCandidate.M_e838ddc691ddff54
open AggregateRing AggregateRing.Strong AggregateMoment AggregateOffers
open AggregateCoins AggregateGuard AggregateAssembly AggregateCaps

noncomputable def tightAmountDue : Nat := (Nat.add (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band0) Point02.cap) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band0) Point00.cap) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band0) Point01.cap) 1000) 0))) (Nat.add (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band1) Point06.cap) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band1) Point03.cap) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band1) Point04.cap) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band1) Point05.cap) 1000) 0)))) (Nat.add (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band2) Point11.cap) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band2) Point07.cap) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band2) Point08.cap) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band2) Point09.cap) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band2) Point10.cap) 1000) 0))))) (Nat.add (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band3) Point16.cap) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band3) Point12.cap) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band3) Point13.cap) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band3) Point14.cap) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band3) Point15.cap) 1000) 0))))) (Nat.add (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band4) cap20) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band4) cap17) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band4) cap18) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band4) cap19) 1000) 0)))) (Nat.add (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band5) cap23) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band5) cap21) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band5) cap22) 1000) 0))) (Nat.add (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band6) cap26) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band6) cap24) 1000) (Nat.add (AggregateCoins.ceil (Nat.mul (bandNumerator band6) cap25) 1000) 0))) 0)))))))

theorem tight_budget_ok : amount Q192 tightAmountDue + AggregateDual.tailBill .strong ≤ (8354 / 100000 : Rat) := by
  decide +kernel

theorem estimate_tight : AggregateRing.estimate Word.verified rootFee .strong ≤ (8354 / 100000 : Rat) := by
  have hp : AggregateGeometry.Pinned :=
    ⟨A156.RowsClosed.Calendar8.Grid.wideLatePack_ok, A156.RowsClosed.Calendar8.Grid.deeperContPack_ok⟩
  obtain ⟨a4, h4, z17, z18, z19, z20⟩ := FrozenAggregate.Step1885.applyStep
  obtain ⟨a5, h5, z21, z22, z23⟩ := FrozenAggregate.Step1897.applyStep
  obtain ⟨a6, h6, z24, z25, z26⟩ := FrozenAggregate.Step1898.applyStep
  let a0 : AggregateReceipts.Component := ShrincsGolfCandidate.M_19d4da9ac63c3dab.AggregateEarly0.choose
  let a1 : AggregateReceipts.Component := ShrincsGolfCandidate.M_7cf7aa5ca97c6c50.AggregateEarly1.choose
  let a2 : AggregateReceipts.Component := ShrincsGolfCandidate.M_6fa44c3e7f2526e1.AggregateEarly2.choose
  let a3 : AggregateReceipts.Component := ShrincsGolfCandidate.M_0ab8e8a63b0f4a84.AggregateEarly3.choose
  let F : AggregateAssembly.Family := AggregateReceipts.select a0 a1 a2 a3 a4 a5 a6
  have hf : AggregateAssembly.Fits F := by
    intro d hd
    delta scheme at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun _ h => ShrincsGolfCandidate.M_19d4da9ac63c3dab.AggregateEarly0.total hp h
    · exact fun _ h => ShrincsGolfCandidate.M_7cf7aa5ca97c6c50.AggregateEarly1.total hp h
    · exact fun _ h => ShrincsGolfCandidate.M_6fa44c3e7f2526e1.AggregateEarly2.total hp h
    · exact fun _ h => ShrincsGolfCandidate.M_0ab8e8a63b0f4a84.AggregateEarly3.total hp h
    · exact h4
    · exact h5
    · exact h6
  have h0 : F band0 = a0 → TightGuard.Ready (t0 F) 11 Point00.y33 := fun _ => Point00.r33
  have h1 : F band0 = a0 → TightGuard.Ready (t1 F) 11 Point01.y33 := fun _ => Point01.r33
  have h2 : F band0 = a0 → TightGuard.Ready (t2 F) 11 Point02.y33 := fun _ => Point02.r33
  have h3 : F band1 = a1 → TightGuard.Ready (t3 F) 11 Point03.y33 := fun _ => Point03.r33
  have h4 : F band1 = a1 → TightGuard.Ready (t4 F) 11 Point04.y33 := fun _ => Point04.r33
  have h5 : F band1 = a1 → TightGuard.Ready (t5 F) 11 Point05.y33 := fun _ => Point05.r33
  have h6 : F band1 = a1 → TightGuard.Ready (t6 F) 11 Point06.y33 := fun _ => Point06.r33
  have h7 : F band2 = a2 → TightGuard.Ready (t7 F) 11 Point07.y33 := fun _ => Point07.r33
  have h8 : F band2 = a2 → TightGuard.Ready (t8 F) 11 Point08.y33 := fun _ => Point08.r33
  have h9 : F band2 = a2 → TightGuard.Ready (t9 F) 11 Point09.y33 := fun _ => Point09.r33
  have h10 : F band2 = a2 → TightGuard.Ready (t10 F) 11 Point10.y33 := fun _ => Point10.r33
  have h11 : F band2 = a2 → TightGuard.Ready (t11 F) 11 Point11.y33 := fun _ => Point11.r33
  have h12 : F band3 = a3 → TightGuard.Ready (t12 F) 11 Point12.y33 := fun _ => Point12.r33
  have h13 : F band3 = a3 → TightGuard.Ready (t13 F) 11 Point13.y33 := fun _ => Point13.r33
  have h14 : F band3 = a3 → TightGuard.Ready (t14 F) 11 Point14.y33 := fun _ => Point14.r33
  have h15 : F band3 = a3 → TightGuard.Ready (t15 F) 11 Point15.y33 := fun _ => Point15.r33
  have h16 : F band3 = a3 → TightGuard.Ready (t16 F) 11 Point16.y33 := fun _ => Point16.r33
  have hpay : Pays (AggregateGuard.bill (rated (model (TightGuard.entries F)))) tightAmountDue := by
    have e := unfoldNodes (fun b v => Task.due b v (rated (model (TightGuard.entries F))))
    unfold AggregateGuard.bill
    rw [e]
    exact (Pays.add (Pays.add (TightGuard.chargeTight F in0 v2 plan2 Point02.y33 Point02.cap (h2 (by rfl)) Point02.last) (Pays.add (TightGuard.chargeTight F in0 v0 plan0 Point00.y33 Point00.cap (h0 (by rfl)) Point00.last) (Pays.add (TightGuard.chargeTight F in0 v1 plan1 Point01.y33 Point01.cap (h1 (by rfl)) Point01.last) AggregateCoins.zero))) (Pays.add (Pays.add (TightGuard.chargeTight F in1 v6 plan6 Point06.y33 Point06.cap (h6 (by rfl)) Point06.last) (Pays.add (TightGuard.chargeTight F in1 v3 plan3 Point03.y33 Point03.cap (h3 (by rfl)) Point03.last) (Pays.add (TightGuard.chargeTight F in1 v4 plan4 Point04.y33 Point04.cap (h4 (by rfl)) Point04.last) (Pays.add (TightGuard.chargeTight F in1 v5 plan5 Point05.y33 Point05.cap (h5 (by rfl)) Point05.last) AggregateCoins.zero)))) (Pays.add (Pays.add (TightGuard.chargeTight F in2 v11 plan11 Point11.y33 Point11.cap (h11 (by rfl)) Point11.last) (Pays.add (TightGuard.chargeTight F in2 v7 plan7 Point07.y33 Point07.cap (h7 (by rfl)) Point07.last) (Pays.add (TightGuard.chargeTight F in2 v8 plan8 Point08.y33 Point08.cap (h8 (by rfl)) Point08.last) (Pays.add (TightGuard.chargeTight F in2 v9 plan9 Point09.y33 Point09.cap (h9 (by rfl)) Point09.last) (Pays.add (TightGuard.chargeTight F in2 v10 plan10 Point10.y33 Point10.cap (h10 (by rfl)) Point10.last) AggregateCoins.zero))))) (Pays.add (Pays.add (TightGuard.chargeTight F in3 v16 plan16 Point16.y33 Point16.cap (h16 (by rfl)) Point16.last) (Pays.add (TightGuard.chargeTight F in3 v12 plan12 Point12.y33 Point12.cap (h12 (by rfl)) Point12.last) (Pays.add (TightGuard.chargeTight F in3 v13 plan13 Point13.y33 Point13.cap (h13 (by rfl)) Point13.last) (Pays.add (TightGuard.chargeTight F in3 v14 plan14 Point14.y33 Point14.cap (h14 (by rfl)) Point14.last) (Pays.add (TightGuard.chargeTight F in3 v15 plan15 Point15.y33 Point15.cap (h15 (by rfl)) Point15.last) AggregateCoins.zero))))) (Pays.add (Pays.add (AggregateGuard.Task.receipt (AggregateAssembly.valid F in4 v20 plan20) z20 last20 (TightGuard.entries F) rfl) (Pays.add (AggregateGuard.Task.receipt (AggregateAssembly.valid F in4 v17 plan17) z17 last17 (TightGuard.entries F) rfl) (Pays.add (AggregateGuard.Task.receipt (AggregateAssembly.valid F in4 v18 plan18) z18 last18 (TightGuard.entries F) rfl) (Pays.add (AggregateGuard.Task.receipt (AggregateAssembly.valid F in4 v19 plan19) z19 last19 (TightGuard.entries F) rfl) AggregateCoins.zero)))) (Pays.add (Pays.add (AggregateGuard.Task.receipt (AggregateAssembly.valid F in5 v23 plan23) z23 last23 (TightGuard.entries F) rfl) (Pays.add (AggregateGuard.Task.receipt (AggregateAssembly.valid F in5 v21 plan21) z21 last21 (TightGuard.entries F) rfl) (Pays.add (AggregateGuard.Task.receipt (AggregateAssembly.valid F in5 v22 plan22) z22 last22 (TightGuard.entries F) rfl) AggregateCoins.zero))) (Pays.add (Pays.add (AggregateGuard.Task.receipt (AggregateAssembly.valid F in6 v26 plan26) z26 last26 (TightGuard.entries F) rfl) (Pays.add (AggregateGuard.Task.receipt (AggregateAssembly.valid F in6 v24 plan24) z24 last24 (TightGuard.entries F) rfl) (Pays.add (AggregateGuard.Task.receipt (AggregateAssembly.valid F in6 v25 plan25) z25 last25 (TightGuard.entries F) rfl) AggregateCoins.zero))) AggregateCoins.zero)))))))
  refine Rat.le_trans (ShrincsGolfCandidate.M_8aa3fc03c80e7213.AggregateRing.paid checkedAll disjoint (AggregateOffers.covers (TightGuard.sound hf AggregateLate.valid))) ?_
  rw [AggregateGuard.bill_eq]
  exact Rat.le_trans (rat_add_le_add_ws hpay.le Rat.le_refl) tight_budget_ok

end TightAggregate
end
