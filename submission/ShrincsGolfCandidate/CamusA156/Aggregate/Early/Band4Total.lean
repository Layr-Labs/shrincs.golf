import ShrincsGolfCandidate.CamusA156.Aggregate.Early.Band4TotalPartA
import ShrincsGolfCandidate.CamusA156.Aggregate.Early.Band4TotalPartB
import ShrincsGolfCandidate.CamusA156.Aggregate.Fast.LiftInterval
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
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.PrefixBooks
import ShrincsGolfCandidate.CamusA156.Aggregate.Grid.Band4
import ShrincsGolfCandidate.CamusA156.Aggregate.Early.Band4Hits
import ShrincsGolfCandidate.CamusText.Tables

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_54929f796b3529c3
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
open ShrincsGolfCandidate.M_f1081aec281dd4d5


open ShrincsGolfCandidate.M_d757959b5f5f0899
open ShrincsGolfCandidate.M_785b1c45229c9159
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 29900
set_option exponentiation.threshold 5500
set_option Elab.async false
noncomputable section
namespace AggregateEarly4
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Calendar8.Grid
open AggregateRatesBook AggregateOffers AggregateMoment AggregateRing.Strong AggregateDemand ShrincsGolfCandidate.M_d757959b5f5f0899.AggregateGrid4
open ShrincsGolfCandidate.M_785b1c45229c9159.AggregateEarly4 (book0 clear0 all0 book1 clear1 all1 book2 clear2 all2 book3 clear3 all3 book4 clear4 all4)
noncomputable def choose : Nat → Book
  | 0 => book0
  | 3 => book1
  | 6 => book2
  | 9 => book3
  | 12 => book4
  | 15 => book5
  | 18 => book6
  | 21 => book7
  | 24 => book8
  | _ => book9

theorem total (hp : AggregateGeometry.Pinned) {j : Nat} (hj : j ∈ [0,3,6,9,12,15,18,21,24,27]) :
    Proper ((choose j).tariff band4) ∧
    (∀ u : Owner, Sufficient band4 (kind (width u) j) j ((choose j).tariff band4)) ∧
    AggregateModel.DebtFits band4 j (AggregateCurve.along (choose j).prior band4) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact quoted (ShrincsGolfCandidate.M_d757959b5f5f0899.AggregateGrid4.correct hp) all0 clear0
  · exact quoted (ShrincsGolfCandidate.M_d757959b5f5f0899.AggregateGrid4.correct hp) all1 clear1
  · exact quoted (ShrincsGolfCandidate.M_d757959b5f5f0899.AggregateGrid4.correct hp) all2 clear2
  · exact quoted (ShrincsGolfCandidate.M_d757959b5f5f0899.AggregateGrid4.correct hp) all3 clear3
  · exact quoted (ShrincsGolfCandidate.M_d757959b5f5f0899.AggregateGrid4.correct hp) all4 clear4
  · exact quoted (ShrincsGolfCandidate.M_d757959b5f5f0899.AggregateGrid4.correct hp) all5 clear5
  · exact quoted (ShrincsGolfCandidate.M_d757959b5f5f0899.AggregateGrid4.correct hp) all6 clear6
  · exact quoted (ShrincsGolfCandidate.M_d757959b5f5f0899.AggregateGrid4.correct hp) all7 clear7
  · exact quoted (ShrincsGolfCandidate.M_d757959b5f5f0899.AggregateGrid4.correct hp) all8 clear8
  · exact quoted (ShrincsGolfCandidate.M_d757959b5f5f0899.AggregateGrid4.correct hp) all9 clear9

end AggregateEarly4
end
end ShrincsGolfCandidate.M_54929f796b3529c3
