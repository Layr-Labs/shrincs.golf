import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.ChangeKernel
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.MomentBasis
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.GrowthRates
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RootPop
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.CurveGrade
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Late
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Overflow
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.StepNodes
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.Coins
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.FlowSplit
import ShrincsGolfCandidate.CamusA156.Aggregate.Grid.Band6

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace ShrincsGolfCandidate.M_2f1a4316edc8af63
open ShrincsGolfCandidate.M_69c5c9e117fe512c.AggregateFlow
open ShrincsGolfCandidate.M_7bbd2524688565f9
open ShrincsGolfCandidate.M_8a6cd662e3d1aaf5
open ShrincsGolfCandidate.M_2a1f8d09c5435983
open ShrincsGolfCandidate.M_fb8cd8213a763849
open ShrincsGolfCandidate.M_b380035546dec2a5

open ShrincsGolfCandidate.M_e6561a166a4c7055

open ShrincsGolfCandidate.M_45ad1de739daae36
open ShrincsGolfCandidate.M_5a0a278e1fc7e1e1

open ShrincsGolfCandidate.M_2daee235e8c9e93f
open ShrincsGolfCandidate.M_69c5c9e117fe512c
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 18000

noncomputable section
namespace AggregateFlow
open A156.C4 A156.RowsClosed.Calendar8 A156.RowsClosed.Window A156.RowsClosed.WindowSound1
open A156.RowsClosed.Calendar8.Grid
open AggregateMoment AggregateStep AggregateCoins


noncomputable def days : Nat → List Nat
  | 0 => []
  | n+1 => ((n+1)*3) :: days n


end AggregateFlow
end

end ShrincsGolfCandidate.M_2f1a4316edc8af63
