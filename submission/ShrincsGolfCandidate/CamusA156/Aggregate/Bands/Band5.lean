import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.AssemblyCaps
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingStrong
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.TerminalWindow
import ShrincsGolfCandidate.CamusA156.Aggregate.Early.Band5Total
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point21R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point22R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point23R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band3

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace FrozenAggregate.Step1897

set_option maxRecDepth 29900
set_option maxHeartbeats 2000000
namespace Contribution5
theorem region : ∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
    ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band5 a ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t21 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price21 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t22 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price22 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t23 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price23 :=
  by
    have hp : ShrincsGolfCandidate.M_ac7a6ce3c51b6faf.AggregateGeometry.Pinned :=
      ⟨A156.RowsClosed.Calendar8.Grid.wideLatePack_ok, A156.RowsClosed.Calendar8.Grid.deeperContPack_ok⟩
    exact ⟨ShrincsGolfCandidate.M_e65ad06c8de8932e.AggregateEarly5.choose, (fun _ h => ShrincsGolfCandidate.M_e65ad06c8de8932e.AggregateEarly5.total hp h),
      ShrincsGolfCandidate.M_21873d9916085235.AggregatePoint21.r33,
      ShrincsGolfCandidate.M_1a9b63620d671725.AggregatePoint22.r33,
      ShrincsGolfCandidate.M_7819f869f90a8d10.AggregatePoint23.r33⟩
end Contribution5


theorem applyStep :
    ∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
        ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band5 a ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t21 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price21 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t22 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price22 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t23 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price23 :=
  Contribution5.region

end FrozenAggregate.Step1897
