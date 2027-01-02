import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.AssemblyCaps
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingStrong
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.TerminalWindow
import ShrincsGolfCandidate.CamusA156.Aggregate.Early.Band2Total
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point07R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point08R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point09R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point10R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point11R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point20R33

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace FrozenAggregate.Step1883

set_option maxRecDepth 29900
set_option maxHeartbeats 2000000
namespace Contribution2
theorem region : ∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
    ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band2 a ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t7 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price7 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t8 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price8 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t9 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price9 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t10 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price10 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t11 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price11 :=
  by
    have hp : ShrincsGolfCandidate.M_ac7a6ce3c51b6faf.AggregateGeometry.Pinned :=
      ⟨A156.RowsClosed.Calendar8.Grid.wideLatePack_ok, A156.RowsClosed.Calendar8.Grid.deeperContPack_ok⟩
    exact ⟨ShrincsGolfCandidate.M_6fa44c3e7f2526e1.AggregateEarly2.choose, (fun _ h => ShrincsGolfCandidate.M_6fa44c3e7f2526e1.AggregateEarly2.total hp h),
      ShrincsGolfCandidate.M_bdb10ec2bcce1daa.AggregatePoint7.r33,
      ShrincsGolfCandidate.M_c875e7800e2b9302.AggregatePoint8.r33,
      ShrincsGolfCandidate.M_57341534abe3ad97.AggregatePoint9.r33,
      ShrincsGolfCandidate.M_9a987d76214856e0.AggregatePoint10.r33,
      ShrincsGolfCandidate.M_1dc685d45b324e82.AggregatePoint11.r33⟩
end Contribution2


theorem applyStep :
    ∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
        ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band2 a ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t7 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price7 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t8 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price8 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t9 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price9 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t10 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price10 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t11 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price11 :=
  Contribution2.region

end FrozenAggregate.Step1883
