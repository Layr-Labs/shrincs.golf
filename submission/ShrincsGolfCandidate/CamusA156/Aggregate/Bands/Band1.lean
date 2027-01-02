import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.AssemblyCaps
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingStrong
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.TerminalWindow
import ShrincsGolfCandidate.CamusA156.Aggregate.Grid.Band1
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point03R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point04R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point05R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point06R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band6

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace FrozenAggregate.Step1882

set_option maxRecDepth 29900
set_option maxHeartbeats 2000000
namespace Contribution1
theorem region : ∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
    ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band1 a ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t3 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price3 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t4 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price4 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t5 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price5 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t6 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price6 :=
  by
    have hp : ShrincsGolfCandidate.M_ac7a6ce3c51b6faf.AggregateGeometry.Pinned :=
      ⟨A156.RowsClosed.Calendar8.Grid.wideLatePack_ok, A156.RowsClosed.Calendar8.Grid.deeperContPack_ok⟩
    exact ⟨ShrincsGolfCandidate.M_7cf7aa5ca97c6c50.AggregateEarly1.choose, (fun _ h => ShrincsGolfCandidate.M_7cf7aa5ca97c6c50.AggregateEarly1.total hp h),
      ShrincsGolfCandidate.M_0c9efaf4f15156bf.AggregatePoint3.r33,
      ShrincsGolfCandidate.M_2af6b8daa18176cc.AggregatePoint4.r33,
      ShrincsGolfCandidate.M_f825f8471c8449ea.AggregatePoint5.r33,
      ShrincsGolfCandidate.M_8a2ae91567648c32.AggregatePoint6.r33⟩
end Contribution1


theorem applyStep :
    ∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
        ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band1 a ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t3 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price3 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t4 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price4 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t5 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price5 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t6 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price6 :=
  Contribution1.region

end FrozenAggregate.Step1882
