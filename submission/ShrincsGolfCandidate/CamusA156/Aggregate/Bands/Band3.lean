import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.AssemblyCaps
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingStrong
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.TerminalWindow
import ShrincsGolfCandidate.CamusA156.Aggregate.Early.Band3
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point12R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point13R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point14R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point15R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point16R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band1

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace FrozenAggregate.Step1884

set_option maxRecDepth 29900
set_option maxHeartbeats 2000000
namespace Contribution3
theorem region : ∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
    ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band3 a ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t12 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price12 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t13 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price13 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t14 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price14 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t15 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price15 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t16 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price16 :=
  by
    have hp : ShrincsGolfCandidate.M_ac7a6ce3c51b6faf.AggregateGeometry.Pinned :=
      ⟨A156.RowsClosed.Calendar8.Grid.wideLatePack_ok, A156.RowsClosed.Calendar8.Grid.deeperContPack_ok⟩
    exact ⟨ShrincsGolfCandidate.M_0ab8e8a63b0f4a84.AggregateEarly3.choose, (fun _ h => ShrincsGolfCandidate.M_0ab8e8a63b0f4a84.AggregateEarly3.total hp h),
      ShrincsGolfCandidate.M_31c3547a8a08882e.AggregatePoint12.r33,
      ShrincsGolfCandidate.M_cb7c2386c913bd72.AggregatePoint13.r33,
      ShrincsGolfCandidate.M_e69ad96a3076fe05.AggregatePoint14.r33,
      ShrincsGolfCandidate.M_55e8232611d1dbca.AggregatePoint15.r33,
      ShrincsGolfCandidate.M_a9120a1b7d1515cf.AggregatePoint16.r33⟩
end Contribution3


theorem applyStep :
    ∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
        ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band3 a ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t12 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price12 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t13 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price13 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t14 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price14 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t15 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price15 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t16 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price16 :=
  Contribution3.region

end FrozenAggregate.Step1884
