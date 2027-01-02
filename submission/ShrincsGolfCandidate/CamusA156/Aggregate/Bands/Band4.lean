import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.AssemblyCaps
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingStrong
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.TerminalWindow
import ShrincsGolfCandidate.CamusA156.Aggregate.Early.Band4Total
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point17R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point18R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point19R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point20R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Bands.Band2

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace FrozenAggregate.Step1885

set_option maxRecDepth 29900
set_option maxHeartbeats 2000000
namespace Contribution4
theorem region : ∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
    ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band4 a ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t17 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price17 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t18 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price18 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t19 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price19 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t20 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price20 :=
  by
    have hp : ShrincsGolfCandidate.M_ac7a6ce3c51b6faf.AggregateGeometry.Pinned :=
      ⟨A156.RowsClosed.Calendar8.Grid.wideLatePack_ok, A156.RowsClosed.Calendar8.Grid.deeperContPack_ok⟩
    exact ⟨ShrincsGolfCandidate.M_54929f796b3529c3.AggregateEarly4.choose, (fun _ h => ShrincsGolfCandidate.M_54929f796b3529c3.AggregateEarly4.total hp h),
      ShrincsGolfCandidate.M_67f0bc500477cecc.AggregatePoint17.r33,
      ShrincsGolfCandidate.M_cafcfb895a10bb4d.AggregatePoint18.r33,
      ShrincsGolfCandidate.M_98288a9685caae9b.AggregatePoint19.r33,
      ShrincsGolfCandidate.M_0f3820a29996690a.AggregatePoint20.r33⟩
end Contribution4


theorem applyStep :
    ∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
        ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band4 a ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t17 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price17 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t18 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price18 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t19 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price19 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t20 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price20 :=
  Contribution4.region

end FrozenAggregate.Step1885
