import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.AssemblyCaps
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingStrong
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.TerminalWindow
import ShrincsGolfCandidate.CamusA156.Aggregate.Early.Band6Total
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point24R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point25R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point26R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point22R33

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace FrozenAggregate.Step1898

set_option maxRecDepth 29900
set_option maxHeartbeats 2000000
namespace Contribution6
theorem region : ∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
    ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band6 a ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t24 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price24 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t25 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price25 ∧
    (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t26 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price26 :=
  by
    have hp : ShrincsGolfCandidate.M_ac7a6ce3c51b6faf.AggregateGeometry.Pinned :=
      ⟨A156.RowsClosed.Calendar8.Grid.wideLatePack_ok, A156.RowsClosed.Calendar8.Grid.deeperContPack_ok⟩
    exact ⟨ShrincsGolfCandidate.M_d7e5229650a503e4.AggregateEarly6.choose, (fun _ h => ShrincsGolfCandidate.M_d7e5229650a503e4.AggregateEarly6.total hp h),
      ShrincsGolfCandidate.M_de45a604177036b2.AggregatePoint24.r33,
      ShrincsGolfCandidate.M_a101611cddb9f0e1.AggregatePoint25.r33,
      ShrincsGolfCandidate.M_43b88add3fb564b7.AggregatePoint26.r33⟩
end Contribution6


theorem applyStep :
    ∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
        ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band6 a ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t24 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price24 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t25 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price25 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t26 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price26 :=
  Contribution6.region

end FrozenAggregate.Step1898
