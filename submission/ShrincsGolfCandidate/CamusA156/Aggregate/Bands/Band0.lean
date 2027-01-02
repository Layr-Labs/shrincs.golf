import ShrincsGolfCandidate.CamusA156.Base.Bounds
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.AssemblyCaps
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.RingStrong
import ShrincsGolfCandidate.CamusA156.Aggregate.Theory.TerminalWindow
import ShrincsGolfCandidate.CamusA156.Aggregate.Grid.Band0
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point00R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point01R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point02R33
import ShrincsGolfCandidate.CamusA156.Aggregate.Points.Point20R12

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace FrozenAggregate.Step1823

theorem applyStep :
    ∃ a : ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateReceipts.Component,
        ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateAssembly.Quoted ShrincsGolfCandidate.M_a291259801c79503.AggregateRing.Strong.band0 a ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t0 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price0 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t1 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price1 ∧
        (ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.t2 (fun _ => a)).Ready 11 ShrincsGolfCandidate.M_e838ddc691ddff54.AggregateCaps.price2 :=
  by
    have hp : ShrincsGolfCandidate.M_ac7a6ce3c51b6faf.AggregateGeometry.Pinned :=
      ⟨A156.RowsClosed.Calendar8.Grid.wideLatePack_ok, A156.RowsClosed.Calendar8.Grid.deeperContPack_ok⟩
    exact ⟨ShrincsGolfCandidate.M_19d4da9ac63c3dab.AggregateEarly0.choose, (fun _ h => ShrincsGolfCandidate.M_19d4da9ac63c3dab.AggregateEarly0.total hp h),
      ShrincsGolfCandidate.M_eb255ee32d583b62.AggregatePoint0.r33,
      ShrincsGolfCandidate.M_818e8cf6cced0eb4.AggregatePoint1.r33,
      ShrincsGolfCandidate.M_73e1f9fc2222b30f.AggregatePoint2.r33⟩

end FrozenAggregate.Step1823
