import ShrincsGolfCandidate.Caps2833.Occupancy.WeightBank16
import ShrincsGolfCandidate.Caps2833.Occupancy.SiteCard

set_option Elab.async false
namespace F5Caps2833.Occupancy.NumericWeights
open ShrincsGolfCandidate.F5_2871.OccNumeric ShrincsGolfCandidate.F5_2871.OccNumeric.Lane
set_option autoImplicit false
set_option maxHeartbeats 1500000
/-- The integer mixture at fixed current and previous loads is independent of the total
receipt cap. Each checked binomial weight can be reused by all 55 target-load calculations. -/
def regLine (r:Bool) (j z m:Nat):Vec:=tab (z+1) fun k=>round2 (sum (m+1) fun v=>if v≤k then
 W16.get m v*FastTable.gl r j v (m-v) (z-m-(k-v))*W16.get (z-m) (k-v) else 0)
def guardLine (r:Bool) (j z m:Nat):Vec:=tab (z+1) fun k=>round2 (sum (m+1) fun v=>if v≤k then
 W16.get m v*FastTable.gu r j m v*W16.get (z-m) (k-v) else 0)
def regBlock (r:Bool) (j z:Nat):Mat:=tab (z+1) (regLine r j z)
def guardBlock (r:Bool) (j z:Nat):Mat:=tab (z+1) (guardLine r j z)
theorem regular (r:Bool) (j q:Nat) (cap:q≤63):
 DP.ordinaryKernel (FastTable.gl r j) q=tab (q+1) (regBlock r j):=by
 unfold DP.ordinaryKernel regBlock regLine
 apply tab_pair;intro z hz;apply tab_pair;intro m hm;apply tab_pair;intro k hk
 apply congrArg round2;apply list_sum_congr;intro v _
 rw [read_bins_full 16 q m v (by omega),read_bins_full 16 q (z-m) (k-v) (by omega),W16.sound m v (by omega),W16.sound (z-m) (k-v) (by omega)]
theorem guarded (r:Bool) (j q:Nat) (cap:q≤63):
 DP.guardKernel (FastTable.gu r j) q=tab (q+1) (guardBlock r j):=by
 unfold DP.guardKernel guardBlock guardLine
 apply tab_pair;intro z hz;apply tab_pair;intro m hm;apply tab_pair;intro k hk
 apply congrArg round2;apply list_sum_congr;intro v _
 rw [read_bins_full 16 q m v (by omega),read_bins_full 16 q (z-m) (k-v) (by omega),W16.sound m v (by omega),W16.sound (z-m) (k-v) (by omega)]
#print axioms regular
#print axioms guarded
end F5Caps2833.Occupancy.NumericWeights
