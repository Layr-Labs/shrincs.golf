import ShrincsGolfCandidate.Caps2833.Occupancy.Weights0
import ShrincsGolfCandidate.Caps2833.Occupancy.Weights1

set_option Elab.async false
namespace F5Caps2833.Occupancy.CapTest
def word (x:Nat):Bool:=(List.range 8).all fun k=>decide (((x >>> (225*k))%2^225)≤2^224)
def arrayOK (xs:Array Nat):Bool:=xs.all word
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
theorem cap0_0:arrayOK (Replay.routeWeights0 0)=true:=by decide +kernel
theorem cap0_1:arrayOK (Replay.routeWeights0 1)=true:=by decide +kernel
theorem cap0_2:arrayOK (Replay.routeWeights0 2)=true:=by decide +kernel
theorem cap0_3:arrayOK (Replay.routeWeights0 3)=true:=by decide +kernel
theorem cap0_4:arrayOK (Replay.routeWeights0 4)=true:=by decide +kernel
theorem cap0_5:arrayOK (Replay.routeWeights0 5)=true:=by decide +kernel
theorem cap0_6:arrayOK (Replay.routeWeights0 6)=true:=by decide +kernel
theorem cap0_7:arrayOK (Replay.routeWeights0 7)=true:=by decide +kernel
theorem cap0_8:arrayOK (Replay.routeWeights0 8)=true:=by decide +kernel
theorem cap0_9:arrayOK (Replay.routeWeights0 9)=true:=by decide +kernel
theorem cap0_10:arrayOK (Replay.routeWeights0 10)=true:=by decide +kernel
theorem cap0_11:arrayOK (Replay.routeWeights0 11)=true:=by decide +kernel
theorem cap1_0:arrayOK (Replay.routeWeights1 0)=true:=by decide +kernel
theorem cap1_1:arrayOK (Replay.routeWeights1 1)=true:=by decide +kernel
theorem cap1_2:arrayOK (Replay.routeWeights1 2)=true:=by decide +kernel
theorem cap1_3:arrayOK (Replay.routeWeights1 3)=true:=by decide +kernel
theorem cap1_4:arrayOK (Replay.routeWeights1 4)=true:=by decide +kernel
theorem cap1_5:arrayOK (Replay.routeWeights1 5)=true:=by decide +kernel
theorem cap1_6:arrayOK (Replay.routeWeights1 6)=true:=by decide +kernel
theorem cap1_7:arrayOK (Replay.routeWeights1 7)=true:=by decide +kernel
theorem cap1_8:arrayOK (Replay.routeWeights1 8)=true:=by decide +kernel
theorem cap1_9:arrayOK (Replay.routeWeights1 9)=true:=by decide +kernel
theorem cap1_10:arrayOK (Replay.routeWeights1 10)=true:=by decide +kernel
theorem cap1_11:arrayOK (Replay.routeWeights1 11)=true:=by decide +kernel
#print axioms cap1_11
end F5Caps2833.Occupancy.CapTest
