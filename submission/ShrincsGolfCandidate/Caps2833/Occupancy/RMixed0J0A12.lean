import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J9A12
import ShrincsGolfCandidate.Caps2833.Occupancy.GridLite
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R9B0
import ShrincsGolfCandidate.Caps2833.Occupancy.WitnessLiteral
import ShrincsGolfCandidate.Caps2833.Occupancy.GridLedger
import ShrincsGolfCandidate.Caps2833.Occupancy.RGrid0J9

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S12
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 12 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S12
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S13
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 13 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S13
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S14
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 14 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S14
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S15
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 15 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S15
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S4
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 4 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S4
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S5
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 5 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S5
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S6
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 6 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S6
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S7
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 7 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S7
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S8
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 8 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S8
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S9
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 9 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S9
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S10
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 10 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S10
namespace F5Caps2833.Occupancy.Grid.RMixed0J0S11
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 0 [7,10,11,12] 4 11 288 11 RGrid0J0.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 22)
private theorem p7:run 224 22=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 22=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J0S11
end

section
namespace F5Caps2833.Occupancy.Grid.RLedger0J0
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
def packed : Array Nat := #[RMixed0J0S0.value,RMixed0J0S1.value,RMixed0J0S2.value,RMixed0J0S3.value,RMixed0J0S4.value,RMixed0J0S5.value,RMixed0J0S6.value,RMixed0J0S7.value,RMixed0J0S8.value,RMixed0J0S9.value,RMixed0J0S10.value,RMixed0J0S11.value,RMixed0J0S12.value,RMixed0J0S13.value,RMixed0J0S14.value,RMixed0J0S15.value]
private def run (mask:Nat):=Lite.mixedChunk false 0 [7,10,11,12] 4 mask 288 11 RGrid0J0.grid15
private theorem assemble (mask value:Nat) (eval:run mask 0 32 + run mask 32 32 + run mask 64 32 + run mask 96 32 + run mask 128 32 + run mask 160 32 + run mask 192 32 + run mask 224 22=value):measured false 0 [7,10,11,12] 4 mask 288 11=value:=by
  unfold measured
  rw [RGrid0J0.actual_prefix]
  exact eval
private theorem m0:measured false 0 [7,10,11,12] 4 0 288 11=packed[0]! := assemble 0 RMixed0J0S0.value RMixed0J0S0.actual_moment
private theorem m1:measured false 0 [7,10,11,12] 4 1 288 11=packed[1]! := assemble 1 RMixed0J0S1.value RMixed0J0S1.actual_moment
private theorem m2:measured false 0 [7,10,11,12] 4 2 288 11=packed[2]! := assemble 2 RMixed0J0S2.value RMixed0J0S2.actual_moment
private theorem m3:measured false 0 [7,10,11,12] 4 3 288 11=packed[3]! := assemble 3 RMixed0J0S3.value RMixed0J0S3.actual_moment
private theorem m4:measured false 0 [7,10,11,12] 4 4 288 11=packed[4]! := assemble 4 RMixed0J0S4.value RMixed0J0S4.actual_moment
private theorem m5:measured false 0 [7,10,11,12] 4 5 288 11=packed[5]! := assemble 5 RMixed0J0S5.value RMixed0J0S5.actual_moment
private theorem m6:measured false 0 [7,10,11,12] 4 6 288 11=packed[6]! := assemble 6 RMixed0J0S6.value RMixed0J0S6.actual_moment
private theorem m7:measured false 0 [7,10,11,12] 4 7 288 11=packed[7]! := assemble 7 RMixed0J0S7.value RMixed0J0S7.actual_moment
private theorem m8:measured false 0 [7,10,11,12] 4 8 288 11=packed[8]! := assemble 8 RMixed0J0S8.value RMixed0J0S8.actual_moment
private theorem m9:measured false 0 [7,10,11,12] 4 9 288 11=packed[9]! := assemble 9 RMixed0J0S9.value RMixed0J0S9.actual_moment
private theorem m10:measured false 0 [7,10,11,12] 4 10 288 11=packed[10]! := assemble 10 RMixed0J0S10.value RMixed0J0S10.actual_moment
private theorem m11:measured false 0 [7,10,11,12] 4 11 288 11=packed[11]! := assemble 11 RMixed0J0S11.value RMixed0J0S11.actual_moment
private theorem m12:measured false 0 [7,10,11,12] 4 12 288 11=packed[12]! := assemble 12 RMixed0J0S12.value RMixed0J0S12.actual_moment
private theorem m13:measured false 0 [7,10,11,12] 4 13 288 11=packed[13]! := assemble 13 RMixed0J0S13.value RMixed0J0S13.actual_moment
private theorem m14:measured false 0 [7,10,11,12] 4 14 288 11=packed[14]! := assemble 14 RMixed0J0S14.value RMixed0J0S14.actual_moment
private theorem m15:measured false 0 [7,10,11,12] 4 15 288 11=packed[15]! := assemble 15 RMixed0J0S15.value RMixed0J0S15.actual_moment
theorem actual (z:Fin 16):measured false 0 [7,10,11,12] 4 z.val 288 11=packed[z.val]! := Fin.cases m0 (fun z=>Fin.cases m1 (fun z=>Fin.cases m2 (fun z=>Fin.cases m3 (fun z=>Fin.cases m4 (fun z=>Fin.cases m5 (fun z=>Fin.cases m6 (fun z=>Fin.cases m7 (fun z=>Fin.cases m8 (fun z=>Fin.cases m9 (fun z=>Fin.cases m10 (fun z=>Fin.cases m11 (fun z=>Fin.cases m12 (fun z=>Fin.cases m13 (fun z=>Fin.cases m14 (fun z=>Fin.cases m15 (fun z=>Fin.elim0 z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z
end F5Caps2833.Occupancy.Grid.RLedger0J0
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S0
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 0 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S0
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S1
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 1 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S1
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S2
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 2 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S2
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S3
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 3 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S3
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S12
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 12 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S12
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S13
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 13 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S13
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S14
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 14 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S14
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S15
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 15 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S15
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S4
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 4 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S4
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S5
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 5 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S5
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S6
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 6 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S6
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S7
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 7 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S7
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S8
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 8 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S8
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S9
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 9 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S9
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S10
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 10 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S10
namespace F5Caps2833.Occupancy.Grid.RMixed0J10S11
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 10 [9,10,10,6] 4 11 320 11 RGrid0J10.grid15
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 16)
private theorem p7:run 224 16=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 16=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J10S11
end

section
namespace F5Caps2833.Occupancy.Grid.RLedger0J10
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
def packed : Array Nat := #[RMixed0J10S0.value,RMixed0J10S1.value,RMixed0J10S2.value,RMixed0J10S3.value,RMixed0J10S4.value,RMixed0J10S5.value,RMixed0J10S6.value,RMixed0J10S7.value,RMixed0J10S8.value,RMixed0J10S9.value,RMixed0J10S10.value,RMixed0J10S11.value,RMixed0J10S12.value,RMixed0J10S13.value,RMixed0J10S14.value,RMixed0J10S15.value]
private def run (mask:Nat):=Lite.mixedChunk false 10 [9,10,10,6] 4 mask 320 11 RGrid0J10.grid15
private theorem assemble (mask value:Nat) (eval:run mask 0 32 + run mask 32 32 + run mask 64 32 + run mask 96 32 + run mask 128 32 + run mask 160 32 + run mask 192 32 + run mask 224 16=value):measured false 10 [9,10,10,6] 4 mask 320 11=value:=by
  unfold measured
  rw [RGrid0J10.actual_prefix]
  exact eval
private theorem m0:measured false 10 [9,10,10,6] 4 0 320 11=packed[0]! := assemble 0 RMixed0J10S0.value RMixed0J10S0.actual_moment
private theorem m1:measured false 10 [9,10,10,6] 4 1 320 11=packed[1]! := assemble 1 RMixed0J10S1.value RMixed0J10S1.actual_moment
private theorem m2:measured false 10 [9,10,10,6] 4 2 320 11=packed[2]! := assemble 2 RMixed0J10S2.value RMixed0J10S2.actual_moment
private theorem m3:measured false 10 [9,10,10,6] 4 3 320 11=packed[3]! := assemble 3 RMixed0J10S3.value RMixed0J10S3.actual_moment
private theorem m4:measured false 10 [9,10,10,6] 4 4 320 11=packed[4]! := assemble 4 RMixed0J10S4.value RMixed0J10S4.actual_moment
private theorem m5:measured false 10 [9,10,10,6] 4 5 320 11=packed[5]! := assemble 5 RMixed0J10S5.value RMixed0J10S5.actual_moment
private theorem m6:measured false 10 [9,10,10,6] 4 6 320 11=packed[6]! := assemble 6 RMixed0J10S6.value RMixed0J10S6.actual_moment
private theorem m7:measured false 10 [9,10,10,6] 4 7 320 11=packed[7]! := assemble 7 RMixed0J10S7.value RMixed0J10S7.actual_moment
private theorem m8:measured false 10 [9,10,10,6] 4 8 320 11=packed[8]! := assemble 8 RMixed0J10S8.value RMixed0J10S8.actual_moment
private theorem m9:measured false 10 [9,10,10,6] 4 9 320 11=packed[9]! := assemble 9 RMixed0J10S9.value RMixed0J10S9.actual_moment
private theorem m10:measured false 10 [9,10,10,6] 4 10 320 11=packed[10]! := assemble 10 RMixed0J10S10.value RMixed0J10S10.actual_moment
private theorem m11:measured false 10 [9,10,10,6] 4 11 320 11=packed[11]! := assemble 11 RMixed0J10S11.value RMixed0J10S11.actual_moment
private theorem m12:measured false 10 [9,10,10,6] 4 12 320 11=packed[12]! := assemble 12 RMixed0J10S12.value RMixed0J10S12.actual_moment
private theorem m13:measured false 10 [9,10,10,6] 4 13 320 11=packed[13]! := assemble 13 RMixed0J10S13.value RMixed0J10S13.actual_moment
private theorem m14:measured false 10 [9,10,10,6] 4 14 320 11=packed[14]! := assemble 14 RMixed0J10S14.value RMixed0J10S14.actual_moment
private theorem m15:measured false 10 [9,10,10,6] 4 15 320 11=packed[15]! := assemble 15 RMixed0J10S15.value RMixed0J10S15.actual_moment
theorem actual (z:Fin 16):measured false 10 [9,10,10,6] 4 z.val 320 11=packed[z.val]! := Fin.cases m0 (fun z=>Fin.cases m1 (fun z=>Fin.cases m2 (fun z=>Fin.cases m3 (fun z=>Fin.cases m4 (fun z=>Fin.cases m5 (fun z=>Fin.cases m6 (fun z=>Fin.cases m7 (fun z=>Fin.cases m8 (fun z=>Fin.cases m9 (fun z=>Fin.cases m10 (fun z=>Fin.cases m11 (fun z=>Fin.cases m12 (fun z=>Fin.cases m13 (fun z=>Fin.cases m14 (fun z=>Fin.cases m15 (fun z=>Fin.elim0 z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z
end F5Caps2833.Occupancy.Grid.RLedger0J10
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S0
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 0 384 13 RGrid0J11.grid17
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 32)
private theorem p7:run 224 32=v7:=by decide +kernel
private def v8:Nat:=natLiteral% (run 256 32)
private theorem p8:run 256 32=v8:=by decide +kernel
private def v9:Nat:=natLiteral% (run 288 32)
private theorem p9:run 288 32=v9:=by decide +kernel
private def v10:Nat:=natLiteral% (run 320 32)
private theorem p10:run 320 32=v10:=by decide +kernel
private def v11:Nat:=natLiteral% (run 352 32)
private theorem p11:run 352 32=v11:=by decide +kernel
private def v12:Nat:=natLiteral% (run 384 32)
private theorem p12:run 384 32=v12:=by decide +kernel
private def v13:Nat:=natLiteral% (run 416 32)
private theorem p13:run 416 32=v13:=by decide +kernel
private def v14:Nat:=natLiteral% (run 448 32)
private theorem p14:run 448 32=v14:=by decide +kernel
private def v15:Nat:=natLiteral% (run 480 32)
private theorem p15:run 480 32=v15:=by decide +kernel
private def v16:Nat:=natLiteral% (run 512 32)
private theorem p16:run 512 32=v16:=by decide +kernel
private def v17:Nat:=natLiteral% (run 544 32)
private theorem p17:run 544 32=v17:=by decide +kernel
private def v18:Nat:=natLiteral% (run 576 32)
private theorem p18:run 576 32=v18:=by decide +kernel
private def v19:Nat:=natLiteral% (run 608 32)
private theorem p19:run 608 32=v19:=by decide +kernel
private def v20:Nat:=natLiteral% (run 640 32)
private theorem p20:run 640 32=v20:=by decide +kernel
private def v21:Nat:=natLiteral% (run 672 32)
private theorem p21:run 672 32=v21:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J11S0
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S1
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 1 384 13 RGrid0J11.grid17
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 32)
private theorem p7:run 224 32=v7:=by decide +kernel
private def v8:Nat:=natLiteral% (run 256 32)
private theorem p8:run 256 32=v8:=by decide +kernel
private def v9:Nat:=natLiteral% (run 288 32)
private theorem p9:run 288 32=v9:=by decide +kernel
private def v10:Nat:=natLiteral% (run 320 32)
private theorem p10:run 320 32=v10:=by decide +kernel
private def v11:Nat:=natLiteral% (run 352 32)
private theorem p11:run 352 32=v11:=by decide +kernel
private def v12:Nat:=natLiteral% (run 384 32)
private theorem p12:run 384 32=v12:=by decide +kernel
private def v13:Nat:=natLiteral% (run 416 32)
private theorem p13:run 416 32=v13:=by decide +kernel
private def v14:Nat:=natLiteral% (run 448 32)
private theorem p14:run 448 32=v14:=by decide +kernel
private def v15:Nat:=natLiteral% (run 480 32)
private theorem p15:run 480 32=v15:=by decide +kernel
private def v16:Nat:=natLiteral% (run 512 32)
private theorem p16:run 512 32=v16:=by decide +kernel
private def v17:Nat:=natLiteral% (run 544 32)
private theorem p17:run 544 32=v17:=by decide +kernel
private def v18:Nat:=natLiteral% (run 576 32)
private theorem p18:run 576 32=v18:=by decide +kernel
private def v19:Nat:=natLiteral% (run 608 32)
private theorem p19:run 608 32=v19:=by decide +kernel
private def v20:Nat:=natLiteral% (run 640 32)
private theorem p20:run 640 32=v20:=by decide +kernel
private def v21:Nat:=natLiteral% (run 672 32)
private theorem p21:run 672 32=v21:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J11S1
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S10
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 10 384 13 RGrid0J11.grid17
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 32)
private theorem p7:run 224 32=v7:=by decide +kernel
private def v8:Nat:=natLiteral% (run 256 32)
private theorem p8:run 256 32=v8:=by decide +kernel
private def v9:Nat:=natLiteral% (run 288 32)
private theorem p9:run 288 32=v9:=by decide +kernel
private def v10:Nat:=natLiteral% (run 320 32)
private theorem p10:run 320 32=v10:=by decide +kernel
private def v11:Nat:=natLiteral% (run 352 32)
private theorem p11:run 352 32=v11:=by decide +kernel
private def v12:Nat:=natLiteral% (run 384 32)
private theorem p12:run 384 32=v12:=by decide +kernel
private def v13:Nat:=natLiteral% (run 416 32)
private theorem p13:run 416 32=v13:=by decide +kernel
private def v14:Nat:=natLiteral% (run 448 32)
private theorem p14:run 448 32=v14:=by decide +kernel
private def v15:Nat:=natLiteral% (run 480 32)
private theorem p15:run 480 32=v15:=by decide +kernel
private def v16:Nat:=natLiteral% (run 512 32)
private theorem p16:run 512 32=v16:=by decide +kernel
private def v17:Nat:=natLiteral% (run 544 32)
private theorem p17:run 544 32=v17:=by decide +kernel
private def v18:Nat:=natLiteral% (run 576 32)
private theorem p18:run 576 32=v18:=by decide +kernel
private def v19:Nat:=natLiteral% (run 608 32)
private theorem p19:run 608 32=v19:=by decide +kernel
private def v20:Nat:=natLiteral% (run 640 32)
private theorem p20:run 640 32=v20:=by decide +kernel
private def v21:Nat:=natLiteral% (run 672 32)
private theorem p21:run 672 32=v21:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J11S10
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S11
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 11 384 13 RGrid0J11.grid17
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 32)
private theorem p7:run 224 32=v7:=by decide +kernel
private def v8:Nat:=natLiteral% (run 256 32)
private theorem p8:run 256 32=v8:=by decide +kernel
private def v9:Nat:=natLiteral% (run 288 32)
private theorem p9:run 288 32=v9:=by decide +kernel
private def v10:Nat:=natLiteral% (run 320 32)
private theorem p10:run 320 32=v10:=by decide +kernel
private def v11:Nat:=natLiteral% (run 352 32)
private theorem p11:run 352 32=v11:=by decide +kernel
private def v12:Nat:=natLiteral% (run 384 32)
private theorem p12:run 384 32=v12:=by decide +kernel
private def v13:Nat:=natLiteral% (run 416 32)
private theorem p13:run 416 32=v13:=by decide +kernel
private def v14:Nat:=natLiteral% (run 448 32)
private theorem p14:run 448 32=v14:=by decide +kernel
private def v15:Nat:=natLiteral% (run 480 32)
private theorem p15:run 480 32=v15:=by decide +kernel
private def v16:Nat:=natLiteral% (run 512 32)
private theorem p16:run 512 32=v16:=by decide +kernel
private def v17:Nat:=natLiteral% (run 544 32)
private theorem p17:run 544 32=v17:=by decide +kernel
private def v18:Nat:=natLiteral% (run 576 32)
private theorem p18:run 576 32=v18:=by decide +kernel
private def v19:Nat:=natLiteral% (run 608 32)
private theorem p19:run 608 32=v19:=by decide +kernel
private def v20:Nat:=natLiteral% (run 640 32)
private theorem p20:run 640 32=v20:=by decide +kernel
private def v21:Nat:=natLiteral% (run 672 32)
private theorem p21:run 672 32=v21:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J11S11
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S12
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 12 384 13 RGrid0J11.grid17
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 32)
private theorem p7:run 224 32=v7:=by decide +kernel
private def v8:Nat:=natLiteral% (run 256 32)
private theorem p8:run 256 32=v8:=by decide +kernel
private def v9:Nat:=natLiteral% (run 288 32)
private theorem p9:run 288 32=v9:=by decide +kernel
private def v10:Nat:=natLiteral% (run 320 32)
private theorem p10:run 320 32=v10:=by decide +kernel
private def v11:Nat:=natLiteral% (run 352 32)
private theorem p11:run 352 32=v11:=by decide +kernel
private def v12:Nat:=natLiteral% (run 384 32)
private theorem p12:run 384 32=v12:=by decide +kernel
private def v13:Nat:=natLiteral% (run 416 32)
private theorem p13:run 416 32=v13:=by decide +kernel
private def v14:Nat:=natLiteral% (run 448 32)
private theorem p14:run 448 32=v14:=by decide +kernel
private def v15:Nat:=natLiteral% (run 480 32)
private theorem p15:run 480 32=v15:=by decide +kernel
private def v16:Nat:=natLiteral% (run 512 32)
private theorem p16:run 512 32=v16:=by decide +kernel
private def v17:Nat:=natLiteral% (run 544 32)
private theorem p17:run 544 32=v17:=by decide +kernel
private def v18:Nat:=natLiteral% (run 576 32)
private theorem p18:run 576 32=v18:=by decide +kernel
private def v19:Nat:=natLiteral% (run 608 32)
private theorem p19:run 608 32=v19:=by decide +kernel
private def v20:Nat:=natLiteral% (run 640 32)
private theorem p20:run 640 32=v20:=by decide +kernel
private def v21:Nat:=natLiteral% (run 672 32)
private theorem p21:run 672 32=v21:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J11S12
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S13
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 13 384 13 RGrid0J11.grid17
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 32)
private theorem p7:run 224 32=v7:=by decide +kernel
private def v8:Nat:=natLiteral% (run 256 32)
private theorem p8:run 256 32=v8:=by decide +kernel
private def v9:Nat:=natLiteral% (run 288 32)
private theorem p9:run 288 32=v9:=by decide +kernel
private def v10:Nat:=natLiteral% (run 320 32)
private theorem p10:run 320 32=v10:=by decide +kernel
private def v11:Nat:=natLiteral% (run 352 32)
private theorem p11:run 352 32=v11:=by decide +kernel
private def v12:Nat:=natLiteral% (run 384 32)
private theorem p12:run 384 32=v12:=by decide +kernel
private def v13:Nat:=natLiteral% (run 416 32)
private theorem p13:run 416 32=v13:=by decide +kernel
private def v14:Nat:=natLiteral% (run 448 32)
private theorem p14:run 448 32=v14:=by decide +kernel
private def v15:Nat:=natLiteral% (run 480 32)
private theorem p15:run 480 32=v15:=by decide +kernel
private def v16:Nat:=natLiteral% (run 512 32)
private theorem p16:run 512 32=v16:=by decide +kernel
private def v17:Nat:=natLiteral% (run 544 32)
private theorem p17:run 544 32=v17:=by decide +kernel
private def v18:Nat:=natLiteral% (run 576 32)
private theorem p18:run 576 32=v18:=by decide +kernel
private def v19:Nat:=natLiteral% (run 608 32)
private theorem p19:run 608 32=v19:=by decide +kernel
private def v20:Nat:=natLiteral% (run 640 32)
private theorem p20:run 640 32=v20:=by decide +kernel
private def v21:Nat:=natLiteral% (run 672 32)
private theorem p21:run 672 32=v21:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J11S13
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S14
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 14 384 13 RGrid0J11.grid17
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 32)
private theorem p7:run 224 32=v7:=by decide +kernel
private def v8:Nat:=natLiteral% (run 256 32)
private theorem p8:run 256 32=v8:=by decide +kernel
private def v9:Nat:=natLiteral% (run 288 32)
private theorem p9:run 288 32=v9:=by decide +kernel
private def v10:Nat:=natLiteral% (run 320 32)
private theorem p10:run 320 32=v10:=by decide +kernel
private def v11:Nat:=natLiteral% (run 352 32)
private theorem p11:run 352 32=v11:=by decide +kernel
private def v12:Nat:=natLiteral% (run 384 32)
private theorem p12:run 384 32=v12:=by decide +kernel
private def v13:Nat:=natLiteral% (run 416 32)
private theorem p13:run 416 32=v13:=by decide +kernel
private def v14:Nat:=natLiteral% (run 448 32)
private theorem p14:run 448 32=v14:=by decide +kernel
private def v15:Nat:=natLiteral% (run 480 32)
private theorem p15:run 480 32=v15:=by decide +kernel
private def v16:Nat:=natLiteral% (run 512 32)
private theorem p16:run 512 32=v16:=by decide +kernel
private def v17:Nat:=natLiteral% (run 544 32)
private theorem p17:run 544 32=v17:=by decide +kernel
private def v18:Nat:=natLiteral% (run 576 32)
private theorem p18:run 576 32=v18:=by decide +kernel
private def v19:Nat:=natLiteral% (run 608 32)
private theorem p19:run 608 32=v19:=by decide +kernel
private def v20:Nat:=natLiteral% (run 640 32)
private theorem p20:run 640 32=v20:=by decide +kernel
private def v21:Nat:=natLiteral% (run 672 32)
private theorem p21:run 672 32=v21:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J11S14
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S15
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 15 384 13 RGrid0J11.grid17
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 32)
private theorem p7:run 224 32=v7:=by decide +kernel
private def v8:Nat:=natLiteral% (run 256 32)
private theorem p8:run 256 32=v8:=by decide +kernel
private def v9:Nat:=natLiteral% (run 288 32)
private theorem p9:run 288 32=v9:=by decide +kernel
private def v10:Nat:=natLiteral% (run 320 32)
private theorem p10:run 320 32=v10:=by decide +kernel
private def v11:Nat:=natLiteral% (run 352 32)
private theorem p11:run 352 32=v11:=by decide +kernel
private def v12:Nat:=natLiteral% (run 384 32)
private theorem p12:run 384 32=v12:=by decide +kernel
private def v13:Nat:=natLiteral% (run 416 32)
private theorem p13:run 416 32=v13:=by decide +kernel
private def v14:Nat:=natLiteral% (run 448 32)
private theorem p14:run 448 32=v14:=by decide +kernel
private def v15:Nat:=natLiteral% (run 480 32)
private theorem p15:run 480 32=v15:=by decide +kernel
private def v16:Nat:=natLiteral% (run 512 32)
private theorem p16:run 512 32=v16:=by decide +kernel
private def v17:Nat:=natLiteral% (run 544 32)
private theorem p17:run 544 32=v17:=by decide +kernel
private def v18:Nat:=natLiteral% (run 576 32)
private theorem p18:run 576 32=v18:=by decide +kernel
private def v19:Nat:=natLiteral% (run 608 32)
private theorem p19:run 608 32=v19:=by decide +kernel
private def v20:Nat:=natLiteral% (run 640 32)
private theorem p20:run 640 32=v20:=by decide +kernel
private def v21:Nat:=natLiteral% (run 672 32)
private theorem p21:run 672 32=v21:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J11S15
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S2
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 2 384 13 RGrid0J11.grid17
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 32)
private theorem p7:run 224 32=v7:=by decide +kernel
private def v8:Nat:=natLiteral% (run 256 32)
private theorem p8:run 256 32=v8:=by decide +kernel
private def v9:Nat:=natLiteral% (run 288 32)
private theorem p9:run 288 32=v9:=by decide +kernel
private def v10:Nat:=natLiteral% (run 320 32)
private theorem p10:run 320 32=v10:=by decide +kernel
private def v11:Nat:=natLiteral% (run 352 32)
private theorem p11:run 352 32=v11:=by decide +kernel
private def v12:Nat:=natLiteral% (run 384 32)
private theorem p12:run 384 32=v12:=by decide +kernel
private def v13:Nat:=natLiteral% (run 416 32)
private theorem p13:run 416 32=v13:=by decide +kernel
private def v14:Nat:=natLiteral% (run 448 32)
private theorem p14:run 448 32=v14:=by decide +kernel
private def v15:Nat:=natLiteral% (run 480 32)
private theorem p15:run 480 32=v15:=by decide +kernel
private def v16:Nat:=natLiteral% (run 512 32)
private theorem p16:run 512 32=v16:=by decide +kernel
private def v17:Nat:=natLiteral% (run 544 32)
private theorem p17:run 544 32=v17:=by decide +kernel
private def v18:Nat:=natLiteral% (run 576 32)
private theorem p18:run 576 32=v18:=by decide +kernel
private def v19:Nat:=natLiteral% (run 608 32)
private theorem p19:run 608 32=v19:=by decide +kernel
private def v20:Nat:=natLiteral% (run 640 32)
private theorem p20:run 640 32=v20:=by decide +kernel
private def v21:Nat:=natLiteral% (run 672 32)
private theorem p21:run 672 32=v21:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J11S2
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S3
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 3 384 13 RGrid0J11.grid17
private def v0:Nat:=natLiteral% (run 0 32)
private theorem p0:run 0 32=v0:=by decide +kernel
private def v1:Nat:=natLiteral% (run 32 32)
private theorem p1:run 32 32=v1:=by decide +kernel
private def v2:Nat:=natLiteral% (run 64 32)
private theorem p2:run 64 32=v2:=by decide +kernel
private def v3:Nat:=natLiteral% (run 96 32)
private theorem p3:run 96 32=v3:=by decide +kernel
private def v4:Nat:=natLiteral% (run 128 32)
private theorem p4:run 128 32=v4:=by decide +kernel
private def v5:Nat:=natLiteral% (run 160 32)
private theorem p5:run 160 32=v5:=by decide +kernel
private def v6:Nat:=natLiteral% (run 192 32)
private theorem p6:run 192 32=v6:=by decide +kernel
private def v7:Nat:=natLiteral% (run 224 32)
private theorem p7:run 224 32=v7:=by decide +kernel
private def v8:Nat:=natLiteral% (run 256 32)
private theorem p8:run 256 32=v8:=by decide +kernel
private def v9:Nat:=natLiteral% (run 288 32)
private theorem p9:run 288 32=v9:=by decide +kernel
private def v10:Nat:=natLiteral% (run 320 32)
private theorem p10:run 320 32=v10:=by decide +kernel
private def v11:Nat:=natLiteral% (run 352 32)
private theorem p11:run 352 32=v11:=by decide +kernel
private def v12:Nat:=natLiteral% (run 384 32)
private theorem p12:run 384 32=v12:=by decide +kernel
private def v13:Nat:=natLiteral% (run 416 32)
private theorem p13:run 416 32=v13:=by decide +kernel
private def v14:Nat:=natLiteral% (run 448 32)
private theorem p14:run 448 32=v14:=by decide +kernel
private def v15:Nat:=natLiteral% (run 480 32)
private theorem p15:run 480 32=v15:=by decide +kernel
private def v16:Nat:=natLiteral% (run 512 32)
private theorem p16:run 512 32=v16:=by decide +kernel
private def v17:Nat:=natLiteral% (run 544 32)
private theorem p17:run 544 32=v17:=by decide +kernel
private def v18:Nat:=natLiteral% (run 576 32)
private theorem p18:run 576 32=v18:=by decide +kernel
private def v19:Nat:=natLiteral% (run 608 32)
private theorem p19:run 608 32=v19:=by decide +kernel
private def v20:Nat:=natLiteral% (run 640 32)
private theorem p20:run 640 32=v20:=by decide +kernel
private def v21:Nat:=natLiteral% (run 672 32)
private theorem p21:run 672 32=v21:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J11S3
end
