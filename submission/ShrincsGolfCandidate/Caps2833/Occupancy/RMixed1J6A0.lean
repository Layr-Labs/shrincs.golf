import ShrincsGolfCandidate.Caps2833.Occupancy.RGrid0J9
import ShrincsGolfCandidate.Caps2833.Occupancy.GridLite
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R9B0
import ShrincsGolfCandidate.Caps2833.Occupancy.WitnessLiteral
import ShrincsGolfCandidate.Caps2833.Occupancy.GridLedger

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S0
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 0 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S0
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S1
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 1 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S1
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S2
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 2 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S2
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S3
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 3 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S3
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S12
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 12 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S12
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S13
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 13 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S13
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S14
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 14 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S14
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S15
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 15 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S15
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S4
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 4 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S4
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S5
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 5 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S5
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S6
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 6 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S6
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S7
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 7 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S7
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S8
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 8 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S8
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S9
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 9 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S9
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S10
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 10 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S10
namespace F5Caps2833.Occupancy.Grid.RMixed1J6S11
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 6 [9,10,10,6] 4 11 256 11 RGrid1J6.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J6S11
end

section
namespace F5Caps2833.Occupancy.Grid.RLedger1J6
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
def packed : Array Nat := #[RMixed1J6S0.value,RMixed1J6S1.value,RMixed1J6S2.value,RMixed1J6S3.value,RMixed1J6S4.value,RMixed1J6S5.value,RMixed1J6S6.value,RMixed1J6S7.value,RMixed1J6S8.value,RMixed1J6S9.value,RMixed1J6S10.value,RMixed1J6S11.value,RMixed1J6S12.value,RMixed1J6S13.value,RMixed1J6S14.value,RMixed1J6S15.value]
private def run (mask:Nat):=Lite.mixedChunk true 6 [9,10,10,6] 4 mask 256 11 RGrid1J6.grid15
private theorem assemble (mask value:Nat) (eval:run mask 0 32 + run mask 32 32 + run mask 64 32 + run mask 96 32 + run mask 128 32 + run mask 160 32 + run mask 192 32 + run mask 224 16=value):measured true 6 [9,10,10,6] 4 mask 256 11=value:=by
  unfold measured
  rw [RGrid1J6.actual_prefix]
  exact eval
private theorem m0:measured true 6 [9,10,10,6] 4 0 256 11=packed[0]! := assemble 0 RMixed1J6S0.value RMixed1J6S0.actual_moment
private theorem m1:measured true 6 [9,10,10,6] 4 1 256 11=packed[1]! := assemble 1 RMixed1J6S1.value RMixed1J6S1.actual_moment
private theorem m2:measured true 6 [9,10,10,6] 4 2 256 11=packed[2]! := assemble 2 RMixed1J6S2.value RMixed1J6S2.actual_moment
private theorem m3:measured true 6 [9,10,10,6] 4 3 256 11=packed[3]! := assemble 3 RMixed1J6S3.value RMixed1J6S3.actual_moment
private theorem m4:measured true 6 [9,10,10,6] 4 4 256 11=packed[4]! := assemble 4 RMixed1J6S4.value RMixed1J6S4.actual_moment
private theorem m5:measured true 6 [9,10,10,6] 4 5 256 11=packed[5]! := assemble 5 RMixed1J6S5.value RMixed1J6S5.actual_moment
private theorem m6:measured true 6 [9,10,10,6] 4 6 256 11=packed[6]! := assemble 6 RMixed1J6S6.value RMixed1J6S6.actual_moment
private theorem m7:measured true 6 [9,10,10,6] 4 7 256 11=packed[7]! := assemble 7 RMixed1J6S7.value RMixed1J6S7.actual_moment
private theorem m8:measured true 6 [9,10,10,6] 4 8 256 11=packed[8]! := assemble 8 RMixed1J6S8.value RMixed1J6S8.actual_moment
private theorem m9:measured true 6 [9,10,10,6] 4 9 256 11=packed[9]! := assemble 9 RMixed1J6S9.value RMixed1J6S9.actual_moment
private theorem m10:measured true 6 [9,10,10,6] 4 10 256 11=packed[10]! := assemble 10 RMixed1J6S10.value RMixed1J6S10.actual_moment
private theorem m11:measured true 6 [9,10,10,6] 4 11 256 11=packed[11]! := assemble 11 RMixed1J6S11.value RMixed1J6S11.actual_moment
private theorem m12:measured true 6 [9,10,10,6] 4 12 256 11=packed[12]! := assemble 12 RMixed1J6S12.value RMixed1J6S12.actual_moment
private theorem m13:measured true 6 [9,10,10,6] 4 13 256 11=packed[13]! := assemble 13 RMixed1J6S13.value RMixed1J6S13.actual_moment
private theorem m14:measured true 6 [9,10,10,6] 4 14 256 11=packed[14]! := assemble 14 RMixed1J6S14.value RMixed1J6S14.actual_moment
private theorem m15:measured true 6 [9,10,10,6] 4 15 256 11=packed[15]! := assemble 15 RMixed1J6S15.value RMixed1J6S15.actual_moment
theorem actual (z:Fin 16):measured true 6 [9,10,10,6] 4 z.val 256 11=packed[z.val]! := Fin.cases m0 (fun z=>Fin.cases m1 (fun z=>Fin.cases m2 (fun z=>Fin.cases m3 (fun z=>Fin.cases m4 (fun z=>Fin.cases m5 (fun z=>Fin.cases m6 (fun z=>Fin.cases m7 (fun z=>Fin.cases m8 (fun z=>Fin.cases m9 (fun z=>Fin.cases m10 (fun z=>Fin.cases m11 (fun z=>Fin.cases m12 (fun z=>Fin.cases m13 (fun z=>Fin.cases m14 (fun z=>Fin.cases m15 (fun z=>Fin.elim0 z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z
end F5Caps2833.Occupancy.Grid.RLedger1J6
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S0
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 0 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S0
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S1
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 1 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S1
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S2
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 2 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S2
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S3
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 3 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S3
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S12
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 12 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S12
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S13
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 13 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S13
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S14
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 14 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S14
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S15
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 15 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S15
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S4
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 4 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S4
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S5
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 5 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S5
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S6
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 6 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S6
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S7
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 7 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S7
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S8
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 8 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S8
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S9
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 9 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S9
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S10
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 10 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S10
namespace F5Caps2833.Occupancy.Grid.RMixed1J7S11
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 7 [9,10,10,6] 4 11 256 11 RGrid1J7.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J7S11
end
