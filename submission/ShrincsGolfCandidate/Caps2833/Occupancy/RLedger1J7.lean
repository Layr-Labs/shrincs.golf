import ShrincsGolfCandidate.Caps2833.Occupancy.GridLedger
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed1J6A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RGrid0J9
import ShrincsGolfCandidate.Caps2833.Occupancy.GridLite
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R9B0
import ShrincsGolfCandidate.Caps2833.Occupancy.WitnessLiteral
import ShrincsGolfCandidate.Caps2833.Forest.Rows

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid.RLedger1J7
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
def packed : Array Nat := #[RMixed1J7S0.value,RMixed1J7S1.value,RMixed1J7S2.value,RMixed1J7S3.value,RMixed1J7S4.value,RMixed1J7S5.value,RMixed1J7S6.value,RMixed1J7S7.value,RMixed1J7S8.value,RMixed1J7S9.value,RMixed1J7S10.value,RMixed1J7S11.value,RMixed1J7S12.value,RMixed1J7S13.value,RMixed1J7S14.value,RMixed1J7S15.value]
private def run (mask:Nat):=Lite.mixedChunk true 7 [9,10,10,6] 4 mask 256 11 RGrid1J7.grid15
private theorem assemble (mask value:Nat) (eval:run mask 0 32 + run mask 32 32 + run mask 64 32 + run mask 96 32 + run mask 128 32 + run mask 160 32 + run mask 192 32 + run mask 224 16=value):measured true 7 [9,10,10,6] 4 mask 256 11=value:=by
  unfold measured
  rw [RGrid1J7.actual_prefix]
  exact eval
private theorem m0:measured true 7 [9,10,10,6] 4 0 256 11=packed[0]! := assemble 0 RMixed1J7S0.value RMixed1J7S0.actual_moment
private theorem m1:measured true 7 [9,10,10,6] 4 1 256 11=packed[1]! := assemble 1 RMixed1J7S1.value RMixed1J7S1.actual_moment
private theorem m2:measured true 7 [9,10,10,6] 4 2 256 11=packed[2]! := assemble 2 RMixed1J7S2.value RMixed1J7S2.actual_moment
private theorem m3:measured true 7 [9,10,10,6] 4 3 256 11=packed[3]! := assemble 3 RMixed1J7S3.value RMixed1J7S3.actual_moment
private theorem m4:measured true 7 [9,10,10,6] 4 4 256 11=packed[4]! := assemble 4 RMixed1J7S4.value RMixed1J7S4.actual_moment
private theorem m5:measured true 7 [9,10,10,6] 4 5 256 11=packed[5]! := assemble 5 RMixed1J7S5.value RMixed1J7S5.actual_moment
private theorem m6:measured true 7 [9,10,10,6] 4 6 256 11=packed[6]! := assemble 6 RMixed1J7S6.value RMixed1J7S6.actual_moment
private theorem m7:measured true 7 [9,10,10,6] 4 7 256 11=packed[7]! := assemble 7 RMixed1J7S7.value RMixed1J7S7.actual_moment
private theorem m8:measured true 7 [9,10,10,6] 4 8 256 11=packed[8]! := assemble 8 RMixed1J7S8.value RMixed1J7S8.actual_moment
private theorem m9:measured true 7 [9,10,10,6] 4 9 256 11=packed[9]! := assemble 9 RMixed1J7S9.value RMixed1J7S9.actual_moment
private theorem m10:measured true 7 [9,10,10,6] 4 10 256 11=packed[10]! := assemble 10 RMixed1J7S10.value RMixed1J7S10.actual_moment
private theorem m11:measured true 7 [9,10,10,6] 4 11 256 11=packed[11]! := assemble 11 RMixed1J7S11.value RMixed1J7S11.actual_moment
private theorem m12:measured true 7 [9,10,10,6] 4 12 256 11=packed[12]! := assemble 12 RMixed1J7S12.value RMixed1J7S12.actual_moment
private theorem m13:measured true 7 [9,10,10,6] 4 13 256 11=packed[13]! := assemble 13 RMixed1J7S13.value RMixed1J7S13.actual_moment
private theorem m14:measured true 7 [9,10,10,6] 4 14 256 11=packed[14]! := assemble 14 RMixed1J7S14.value RMixed1J7S14.actual_moment
private theorem m15:measured true 7 [9,10,10,6] 4 15 256 11=packed[15]! := assemble 15 RMixed1J7S15.value RMixed1J7S15.actual_moment
theorem actual (z:Fin 16):measured true 7 [9,10,10,6] 4 z.val 256 11=packed[z.val]! := Fin.cases m0 (fun z=>Fin.cases m1 (fun z=>Fin.cases m2 (fun z=>Fin.cases m3 (fun z=>Fin.cases m4 (fun z=>Fin.cases m5 (fun z=>Fin.cases m6 (fun z=>Fin.cases m7 (fun z=>Fin.cases m8 (fun z=>Fin.cases m9 (fun z=>Fin.cases m10 (fun z=>Fin.cases m11 (fun z=>Fin.cases m12 (fun z=>Fin.cases m13 (fun z=>Fin.cases m14 (fun z=>Fin.cases m15 (fun z=>Fin.elim0 z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z
end F5Caps2833.Occupancy.Grid.RLedger1J7
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S0
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 0 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S0
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S1
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 1 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S1
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S2
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 2 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S2
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S3
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 3 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S3
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S12
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 12 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S12
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S13
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 13 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S13
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S14
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 14 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S14
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S15
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 15 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S15
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S4
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 4 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S4
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S5
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 5 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S5
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S6
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 6 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S6
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S7
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 7 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S7
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S8
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 8 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S8
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S9
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 9 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S9
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S10
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 10 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S10
namespace F5Caps2833.Occupancy.Grid.RMixed1J8S11
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 8 [9,10,10,6] 4 11 320 11 RGrid1J8.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J8S11
end

section
namespace F5Caps2833.Occupancy.Grid.RLedger1J8
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
def packed : Array Nat := #[RMixed1J8S0.value,RMixed1J8S1.value,RMixed1J8S2.value,RMixed1J8S3.value,RMixed1J8S4.value,RMixed1J8S5.value,RMixed1J8S6.value,RMixed1J8S7.value,RMixed1J8S8.value,RMixed1J8S9.value,RMixed1J8S10.value,RMixed1J8S11.value,RMixed1J8S12.value,RMixed1J8S13.value,RMixed1J8S14.value,RMixed1J8S15.value]
private def run (mask:Nat):=Lite.mixedChunk true 8 [9,10,10,6] 4 mask 320 11 RGrid1J8.grid15
private theorem assemble (mask value:Nat) (eval:run mask 0 32 + run mask 32 32 + run mask 64 32 + run mask 96 32 + run mask 128 32 + run mask 160 32 + run mask 192 32 + run mask 224 16=value):measured true 8 [9,10,10,6] 4 mask 320 11=value:=by
  unfold measured
  rw [RGrid1J8.actual_prefix]
  exact eval
private theorem m0:measured true 8 [9,10,10,6] 4 0 320 11=packed[0]! := assemble 0 RMixed1J8S0.value RMixed1J8S0.actual_moment
private theorem m1:measured true 8 [9,10,10,6] 4 1 320 11=packed[1]! := assemble 1 RMixed1J8S1.value RMixed1J8S1.actual_moment
private theorem m2:measured true 8 [9,10,10,6] 4 2 320 11=packed[2]! := assemble 2 RMixed1J8S2.value RMixed1J8S2.actual_moment
private theorem m3:measured true 8 [9,10,10,6] 4 3 320 11=packed[3]! := assemble 3 RMixed1J8S3.value RMixed1J8S3.actual_moment
private theorem m4:measured true 8 [9,10,10,6] 4 4 320 11=packed[4]! := assemble 4 RMixed1J8S4.value RMixed1J8S4.actual_moment
private theorem m5:measured true 8 [9,10,10,6] 4 5 320 11=packed[5]! := assemble 5 RMixed1J8S5.value RMixed1J8S5.actual_moment
private theorem m6:measured true 8 [9,10,10,6] 4 6 320 11=packed[6]! := assemble 6 RMixed1J8S6.value RMixed1J8S6.actual_moment
private theorem m7:measured true 8 [9,10,10,6] 4 7 320 11=packed[7]! := assemble 7 RMixed1J8S7.value RMixed1J8S7.actual_moment
private theorem m8:measured true 8 [9,10,10,6] 4 8 320 11=packed[8]! := assemble 8 RMixed1J8S8.value RMixed1J8S8.actual_moment
private theorem m9:measured true 8 [9,10,10,6] 4 9 320 11=packed[9]! := assemble 9 RMixed1J8S9.value RMixed1J8S9.actual_moment
private theorem m10:measured true 8 [9,10,10,6] 4 10 320 11=packed[10]! := assemble 10 RMixed1J8S10.value RMixed1J8S10.actual_moment
private theorem m11:measured true 8 [9,10,10,6] 4 11 320 11=packed[11]! := assemble 11 RMixed1J8S11.value RMixed1J8S11.actual_moment
private theorem m12:measured true 8 [9,10,10,6] 4 12 320 11=packed[12]! := assemble 12 RMixed1J8S12.value RMixed1J8S12.actual_moment
private theorem m13:measured true 8 [9,10,10,6] 4 13 320 11=packed[13]! := assemble 13 RMixed1J8S13.value RMixed1J8S13.actual_moment
private theorem m14:measured true 8 [9,10,10,6] 4 14 320 11=packed[14]! := assemble 14 RMixed1J8S14.value RMixed1J8S14.actual_moment
private theorem m15:measured true 8 [9,10,10,6] 4 15 320 11=packed[15]! := assemble 15 RMixed1J8S15.value RMixed1J8S15.actual_moment
theorem actual (z:Fin 16):measured true 8 [9,10,10,6] 4 z.val 320 11=packed[z.val]! := Fin.cases m0 (fun z=>Fin.cases m1 (fun z=>Fin.cases m2 (fun z=>Fin.cases m3 (fun z=>Fin.cases m4 (fun z=>Fin.cases m5 (fun z=>Fin.cases m6 (fun z=>Fin.cases m7 (fun z=>Fin.cases m8 (fun z=>Fin.cases m9 (fun z=>Fin.cases m10 (fun z=>Fin.cases m11 (fun z=>Fin.cases m12 (fun z=>Fin.cases m13 (fun z=>Fin.cases m14 (fun z=>Fin.cases m15 (fun z=>Fin.elim0 z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z
end F5Caps2833.Occupancy.Grid.RLedger1J8
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S0
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 0 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S0
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S1
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 1 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S1
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S2
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 2 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S2
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S3
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 3 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S3
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S12
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 12 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S12
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S13
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 13 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S13
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S14
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 14 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S14
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S15
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 15 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S15
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S4
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 4 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S4
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S5
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 5 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S5
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S6
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 6 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S6
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S7
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 7 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S7
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S8
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 8 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S8
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S9
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 9 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S9
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S10
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 10 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S10
namespace F5Caps2833.Occupancy.Grid.RMixed1J9S11
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 9 [8,10,10,6] 4 11 320 11 RGrid1J9.grid14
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
private def v7:Nat:=natLiteral% (run 224 1)
private theorem p7:run 224 1=v7:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 1=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J9S11
end

section
namespace F5Caps2833.Occupancy.Grid.RLedger1J9
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
def packed : Array Nat := #[RMixed1J9S0.value,RMixed1J9S1.value,RMixed1J9S2.value,RMixed1J9S3.value,RMixed1J9S4.value,RMixed1J9S5.value,RMixed1J9S6.value,RMixed1J9S7.value,RMixed1J9S8.value,RMixed1J9S9.value,RMixed1J9S10.value,RMixed1J9S11.value,RMixed1J9S12.value,RMixed1J9S13.value,RMixed1J9S14.value,RMixed1J9S15.value]
private def run (mask:Nat):=Lite.mixedChunk true 9 [8,10,10,6] 4 mask 320 11 RGrid1J9.grid14
private theorem assemble (mask value:Nat) (eval:run mask 0 32 + run mask 32 32 + run mask 64 32 + run mask 96 32 + run mask 128 32 + run mask 160 32 + run mask 192 32 + run mask 224 1=value):measured true 9 [8,10,10,6] 4 mask 320 11=value:=by
  unfold measured
  rw [RGrid1J9.actual_prefix]
  exact eval
private theorem m0:measured true 9 [8,10,10,6] 4 0 320 11=packed[0]! := assemble 0 RMixed1J9S0.value RMixed1J9S0.actual_moment
private theorem m1:measured true 9 [8,10,10,6] 4 1 320 11=packed[1]! := assemble 1 RMixed1J9S1.value RMixed1J9S1.actual_moment
private theorem m2:measured true 9 [8,10,10,6] 4 2 320 11=packed[2]! := assemble 2 RMixed1J9S2.value RMixed1J9S2.actual_moment
private theorem m3:measured true 9 [8,10,10,6] 4 3 320 11=packed[3]! := assemble 3 RMixed1J9S3.value RMixed1J9S3.actual_moment
private theorem m4:measured true 9 [8,10,10,6] 4 4 320 11=packed[4]! := assemble 4 RMixed1J9S4.value RMixed1J9S4.actual_moment
private theorem m5:measured true 9 [8,10,10,6] 4 5 320 11=packed[5]! := assemble 5 RMixed1J9S5.value RMixed1J9S5.actual_moment
private theorem m6:measured true 9 [8,10,10,6] 4 6 320 11=packed[6]! := assemble 6 RMixed1J9S6.value RMixed1J9S6.actual_moment
private theorem m7:measured true 9 [8,10,10,6] 4 7 320 11=packed[7]! := assemble 7 RMixed1J9S7.value RMixed1J9S7.actual_moment
private theorem m8:measured true 9 [8,10,10,6] 4 8 320 11=packed[8]! := assemble 8 RMixed1J9S8.value RMixed1J9S8.actual_moment
private theorem m9:measured true 9 [8,10,10,6] 4 9 320 11=packed[9]! := assemble 9 RMixed1J9S9.value RMixed1J9S9.actual_moment
private theorem m10:measured true 9 [8,10,10,6] 4 10 320 11=packed[10]! := assemble 10 RMixed1J9S10.value RMixed1J9S10.actual_moment
private theorem m11:measured true 9 [8,10,10,6] 4 11 320 11=packed[11]! := assemble 11 RMixed1J9S11.value RMixed1J9S11.actual_moment
private theorem m12:measured true 9 [8,10,10,6] 4 12 320 11=packed[12]! := assemble 12 RMixed1J9S12.value RMixed1J9S12.actual_moment
private theorem m13:measured true 9 [8,10,10,6] 4 13 320 11=packed[13]! := assemble 13 RMixed1J9S13.value RMixed1J9S13.actual_moment
private theorem m14:measured true 9 [8,10,10,6] 4 14 320 11=packed[14]! := assemble 14 RMixed1J9S14.value RMixed1J9S14.actual_moment
private theorem m15:measured true 9 [8,10,10,6] 4 15 320 11=packed[15]! := assemble 15 RMixed1J9S15.value RMixed1J9S15.actual_moment
theorem actual (z:Fin 16):measured true 9 [8,10,10,6] 4 z.val 320 11=packed[z.val]! := Fin.cases m0 (fun z=>Fin.cases m1 (fun z=>Fin.cases m2 (fun z=>Fin.cases m3 (fun z=>Fin.cases m4 (fun z=>Fin.cases m5 (fun z=>Fin.cases m6 (fun z=>Fin.cases m7 (fun z=>Fin.cases m8 (fun z=>Fin.cases m9 (fun z=>Fin.cases m10 (fun z=>Fin.cases m11 (fun z=>Fin.cases m12 (fun z=>Fin.cases m13 (fun z=>Fin.cases m14 (fun z=>Fin.cases m15 (fun z=>Fin.elim0 z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z
end F5Caps2833.Occupancy.Grid.RLedger1J9
end

section
namespace F5Caps2833.Occupancy.Width
open ShrincsGolfCandidate.Caps2833.Forest.Rows
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
def blockOK (z:Nat) := (List.range 16).all fun k=>decide ((z >>> (41*k))%2^41/65536<2^20)
def check (r:Bool) (j:Nat) :=
 if j=5 then true else let a:=(cells r j).2; (List.range a.size).all fun i=>blockOK ((a[i]?).getD 0)

private theorem c0x0 : check false 0=true := by decide +kernel
private theorem c0x1 : check false 1=true := by decide +kernel
private theorem c0x2 : check false 2=true := by decide +kernel
private theorem c0x3 : check false 3=true := by decide +kernel
private theorem c0x4 : check false 4=true := by decide +kernel
private theorem c0x5 : check false 5=true := by decide +kernel
private theorem c0x6 : check false 6=true := by decide +kernel
private theorem c0x7 : check false 7=true := by decide +kernel
private theorem c0x8 : check false 8=true := by decide +kernel
private theorem c0x9 : check false 9=true := by decide +kernel
private theorem c0x10 : check false 10=true := by decide +kernel
private theorem c0x11 : check false 11=true := by decide +kernel
private theorem c1x0 : check true 0=true := by decide +kernel
private theorem c1x1 : check true 1=true := by decide +kernel
private theorem c1x2 : check true 2=true := by decide +kernel
private theorem c1x3 : check true 3=true := by decide +kernel
private theorem c1x4 : check true 4=true := by decide +kernel
private theorem c1x5 : check true 5=true := by decide +kernel
private theorem c1x6 : check true 6=true := by decide +kernel
private theorem c1x7 : check true 7=true := by decide +kernel
private theorem c1x8 : check true 8=true := by decide +kernel
private theorem c1x9 : check true 9=true := by decide +kernel
private theorem c1x10 : check true 10=true := by decide +kernel
private theorem c1x11 : check true 11=true := by decide +kernel
theorem checks (r:Bool) (j:Fin 12) : check r j.val=true := by
 cases r
 · exact Fin.cases c0x0 (fun y=>Fin.cases c0x1 (fun y=>Fin.cases c0x2 (fun y=>Fin.cases c0x3 (fun y=>Fin.cases c0x4 (fun y=>Fin.cases c0x5 (fun y=>Fin.cases c0x6 (fun y=>Fin.cases c0x7 (fun y=>Fin.cases c0x8 (fun y=>Fin.cases c0x9 (fun y=>Fin.cases c0x10 (fun y=>Fin.cases c0x11 (fun z=>Fin.elim0 z) y) y) y) y) y) y) y) y) y) y) y) j
 · exact Fin.cases c1x0 (fun y=>Fin.cases c1x1 (fun y=>Fin.cases c1x2 (fun y=>Fin.cases c1x3 (fun y=>Fin.cases c1x4 (fun y=>Fin.cases c1x5 (fun y=>Fin.cases c1x6 (fun y=>Fin.cases c1x7 (fun y=>Fin.cases c1x8 (fun y=>Fin.cases c1x9 (fun y=>Fin.cases c1x10 (fun y=>Fin.cases c1x11 (fun z=>Fin.elim0 z) y) y) y) y) y) y) y) y) y) y) y) j
theorem cell_width (r:Bool) (j:Fin 12) (i:Nat) :
 cell (cells r j.val).2 i /65536<2^(5*(if j.val=5 then 5 else 4)) := by
 by_cases hj:j.val=5
 · rw [if_pos hj]
   have b:cell (cells r j.val).2 i<2^41:=Nat.mod_lt _ (Nat.two_pow_pos _)
   omega
 · rw [if_neg hj]
   have v:=checks r j
   rw [check,if_neg hj] at v
   let a:=(cells r j.val).2
   have b:blockOK ((a[i/16]?).getD 0)=true := by
      by_cases hi:i/16<a.size
      · exact List.all_eq_true.mp v _ (List.mem_range.mpr hi)
      · rw [Array.getElem?_eq_none (Nat.not_lt.mp hi)];decide +kernel
   exact of_decide_eq_true (List.all_eq_true.mp b _ (List.mem_range.mpr (Nat.mod_lt i (by decide))))
theorem word_width (r:Bool) (j:Fin 12) (rk:Nat) :
 word r j.val rk<2^(5*(if j.val=5 then 5 else 4)) := cell_width r j _
#print axioms word_width
end F5Caps2833.Occupancy.Width
end
