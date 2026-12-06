import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J9A12
import ShrincsGolfCandidate.Caps2833.Occupancy.GridLite
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R9B0
import ShrincsGolfCandidate.Caps2833.Occupancy.WitnessLiteral

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S4
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 4 384 13 RGrid0J11.grid17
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
end F5Caps2833.Occupancy.Grid.RMixed0J11S4
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S5
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 5 384 13 RGrid0J11.grid17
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
end F5Caps2833.Occupancy.Grid.RMixed0J11S5
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S6
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 6 384 13 RGrid0J11.grid17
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
end F5Caps2833.Occupancy.Grid.RMixed0J11S6
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S7
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 7 384 13 RGrid0J11.grid17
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
end F5Caps2833.Occupancy.Grid.RMixed0J11S7
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S8
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 8 384 13 RGrid0J11.grid17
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
end F5Caps2833.Occupancy.Grid.RMixed0J11S8
namespace F5Caps2833.Occupancy.Grid.RMixed0J11S9
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 11 [9,10,12,18] 3 9 384 13 RGrid0J11.grid17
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
end F5Caps2833.Occupancy.Grid.RMixed0J11S9
end
