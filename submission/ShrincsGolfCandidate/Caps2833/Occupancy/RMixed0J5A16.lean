import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J9A12
import ShrincsGolfCandidate.Caps2833.Occupancy.GridLite
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R9B0
import ShrincsGolfCandidate.Caps2833.Occupancy.WitnessLiteral

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S16
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 16 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S16
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S17
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 17 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S17
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S18
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 18 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S18
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S19
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 19 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S19
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S2
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 2 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S2
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S3
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 3 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S3
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S20
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 20 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S20
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S21
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 21 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S21
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S22
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 22 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S22
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S23
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 23 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S23
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S24
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 24 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S24
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S25
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 25 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S25
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S26
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 26 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S26
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S27
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 27 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S27
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S28
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 28 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S28
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S29
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 29 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S29
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S30
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 30 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S30
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S31
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 31 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S31
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S4
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 4 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S4
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S5
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 5 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S5
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S6
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 6 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S6
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S7
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 7 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S7
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S8
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 8 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S8
namespace F5Caps2833.Occupancy.Grid.RMixed0J5S9
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk false 5 [7,8,8,8,10] 4 9 448 13 RGrid0J5.grid16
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
private def v22:Nat:=natLiteral% (run 704 32)
private theorem p22:run 704 32=v22:=by decide +kernel
private def v23:Nat:=natLiteral% (run 736 32)
private theorem p23:run 736 32=v23:=by decide +kernel
private def v24:Nat:=natLiteral% (run 768 32)
private theorem p24:run 768 32=v24:=by decide +kernel
private def v25:Nat:=natLiteral% (run 800 32)
private theorem p25:run 800 32=v25:=by decide +kernel
private def v26:Nat:=natLiteral% (run 832 32)
private theorem p26:run 832 32=v26:=by decide +kernel
private def v27:Nat:=natLiteral% (run 864 32)
private theorem p27:run 864 32=v27:=by decide +kernel
private def v28:Nat:=natLiteral% (run 896 32)
private theorem p28:run 896 32=v28:=by decide +kernel
private def v29:Nat:=natLiteral% (run 928 32)
private theorem p29:run 928 32=v29:=by decide +kernel
private def v30:Nat:=natLiteral% (run 960 32)
private theorem p30:run 960 32=v30:=by decide +kernel
private def v31:Nat:=natLiteral% (run 992 32)
private theorem p31:run 992 32=v31:=by decide +kernel
private def v32:Nat:=natLiteral% (run 1024 32)
private theorem p32:run 1024 32=v32:=by decide +kernel
private def v33:Nat:=natLiteral% (run 1056 32)
private theorem p33:run 1056 32=v33:=by decide +kernel
private def v34:Nat:=natLiteral% (run 1088 32)
private theorem p34:run 1088 32=v34:=by decide +kernel
private def v35:Nat:=natLiteral% (run 1120 32)
private theorem p35:run 1120 32=v35:=by decide +kernel
private def v36:Nat:=natLiteral% (run 1152 32)
private theorem p36:run 1152 32=v36:=by decide +kernel
private def v37:Nat:=natLiteral% (run 1184 13)
private theorem p37:run 1184 13=v37:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 13=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed0J5S9
end
