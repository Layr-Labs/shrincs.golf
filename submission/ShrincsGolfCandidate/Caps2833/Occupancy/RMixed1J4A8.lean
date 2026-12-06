import ShrincsGolfCandidate.Caps2833.Occupancy.RGrid0J9
import ShrincsGolfCandidate.Caps2833.Occupancy.GridLite
import ShrincsGolfCandidate.Caps2833.Occupancy.CellAudit1R9B0
import ShrincsGolfCandidate.Caps2833.Occupancy.WitnessLiteral
import ShrincsGolfCandidate.Caps2833.Occupancy.GridLedger
import ShrincsGolfCandidate.Caps2833.Occupancy.RLedger1J1

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J4S8
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 4 [9,10,10,6] 4 8 256 11 RGrid1J4.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J4S8
namespace F5Caps2833.Occupancy.Grid.RMixed1J4S9
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 4 [9,10,10,6] 4 9 256 11 RGrid1J4.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J4S9
namespace F5Caps2833.Occupancy.Grid.RMixed1J4S10
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 4 [9,10,10,6] 4 10 256 11 RGrid1J4.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J4S10
namespace F5Caps2833.Occupancy.Grid.RMixed1J4S11
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 4 [9,10,10,6] 4 11 256 11 RGrid1J4.grid15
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
end F5Caps2833.Occupancy.Grid.RMixed1J4S11
end

section
namespace F5Caps2833.Occupancy.Grid.RLedger1J4
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
def packed : Array Nat := #[RMixed1J4S0.value,RMixed1J4S1.value,RMixed1J4S2.value,RMixed1J4S3.value,RMixed1J4S4.value,RMixed1J4S5.value,RMixed1J4S6.value,RMixed1J4S7.value,RMixed1J4S8.value,RMixed1J4S9.value,RMixed1J4S10.value,RMixed1J4S11.value,RMixed1J4S12.value,RMixed1J4S13.value,RMixed1J4S14.value,RMixed1J4S15.value]
private def run (mask:Nat):=Lite.mixedChunk true 4 [9,10,10,6] 4 mask 256 11 RGrid1J4.grid15
private theorem assemble (mask value:Nat) (eval:run mask 0 32 + run mask 32 32 + run mask 64 32 + run mask 96 32 + run mask 128 32 + run mask 160 32 + run mask 192 32 + run mask 224 16=value):measured true 4 [9,10,10,6] 4 mask 256 11=value:=by
  unfold measured
  rw [RGrid1J4.actual_prefix]
  exact eval
private theorem m0:measured true 4 [9,10,10,6] 4 0 256 11=packed[0]! := assemble 0 RMixed1J4S0.value RMixed1J4S0.actual_moment
private theorem m1:measured true 4 [9,10,10,6] 4 1 256 11=packed[1]! := assemble 1 RMixed1J4S1.value RMixed1J4S1.actual_moment
private theorem m2:measured true 4 [9,10,10,6] 4 2 256 11=packed[2]! := assemble 2 RMixed1J4S2.value RMixed1J4S2.actual_moment
private theorem m3:measured true 4 [9,10,10,6] 4 3 256 11=packed[3]! := assemble 3 RMixed1J4S3.value RMixed1J4S3.actual_moment
private theorem m4:measured true 4 [9,10,10,6] 4 4 256 11=packed[4]! := assemble 4 RMixed1J4S4.value RMixed1J4S4.actual_moment
private theorem m5:measured true 4 [9,10,10,6] 4 5 256 11=packed[5]! := assemble 5 RMixed1J4S5.value RMixed1J4S5.actual_moment
private theorem m6:measured true 4 [9,10,10,6] 4 6 256 11=packed[6]! := assemble 6 RMixed1J4S6.value RMixed1J4S6.actual_moment
private theorem m7:measured true 4 [9,10,10,6] 4 7 256 11=packed[7]! := assemble 7 RMixed1J4S7.value RMixed1J4S7.actual_moment
private theorem m8:measured true 4 [9,10,10,6] 4 8 256 11=packed[8]! := assemble 8 RMixed1J4S8.value RMixed1J4S8.actual_moment
private theorem m9:measured true 4 [9,10,10,6] 4 9 256 11=packed[9]! := assemble 9 RMixed1J4S9.value RMixed1J4S9.actual_moment
private theorem m10:measured true 4 [9,10,10,6] 4 10 256 11=packed[10]! := assemble 10 RMixed1J4S10.value RMixed1J4S10.actual_moment
private theorem m11:measured true 4 [9,10,10,6] 4 11 256 11=packed[11]! := assemble 11 RMixed1J4S11.value RMixed1J4S11.actual_moment
private theorem m12:measured true 4 [9,10,10,6] 4 12 256 11=packed[12]! := assemble 12 RMixed1J4S12.value RMixed1J4S12.actual_moment
private theorem m13:measured true 4 [9,10,10,6] 4 13 256 11=packed[13]! := assemble 13 RMixed1J4S13.value RMixed1J4S13.actual_moment
private theorem m14:measured true 4 [9,10,10,6] 4 14 256 11=packed[14]! := assemble 14 RMixed1J4S14.value RMixed1J4S14.actual_moment
private theorem m15:measured true 4 [9,10,10,6] 4 15 256 11=packed[15]! := assemble 15 RMixed1J4S15.value RMixed1J4S15.actual_moment
theorem actual (z:Fin 16):measured true 4 [9,10,10,6] 4 z.val 256 11=packed[z.val]! := Fin.cases m0 (fun z=>Fin.cases m1 (fun z=>Fin.cases m2 (fun z=>Fin.cases m3 (fun z=>Fin.cases m4 (fun z=>Fin.cases m5 (fun z=>Fin.cases m6 (fun z=>Fin.cases m7 (fun z=>Fin.cases m8 (fun z=>Fin.cases m9 (fun z=>Fin.cases m10 (fun z=>Fin.cases m11 (fun z=>Fin.cases m12 (fun z=>Fin.cases m13 (fun z=>Fin.cases m14 (fun z=>Fin.cases m15 (fun z=>Fin.elim0 z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z
end F5Caps2833.Occupancy.Grid.RLedger1J4
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S0
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 0 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S0
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S1
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 1 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S1
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S10
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 10 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S10
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S11
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 11 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S11
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S12
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 12 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S12
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S13
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 13 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S13
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S14
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 14 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S14
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S15
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 15 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S15
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S16
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 16 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S16
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S17
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 17 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S17
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S18
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 18 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S18
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S19
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 19 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S19
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S2
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 2 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S2
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S3
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 3 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S3
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S20
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 20 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S20
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S21
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 21 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S21
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S22
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 22 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S22
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S23
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 23 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S23
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S24
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 24 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S24
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S25
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 25 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S25
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S26
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 26 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S26
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S27
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 27 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S27
end

section
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S28
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 28 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S28
namespace F5Caps2833.Occupancy.Grid.RMixed1J5S29
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2000000
private def run:=Lite.mixedChunk true 5 [7,8,9,8,10] 4 29 448 13 RGrid1J5.grid17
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
private def v37:Nat:=natLiteral% (run 1184 32)
private theorem p37:run 1184 32=v37:=by decide +kernel
private def v38:Nat:=natLiteral% (run 1216 32)
private theorem p38:run 1216 32=v38:=by decide +kernel
private def v39:Nat:=natLiteral% (run 1248 5)
private theorem p39:run 1248 5=v39:=by decide +kernel
def value:Nat:=natLiteral% (v0+v1+v2+v3+v4+v5+v6+v7+v8+v9+v10+v11+v12+v13+v14+v15+v16+v17+v18+v19+v20+v21+v22+v23+v24+v25+v26+v27+v28+v29+v30+v31+v32+v33+v34+v35+v36+v37+v38+v39)
theorem actual_moment : run 0 32+run 32 32+run 64 32+run 96 32+run 128 32+run 160 32+run 192 32+run 224 32+run 256 32+run 288 32+run 320 32+run 352 32+run 384 32+run 416 32+run 448 32+run 480 32+run 512 32+run 544 32+run 576 32+run 608 32+run 640 32+run 672 32+run 704 32+run 736 32+run 768 32+run 800 32+run 832 32+run 864 32+run 896 32+run 928 32+run 960 32+run 992 32+run 1024 32+run 1056 32+run 1088 32+run 1120 32+run 1152 32+run 1184 32+run 1216 32+run 1248 5=value := by
  rw [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39]
  decide +kernel
end F5Caps2833.Occupancy.Grid.RMixed1J5S29
end
