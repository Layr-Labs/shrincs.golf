import ShrincsGolfCandidate.Caps2833.Occupancy.GridLedger
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J0A12
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J0A12
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J11A4
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J11A4
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J11A4
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J0A12
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J0A12
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J0A12

set_option Elab.async false
namespace F5Caps2833.Occupancy.Grid.RLedger0J11
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
def packed : Array Nat := #[RMixed0J11S0.value,RMixed0J11S1.value,RMixed0J11S2.value,RMixed0J11S3.value,RMixed0J11S4.value,RMixed0J11S5.value,RMixed0J11S6.value,RMixed0J11S7.value,RMixed0J11S8.value,RMixed0J11S9.value,RMixed0J11S10.value,RMixed0J11S11.value,RMixed0J11S12.value,RMixed0J11S13.value,RMixed0J11S14.value,RMixed0J11S15.value]
private def run (mask:Nat):=Lite.mixedChunk false 11 [9,10,12,18] 3 mask 384 13 RGrid0J11.grid17
private theorem assemble (mask value:Nat) (eval:run mask 0 32 + run mask 32 32 + run mask 64 32 + run mask 96 32 + run mask 128 32 + run mask 160 32 + run mask 192 32 + run mask 224 32 + run mask 256 32 + run mask 288 32 + run mask 320 32 + run mask 352 32 + run mask 384 32 + run mask 416 32 + run mask 448 32 + run mask 480 32 + run mask 512 32 + run mask 544 32 + run mask 576 32 + run mask 608 32 + run mask 640 32 + run mask 672 32=value):measured false 11 [9,10,12,18] 3 mask 384 13=value:=by
  unfold measured
  rw [RGrid0J11.actual_prefix]
  exact eval
private theorem m0:measured false 11 [9,10,12,18] 3 0 384 13=packed[0]! := assemble 0 RMixed0J11S0.value RMixed0J11S0.actual_moment
private theorem m1:measured false 11 [9,10,12,18] 3 1 384 13=packed[1]! := assemble 1 RMixed0J11S1.value RMixed0J11S1.actual_moment
private theorem m2:measured false 11 [9,10,12,18] 3 2 384 13=packed[2]! := assemble 2 RMixed0J11S2.value RMixed0J11S2.actual_moment
private theorem m3:measured false 11 [9,10,12,18] 3 3 384 13=packed[3]! := assemble 3 RMixed0J11S3.value RMixed0J11S3.actual_moment
private theorem m4:measured false 11 [9,10,12,18] 3 4 384 13=packed[4]! := assemble 4 RMixed0J11S4.value RMixed0J11S4.actual_moment
private theorem m5:measured false 11 [9,10,12,18] 3 5 384 13=packed[5]! := assemble 5 RMixed0J11S5.value RMixed0J11S5.actual_moment
private theorem m6:measured false 11 [9,10,12,18] 3 6 384 13=packed[6]! := assemble 6 RMixed0J11S6.value RMixed0J11S6.actual_moment
private theorem m7:measured false 11 [9,10,12,18] 3 7 384 13=packed[7]! := assemble 7 RMixed0J11S7.value RMixed0J11S7.actual_moment
private theorem m8:measured false 11 [9,10,12,18] 3 8 384 13=packed[8]! := assemble 8 RMixed0J11S8.value RMixed0J11S8.actual_moment
private theorem m9:measured false 11 [9,10,12,18] 3 9 384 13=packed[9]! := assemble 9 RMixed0J11S9.value RMixed0J11S9.actual_moment
private theorem m10:measured false 11 [9,10,12,18] 3 10 384 13=packed[10]! := assemble 10 RMixed0J11S10.value RMixed0J11S10.actual_moment
private theorem m11:measured false 11 [9,10,12,18] 3 11 384 13=packed[11]! := assemble 11 RMixed0J11S11.value RMixed0J11S11.actual_moment
private theorem m12:measured false 11 [9,10,12,18] 3 12 384 13=packed[12]! := assemble 12 RMixed0J11S12.value RMixed0J11S12.actual_moment
private theorem m13:measured false 11 [9,10,12,18] 3 13 384 13=packed[13]! := assemble 13 RMixed0J11S13.value RMixed0J11S13.actual_moment
private theorem m14:measured false 11 [9,10,12,18] 3 14 384 13=packed[14]! := assemble 14 RMixed0J11S14.value RMixed0J11S14.actual_moment
private theorem m15:measured false 11 [9,10,12,18] 3 15 384 13=packed[15]! := assemble 15 RMixed0J11S15.value RMixed0J11S15.actual_moment
theorem actual (z:Fin 16):measured false 11 [9,10,12,18] 3 z.val 384 13=packed[z.val]! := Fin.cases m0 (fun z=>Fin.cases m1 (fun z=>Fin.cases m2 (fun z=>Fin.cases m3 (fun z=>Fin.cases m4 (fun z=>Fin.cases m5 (fun z=>Fin.cases m6 (fun z=>Fin.cases m7 (fun z=>Fin.cases m8 (fun z=>Fin.cases m9 (fun z=>Fin.cases m10 (fun z=>Fin.cases m11 (fun z=>Fin.cases m12 (fun z=>Fin.cases m13 (fun z=>Fin.cases m14 (fun z=>Fin.cases m15 (fun z=>Fin.elim0 z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z
end F5Caps2833.Occupancy.Grid.RLedger0J11
