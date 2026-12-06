import ShrincsGolfCandidate.Caps2833.Occupancy.GridLedger
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J3A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J5A16
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J5A16
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J5A16
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J5A16
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J3A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J3A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J3A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J5A16
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J5A16
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J5A16
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J5A16
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J5A16
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J5A16
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J5A16
import ShrincsGolfCandidate.Caps2833.Occupancy.RMixed0J5A16

set_option Elab.async false
namespace F5Caps2833.Occupancy.Grid.RLedger0J5
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
def packed : Array Nat := #[RMixed0J5S0.value,RMixed0J5S1.value,RMixed0J5S2.value,RMixed0J5S3.value,RMixed0J5S4.value,RMixed0J5S5.value,RMixed0J5S6.value,RMixed0J5S7.value,RMixed0J5S8.value,RMixed0J5S9.value,RMixed0J5S10.value,RMixed0J5S11.value,RMixed0J5S12.value,RMixed0J5S13.value,RMixed0J5S14.value,RMixed0J5S15.value,RMixed0J5S16.value,RMixed0J5S17.value,RMixed0J5S18.value,RMixed0J5S19.value,RMixed0J5S20.value,RMixed0J5S21.value,RMixed0J5S22.value,RMixed0J5S23.value,RMixed0J5S24.value,RMixed0J5S25.value,RMixed0J5S26.value,RMixed0J5S27.value,RMixed0J5S28.value,RMixed0J5S29.value,RMixed0J5S30.value,RMixed0J5S31.value]
private def run (mask:Nat):=Lite.mixedChunk false 5 [7,8,8,8,10] 4 mask 448 13 RGrid0J5.grid16
private theorem assemble (mask value:Nat) (eval:run mask 0 32 + run mask 32 32 + run mask 64 32 + run mask 96 32 + run mask 128 32 + run mask 160 32 + run mask 192 32 + run mask 224 32 + run mask 256 32 + run mask 288 32 + run mask 320 32 + run mask 352 32 + run mask 384 32 + run mask 416 32 + run mask 448 32 + run mask 480 32 + run mask 512 32 + run mask 544 32 + run mask 576 32 + run mask 608 32 + run mask 640 32 + run mask 672 32 + run mask 704 32 + run mask 736 32 + run mask 768 32 + run mask 800 32 + run mask 832 32 + run mask 864 32 + run mask 896 32 + run mask 928 32 + run mask 960 32 + run mask 992 32 + run mask 1024 32 + run mask 1056 32 + run mask 1088 32 + run mask 1120 32 + run mask 1152 32 + run mask 1184 13=value):measured false 5 [7,8,8,8,10] 4 mask 448 13=value:=by
  unfold measured
  rw [RGrid0J5.actual_prefix]
  exact eval
private theorem m0:measured false 5 [7,8,8,8,10] 4 0 448 13=packed[0]! := assemble 0 RMixed0J5S0.value RMixed0J5S0.actual_moment
private theorem m1:measured false 5 [7,8,8,8,10] 4 1 448 13=packed[1]! := assemble 1 RMixed0J5S1.value RMixed0J5S1.actual_moment
private theorem m2:measured false 5 [7,8,8,8,10] 4 2 448 13=packed[2]! := assemble 2 RMixed0J5S2.value RMixed0J5S2.actual_moment
private theorem m3:measured false 5 [7,8,8,8,10] 4 3 448 13=packed[3]! := assemble 3 RMixed0J5S3.value RMixed0J5S3.actual_moment
private theorem m4:measured false 5 [7,8,8,8,10] 4 4 448 13=packed[4]! := assemble 4 RMixed0J5S4.value RMixed0J5S4.actual_moment
private theorem m5:measured false 5 [7,8,8,8,10] 4 5 448 13=packed[5]! := assemble 5 RMixed0J5S5.value RMixed0J5S5.actual_moment
private theorem m6:measured false 5 [7,8,8,8,10] 4 6 448 13=packed[6]! := assemble 6 RMixed0J5S6.value RMixed0J5S6.actual_moment
private theorem m7:measured false 5 [7,8,8,8,10] 4 7 448 13=packed[7]! := assemble 7 RMixed0J5S7.value RMixed0J5S7.actual_moment
private theorem m8:measured false 5 [7,8,8,8,10] 4 8 448 13=packed[8]! := assemble 8 RMixed0J5S8.value RMixed0J5S8.actual_moment
private theorem m9:measured false 5 [7,8,8,8,10] 4 9 448 13=packed[9]! := assemble 9 RMixed0J5S9.value RMixed0J5S9.actual_moment
private theorem m10:measured false 5 [7,8,8,8,10] 4 10 448 13=packed[10]! := assemble 10 RMixed0J5S10.value RMixed0J5S10.actual_moment
private theorem m11:measured false 5 [7,8,8,8,10] 4 11 448 13=packed[11]! := assemble 11 RMixed0J5S11.value RMixed0J5S11.actual_moment
private theorem m12:measured false 5 [7,8,8,8,10] 4 12 448 13=packed[12]! := assemble 12 RMixed0J5S12.value RMixed0J5S12.actual_moment
private theorem m13:measured false 5 [7,8,8,8,10] 4 13 448 13=packed[13]! := assemble 13 RMixed0J5S13.value RMixed0J5S13.actual_moment
private theorem m14:measured false 5 [7,8,8,8,10] 4 14 448 13=packed[14]! := assemble 14 RMixed0J5S14.value RMixed0J5S14.actual_moment
private theorem m15:measured false 5 [7,8,8,8,10] 4 15 448 13=packed[15]! := assemble 15 RMixed0J5S15.value RMixed0J5S15.actual_moment
private theorem m16:measured false 5 [7,8,8,8,10] 4 16 448 13=packed[16]! := assemble 16 RMixed0J5S16.value RMixed0J5S16.actual_moment
private theorem m17:measured false 5 [7,8,8,8,10] 4 17 448 13=packed[17]! := assemble 17 RMixed0J5S17.value RMixed0J5S17.actual_moment
private theorem m18:measured false 5 [7,8,8,8,10] 4 18 448 13=packed[18]! := assemble 18 RMixed0J5S18.value RMixed0J5S18.actual_moment
private theorem m19:measured false 5 [7,8,8,8,10] 4 19 448 13=packed[19]! := assemble 19 RMixed0J5S19.value RMixed0J5S19.actual_moment
private theorem m20:measured false 5 [7,8,8,8,10] 4 20 448 13=packed[20]! := assemble 20 RMixed0J5S20.value RMixed0J5S20.actual_moment
private theorem m21:measured false 5 [7,8,8,8,10] 4 21 448 13=packed[21]! := assemble 21 RMixed0J5S21.value RMixed0J5S21.actual_moment
private theorem m22:measured false 5 [7,8,8,8,10] 4 22 448 13=packed[22]! := assemble 22 RMixed0J5S22.value RMixed0J5S22.actual_moment
private theorem m23:measured false 5 [7,8,8,8,10] 4 23 448 13=packed[23]! := assemble 23 RMixed0J5S23.value RMixed0J5S23.actual_moment
private theorem m24:measured false 5 [7,8,8,8,10] 4 24 448 13=packed[24]! := assemble 24 RMixed0J5S24.value RMixed0J5S24.actual_moment
private theorem m25:measured false 5 [7,8,8,8,10] 4 25 448 13=packed[25]! := assemble 25 RMixed0J5S25.value RMixed0J5S25.actual_moment
private theorem m26:measured false 5 [7,8,8,8,10] 4 26 448 13=packed[26]! := assemble 26 RMixed0J5S26.value RMixed0J5S26.actual_moment
private theorem m27:measured false 5 [7,8,8,8,10] 4 27 448 13=packed[27]! := assemble 27 RMixed0J5S27.value RMixed0J5S27.actual_moment
private theorem m28:measured false 5 [7,8,8,8,10] 4 28 448 13=packed[28]! := assemble 28 RMixed0J5S28.value RMixed0J5S28.actual_moment
private theorem m29:measured false 5 [7,8,8,8,10] 4 29 448 13=packed[29]! := assemble 29 RMixed0J5S29.value RMixed0J5S29.actual_moment
private theorem m30:measured false 5 [7,8,8,8,10] 4 30 448 13=packed[30]! := assemble 30 RMixed0J5S30.value RMixed0J5S30.actual_moment
private theorem m31:measured false 5 [7,8,8,8,10] 4 31 448 13=packed[31]! := assemble 31 RMixed0J5S31.value RMixed0J5S31.actual_moment
theorem actual (z:Fin 32):measured false 5 [7,8,8,8,10] 4 z.val 448 13=packed[z.val]! := Fin.cases m0 (fun z=>Fin.cases m1 (fun z=>Fin.cases m2 (fun z=>Fin.cases m3 (fun z=>Fin.cases m4 (fun z=>Fin.cases m5 (fun z=>Fin.cases m6 (fun z=>Fin.cases m7 (fun z=>Fin.cases m8 (fun z=>Fin.cases m9 (fun z=>Fin.cases m10 (fun z=>Fin.cases m11 (fun z=>Fin.cases m12 (fun z=>Fin.cases m13 (fun z=>Fin.cases m14 (fun z=>Fin.cases m15 (fun z=>Fin.cases m16 (fun z=>Fin.cases m17 (fun z=>Fin.cases m18 (fun z=>Fin.cases m19 (fun z=>Fin.cases m20 (fun z=>Fin.cases m21 (fun z=>Fin.cases m22 (fun z=>Fin.cases m23 (fun z=>Fin.cases m24 (fun z=>Fin.cases m25 (fun z=>Fin.cases m26 (fun z=>Fin.cases m27 (fun z=>Fin.cases m28 (fun z=>Fin.cases m29 (fun z=>Fin.cases m30 (fun z=>Fin.cases m31 (fun z=>Fin.elim0 z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z) z
end F5Caps2833.Occupancy.Grid.RLedger0J5
