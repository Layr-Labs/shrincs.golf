import ShrincsGolfCandidate.Caps2833.Occupancy.ScalarInteger
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff0J0A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff0J11A4
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff0J10A4
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff0J2A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff0J3A4
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff0J5A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff0J5A2
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff0J5A4
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff0J6A8
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff0J8A12
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff0J9A8
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J11A2
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J1A8

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients0J0
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff0J0S0.value
| 1=>RCoeff0J0S1.value
| 2=>RCoeff0J0S2.value
| 3=>RCoeff0J0S3.value
| 4=>RCoeff0J0S4.value
| 5=>RCoeff0J0S5.value
| 6=>RCoeff0J0S6.value
| 7=>RCoeff0J0S7.value
| 8=>RCoeff0J0S8.value
| 9=>RCoeff0J0S9.value
| 10=>RCoeff0J0S10.value
| 11=>RCoeff0J0S11.value
| 12=>RCoeff0J0S12.value
| 13=>RCoeff0J0S13.value
| 14=>RCoeff0J0S14.value
| 15=>RCoeff0J0S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff0J0S0.packet,RCoeff0J0S1.packet,RCoeff0J0S2.packet,RCoeff0J0S3.packet,RCoeff0J0S4.packet,RCoeff0J0S5.packet,RCoeff0J0S6.packet,RCoeff0J0S7.packet,RCoeff0J0S8.packet,RCoeff0J0S9.packet,RCoeff0J0S10.packet,RCoeff0J0S11.packet,RCoeff0J0S12.packet,RCoeff0J0S13.packet,RCoeff0J0S14.packet,RCoeff0J0S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 288 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff0J0S0.get o v
   · exact RCoeff0J0S1.get o v
   · exact RCoeff0J0S2.get o v
   · exact RCoeff0J0S3.get o v
   · exact RCoeff0J0S4.get o v
   · exact RCoeff0J0S5.get o v
   · exact RCoeff0J0S6.get o v
   · exact RCoeff0J0S7.get o v
   · exact RCoeff0J0S8.get o v
   · exact RCoeff0J0S9.get o v
   · exact RCoeff0J0S10.get o v
   · exact RCoeff0J0S11.get o v
   · exact RCoeff0J0S12.get o v
   · exact RCoeff0J0S13.get o v
   · exact RCoeff0J0S14.get o v
   · exact RCoeff0J0S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients0J0
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients0J1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff0J1S0.value
| 1=>RCoeff0J1S1.value
| 2=>RCoeff0J1S2.value
| 3=>RCoeff0J1S3.value
| 4=>RCoeff0J1S4.value
| 5=>RCoeff0J1S5.value
| 6=>RCoeff0J1S6.value
| 7=>RCoeff0J1S7.value
| 8=>RCoeff0J1S8.value
| 9=>RCoeff0J1S9.value
| 10=>RCoeff0J1S10.value
| 11=>RCoeff0J1S11.value
| 12=>RCoeff0J1S12.value
| 13=>RCoeff0J1S13.value
| 14=>RCoeff0J1S14.value
| 15=>RCoeff0J1S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff0J1S0.packet,RCoeff0J1S1.packet,RCoeff0J1S2.packet,RCoeff0J1S3.packet,RCoeff0J1S4.packet,RCoeff0J1S5.packet,RCoeff0J1S6.packet,RCoeff0J1S7.packet,RCoeff0J1S8.packet,RCoeff0J1S9.packet,RCoeff0J1S10.packet,RCoeff0J1S11.packet,RCoeff0J1S12.packet,RCoeff0J1S13.packet,RCoeff0J1S14.packet,RCoeff0J1S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 256 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff0J1S0.get o v
   · exact RCoeff0J1S1.get o v
   · exact RCoeff0J1S2.get o v
   · exact RCoeff0J1S3.get o v
   · exact RCoeff0J1S4.get o v
   · exact RCoeff0J1S5.get o v
   · exact RCoeff0J1S6.get o v
   · exact RCoeff0J1S7.get o v
   · exact RCoeff0J1S8.get o v
   · exact RCoeff0J1S9.get o v
   · exact RCoeff0J1S10.get o v
   · exact RCoeff0J1S11.get o v
   · exact RCoeff0J1S12.get o v
   · exact RCoeff0J1S13.get o v
   · exact RCoeff0J1S14.get o v
   · exact RCoeff0J1S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients0J1
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients0J10
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff0J10S0.value
| 1=>RCoeff0J10S1.value
| 2=>RCoeff0J10S2.value
| 3=>RCoeff0J10S3.value
| 4=>RCoeff0J10S4.value
| 5=>RCoeff0J10S5.value
| 6=>RCoeff0J10S6.value
| 7=>RCoeff0J10S7.value
| 8=>RCoeff0J10S8.value
| 9=>RCoeff0J10S9.value
| 10=>RCoeff0J10S10.value
| 11=>RCoeff0J10S11.value
| 12=>RCoeff0J10S12.value
| 13=>RCoeff0J10S13.value
| 14=>RCoeff0J10S14.value
| 15=>RCoeff0J10S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff0J10S0.packet,RCoeff0J10S1.packet,RCoeff0J10S2.packet,RCoeff0J10S3.packet,RCoeff0J10S4.packet,RCoeff0J10S5.packet,RCoeff0J10S6.packet,RCoeff0J10S7.packet,RCoeff0J10S8.packet,RCoeff0J10S9.packet,RCoeff0J10S10.packet,RCoeff0J10S11.packet,RCoeff0J10S12.packet,RCoeff0J10S13.packet,RCoeff0J10S14.packet,RCoeff0J10S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 320 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff0J10S0.get o v
   · exact RCoeff0J10S1.get o v
   · exact RCoeff0J10S2.get o v
   · exact RCoeff0J10S3.get o v
   · exact RCoeff0J10S4.get o v
   · exact RCoeff0J10S5.get o v
   · exact RCoeff0J10S6.get o v
   · exact RCoeff0J10S7.get o v
   · exact RCoeff0J10S8.get o v
   · exact RCoeff0J10S9.get o v
   · exact RCoeff0J10S10.get o v
   · exact RCoeff0J10S11.get o v
   · exact RCoeff0J10S12.get o v
   · exact RCoeff0J10S13.get o v
   · exact RCoeff0J10S14.get o v
   · exact RCoeff0J10S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients0J10
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients0J11
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff0J11S0.value
| 1=>RCoeff0J11S1.value
| 2=>RCoeff0J11S2.value
| 3=>RCoeff0J11S3.value
| 4=>RCoeff0J11S4.value
| 5=>RCoeff0J11S5.value
| 6=>RCoeff0J11S6.value
| 7=>RCoeff0J11S7.value
| 8=>RCoeff0J11S8.value
| 9=>RCoeff0J11S9.value
| 10=>RCoeff0J11S10.value
| 11=>RCoeff0J11S11.value
| 12=>RCoeff0J11S12.value
| 13=>RCoeff0J11S13.value
| 14=>RCoeff0J11S14.value
| 15=>RCoeff0J11S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff0J11S0.packet,RCoeff0J11S1.packet,RCoeff0J11S2.packet,RCoeff0J11S3.packet,RCoeff0J11S4.packet,RCoeff0J11S5.packet,RCoeff0J11S6.packet,RCoeff0J11S7.packet,RCoeff0J11S8.packet,RCoeff0J11S9.packet,RCoeff0J11S10.packet,RCoeff0J11S11.packet,RCoeff0J11S12.packet,RCoeff0J11S13.packet,RCoeff0J11S14.packet,RCoeff0J11S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 13): cut packets[k.val]! 384 13 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff0J11S0.get o v
   · exact RCoeff0J11S1.get o v
   · exact RCoeff0J11S2.get o v
   · exact RCoeff0J11S3.get o v
   · exact RCoeff0J11S4.get o v
   · exact RCoeff0J11S5.get o v
   · exact RCoeff0J11S6.get o v
   · exact RCoeff0J11S7.get o v
   · exact RCoeff0J11S8.get o v
   · exact RCoeff0J11S9.get o v
   · exact RCoeff0J11S10.get o v
   · exact RCoeff0J11S11.get o v
   · exact RCoeff0J11S12.get o v
   · exact RCoeff0J11S13.get o v
   · exact RCoeff0J11S14.get o v
   · exact RCoeff0J11S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients0J11
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients0J2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff0J2S0.value
| 1=>RCoeff0J2S1.value
| 2=>RCoeff0J2S2.value
| 3=>RCoeff0J2S3.value
| 4=>RCoeff0J2S4.value
| 5=>RCoeff0J2S5.value
| 6=>RCoeff0J2S6.value
| 7=>RCoeff0J2S7.value
| 8=>RCoeff0J2S8.value
| 9=>RCoeff0J2S9.value
| 10=>RCoeff0J2S10.value
| 11=>RCoeff0J2S11.value
| 12=>RCoeff0J2S12.value
| 13=>RCoeff0J2S13.value
| 14=>RCoeff0J2S14.value
| 15=>RCoeff0J2S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff0J2S0.packet,RCoeff0J2S1.packet,RCoeff0J2S2.packet,RCoeff0J2S3.packet,RCoeff0J2S4.packet,RCoeff0J2S5.packet,RCoeff0J2S6.packet,RCoeff0J2S7.packet,RCoeff0J2S8.packet,RCoeff0J2S9.packet,RCoeff0J2S10.packet,RCoeff0J2S11.packet,RCoeff0J2S12.packet,RCoeff0J2S13.packet,RCoeff0J2S14.packet,RCoeff0J2S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 256 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff0J2S0.get o v
   · exact RCoeff0J2S1.get o v
   · exact RCoeff0J2S2.get o v
   · exact RCoeff0J2S3.get o v
   · exact RCoeff0J2S4.get o v
   · exact RCoeff0J2S5.get o v
   · exact RCoeff0J2S6.get o v
   · exact RCoeff0J2S7.get o v
   · exact RCoeff0J2S8.get o v
   · exact RCoeff0J2S9.get o v
   · exact RCoeff0J2S10.get o v
   · exact RCoeff0J2S11.get o v
   · exact RCoeff0J2S12.get o v
   · exact RCoeff0J2S13.get o v
   · exact RCoeff0J2S14.get o v
   · exact RCoeff0J2S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients0J2
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients0J3
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff0J3S0.value
| 1=>RCoeff0J3S1.value
| 2=>RCoeff0J3S2.value
| 3=>RCoeff0J3S3.value
| 4=>RCoeff0J3S4.value
| 5=>RCoeff0J3S5.value
| 6=>RCoeff0J3S6.value
| 7=>RCoeff0J3S7.value
| 8=>RCoeff0J3S8.value
| 9=>RCoeff0J3S9.value
| 10=>RCoeff0J3S10.value
| 11=>RCoeff0J3S11.value
| 12=>RCoeff0J3S12.value
| 13=>RCoeff0J3S13.value
| 14=>RCoeff0J3S14.value
| 15=>RCoeff0J3S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff0J3S0.packet,RCoeff0J3S1.packet,RCoeff0J3S2.packet,RCoeff0J3S3.packet,RCoeff0J3S4.packet,RCoeff0J3S5.packet,RCoeff0J3S6.packet,RCoeff0J3S7.packet,RCoeff0J3S8.packet,RCoeff0J3S9.packet,RCoeff0J3S10.packet,RCoeff0J3S11.packet,RCoeff0J3S12.packet,RCoeff0J3S13.packet,RCoeff0J3S14.packet,RCoeff0J3S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 256 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff0J3S0.get o v
   · exact RCoeff0J3S1.get o v
   · exact RCoeff0J3S2.get o v
   · exact RCoeff0J3S3.get o v
   · exact RCoeff0J3S4.get o v
   · exact RCoeff0J3S5.get o v
   · exact RCoeff0J3S6.get o v
   · exact RCoeff0J3S7.get o v
   · exact RCoeff0J3S8.get o v
   · exact RCoeff0J3S9.get o v
   · exact RCoeff0J3S10.get o v
   · exact RCoeff0J3S11.get o v
   · exact RCoeff0J3S12.get o v
   · exact RCoeff0J3S13.get o v
   · exact RCoeff0J3S14.get o v
   · exact RCoeff0J3S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients0J3
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients0J4
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff0J4S0.value
| 1=>RCoeff0J4S1.value
| 2=>RCoeff0J4S2.value
| 3=>RCoeff0J4S3.value
| 4=>RCoeff0J4S4.value
| 5=>RCoeff0J4S5.value
| 6=>RCoeff0J4S6.value
| 7=>RCoeff0J4S7.value
| 8=>RCoeff0J4S8.value
| 9=>RCoeff0J4S9.value
| 10=>RCoeff0J4S10.value
| 11=>RCoeff0J4S11.value
| 12=>RCoeff0J4S12.value
| 13=>RCoeff0J4S13.value
| 14=>RCoeff0J4S14.value
| 15=>RCoeff0J4S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff0J4S0.packet,RCoeff0J4S1.packet,RCoeff0J4S2.packet,RCoeff0J4S3.packet,RCoeff0J4S4.packet,RCoeff0J4S5.packet,RCoeff0J4S6.packet,RCoeff0J4S7.packet,RCoeff0J4S8.packet,RCoeff0J4S9.packet,RCoeff0J4S10.packet,RCoeff0J4S11.packet,RCoeff0J4S12.packet,RCoeff0J4S13.packet,RCoeff0J4S14.packet,RCoeff0J4S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 256 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff0J4S0.get o v
   · exact RCoeff0J4S1.get o v
   · exact RCoeff0J4S2.get o v
   · exact RCoeff0J4S3.get o v
   · exact RCoeff0J4S4.get o v
   · exact RCoeff0J4S5.get o v
   · exact RCoeff0J4S6.get o v
   · exact RCoeff0J4S7.get o v
   · exact RCoeff0J4S8.get o v
   · exact RCoeff0J4S9.get o v
   · exact RCoeff0J4S10.get o v
   · exact RCoeff0J4S11.get o v
   · exact RCoeff0J4S12.get o v
   · exact RCoeff0J4S13.get o v
   · exact RCoeff0J4S14.get o v
   · exact RCoeff0J4S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients0J4
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients0J5
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff0J5S0.value
| 1=>RCoeff0J5S1.value
| 2=>RCoeff0J5S2.value
| 3=>RCoeff0J5S3.value
| 4=>RCoeff0J5S4.value
| 5=>RCoeff0J5S5.value
| 6=>RCoeff0J5S6.value
| 7=>RCoeff0J5S7.value
| 8=>RCoeff0J5S8.value
| 9=>RCoeff0J5S9.value
| 10=>RCoeff0J5S10.value
| 11=>RCoeff0J5S11.value
| 12=>RCoeff0J5S12.value
| 13=>RCoeff0J5S13.value
| 14=>RCoeff0J5S14.value
| 15=>RCoeff0J5S15.value
| 16=>RCoeff0J5S16.value
| 17=>RCoeff0J5S17.value
| 18=>RCoeff0J5S18.value
| 19=>RCoeff0J5S19.value
| 20=>RCoeff0J5S20.value
| 21=>RCoeff0J5S21.value
| 22=>RCoeff0J5S22.value
| 23=>RCoeff0J5S23.value
| 24=>RCoeff0J5S24.value
| 25=>RCoeff0J5S25.value
| 26=>RCoeff0J5S26.value
| 27=>RCoeff0J5S27.value
| 28=>RCoeff0J5S28.value
| 29=>RCoeff0J5S29.value
| 30=>RCoeff0J5S30.value
| 31=>RCoeff0J5S31.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff0J5S0.packet,RCoeff0J5S1.packet,RCoeff0J5S2.packet,RCoeff0J5S3.packet,RCoeff0J5S4.packet,RCoeff0J5S5.packet,RCoeff0J5S6.packet,RCoeff0J5S7.packet,RCoeff0J5S8.packet,RCoeff0J5S9.packet,RCoeff0J5S10.packet,RCoeff0J5S11.packet,RCoeff0J5S12.packet,RCoeff0J5S13.packet,RCoeff0J5S14.packet,RCoeff0J5S15.packet,RCoeff0J5S16.packet,RCoeff0J5S17.packet,RCoeff0J5S18.packet,RCoeff0J5S19.packet,RCoeff0J5S20.packet,RCoeff0J5S21.packet,RCoeff0J5S22.packet,RCoeff0J5S23.packet,RCoeff0J5S24.packet,RCoeff0J5S25.packet,RCoeff0J5S26.packet,RCoeff0J5S27.packet,RCoeff0J5S28.packet,RCoeff0J5S29.packet,RCoeff0J5S30.packet,RCoeff0J5S31.packet]
theorem coeff (k:Fin 32) (v o:Fin 13): cut packets[k.val]! 448 13 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff0J5S0.get o v
   · exact RCoeff0J5S1.get o v
   · exact RCoeff0J5S2.get o v
   · exact RCoeff0J5S3.get o v
   · exact RCoeff0J5S4.get o v
   · exact RCoeff0J5S5.get o v
   · exact RCoeff0J5S6.get o v
   · exact RCoeff0J5S7.get o v
   · exact RCoeff0J5S8.get o v
   · exact RCoeff0J5S9.get o v
   · exact RCoeff0J5S10.get o v
   · exact RCoeff0J5S11.get o v
   · exact RCoeff0J5S12.get o v
   · exact RCoeff0J5S13.get o v
   · exact RCoeff0J5S14.get o v
   · exact RCoeff0J5S15.get o v
   · exact RCoeff0J5S16.get o v
   · exact RCoeff0J5S17.get o v
   · exact RCoeff0J5S18.get o v
   · exact RCoeff0J5S19.get o v
   · exact RCoeff0J5S20.get o v
   · exact RCoeff0J5S21.get o v
   · exact RCoeff0J5S22.get o v
   · exact RCoeff0J5S23.get o v
   · exact RCoeff0J5S24.get o v
   · exact RCoeff0J5S25.get o v
   · exact RCoeff0J5S26.get o v
   · exact RCoeff0J5S27.get o v
   · exact RCoeff0J5S28.get o v
   · exact RCoeff0J5S29.get o v
   · exact RCoeff0J5S30.get o v
   · exact RCoeff0J5S31.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients0J5
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients0J6
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff0J6S0.value
| 1=>RCoeff0J6S1.value
| 2=>RCoeff0J6S2.value
| 3=>RCoeff0J6S3.value
| 4=>RCoeff0J6S4.value
| 5=>RCoeff0J6S5.value
| 6=>RCoeff0J6S6.value
| 7=>RCoeff0J6S7.value
| 8=>RCoeff0J6S8.value
| 9=>RCoeff0J6S9.value
| 10=>RCoeff0J6S10.value
| 11=>RCoeff0J6S11.value
| 12=>RCoeff0J6S12.value
| 13=>RCoeff0J6S13.value
| 14=>RCoeff0J6S14.value
| 15=>RCoeff0J6S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff0J6S0.packet,RCoeff0J6S1.packet,RCoeff0J6S2.packet,RCoeff0J6S3.packet,RCoeff0J6S4.packet,RCoeff0J6S5.packet,RCoeff0J6S6.packet,RCoeff0J6S7.packet,RCoeff0J6S8.packet,RCoeff0J6S9.packet,RCoeff0J6S10.packet,RCoeff0J6S11.packet,RCoeff0J6S12.packet,RCoeff0J6S13.packet,RCoeff0J6S14.packet,RCoeff0J6S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 256 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff0J6S0.get o v
   · exact RCoeff0J6S1.get o v
   · exact RCoeff0J6S2.get o v
   · exact RCoeff0J6S3.get o v
   · exact RCoeff0J6S4.get o v
   · exact RCoeff0J6S5.get o v
   · exact RCoeff0J6S6.get o v
   · exact RCoeff0J6S7.get o v
   · exact RCoeff0J6S8.get o v
   · exact RCoeff0J6S9.get o v
   · exact RCoeff0J6S10.get o v
   · exact RCoeff0J6S11.get o v
   · exact RCoeff0J6S12.get o v
   · exact RCoeff0J6S13.get o v
   · exact RCoeff0J6S14.get o v
   · exact RCoeff0J6S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients0J6
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients0J7
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff0J7S0.value
| 1=>RCoeff0J7S1.value
| 2=>RCoeff0J7S2.value
| 3=>RCoeff0J7S3.value
| 4=>RCoeff0J7S4.value
| 5=>RCoeff0J7S5.value
| 6=>RCoeff0J7S6.value
| 7=>RCoeff0J7S7.value
| 8=>RCoeff0J7S8.value
| 9=>RCoeff0J7S9.value
| 10=>RCoeff0J7S10.value
| 11=>RCoeff0J7S11.value
| 12=>RCoeff0J7S12.value
| 13=>RCoeff0J7S13.value
| 14=>RCoeff0J7S14.value
| 15=>RCoeff0J7S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff0J7S0.packet,RCoeff0J7S1.packet,RCoeff0J7S2.packet,RCoeff0J7S3.packet,RCoeff0J7S4.packet,RCoeff0J7S5.packet,RCoeff0J7S6.packet,RCoeff0J7S7.packet,RCoeff0J7S8.packet,RCoeff0J7S9.packet,RCoeff0J7S10.packet,RCoeff0J7S11.packet,RCoeff0J7S12.packet,RCoeff0J7S13.packet,RCoeff0J7S14.packet,RCoeff0J7S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 256 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff0J7S0.get o v
   · exact RCoeff0J7S1.get o v
   · exact RCoeff0J7S2.get o v
   · exact RCoeff0J7S3.get o v
   · exact RCoeff0J7S4.get o v
   · exact RCoeff0J7S5.get o v
   · exact RCoeff0J7S6.get o v
   · exact RCoeff0J7S7.get o v
   · exact RCoeff0J7S8.get o v
   · exact RCoeff0J7S9.get o v
   · exact RCoeff0J7S10.get o v
   · exact RCoeff0J7S11.get o v
   · exact RCoeff0J7S12.get o v
   · exact RCoeff0J7S13.get o v
   · exact RCoeff0J7S14.get o v
   · exact RCoeff0J7S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients0J7
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients0J8
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff0J8S0.value
| 1=>RCoeff0J8S1.value
| 2=>RCoeff0J8S2.value
| 3=>RCoeff0J8S3.value
| 4=>RCoeff0J8S4.value
| 5=>RCoeff0J8S5.value
| 6=>RCoeff0J8S6.value
| 7=>RCoeff0J8S7.value
| 8=>RCoeff0J8S8.value
| 9=>RCoeff0J8S9.value
| 10=>RCoeff0J8S10.value
| 11=>RCoeff0J8S11.value
| 12=>RCoeff0J8S12.value
| 13=>RCoeff0J8S13.value
| 14=>RCoeff0J8S14.value
| 15=>RCoeff0J8S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff0J8S0.packet,RCoeff0J8S1.packet,RCoeff0J8S2.packet,RCoeff0J8S3.packet,RCoeff0J8S4.packet,RCoeff0J8S5.packet,RCoeff0J8S6.packet,RCoeff0J8S7.packet,RCoeff0J8S8.packet,RCoeff0J8S9.packet,RCoeff0J8S10.packet,RCoeff0J8S11.packet,RCoeff0J8S12.packet,RCoeff0J8S13.packet,RCoeff0J8S14.packet,RCoeff0J8S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 320 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff0J8S0.get o v
   · exact RCoeff0J8S1.get o v
   · exact RCoeff0J8S2.get o v
   · exact RCoeff0J8S3.get o v
   · exact RCoeff0J8S4.get o v
   · exact RCoeff0J8S5.get o v
   · exact RCoeff0J8S6.get o v
   · exact RCoeff0J8S7.get o v
   · exact RCoeff0J8S8.get o v
   · exact RCoeff0J8S9.get o v
   · exact RCoeff0J8S10.get o v
   · exact RCoeff0J8S11.get o v
   · exact RCoeff0J8S12.get o v
   · exact RCoeff0J8S13.get o v
   · exact RCoeff0J8S14.get o v
   · exact RCoeff0J8S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients0J8
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients0J9
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff0J9S0.value
| 1=>RCoeff0J9S1.value
| 2=>RCoeff0J9S2.value
| 3=>RCoeff0J9S3.value
| 4=>RCoeff0J9S4.value
| 5=>RCoeff0J9S5.value
| 6=>RCoeff0J9S6.value
| 7=>RCoeff0J9S7.value
| 8=>RCoeff0J9S8.value
| 9=>RCoeff0J9S9.value
| 10=>RCoeff0J9S10.value
| 11=>RCoeff0J9S11.value
| 12=>RCoeff0J9S12.value
| 13=>RCoeff0J9S13.value
| 14=>RCoeff0J9S14.value
| 15=>RCoeff0J9S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff0J9S0.packet,RCoeff0J9S1.packet,RCoeff0J9S2.packet,RCoeff0J9S3.packet,RCoeff0J9S4.packet,RCoeff0J9S5.packet,RCoeff0J9S6.packet,RCoeff0J9S7.packet,RCoeff0J9S8.packet,RCoeff0J9S9.packet,RCoeff0J9S10.packet,RCoeff0J9S11.packet,RCoeff0J9S12.packet,RCoeff0J9S13.packet,RCoeff0J9S14.packet,RCoeff0J9S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 320 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff0J9S0.get o v
   · exact RCoeff0J9S1.get o v
   · exact RCoeff0J9S2.get o v
   · exact RCoeff0J9S3.get o v
   · exact RCoeff0J9S4.get o v
   · exact RCoeff0J9S5.get o v
   · exact RCoeff0J9S6.get o v
   · exact RCoeff0J9S7.get o v
   · exact RCoeff0J9S8.get o v
   · exact RCoeff0J9S9.get o v
   · exact RCoeff0J9S10.get o v
   · exact RCoeff0J9S11.get o v
   · exact RCoeff0J9S12.get o v
   · exact RCoeff0J9S13.get o v
   · exact RCoeff0J9S14.get o v
   · exact RCoeff0J9S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients0J9
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients1J0
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff1J0S0.value
| 1=>RCoeff1J0S1.value
| 2=>RCoeff1J0S2.value
| 3=>RCoeff1J0S3.value
| 4=>RCoeff1J0S4.value
| 5=>RCoeff1J0S5.value
| 6=>RCoeff1J0S6.value
| 7=>RCoeff1J0S7.value
| 8=>RCoeff1J0S8.value
| 9=>RCoeff1J0S9.value
| 10=>RCoeff1J0S10.value
| 11=>RCoeff1J0S11.value
| 12=>RCoeff1J0S12.value
| 13=>RCoeff1J0S13.value
| 14=>RCoeff1J0S14.value
| 15=>RCoeff1J0S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff1J0S0.packet,RCoeff1J0S1.packet,RCoeff1J0S2.packet,RCoeff1J0S3.packet,RCoeff1J0S4.packet,RCoeff1J0S5.packet,RCoeff1J0S6.packet,RCoeff1J0S7.packet,RCoeff1J0S8.packet,RCoeff1J0S9.packet,RCoeff1J0S10.packet,RCoeff1J0S11.packet,RCoeff1J0S12.packet,RCoeff1J0S13.packet,RCoeff1J0S14.packet,RCoeff1J0S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 288 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff1J0S0.get o v
   · exact RCoeff1J0S1.get o v
   · exact RCoeff1J0S2.get o v
   · exact RCoeff1J0S3.get o v
   · exact RCoeff1J0S4.get o v
   · exact RCoeff1J0S5.get o v
   · exact RCoeff1J0S6.get o v
   · exact RCoeff1J0S7.get o v
   · exact RCoeff1J0S8.get o v
   · exact RCoeff1J0S9.get o v
   · exact RCoeff1J0S10.get o v
   · exact RCoeff1J0S11.get o v
   · exact RCoeff1J0S12.get o v
   · exact RCoeff1J0S13.get o v
   · exact RCoeff1J0S14.get o v
   · exact RCoeff1J0S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients1J0
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients1J1
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff1J1S0.value
| 1=>RCoeff1J1S1.value
| 2=>RCoeff1J1S2.value
| 3=>RCoeff1J1S3.value
| 4=>RCoeff1J1S4.value
| 5=>RCoeff1J1S5.value
| 6=>RCoeff1J1S6.value
| 7=>RCoeff1J1S7.value
| 8=>RCoeff1J1S8.value
| 9=>RCoeff1J1S9.value
| 10=>RCoeff1J1S10.value
| 11=>RCoeff1J1S11.value
| 12=>RCoeff1J1S12.value
| 13=>RCoeff1J1S13.value
| 14=>RCoeff1J1S14.value
| 15=>RCoeff1J1S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff1J1S0.packet,RCoeff1J1S1.packet,RCoeff1J1S2.packet,RCoeff1J1S3.packet,RCoeff1J1S4.packet,RCoeff1J1S5.packet,RCoeff1J1S6.packet,RCoeff1J1S7.packet,RCoeff1J1S8.packet,RCoeff1J1S9.packet,RCoeff1J1S10.packet,RCoeff1J1S11.packet,RCoeff1J1S12.packet,RCoeff1J1S13.packet,RCoeff1J1S14.packet,RCoeff1J1S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 256 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff1J1S0.get o v
   · exact RCoeff1J1S1.get o v
   · exact RCoeff1J1S2.get o v
   · exact RCoeff1J1S3.get o v
   · exact RCoeff1J1S4.get o v
   · exact RCoeff1J1S5.get o v
   · exact RCoeff1J1S6.get o v
   · exact RCoeff1J1S7.get o v
   · exact RCoeff1J1S8.get o v
   · exact RCoeff1J1S9.get o v
   · exact RCoeff1J1S10.get o v
   · exact RCoeff1J1S11.get o v
   · exact RCoeff1J1S12.get o v
   · exact RCoeff1J1S13.get o v
   · exact RCoeff1J1S14.get o v
   · exact RCoeff1J1S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients1J1
end
