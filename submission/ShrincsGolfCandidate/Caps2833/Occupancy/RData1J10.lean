import ShrincsGolfCandidate.Caps2833.Occupancy.ScalarInteger
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff0J9A8
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J10A12
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J11A2
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J1A8
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J3A12
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J4A8
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J5A18
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J5A28
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J6A4
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J8A0
import ShrincsGolfCandidate.Caps2833.Occupancy.RCoeff1J9A12
import ShrincsGolfCandidate.Caps2833.Occupancy.RData0J0

set_option Elab.async false

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients1J10
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff1J10S0.value
| 1=>RCoeff1J10S1.value
| 2=>RCoeff1J10S2.value
| 3=>RCoeff1J10S3.value
| 4=>RCoeff1J10S4.value
| 5=>RCoeff1J10S5.value
| 6=>RCoeff1J10S6.value
| 7=>RCoeff1J10S7.value
| 8=>RCoeff1J10S8.value
| 9=>RCoeff1J10S9.value
| 10=>RCoeff1J10S10.value
| 11=>RCoeff1J10S11.value
| 12=>RCoeff1J10S12.value
| 13=>RCoeff1J10S13.value
| 14=>RCoeff1J10S14.value
| 15=>RCoeff1J10S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff1J10S0.packet,RCoeff1J10S1.packet,RCoeff1J10S2.packet,RCoeff1J10S3.packet,RCoeff1J10S4.packet,RCoeff1J10S5.packet,RCoeff1J10S6.packet,RCoeff1J10S7.packet,RCoeff1J10S8.packet,RCoeff1J10S9.packet,RCoeff1J10S10.packet,RCoeff1J10S11.packet,RCoeff1J10S12.packet,RCoeff1J10S13.packet,RCoeff1J10S14.packet,RCoeff1J10S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 320 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff1J10S0.get o v
   · exact RCoeff1J10S1.get o v
   · exact RCoeff1J10S2.get o v
   · exact RCoeff1J10S3.get o v
   · exact RCoeff1J10S4.get o v
   · exact RCoeff1J10S5.get o v
   · exact RCoeff1J10S6.get o v
   · exact RCoeff1J10S7.get o v
   · exact RCoeff1J10S8.get o v
   · exact RCoeff1J10S9.get o v
   · exact RCoeff1J10S10.get o v
   · exact RCoeff1J10S11.get o v
   · exact RCoeff1J10S12.get o v
   · exact RCoeff1J10S13.get o v
   · exact RCoeff1J10S14.get o v
   · exact RCoeff1J10S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients1J10
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients1J11
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff1J11S0.value
| 1=>RCoeff1J11S1.value
| 2=>RCoeff1J11S2.value
| 3=>RCoeff1J11S3.value
| 4=>RCoeff1J11S4.value
| 5=>RCoeff1J11S5.value
| 6=>RCoeff1J11S6.value
| 7=>RCoeff1J11S7.value
| 8=>RCoeff1J11S8.value
| 9=>RCoeff1J11S9.value
| 10=>RCoeff1J11S10.value
| 11=>RCoeff1J11S11.value
| 12=>RCoeff1J11S12.value
| 13=>RCoeff1J11S13.value
| 14=>RCoeff1J11S14.value
| 15=>RCoeff1J11S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff1J11S0.packet,RCoeff1J11S1.packet,RCoeff1J11S2.packet,RCoeff1J11S3.packet,RCoeff1J11S4.packet,RCoeff1J11S5.packet,RCoeff1J11S6.packet,RCoeff1J11S7.packet,RCoeff1J11S8.packet,RCoeff1J11S9.packet,RCoeff1J11S10.packet,RCoeff1J11S11.packet,RCoeff1J11S12.packet,RCoeff1J11S13.packet,RCoeff1J11S14.packet,RCoeff1J11S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 13): cut packets[k.val]! 384 13 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff1J11S0.get o v
   · exact RCoeff1J11S1.get o v
   · exact RCoeff1J11S2.get o v
   · exact RCoeff1J11S3.get o v
   · exact RCoeff1J11S4.get o v
   · exact RCoeff1J11S5.get o v
   · exact RCoeff1J11S6.get o v
   · exact RCoeff1J11S7.get o v
   · exact RCoeff1J11S8.get o v
   · exact RCoeff1J11S9.get o v
   · exact RCoeff1J11S10.get o v
   · exact RCoeff1J11S11.get o v
   · exact RCoeff1J11S12.get o v
   · exact RCoeff1J11S13.get o v
   · exact RCoeff1J11S14.get o v
   · exact RCoeff1J11S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients1J11
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients1J2
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff1J2S0.value
| 1=>RCoeff1J2S1.value
| 2=>RCoeff1J2S2.value
| 3=>RCoeff1J2S3.value
| 4=>RCoeff1J2S4.value
| 5=>RCoeff1J2S5.value
| 6=>RCoeff1J2S6.value
| 7=>RCoeff1J2S7.value
| 8=>RCoeff1J2S8.value
| 9=>RCoeff1J2S9.value
| 10=>RCoeff1J2S10.value
| 11=>RCoeff1J2S11.value
| 12=>RCoeff1J2S12.value
| 13=>RCoeff1J2S13.value
| 14=>RCoeff1J2S14.value
| 15=>RCoeff1J2S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff1J2S0.packet,RCoeff1J2S1.packet,RCoeff1J2S2.packet,RCoeff1J2S3.packet,RCoeff1J2S4.packet,RCoeff1J2S5.packet,RCoeff1J2S6.packet,RCoeff1J2S7.packet,RCoeff1J2S8.packet,RCoeff1J2S9.packet,RCoeff1J2S10.packet,RCoeff1J2S11.packet,RCoeff1J2S12.packet,RCoeff1J2S13.packet,RCoeff1J2S14.packet,RCoeff1J2S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 256 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff1J2S0.get o v
   · exact RCoeff1J2S1.get o v
   · exact RCoeff1J2S2.get o v
   · exact RCoeff1J2S3.get o v
   · exact RCoeff1J2S4.get o v
   · exact RCoeff1J2S5.get o v
   · exact RCoeff1J2S6.get o v
   · exact RCoeff1J2S7.get o v
   · exact RCoeff1J2S8.get o v
   · exact RCoeff1J2S9.get o v
   · exact RCoeff1J2S10.get o v
   · exact RCoeff1J2S11.get o v
   · exact RCoeff1J2S12.get o v
   · exact RCoeff1J2S13.get o v
   · exact RCoeff1J2S14.get o v
   · exact RCoeff1J2S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients1J2
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients1J3
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff1J3S0.value
| 1=>RCoeff1J3S1.value
| 2=>RCoeff1J3S2.value
| 3=>RCoeff1J3S3.value
| 4=>RCoeff1J3S4.value
| 5=>RCoeff1J3S5.value
| 6=>RCoeff1J3S6.value
| 7=>RCoeff1J3S7.value
| 8=>RCoeff1J3S8.value
| 9=>RCoeff1J3S9.value
| 10=>RCoeff1J3S10.value
| 11=>RCoeff1J3S11.value
| 12=>RCoeff1J3S12.value
| 13=>RCoeff1J3S13.value
| 14=>RCoeff1J3S14.value
| 15=>RCoeff1J3S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff1J3S0.packet,RCoeff1J3S1.packet,RCoeff1J3S2.packet,RCoeff1J3S3.packet,RCoeff1J3S4.packet,RCoeff1J3S5.packet,RCoeff1J3S6.packet,RCoeff1J3S7.packet,RCoeff1J3S8.packet,RCoeff1J3S9.packet,RCoeff1J3S10.packet,RCoeff1J3S11.packet,RCoeff1J3S12.packet,RCoeff1J3S13.packet,RCoeff1J3S14.packet,RCoeff1J3S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 256 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff1J3S0.get o v
   · exact RCoeff1J3S1.get o v
   · exact RCoeff1J3S2.get o v
   · exact RCoeff1J3S3.get o v
   · exact RCoeff1J3S4.get o v
   · exact RCoeff1J3S5.get o v
   · exact RCoeff1J3S6.get o v
   · exact RCoeff1J3S7.get o v
   · exact RCoeff1J3S8.get o v
   · exact RCoeff1J3S9.get o v
   · exact RCoeff1J3S10.get o v
   · exact RCoeff1J3S11.get o v
   · exact RCoeff1J3S12.get o v
   · exact RCoeff1J3S13.get o v
   · exact RCoeff1J3S14.get o v
   · exact RCoeff1J3S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients1J3
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients1J4
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff1J4S0.value
| 1=>RCoeff1J4S1.value
| 2=>RCoeff1J4S2.value
| 3=>RCoeff1J4S3.value
| 4=>RCoeff1J4S4.value
| 5=>RCoeff1J4S5.value
| 6=>RCoeff1J4S6.value
| 7=>RCoeff1J4S7.value
| 8=>RCoeff1J4S8.value
| 9=>RCoeff1J4S9.value
| 10=>RCoeff1J4S10.value
| 11=>RCoeff1J4S11.value
| 12=>RCoeff1J4S12.value
| 13=>RCoeff1J4S13.value
| 14=>RCoeff1J4S14.value
| 15=>RCoeff1J4S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff1J4S0.packet,RCoeff1J4S1.packet,RCoeff1J4S2.packet,RCoeff1J4S3.packet,RCoeff1J4S4.packet,RCoeff1J4S5.packet,RCoeff1J4S6.packet,RCoeff1J4S7.packet,RCoeff1J4S8.packet,RCoeff1J4S9.packet,RCoeff1J4S10.packet,RCoeff1J4S11.packet,RCoeff1J4S12.packet,RCoeff1J4S13.packet,RCoeff1J4S14.packet,RCoeff1J4S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 256 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff1J4S0.get o v
   · exact RCoeff1J4S1.get o v
   · exact RCoeff1J4S2.get o v
   · exact RCoeff1J4S3.get o v
   · exact RCoeff1J4S4.get o v
   · exact RCoeff1J4S5.get o v
   · exact RCoeff1J4S6.get o v
   · exact RCoeff1J4S7.get o v
   · exact RCoeff1J4S8.get o v
   · exact RCoeff1J4S9.get o v
   · exact RCoeff1J4S10.get o v
   · exact RCoeff1J4S11.get o v
   · exact RCoeff1J4S12.get o v
   · exact RCoeff1J4S13.get o v
   · exact RCoeff1J4S14.get o v
   · exact RCoeff1J4S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients1J4
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients1J5
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff1J5S0.value
| 1=>RCoeff1J5S1.value
| 2=>RCoeff1J5S2.value
| 3=>RCoeff1J5S3.value
| 4=>RCoeff1J5S4.value
| 5=>RCoeff1J5S5.value
| 6=>RCoeff1J5S6.value
| 7=>RCoeff1J5S7.value
| 8=>RCoeff1J5S8.value
| 9=>RCoeff1J5S9.value
| 10=>RCoeff1J5S10.value
| 11=>RCoeff1J5S11.value
| 12=>RCoeff1J5S12.value
| 13=>RCoeff1J5S13.value
| 14=>RCoeff1J5S14.value
| 15=>RCoeff1J5S15.value
| 16=>RCoeff1J5S16.value
| 17=>RCoeff1J5S17.value
| 18=>RCoeff1J5S18.value
| 19=>RCoeff1J5S19.value
| 20=>RCoeff1J5S20.value
| 21=>RCoeff1J5S21.value
| 22=>RCoeff1J5S22.value
| 23=>RCoeff1J5S23.value
| 24=>RCoeff1J5S24.value
| 25=>RCoeff1J5S25.value
| 26=>RCoeff1J5S26.value
| 27=>RCoeff1J5S27.value
| 28=>RCoeff1J5S28.value
| 29=>RCoeff1J5S29.value
| 30=>RCoeff1J5S30.value
| 31=>RCoeff1J5S31.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff1J5S0.packet,RCoeff1J5S1.packet,RCoeff1J5S2.packet,RCoeff1J5S3.packet,RCoeff1J5S4.packet,RCoeff1J5S5.packet,RCoeff1J5S6.packet,RCoeff1J5S7.packet,RCoeff1J5S8.packet,RCoeff1J5S9.packet,RCoeff1J5S10.packet,RCoeff1J5S11.packet,RCoeff1J5S12.packet,RCoeff1J5S13.packet,RCoeff1J5S14.packet,RCoeff1J5S15.packet,RCoeff1J5S16.packet,RCoeff1J5S17.packet,RCoeff1J5S18.packet,RCoeff1J5S19.packet,RCoeff1J5S20.packet,RCoeff1J5S21.packet,RCoeff1J5S22.packet,RCoeff1J5S23.packet,RCoeff1J5S24.packet,RCoeff1J5S25.packet,RCoeff1J5S26.packet,RCoeff1J5S27.packet,RCoeff1J5S28.packet,RCoeff1J5S29.packet,RCoeff1J5S30.packet,RCoeff1J5S31.packet]
theorem coeff (k:Fin 32) (v o:Fin 13): cut packets[k.val]! 448 13 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff1J5S0.get o v
   · exact RCoeff1J5S1.get o v
   · exact RCoeff1J5S2.get o v
   · exact RCoeff1J5S3.get o v
   · exact RCoeff1J5S4.get o v
   · exact RCoeff1J5S5.get o v
   · exact RCoeff1J5S6.get o v
   · exact RCoeff1J5S7.get o v
   · exact RCoeff1J5S8.get o v
   · exact RCoeff1J5S9.get o v
   · exact RCoeff1J5S10.get o v
   · exact RCoeff1J5S11.get o v
   · exact RCoeff1J5S12.get o v
   · exact RCoeff1J5S13.get o v
   · exact RCoeff1J5S14.get o v
   · exact RCoeff1J5S15.get o v
   · exact RCoeff1J5S16.get o v
   · exact RCoeff1J5S17.get o v
   · exact RCoeff1J5S18.get o v
   · exact RCoeff1J5S19.get o v
   · exact RCoeff1J5S20.get o v
   · exact RCoeff1J5S21.get o v
   · exact RCoeff1J5S22.get o v
   · exact RCoeff1J5S23.get o v
   · exact RCoeff1J5S24.get o v
   · exact RCoeff1J5S25.get o v
   · exact RCoeff1J5S26.get o v
   · exact RCoeff1J5S27.get o v
   · exact RCoeff1J5S28.get o v
   · exact RCoeff1J5S29.get o v
   · exact RCoeff1J5S30.get o v
   · exact RCoeff1J5S31.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients1J5
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients1J6
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff1J6S0.value
| 1=>RCoeff1J6S1.value
| 2=>RCoeff1J6S2.value
| 3=>RCoeff1J6S3.value
| 4=>RCoeff1J6S4.value
| 5=>RCoeff1J6S5.value
| 6=>RCoeff1J6S6.value
| 7=>RCoeff1J6S7.value
| 8=>RCoeff1J6S8.value
| 9=>RCoeff1J6S9.value
| 10=>RCoeff1J6S10.value
| 11=>RCoeff1J6S11.value
| 12=>RCoeff1J6S12.value
| 13=>RCoeff1J6S13.value
| 14=>RCoeff1J6S14.value
| 15=>RCoeff1J6S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff1J6S0.packet,RCoeff1J6S1.packet,RCoeff1J6S2.packet,RCoeff1J6S3.packet,RCoeff1J6S4.packet,RCoeff1J6S5.packet,RCoeff1J6S6.packet,RCoeff1J6S7.packet,RCoeff1J6S8.packet,RCoeff1J6S9.packet,RCoeff1J6S10.packet,RCoeff1J6S11.packet,RCoeff1J6S12.packet,RCoeff1J6S13.packet,RCoeff1J6S14.packet,RCoeff1J6S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 256 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff1J6S0.get o v
   · exact RCoeff1J6S1.get o v
   · exact RCoeff1J6S2.get o v
   · exact RCoeff1J6S3.get o v
   · exact RCoeff1J6S4.get o v
   · exact RCoeff1J6S5.get o v
   · exact RCoeff1J6S6.get o v
   · exact RCoeff1J6S7.get o v
   · exact RCoeff1J6S8.get o v
   · exact RCoeff1J6S9.get o v
   · exact RCoeff1J6S10.get o v
   · exact RCoeff1J6S11.get o v
   · exact RCoeff1J6S12.get o v
   · exact RCoeff1J6S13.get o v
   · exact RCoeff1J6S14.get o v
   · exact RCoeff1J6S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients1J6
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients1J7
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff1J7S0.value
| 1=>RCoeff1J7S1.value
| 2=>RCoeff1J7S2.value
| 3=>RCoeff1J7S3.value
| 4=>RCoeff1J7S4.value
| 5=>RCoeff1J7S5.value
| 6=>RCoeff1J7S6.value
| 7=>RCoeff1J7S7.value
| 8=>RCoeff1J7S8.value
| 9=>RCoeff1J7S9.value
| 10=>RCoeff1J7S10.value
| 11=>RCoeff1J7S11.value
| 12=>RCoeff1J7S12.value
| 13=>RCoeff1J7S13.value
| 14=>RCoeff1J7S14.value
| 15=>RCoeff1J7S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff1J7S0.packet,RCoeff1J7S1.packet,RCoeff1J7S2.packet,RCoeff1J7S3.packet,RCoeff1J7S4.packet,RCoeff1J7S5.packet,RCoeff1J7S6.packet,RCoeff1J7S7.packet,RCoeff1J7S8.packet,RCoeff1J7S9.packet,RCoeff1J7S10.packet,RCoeff1J7S11.packet,RCoeff1J7S12.packet,RCoeff1J7S13.packet,RCoeff1J7S14.packet,RCoeff1J7S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 256 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff1J7S0.get o v
   · exact RCoeff1J7S1.get o v
   · exact RCoeff1J7S2.get o v
   · exact RCoeff1J7S3.get o v
   · exact RCoeff1J7S4.get o v
   · exact RCoeff1J7S5.get o v
   · exact RCoeff1J7S6.get o v
   · exact RCoeff1J7S7.get o v
   · exact RCoeff1J7S8.get o v
   · exact RCoeff1J7S9.get o v
   · exact RCoeff1J7S10.get o v
   · exact RCoeff1J7S11.get o v
   · exact RCoeff1J7S12.get o v
   · exact RCoeff1J7S13.get o v
   · exact RCoeff1J7S14.get o v
   · exact RCoeff1J7S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients1J7
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients1J8
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff1J8S0.value
| 1=>RCoeff1J8S1.value
| 2=>RCoeff1J8S2.value
| 3=>RCoeff1J8S3.value
| 4=>RCoeff1J8S4.value
| 5=>RCoeff1J8S5.value
| 6=>RCoeff1J8S6.value
| 7=>RCoeff1J8S7.value
| 8=>RCoeff1J8S8.value
| 9=>RCoeff1J8S9.value
| 10=>RCoeff1J8S10.value
| 11=>RCoeff1J8S11.value
| 12=>RCoeff1J8S12.value
| 13=>RCoeff1J8S13.value
| 14=>RCoeff1J8S14.value
| 15=>RCoeff1J8S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff1J8S0.packet,RCoeff1J8S1.packet,RCoeff1J8S2.packet,RCoeff1J8S3.packet,RCoeff1J8S4.packet,RCoeff1J8S5.packet,RCoeff1J8S6.packet,RCoeff1J8S7.packet,RCoeff1J8S8.packet,RCoeff1J8S9.packet,RCoeff1J8S10.packet,RCoeff1J8S11.packet,RCoeff1J8S12.packet,RCoeff1J8S13.packet,RCoeff1J8S14.packet,RCoeff1J8S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 320 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff1J8S0.get o v
   · exact RCoeff1J8S1.get o v
   · exact RCoeff1J8S2.get o v
   · exact RCoeff1J8S3.get o v
   · exact RCoeff1J8S4.get o v
   · exact RCoeff1J8S5.get o v
   · exact RCoeff1J8S6.get o v
   · exact RCoeff1J8S7.get o v
   · exact RCoeff1J8S8.get o v
   · exact RCoeff1J8S9.get o v
   · exact RCoeff1J8S10.get o v
   · exact RCoeff1J8S11.get o v
   · exact RCoeff1J8S12.get o v
   · exact RCoeff1J8S13.get o v
   · exact RCoeff1J8S14.get o v
   · exact RCoeff1J8S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients1J8
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RCoefficients1J9
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def data:Nat→Nat→Nat→Nat
| 0=>RCoeff1J9S0.value
| 1=>RCoeff1J9S1.value
| 2=>RCoeff1J9S2.value
| 3=>RCoeff1J9S3.value
| 4=>RCoeff1J9S4.value
| 5=>RCoeff1J9S5.value
| 6=>RCoeff1J9S6.value
| 7=>RCoeff1J9S7.value
| 8=>RCoeff1J9S8.value
| 9=>RCoeff1J9S9.value
| 10=>RCoeff1J9S10.value
| 11=>RCoeff1J9S11.value
| 12=>RCoeff1J9S12.value
| 13=>RCoeff1J9S13.value
| 14=>RCoeff1J9S14.value
| 15=>RCoeff1J9S15.value
| _=>fun _ _=>0
def packets:Array Nat:=#[RCoeff1J9S0.packet,RCoeff1J9S1.packet,RCoeff1J9S2.packet,RCoeff1J9S3.packet,RCoeff1J9S4.packet,RCoeff1J9S5.packet,RCoeff1J9S6.packet,RCoeff1J9S7.packet,RCoeff1J9S8.packet,RCoeff1J9S9.packet,RCoeff1J9S10.packet,RCoeff1J9S11.packet,RCoeff1J9S12.packet,RCoeff1J9S13.packet,RCoeff1J9S14.packet,RCoeff1J9S15.packet]
theorem coeff (k:Fin 16) (v o:Fin 11): cut packets[k.val]! 320 11 v.val o.val=data k.val o.val v.val:=by
   fin_cases k
   · exact RCoeff1J9S0.get o v
   · exact RCoeff1J9S1.get o v
   · exact RCoeff1J9S2.get o v
   · exact RCoeff1J9S3.get o v
   · exact RCoeff1J9S4.get o v
   · exact RCoeff1J9S5.get o v
   · exact RCoeff1J9S6.get o v
   · exact RCoeff1J9S7.get o v
   · exact RCoeff1J9S8.get o v
   · exact RCoeff1J9S9.get o v
   · exact RCoeff1J9S10.get o v
   · exact RCoeff1J9S11.get o v
   · exact RCoeff1J9S12.get o v
   · exact RCoeff1J9S13.get o v
   · exact RCoeff1J9S14.get o v
   · exact RCoeff1J9S15.get o v
end F5Caps2833.Occupancy.Grid.Table.RCoefficients1J9
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J0V0
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
private theorem o0:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 0 0 u.val:=by decide +kernel
private theorem o1:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 0 1 u.val:=by decide +kernel
private theorem o2:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 0 2 u.val:=by decide +kernel
private theorem o3:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 0 3 u.val:=by decide +kernel
private theorem o4:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 0 4 u.val:=by decide +kernel
private theorem o5:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 0 5 u.val:=by decide +kernel
private theorem o6:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 0 6 u.val:=by decide +kernel
private theorem o7:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 0 7 u.val:=by decide +kernel
private theorem o8:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 0 8 u.val:=by decide +kernel
private theorem o9:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 0 9 u.val:=by decide +kernel
private theorem o10:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 0 10 u.val:=by decide +kernel
theorem all (z:Fin 11):∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 0 z.val u.val:=Fin.cases o0 (fun z=>Fin.cases o1 (fun z=>Fin.cases o2 (fun z=>Fin.cases o3 (fun z=>Fin.cases o4 (fun z=>Fin.cases o5 (fun z=>Fin.cases o6 (fun z=>Fin.cases o7 (fun z=>Fin.cases o8 (fun z=>Fin.cases o9 (fun z=>Fin.cases o10 (fun z=>Fin.elim0 z) z) z) z) z) z) z) z) z) z) z) z
end F5Caps2833.Occupancy.Grid.Table.RInteger0J0V0
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J0V1
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
private theorem o0:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 1 0 u.val:=by decide +kernel
private theorem o1:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 1 1 u.val:=by decide +kernel
private theorem o2:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 1 2 u.val:=by decide +kernel
private theorem o3:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 1 3 u.val:=by decide +kernel
private theorem o4:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 1 4 u.val:=by decide +kernel
private theorem o5:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 1 5 u.val:=by decide +kernel
private theorem o6:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 1 6 u.val:=by decide +kernel
private theorem o7:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 1 7 u.val:=by decide +kernel
private theorem o8:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 1 8 u.val:=by decide +kernel
private theorem o9:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 1 9 u.val:=by decide +kernel
theorem all (z:Fin 10):∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 1 z.val u.val:=Fin.cases o0 (fun z=>Fin.cases o1 (fun z=>Fin.cases o2 (fun z=>Fin.cases o3 (fun z=>Fin.cases o4 (fun z=>Fin.cases o5 (fun z=>Fin.cases o6 (fun z=>Fin.cases o7 (fun z=>Fin.cases o8 (fun z=>Fin.cases o9 (fun z=>Fin.elim0 z) z) z) z) z) z) z) z) z) z) z
end F5Caps2833.Occupancy.Grid.Table.RInteger0J0V1
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J0V2
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
private theorem o0:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 2 0 u.val:=by decide +kernel
private theorem o1:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 2 1 u.val:=by decide +kernel
private theorem o2:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 2 2 u.val:=by decide +kernel
private theorem o3:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 2 3 u.val:=by decide +kernel
private theorem o4:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 2 4 u.val:=by decide +kernel
private theorem o5:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 2 5 u.val:=by decide +kernel
private theorem o6:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 2 6 u.val:=by decide +kernel
private theorem o7:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 2 7 u.val:=by decide +kernel
private theorem o8:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 2 8 u.val:=by decide +kernel
theorem all (z:Fin 9):∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 2 z.val u.val:=Fin.cases o0 (fun z=>Fin.cases o1 (fun z=>Fin.cases o2 (fun z=>Fin.cases o3 (fun z=>Fin.cases o4 (fun z=>Fin.cases o5 (fun z=>Fin.cases o6 (fun z=>Fin.cases o7 (fun z=>Fin.cases o8 (fun z=>Fin.elim0 z) z) z) z) z) z) z) z) z) z
end F5Caps2833.Occupancy.Grid.Table.RInteger0J0V2
end

section
namespace F5Caps2833.Occupancy.Grid.Table.RInteger0J0V3
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
private theorem o0:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 3 0 u.val:=by decide +kernel
private theorem o1:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 3 1 u.val:=by decide +kernel
private theorem o2:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 3 2 u.val:=by decide +kernel
private theorem o3:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 3 3 u.val:=by decide +kernel
private theorem o4:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 3 4 u.val:=by decide +kernel
private theorem o5:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 3 5 u.val:=by decide +kernel
private theorem o6:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 3 6 u.val:=by decide +kernel
private theorem o7:∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 3 7 u.val:=by decide +kernel
theorem all (z:Fin 8):∀ u:Fin 25,integer3 false 0 2048 RCoefficients0J0.data 3 z.val u.val:=Fin.cases o0 (fun z=>Fin.cases o1 (fun z=>Fin.cases o2 (fun z=>Fin.cases o3 (fun z=>Fin.cases o4 (fun z=>Fin.cases o5 (fun z=>Fin.cases o6 (fun z=>Fin.cases o7 (fun z=>Fin.elim0 z) z) z) z) z) z) z) z) z
end F5Caps2833.Occupancy.Grid.Table.RInteger0J0V3
end
