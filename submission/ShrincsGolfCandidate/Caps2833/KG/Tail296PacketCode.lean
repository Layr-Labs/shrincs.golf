import ShrincsGolfCandidate.Caps2833.KG.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KG.Tail296Packet
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option maxHeartbeats 600000

def seg137cWords : List (BitVec 32) := [0x04013503#32, 0x00a6bc23#32, 0x03813503#32, 0x00a6b823#32, 0x03013503#32, 0x00a6b423#32, 0x02813503#32, 0x00a6b023#32]
theorem seg137cAt : CodeAt keygenImage 0x137c#64 seg137cWords :=KG.Code.codeAt 223 seg137cWords (by decide) (by decide +kernel)
shrincs_block seg137cSym := symRun {noAlias:=true} seg137cWords 0x137c#64 9
abbrev seg137c (s : MachineState) := seg137cSym.res.toState s
theorem seg137c_steps (s : MachineState) (p : s.pc=0x137c#64) (valid : seg137cSym.res.obligs s) : Steps keygenImage s 8 8 (seg137c s) :=symRun_sound seg137cSym seg137cAt s p valid

def seg139cWords : List (BitVec 32) := [0x04813503#32, 0x00e50533#32, 0x02068693#32, 0x04a13423#32]
theorem seg139cAt : CodeAt keygenImage 0x139c#64 seg139cWords :=KG.Code.codeAt 231 seg139cWords (by decide) (by decide +kernel)
shrincs_block seg139cSym := symRun {noAlias:=true} seg139cWords 0x139c#64 5
abbrev seg139c (s : MachineState) := seg139cSym.res.toState s
theorem seg139c_steps (s : MachineState) (p : s.pc=0x139c#64) (valid : seg139cSym.res.obligs s) : Steps keygenImage s 4 4 (seg139c s) :=symRun_sound seg139cSym seg139cAt s p valid

def seg13acWords : List (BitVec 32) := [0xfaf69ee3#32]
theorem seg13acAt : CodeAt keygenImage 0x13ac#64 seg13acWords :=KG.Code.codeAt 235 seg13acWords (by decide) (by decide +kernel)
shrincs_block seg13acSym := symRun {noAlias:=true} seg13acWords 0x13ac#64 2
abbrev seg13ac (s : MachineState) := seg13acSym.res.toState s
theorem seg13ac_steps (s : MachineState) (p : s.pc=0x13ac#64) (valid : seg13acSym.res.obligs s) : Steps keygenImage s 1 1 (seg13ac s) :=symRun_sound seg13acSym seg13acAt s p valid
end ShrincsGolfCandidate.Caps2833.KG.Tail296Packet
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Tail44Packet
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option maxHeartbeats 600000

def seg120cWords : List (BitVec 32) := [0x04013503#32, 0x00a6bc23#32, 0x03813503#32, 0x00a6b823#32, 0x03013503#32, 0x00a6b423#32, 0x02813503#32, 0x00a6b023#32]
theorem seg120cAt : CodeAt keygenImage 0x120c#64 seg120cWords :=KG.Code.codeAt 131 seg120cWords (by decide) (by decide +kernel)
shrincs_block seg120cSym := symRun {noAlias:=true} seg120cWords 0x120c#64 9
abbrev seg120c (s : MachineState) := seg120cSym.res.toState s
theorem seg120c_steps (s : MachineState) (p : s.pc=0x120c#64) (valid : seg120cSym.res.obligs s) : Steps keygenImage s 8 8 (seg120c s) :=symRun_sound seg120cSym seg120cAt s p valid

def seg122cWords : List (BitVec 32) := [0x04813503#32, 0x00e50533#32, 0x02068693#32, 0x04a13423#32]
theorem seg122cAt : CodeAt keygenImage 0x122c#64 seg122cWords :=KG.Code.codeAt 139 seg122cWords (by decide) (by decide +kernel)
shrincs_block seg122cSym := symRun {noAlias:=true} seg122cWords 0x122c#64 5
abbrev seg122c (s : MachineState) := seg122cSym.res.toState s
theorem seg122c_steps (s : MachineState) (p : s.pc=0x122c#64) (valid : seg122cSym.res.obligs s) : Steps keygenImage s 4 4 (seg122c s) :=symRun_sound seg122cSym seg122cAt s p valid

def seg123cWords : List (BitVec 32) := [0xfaf69ee3#32]
theorem seg123cAt : CodeAt keygenImage 0x123c#64 seg123cWords :=KG.Code.codeAt 143 seg123cWords (by decide) (by decide +kernel)
shrincs_block seg123cSym := symRun {noAlias:=true} seg123cWords 0x123c#64 2
abbrev seg123c (s : MachineState) := seg123cSym.res.toState s
theorem seg123c_steps (s : MachineState) (p : s.pc=0x123c#64) (valid : seg123cSym.res.obligs s) : Steps keygenImage s 1 1 (seg123c s) :=symRun_sound seg123cSym seg123cAt s p valid
end ShrincsGolfCandidate.Caps2833.KG.Tail44Packet
end
