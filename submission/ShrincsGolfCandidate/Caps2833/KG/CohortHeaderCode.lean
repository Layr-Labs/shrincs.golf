import ShrincsGolfCandidate.Caps2833.KG.Code
import ShrincsGolfCandidate.F5_2871.Machine.RvTactic

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.KG.HeaderCode
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1114Words : List (BitVec 32) := [0x039c0533#32,0x01550533#32,0x04a13423#32,0x05213823#32,0x00003503#32,0x04a13c23#32,0x00803503#32,0x009c1693#32,0x06a13023#32,0x06013423#32,0x06013823#32,0x06013c23#32]
theorem b1114At : CodeAt keygenImage 0x1114#64 b1114Words :=
  Code.codeAt 69 b1114Words (by decide) (by decide +kernel)
shrincs_block b1114Sym := symRun {noAlias:=true} b1114Words 0x1114#64 13
abbrev b1114 (s : MachineState) := b1114Sym.res.toState s
theorem b1114_steps (s : MachineState) (p : s.pc=0x1114#64) (valid : b1114Sym.res.obligs s) :
    Steps keygenImage s 12 15 (b1114 s) :=
  symRun_sound b1114Sym b1114At s p valid

def b1144Words : List (BitVec 32) := [0x08013023#32,0x00160737#32]
theorem b1144At : CodeAt keygenImage 0x1144#64 b1144Words :=
  Code.codeAt 81 b1144Words (by decide) (by decide +kernel)
shrincs_block b1144Sym := symRun {noAlias:=true} b1144Words 0x1144#64 3
abbrev b1144 (s : MachineState) := b1144Sym.res.toState s
theorem b1144_steps (s : MachineState) (p : s.pc=0x1144#64) (valid : b1144Sym.res.obligs s) :
    Steps keygenImage s 2 2 (b1144 s) :=
  symRun_sound b1144Sym b1144At s p valid

def b11b4Words : List (BitVec 32) := [0x0050a537#32,0x02d5051b#32,0x01b13c23#32,0x00ad8533#32,0x04a13423#32,0x05213823#32,0x00003503#32,0x04a13c23#32,0x00803503#32,0x06a13023#32,0x06013423#32,0x06013823#32]
theorem b11b4At : CodeAt keygenImage 0x11b4#64 b11b4Words :=
  Code.codeAt 109 b11b4Words (by decide) (by decide +kernel)
shrincs_block b11b4Sym := symRun {noAlias:=true} b11b4Words 0x11b4#64 13
abbrev b11b4 (s : MachineState) := b11b4Sym.res.toState s
theorem b11b4_steps (s : MachineState) (p : s.pc=0x11b4#64) (valid : b11b4Sym.res.obligs s) :
    Steps keygenImage s 12 12 (b11b4 s) :=
  symRun_sound b11b4Sym b11b4At s p valid

def b11e4Words : List (BitVec 32) := [0x06013c23#32,0x08013023#32,0x001606b7#32,0x00001737#32,0x3006879b#32]
theorem b11e4At : CodeAt keygenImage 0x11e4#64 b11e4Words :=
  Code.codeAt 121 b11e4Words (by decide) (by decide +kernel)
shrincs_block b11e4Sym := symRun {noAlias:=true} b11e4Words 0x11e4#64 6
abbrev b11e4 (s : MachineState) := b11e4Sym.res.toState s
theorem b11e4_steps (s : MachineState) (p : s.pc=0x11e4#64) (valid : b11e4Sym.res.obligs s) :
    Steps keygenImage s 5 5 (b11e4 s) :=
  symRun_sound b11e4Sym b11e4At s p valid

def b1258Words : List (BitVec 32) := [0x00000c13#32,0x00102cb7#32,0x00522d37#32,0x00001db7#32,0x00162537#32,0x0405041b#32,0x01800b13#32,0x42048b9b#32,0x00700493#32]
theorem b1258At : CodeAt keygenImage 0x1258#64 b1258Words :=
  Code.codeAt 150 b1258Words (by decide) (by decide +kernel)
shrincs_block b1258Sym := symRun {noAlias:=true} b1258Words 0x1258#64 10
abbrev b1258 (s : MachineState) := b1258Sym.res.toState s
theorem b1258_steps (s : MachineState) (p : s.pc=0x1258#64) (valid : b1258Sym.res.obligs s) :
    Steps keygenImage s 9 9 (b1258 s) :=
  symRun_sound b1258Sym b1258At s p valid
def b127cWords : List (BitVec 32) := [0x039c0533#32,0x01550533#32,0x01a50533#32,0x04a13423#32,0x05213823#32,0x00003503#32,0x04a13c23#32,0x00803503#32,0x009c1693#32,0x06a13023#32,0x06013423#32,0x06013823#32]
theorem b127cAt : CodeAt keygenImage 0x127c#64 b127cWords :=
  Code.codeAt 159 b127cWords (by decide) (by decide +kernel)
shrincs_block b127cSym := symRun {noAlias:=true} b127cWords 0x127c#64 13
abbrev b127c (s : MachineState) := b127cSym.res.toState s
theorem b127c_steps (s : MachineState) (p : s.pc=0x127c#64) (valid : b127cSym.res.obligs s) :
    Steps keygenImage s 12 15 (b127c s) :=
  symRun_sound b127cSym b127cAt s p valid

def b12acWords : List (BitVec 32) := [0x06013c23#32,0x08013023#32,0x00160737#32]
theorem b12acAt : CodeAt keygenImage 0x12ac#64 b12acWords :=
  Code.codeAt 171 b12acWords (by decide) (by decide +kernel)
shrincs_block b12acSym := symRun {noAlias:=true} b12acWords 0x12ac#64 4
abbrev b12ac (s : MachineState) := b12acSym.res.toState s
theorem b12ac_steps (s : MachineState) (p : s.pc=0x12ac#64) (valid : b12acSym.res.obligs s) :
    Steps keygenImage s 3 3 (b12ac s) :=
  symRun_sound b12acSym b12acAt s p valid

def b1320Words : List (BitVec 32) := [0x00c30537#32,0x02d5051b#32,0x01813c83#32,0x00ac8533#32,0x04a13423#32,0x05213823#32,0x00003503#32,0x04a13c23#32,0x00803503#32,0x06a13023#32,0x06013423#32,0x06013823#32]
theorem b1320At : CodeAt keygenImage 0x1320#64 b1320Words :=
  Code.codeAt 200 b1320Words (by decide) (by decide +kernel)
shrincs_block b1320Sym := symRun {noAlias:=true} b1320Words 0x1320#64 13
abbrev b1320 (s : MachineState) := b1320Sym.res.toState s
theorem b1320_steps (s : MachineState) (p : s.pc=0x1320#64) (valid : b1320Sym.res.obligs s) :
    Steps keygenImage s 12 12 (b1320 s) :=
  symRun_sound b1320Sym b1320At s p valid

def b1350Words : List (BitVec 32) := [0x06013c23#32,0x08013023#32,0x001606b7#32,0x00001737#32,0x00161537#32,0x2c05079b#32]
theorem b1350At : CodeAt keygenImage 0x1350#64 b1350Words :=
  Code.codeAt 212 b1350Words (by decide) (by decide +kernel)
shrincs_block b1350Sym := symRun {noAlias:=true} b1350Words 0x1350#64 7
abbrev b1350 (s : MachineState) := b1350Sym.res.toState s
theorem b1350_steps (s : MachineState) (p : s.pc=0x1350#64) (valid : b1350Sym.res.obligs s) :
    Steps keygenImage s 6 6 (b1350 s) :=
  symRun_sound b1350Sym b1350At s p valid


end ShrincsGolfCandidate.Caps2833.KG.HeaderCode
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.CohortBlock
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1194Words : List (BitVec 32) := [0x03668633#32,0x00960633#32,0x00160537#32,0x20000593#32,0x00000097#32,0x7ec080e7#32]
theorem b1194At : CodeAt keygenImage 0x1194#64 b1194Words :=
  Code.codeAt 101 b1194Words (by decide) (by decide +kernel)
shrincs_block b1194Sym := symRun {noAlias:=true} b1194Words 0x1194#64 7
abbrev b1194 (s : MachineState) := b1194Sym.res.toState s
theorem b1194_steps (s : MachineState) (p : s.pc=0x1194#64) (valid : b1194Sym.res.obligs s) :
    Steps keygenImage s 6 9 (b1194 s) :=
  symRun_sound b1194Sym b1194At s p valid

def b1240Words : List (BitVec 32) := [0x00160537#32,0x02c00593#32,0x0022f637#32,0x0022f4b7#32,0x00000097#32,0x740080e7#32]
theorem b1240At : CodeAt keygenImage 0x1240#64 b1240Words :=
  Code.codeAt 144 b1240Words (by decide) (by decide +kernel)
shrincs_block b1240Sym := symRun {noAlias:=true} b1240Words 0x1240#64 7
abbrev b1240 (s : MachineState) := b1240Sym.res.toState s
theorem b1240_steps (s : MachineState) (p : s.pc=0x1240#64) (valid : b1240Sym.res.obligs s) :
    Steps keygenImage s 6 6 (b1240 s) :=
  symRun_sound b1240Sym b1240At s p valid

def b1300Words : List (BitVec 32) := [0x03668633#32,0x01760633#32,0x00160537#32,0x20000593#32,0x00000097#32,0x680080e7#32]
theorem b1300At : CodeAt keygenImage 0x1300#64 b1300Words :=
  Code.codeAt 192 b1300Words (by decide) (by decide +kernel)
shrincs_block b1300Sym := symRun {noAlias:=true} b1300Words 0x1300#64 7
abbrev b1300 (s : MachineState) := b1300Sym.res.toState s
theorem b1300_steps (s : MachineState) (p : s.pc=0x1300#64) (valid : b1300Sym.res.obligs s) :
    Steps keygenImage s 6 9 (b1300 s) :=
  symRun_sound b1300Sym b1300At s p valid

def b13b0Words : List (BitVec 32) := [0x00244537#32,0x4205061b#32,0x00160537#32,0x12800593#32,0x00000097#32,0x5d0080e7#32]
theorem b13b0At : CodeAt keygenImage 0x13b0#64 b13b0Words :=
  Code.codeAt 236 b13b0Words (by decide) (by decide +kernel)
shrincs_block b13b0Sym := symRun {noAlias:=true} b13b0Words 0x13b0#64 7
abbrev b13b0 (s : MachineState) := b13b0Sym.res.toState s
theorem b13b0_steps (s : MachineState) (p : s.pc=0x13b0#64) (valid : b13b0Sym.res.obligs s) :
    Steps keygenImage s 6 6 (b13b0 s) :=
  symRun_sound b13b0Sym b13b0At s p valid

def b11acWords : List (BitVec 32) := [0x001c0c13#32,0xf77c12e3#32]
theorem b11acAt : CodeAt keygenImage 0x11ac#64 b11acWords :=
  Code.codeAt 107 b11acWords (by decide) (by decide +kernel)
shrincs_block b11acSym := symRun {noAlias:=true} b11acWords 0x11ac#64 3
abbrev b11ac (s : MachineState) := b11acSym.res.toState s
theorem b11ac_steps (s : MachineState) (p : s.pc=0x11ac#64) (valid : b11acSym.res.obligs s) :
    Steps keygenImage s 2 2 (b11ac s) :=
  symRun_sound b11acSym b11acAt s p valid

def b1318Words : List (BitVec 32) := [0x001c0c13#32,0xf69c10e3#32]
theorem b1318At : CodeAt keygenImage 0x1318#64 b1318Words :=
  Code.codeAt 198 b1318Words (by decide) (by decide +kernel)
shrincs_block b1318Sym := symRun {noAlias:=true} b1318Words 0x1318#64 3
abbrev b1318 (s : MachineState) := b1318Sym.res.toState s
theorem b1318_steps (s : MachineState) (p : s.pc=0x1318#64) (valid : b1318Sym.res.obligs s) :
    Steps keygenImage s 2 2 (b1318 s) :=
  symRun_sound b1318Sym b1318At s p valid
end ShrincsGolfCandidate.Caps2833.KG.CohortBlock
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.DeepPacket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option maxHeartbeats 600000

def seg1160Words : List (BitVec 32) := [0x04013503#32, 0x00a73c23#32, 0x03813503#32, 0x00a73823#32, 0x03013503#32, 0x00a73423#32, 0x02813503#32, 0x00a73023#32]
theorem seg1160At : CodeAt keygenImage 0x1160#64 seg1160Words :=KG.Code.codeAt 88 seg1160Words (by decide) (by decide +kernel)
shrincs_block seg1160Sym := symRun {noAlias:=true} seg1160Words 0x1160#64 9
abbrev seg1160 (s : MachineState) := seg1160Sym.res.toState s
theorem seg1160_steps (s : MachineState) (p : s.pc=0x1160#64) (valid : seg1160Sym.res.obligs s) : Steps keygenImage s 8 8 (seg1160 s) :=symRun_sound seg1160Sym seg1160At s p valid

def seg1180Words : List (BitVec 32) := [0x04813503#32, 0x01a50533#32, 0x02070713#32, 0x04a13423#32]
theorem seg1180At : CodeAt keygenImage 0x1180#64 seg1180Words :=KG.Code.codeAt 96 seg1180Words (by decide) (by decide +kernel)
shrincs_block seg1180Sym := symRun {noAlias:=true} seg1180Words 0x1180#64 5
abbrev seg1180 (s : MachineState) := seg1180Sym.res.toState s
theorem seg1180_steps (s : MachineState) (p : s.pc=0x1180#64) (valid : seg1180Sym.res.obligs s) : Steps keygenImage s 4 4 (seg1180 s) :=symRun_sound seg1180Sym seg1180At s p valid

def seg1190Words : List (BitVec 32) := [0xfa871ee3#32]
theorem seg1190At : CodeAt keygenImage 0x1190#64 seg1190Words :=KG.Code.codeAt 100 seg1190Words (by decide) (by decide +kernel)
shrincs_block seg1190Sym := symRun {noAlias:=true} seg1190Words 0x1190#64 2
abbrev seg1190 (s : MachineState) := seg1190Sym.res.toState s
theorem seg1190_steps (s : MachineState) (p : s.pc=0x1190#64) (valid : seg1190Sym.res.obligs s) : Steps keygenImage s 1 1 (seg1190 s) :=symRun_sound seg1190Sym seg1190At s p valid
end ShrincsGolfCandidate.Caps2833.KG.DeepPacket
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.DepositBlock
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1518Words : List (BitVec 32) := [0x04013503#32,0x03813583#32,0x03013603#32,0x02813283#32,0x00a9bc23#32,0x00b9b823#32,0x00c9b423#32,0x0059b023#32,0x020f1513#32,0x02055513#32,0x03050533#32,0x01150533#32]
theorem b1518At : CodeAt keygenImage 0x1518#64 b1518Words :=
  Code.codeAt 326 b1518Words (by decide) (by decide +kernel)
shrincs_block b1518Sym := symRun {noAlias:=true} b1518Words 0x1518#64 13
abbrev b1518 (s : MachineState) := b1518Sym.res.toState s
theorem b1518_steps (s : MachineState) (p : s.pc=0x1518#64) (valid : b1518Sym.res.obligs s) :
    Steps keygenImage s 12 15 (b1518 s) :=
  symRun_sound b1518Sym b1518At s p valid

def b1548Words : List (BitVec 32) := [0x0089b583#32,0x0009b603#32,0x0109b283#32,0x0189b403#32,0x01059593#32,0x0105d593#32,0x0262f2b3#32,0x02647433#32,0x02740433#32,0x005402b3#32,0x0262f2b3#32,0x00c53023#32]
theorem b1548At : CodeAt keygenImage 0x1548#64 b1548Words :=
  Code.codeAt 338 b1548Words (by decide) (by decide +kernel)
shrincs_block b1548Sym := symRun {noAlias:=true} b1548Words 0x1548#64 13
abbrev b1548 (s : MachineState) := b1548Sym.res.toState s
theorem b1548_steps (s : MachineState) (p : s.pc=0x1548#64) (valid : b1548Sym.res.obligs s) :
    Steps keygenImage s 12 24 (b1548 s) :=
  symRun_sound b1548Sym b1548At s p valid

def b1578Words : List (BitVec 32) := [0x00b53423#32,0x00553823#32,0x002a0a13#32,0x001f0f13#32,0xffff8f93#32,0x01ca8ab3#32,0xf00f94e3#32]
theorem b1578At : CodeAt keygenImage 0x1578#64 b1578Words :=
  Code.codeAt 350 b1578Words (by decide) (by decide +kernel)
shrincs_block b1578Sym := symRun {noAlias:=true} b1578Words 0x1578#64 8
abbrev b1578 (s : MachineState) := b1578Sym.res.toState s
theorem b1578_steps (s : MachineState) (p : s.pc=0x1578#64) (valid : b1578Sym.res.obligs s) :
    Steps keygenImage s 7 7 (b1578 s) :=
  symRun_sound b1578Sym b1578At s p valid


end ShrincsGolfCandidate.Caps2833.KG.DepositBlock
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.LeafCallBlock
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b13c8Words : List (BitVec 32) := [0x00000a93#32,0x01800413#32,0x000204b7#32,0x13e00b13#32,0x02013c03#32]
theorem b13c8At : CodeAt keygenImage 0x13c8#64 b13c8Words :=
  Code.codeAt 242 b13c8Words (by decide) (by decide +kernel)
shrincs_block b13c8Sym := symRun {noAlias:=true} b13c8Words 0x13c8#64 6
abbrev b13c8 (s : MachineState) := b13c8Sym.res.toState s
theorem b13c8_steps (s : MachineState) (p : s.pc=0x13c8#64) (valid : b13c8Sym.res.obligs s) :
    Steps keygenImage s 5 5 (b13c8 s) :=
  symRun_sound b13c8Sym b13c8At s p valid

def b13dcWords : List (BitVec 32) := [0x07cab513#32,0x00154593#32,0xfff50513#32,0xec257513#32,0x00aa8533#32,0x2005051b#32,0x02850533#32,0x00950bb3#32,0x04810513#32,0x000a0613#32,0x000a8693#32,0x00090713#32]
theorem b13dcAt : CodeAt keygenImage 0x13dc#64 b13dcWords :=
  Code.codeAt 247 b13dcWords (by decide) (by decide +kernel)
shrincs_block b13dcSym := symRun {noAlias:=true} b13dcWords 0x13dc#64 13
abbrev b13dc (s : MachineState) := b13dcSym.res.toState s
theorem b13dc_steps (s : MachineState) (p : s.pc=0x13dc#64) (valid : b13dcSym.res.obligs s) :
    Steps keygenImage s 12 15 (b13dc s) :=
  symRun_sound b13dcSym b13dcAt s p valid

def b140cWords : List (BitVec 32) := [0x000c0793#32,0x00000813#32,0x00000893#32,0x00000097#32,0x258080e7#32]
theorem b140cAt : CodeAt keygenImage 0x140c#64 b140cWords :=
  Code.codeAt 259 b140cWords (by decide) (by decide +kernel)
shrincs_block b140cSym := symRun {noAlias:=true} b140cWords 0x140c#64 6
abbrev b140c (s : MachineState) := b140cSym.res.toState s
theorem b140c_steps (s : MachineState) (p : s.pc=0x140c#64) (valid : b140cSym.res.obligs s) :
    Steps keygenImage s 5 5 (b140c s) :=
  symRun_sound b140cSym b140cAt s p valid
def b1420Words : List (BitVec 32) := [0x05813503#32,0x00abb823#32,0x05013503#32,0x00abb423#32,0x04813503#32,0x001a8a9b#32,0x00abb023#32,0xfb6a90e3#32]
theorem b1420At : CodeAt keygenImage 0x1420#64 b1420Words :=
  Code.codeAt 264 b1420Words (by decide) (by decide +kernel)
shrincs_block b1420Sym := symRun {noAlias:=true} b1420Words 0x1420#64 9
abbrev b1420 (s : MachineState) := b1420Sym.res.toState s
theorem b1420_steps (s : MachineState) (p : s.pc=0x1420#64) (valid : b1420Sym.res.obligs s) :
    Steps keygenImage s 8 8 (b1420 s) :=
  symRun_sound b1420Sym b1420At s p valid

def b1440Words : List (BitVec 32) := [0x000016b7#32,0x02068b9b#32,0x017c8bb3#32,0x00800713#32,0x00100793#32,0x01800813#32,0x000208b7#32,0x00009537#32,0xcef5031b#32,0x00005537#32,0x6b15039b#32,0x00010e37#32]
theorem b1440At : CodeAt keygenImage 0x1440#64 b1440Words :=
  Code.codeAt 272 b1440Words (by decide) (by decide +kernel)
shrincs_block b1440Sym := symRun {noAlias:=true} b1440Words 0x1440#64 13
abbrev b1440 (s : MachineState) := b1440Sym.res.toState s
theorem b1440_steps (s : MachineState) (p : s.pc=0x1440#64) (valid : b1440Sym.res.obligs s) :
    Steps keygenImage s 12 12 (b1440 s) :=
  symRun_sound b1440Sym b1440At s p valid

def b1470Words : List (BitVec 32) := [0x00800513#32]
theorem b1470At : CodeAt keygenImage 0x1470#64 b1470Words :=
  Code.codeAt 284 b1470Words (by decide) (by decide +kernel)
shrincs_block b1470Sym := symRun {noAlias:=true} b1470Words 0x1470#64 2
abbrev b1470 (s : MachineState) := b1470Sym.res.toState s
theorem b1470_steps (s : MachineState) (p : s.pc=0x1470#64) (valid : b1470Sym.res.obligs s) :
    Steps keygenImage s 1 1 (b1470 s) :=
  symRun_sound b1470Sym b1470At s p valid

def b1474Words : List (BitVec 32) := [0x00050e93#32,0x00a79f3b#32,0x00e51663#32]
theorem b1474At : CodeAt keygenImage 0x1474#64 b1474Words :=
  Code.codeAt 285 b1474Words (by decide) (by decide +kernel)
shrincs_block b1474Sym := symRun {noAlias:=true} b1474Words 0x1474#64 4
abbrev b1474 (s : MachineState) := b1474Sym.res.toState s
theorem b1474_steps (s : MachineState) (p : s.pc=0x1474#64) (valid : b1474Sym.res.obligs s) :
    Steps keygenImage s 3 3 (b1474 s) :=
  symRun_sound b1474Sym b1474At s p valid

def b1480Words : List (BitVec 32) := [0x03e00f93#32,0x00c0006f#32]
theorem b1480At : CodeAt keygenImage 0x1480#64 b1480Words :=
  Code.codeAt 288 b1480Words (by decide) (by decide +kernel)
shrincs_block b1480Sym := symRun {noAlias:=true} b1480Words 0x1480#64 3
abbrev b1480 (s : MachineState) := b1480Sym.res.toState s
theorem b1480_steps (s : MachineState) (p : s.pc=0x1480#64) (valid : b1480Sym.res.obligs s) :
    Steps keygenImage s 2 2 (b1480 s) :=
  symRun_sound b1480Sym b1480At s p valid

def b1488Words : List (BitVec 32) := [0x020f1513#32,0x02055f93#32]
theorem b1488At : CodeAt keygenImage 0x1488#64 b1488Words :=
  Code.codeAt 290 b1488Words (by decide) (by decide +kernel)
shrincs_block b1488Sym := symRun {noAlias:=true} b1488Words 0x1488#64 3
abbrev b1488 (s : MachineState) := b1488Sym.res.toState s
theorem b1488_steps (s : MachineState) (p : s.pc=0x1488#64) (valid : b1488Sym.res.obligs s) :
    Steps keygenImage s 2 2 (b1488 s) :=
  symRun_sound b1488Sym b1488At s p valid

def b1490Words : List (BitVec 32) := [0x001f1a13#32,0x000b8a93#32]
theorem b1490At : CodeAt keygenImage 0x1490#64 b1490Words :=
  Code.codeAt 292 b1490Words (by decide) (by decide +kernel)
shrincs_block b1490Sym := symRun {noAlias:=true} b1490Words 0x1490#64 3
abbrev b1490 (s : MachineState) := b1490Sym.res.toState s
theorem b1490_steps (s : MachineState) (p : s.pc=0x1490#64) (valid : b1490Sym.res.obligs s) :
    Steps keygenImage s 2 2 (b1490 s) :=
  symRun_sound b1490Sym b1490At s p valid

def b1594Words : List (BitVec 32) := [0xfffe8513#32,0x00db8bb3#32,0xec0e9ce3#32]
theorem b1594At : CodeAt keygenImage 0x1594#64 b1594Words :=
  Code.codeAt 357 b1594Words (by decide) (by decide +kernel)
shrincs_block b1594Sym := symRun {noAlias:=true} b1594Words 0x1594#64 4
abbrev b1594 (s : MachineState) := b1594Sym.res.toState s
theorem b1594_steps (s : MachineState) (p : s.pc=0x1594#64) (valid : b1594Sym.res.obligs s) :
    Steps keygenImage s 3 3 (b1594 s) :=
  symRun_sound b1594Sym b1594At s p valid

end ShrincsGolfCandidate.Caps2833.KG.LeafCallBlock
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.MergeBlock
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1498Words : List (BitVec 32) := [0x020a1513#32,0x02055513#32,0x03050533#32,0x01150533#32,0x001a0593#32,0x02059593#32,0x0205d593#32,0x030585b3#32,0x011585b3#32,0x00053603#32,0x00853283#32,0x01053503#32]
theorem b1498At : CodeAt keygenImage 0x1498#64 b1498Words :=
  Code.codeAt 294 b1498Words (by decide) (by decide +kernel)
shrincs_block b1498Sym := symRun {noAlias:=true} b1498Words 0x1498#64 13
abbrev b1498 (s : MachineState) := b1498Sym.res.toState s
theorem b1498_steps (s : MachineState) (p : s.pc=0x1498#64) (valid : b1498Sym.res.obligs s) :
    Steps keygenImage s 12 18 (b1498 s) :=
  symRun_sound b1498Sym b1498At s p valid

def b14c8Words : List (BitVec 32) := [0x0005b403#32,0x0085b483#32,0x0105b583#32,0x05513423#32,0x05213823#32,0x04c13c23#32,0x03051513#32,0x00556533#32,0x06a13023#32,0x06813423#32,0x03059593#32,0x0095e5b3#32]
theorem b14c8At : CodeAt keygenImage 0x14c8#64 b14c8Words :=
  Code.codeAt 306 b14c8Words (by decide) (by decide +kernel)
shrincs_block b14c8Sym := symRun {noAlias:=true} b14c8Words 0x14c8#64 13
abbrev b14c8 (s : MachineState) := b14c8Sym.res.toState s
theorem b14c8_steps (s : MachineState) (p : s.pc=0x14c8#64) (valid : b14c8Sym.res.obligs s) :
    Steps keygenImage s 12 12 (b14c8 s) :=
  symRun_sound b14c8Sym b14c8At s p valid

def b14f8Words : List (BitVec 32) := [0x06b13823#32,0x06013c23#32,0x08013023#32,0x04810513#32,0x04000593#32,0x02810613#32,0x00000293#32]
theorem b14f8At : CodeAt keygenImage 0x14f8#64 b14f8Words :=
  Code.codeAt 318 b14f8Words (by decide) (by decide +kernel)
shrincs_block b14f8Sym := symRun {noAlias:=true} b14f8Words 0x14f8#64 8
abbrev b14f8 (s : MachineState) := b14f8Sym.res.toState s
theorem b14f8_steps (s : MachineState) (p : s.pc=0x14f8#64) (valid : b14f8Sym.res.obligs s) :
    Steps keygenImage s 7 7 (b14f8 s) :=
  symRun_sound b14f8Sym b14f8At s p valid
def b1514Words : List (BitVec 32) := [0x00000073#32]
theorem b1514At : CodeAt keygenImage 0x1514#64 b1514Words :=
  Code.codeAt 325 b1514Words (by decide) (by decide +kernel)
theorem b1514_fetch (s : MachineState) (p : s.pc=0x1514#64) :
    fetch keygenImage s=some (.base .ECALL) := (CodeAt.fetch b1514At s p).trans rfl

end ShrincsGolfCandidate.Caps2833.KG.MergeBlock
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1094Words : List (BitVec 32) := [0xf1010113#32,0x0e113423#32,0x0e813023#32,0x0c913c23#32,0x0d213823#32,0x0d313423#32,0x0d413023#32,0x0b513c23#32,0x0b613823#32,0x0b713423#32,0x0b813023#32,0x09913c23#32]
theorem b1094At : CodeAt keygenImage 0x1094#64 b1094Words :=
  Code.codeAt 37 b1094Words (by decide) (by decide +kernel)
shrincs_block b1094Sym := symRun {noAlias:=true} b1094Words 0x1094#64 13
abbrev b1094 (s : MachineState) := b1094Sym.res.toState s
theorem b1094_steps (s : MachineState) (p : s.pc=0x1094#64) (valid : b1094Sym.res.obligs s) :
    Steps keygenImage s 12 12 (b1094 s) :=
  symRun_sound b1094Sym b1094At s p valid

def b10c4Words : List (BitVec 32) := [0x09a13823#32,0x09b13423#32,0x02e13023#32,0x00068913#32,0x00060a13#32,0x00b13823#32,0x00050993#32,0x00000c13#32,0x02061513#32,0x02055593#32,0x00b13423#32,0x01855d93#32]
theorem b10c4At : CodeAt keygenImage 0x10c4#64 b10c4Words :=
  Code.codeAt 49 b10c4Words (by decide) (by decide +kernel)
shrincs_block b10c4Sym := symRun {noAlias:=true} b10c4Words 0x10c4#64 13
abbrev b10c4 (s : MachineState) := b10c4Sym.res.toState s
theorem b10c4_steps (s : MachineState) (p : s.pc=0x10c4#64) (valid : b10c4Sym.res.obligs s) :
    Steps keygenImage s 12 12 (b10c4 s) :=
  symRun_sound b10c4Sym b10c4At s p valid

def b10f4Words : List (BitVec 32) := [0x02dd8a93#32,0x00102cb7#32,0x00001d37#32,0x00162537#32,0x0405041b#32,0x01800b13#32,0x002204b7#32,0x00500b93#32]
theorem b10f4At : CodeAt keygenImage 0x10f4#64 b10f4Words :=
  Code.codeAt 61 b10f4Words (by decide) (by decide +kernel)
shrincs_block b10f4Sym := symRun {noAlias:=true} b10f4Words 0x10f4#64 9
abbrev b10f4 (s : MachineState) := b10f4Sym.res.toState s
theorem b10f4_steps (s : MachineState) (p : s.pc=0x10f4#64) (valid : b10f4Sym.res.obligs s) :
    Steps keygenImage s 8 8 (b10f4 s) :=
  symRun_sound b10f4Sym b10f4At s p valid

def b1114Words : List (BitVec 32) := [0x039c0533#32,0x01550533#32,0x04a13423#32,0x05213823#32,0x00003503#32,0x04a13c23#32,0x00803503#32,0x009c1693#32,0x06a13023#32,0x06013423#32,0x06013823#32,0x06013c23#32]
theorem b1114At : CodeAt keygenImage 0x1114#64 b1114Words :=
  Code.codeAt 69 b1114Words (by decide) (by decide +kernel)
shrincs_block b1114Sym := symRun {noAlias:=true} b1114Words 0x1114#64 13
abbrev b1114 (s : MachineState) := b1114Sym.res.toState s
theorem b1114_steps (s : MachineState) (p : s.pc=0x1114#64) (valid : b1114Sym.res.obligs s) :
    Steps keygenImage s 12 15 (b1114 s) :=
  symRun_sound b1114Sym b1114At s p valid

def b1144Words : List (BitVec 32) := [0x08013023#32,0x00160737#32]
theorem b1144At : CodeAt keygenImage 0x1144#64 b1144Words :=
  Code.codeAt 81 b1144Words (by decide) (by decide +kernel)
shrincs_block b1144Sym := symRun {noAlias:=true} b1144Words 0x1144#64 3
abbrev b1144 (s : MachineState) := b1144Sym.res.toState s
theorem b1144_steps (s : MachineState) (p : s.pc=0x1144#64) (valid : b1144Sym.res.obligs s) :
    Steps keygenImage s 2 2 (b1144 s) :=
  symRun_sound b1144Sym b1144At s p valid

def b114cWords : List (BitVec 32) := [0x04810513#32,0x04000593#32,0x02810613#32,0x00000293#32]
theorem b114cAt : CodeAt keygenImage 0x114c#64 b114cWords :=
  Code.codeAt 83 b114cWords (by decide) (by decide +kernel)
shrincs_block b114cSym := symRun {noAlias:=true} b114cWords 0x114c#64 5
abbrev b114c (s : MachineState) := b114cSym.res.toState s
theorem b114c_steps (s : MachineState) (p : s.pc=0x114c#64) (valid : b114cSym.res.obligs s) :
    Steps keygenImage s 4 4 (b114c s) :=
  symRun_sound b114cSym b114cAt s p valid

def b115cWords : List (BitVec 32) := [0x00000073#32]
theorem b115cAt : CodeAt keygenImage 0x115c#64 b115cWords :=
  Code.codeAt 87 b115cWords (by decide) (by decide +kernel)
theorem b115c_fetch (s : MachineState) (p : s.pc=0x115c#64) :
    fetch keygenImage s=some (.base .ECALL) := (CodeAt.fetch b115cAt s p).trans rfl

def b1160Words : List (BitVec 32) := [0x04013503#32,0x00a73c23#32,0x03813503#32,0x00a73823#32,0x03013503#32,0x00a73423#32,0x02813503#32,0x00a73023#32]
theorem b1160At : CodeAt keygenImage 0x1160#64 b1160Words :=
  Code.codeAt 88 b1160Words (by decide) (by decide +kernel)
shrincs_block b1160Sym := symRun {noAlias:=true} b1160Words 0x1160#64 9
abbrev b1160 (s : MachineState) := b1160Sym.res.toState s
theorem b1160_steps (s : MachineState) (p : s.pc=0x1160#64) (valid : b1160Sym.res.obligs s) :
    Steps keygenImage s 8 8 (b1160 s) :=
  symRun_sound b1160Sym b1160At s p valid

def b1180Words : List (BitVec 32) := [0x04813503#32,0x01a50533#32,0x02070713#32,0x04a13423#32]
theorem b1180At : CodeAt keygenImage 0x1180#64 b1180Words :=
  Code.codeAt 96 b1180Words (by decide) (by decide +kernel)
shrincs_block b1180Sym := symRun {noAlias:=true} b1180Words 0x1180#64 5
abbrev b1180 (s : MachineState) := b1180Sym.res.toState s
theorem b1180_steps (s : MachineState) (p : s.pc=0x1180#64) (valid : b1180Sym.res.obligs s) :
    Steps keygenImage s 4 4 (b1180 s) :=
  symRun_sound b1180Sym b1180At s p valid

def b1190Words : List (BitVec 32) := [0xfa871ee3#32]
theorem b1190At : CodeAt keygenImage 0x1190#64 b1190Words :=
  Code.codeAt 100 b1190Words (by decide) (by decide +kernel)
shrincs_block b1190Sym := symRun {noAlias:=true} b1190Words 0x1190#64 2
abbrev b1190 (s : MachineState) := b1190Sym.res.toState s
theorem b1190_steps (s : MachineState) (p : s.pc=0x1190#64) (valid : b1190Sym.res.obligs s) :
    Steps keygenImage s 1 1 (b1190 s) :=
  symRun_sound b1190Sym b1190At s p valid
#print axioms b1094_steps
end ShrincsGolfCandidate.Caps2833.KG.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1194Words : List (BitVec 32) := [0x03668633#32,0x00960633#32,0x00160537#32,0x20000593#32,0x00000097#32,0x7ec080e7#32]
theorem b1194At : CodeAt keygenImage 0x1194#64 b1194Words :=
  Code.codeAt 101 b1194Words (by decide) (by decide +kernel)
shrincs_block b1194Sym := symRun {noAlias:=true} b1194Words 0x1194#64 7
abbrev b1194 (s : MachineState) := b1194Sym.res.toState s
theorem b1194_steps (s : MachineState) (p : s.pc=0x1194#64) (valid : b1194Sym.res.obligs s) :
    Steps keygenImage s 6 9 (b1194 s) :=
  symRun_sound b1194Sym b1194At s p valid

def b11acWords : List (BitVec 32) := [0x001c0c13#32,0xf77c12e3#32]
theorem b11acAt : CodeAt keygenImage 0x11ac#64 b11acWords :=
  Code.codeAt 107 b11acWords (by decide) (by decide +kernel)
shrincs_block b11acSym := symRun {noAlias:=true} b11acWords 0x11ac#64 3
abbrev b11ac (s : MachineState) := b11acSym.res.toState s
theorem b11ac_steps (s : MachineState) (p : s.pc=0x11ac#64) (valid : b11acSym.res.obligs s) :
    Steps keygenImage s 2 2 (b11ac s) :=
  symRun_sound b11acSym b11acAt s p valid

def b11b4Words : List (BitVec 32) := [0x0050a537#32,0x02d5051b#32,0x01b13c23#32,0x00ad8533#32,0x04a13423#32,0x05213823#32,0x00003503#32,0x04a13c23#32,0x00803503#32,0x06a13023#32,0x06013423#32,0x06013823#32]
theorem b11b4At : CodeAt keygenImage 0x11b4#64 b11b4Words :=
  Code.codeAt 109 b11b4Words (by decide) (by decide +kernel)
shrincs_block b11b4Sym := symRun {noAlias:=true} b11b4Words 0x11b4#64 13
abbrev b11b4 (s : MachineState) := b11b4Sym.res.toState s
theorem b11b4_steps (s : MachineState) (p : s.pc=0x11b4#64) (valid : b11b4Sym.res.obligs s) :
    Steps keygenImage s 12 12 (b11b4 s) :=
  symRun_sound b11b4Sym b11b4At s p valid

def b11e4Words : List (BitVec 32) := [0x06013c23#32,0x08013023#32,0x001606b7#32,0x00001737#32,0x3006879b#32]
theorem b11e4At : CodeAt keygenImage 0x11e4#64 b11e4Words :=
  Code.codeAt 121 b11e4Words (by decide) (by decide +kernel)
shrincs_block b11e4Sym := symRun {noAlias:=true} b11e4Words 0x11e4#64 6
abbrev b11e4 (s : MachineState) := b11e4Sym.res.toState s
theorem b11e4_steps (s : MachineState) (p : s.pc=0x11e4#64) (valid : b11e4Sym.res.obligs s) :
    Steps keygenImage s 5 5 (b11e4 s) :=
  symRun_sound b11e4Sym b11e4At s p valid

def b11f8Words : List (BitVec 32) := [0x04810513#32,0x04000593#32,0x02810613#32,0x00000293#32]
theorem b11f8At : CodeAt keygenImage 0x11f8#64 b11f8Words :=
  Code.codeAt 126 b11f8Words (by decide) (by decide +kernel)
shrincs_block b11f8Sym := symRun {noAlias:=true} b11f8Words 0x11f8#64 5
abbrev b11f8 (s : MachineState) := b11f8Sym.res.toState s
theorem b11f8_steps (s : MachineState) (p : s.pc=0x11f8#64) (valid : b11f8Sym.res.obligs s) :
    Steps keygenImage s 4 4 (b11f8 s) :=
  symRun_sound b11f8Sym b11f8At s p valid

def b1208Words : List (BitVec 32) := [0x00000073#32]
theorem b1208At : CodeAt keygenImage 0x1208#64 b1208Words :=
  Code.codeAt 130 b1208Words (by decide) (by decide +kernel)
theorem b1208_fetch (s : MachineState) (p : s.pc=0x1208#64) :
    fetch keygenImage s=some (.base .ECALL) := (CodeAt.fetch b1208At s p).trans rfl

def b120cWords : List (BitVec 32) := [0x04013503#32,0x00a6bc23#32,0x03813503#32,0x00a6b823#32,0x03013503#32,0x00a6b423#32,0x02813503#32,0x00a6b023#32,0x04813503#32,0x00e50533#32,0x02068693#32,0x04a13423#32]
theorem b120cAt : CodeAt keygenImage 0x120c#64 b120cWords :=
  Code.codeAt 131 b120cWords (by decide) (by decide +kernel)
shrincs_block b120cSym := symRun {noAlias:=true} b120cWords 0x120c#64 13
abbrev b120c (s : MachineState) := b120cSym.res.toState s
theorem b120c_steps (s : MachineState) (p : s.pc=0x120c#64) (valid : b120cSym.res.obligs s) :
    Steps keygenImage s 12 12 (b120c s) :=
  symRun_sound b120cSym b120cAt s p valid

def b123cWords : List (BitVec 32) := [0xfaf69ee3#32]
theorem b123cAt : CodeAt keygenImage 0x123c#64 b123cWords :=
  Code.codeAt 143 b123cWords (by decide) (by decide +kernel)
shrincs_block b123cSym := symRun {noAlias:=true} b123cWords 0x123c#64 2
abbrev b123c (s : MachineState) := b123cSym.res.toState s
theorem b123c_steps (s : MachineState) (p : s.pc=0x123c#64) (valid : b123cSym.res.obligs s) :
    Steps keygenImage s 1 1 (b123c s) :=
  symRun_sound b123cSym b123cAt s p valid

def b1240Words : List (BitVec 32) := [0x00160537#32,0x02c00593#32,0x0022f637#32,0x0022f4b7#32,0x00000097#32,0x740080e7#32]
theorem b1240At : CodeAt keygenImage 0x1240#64 b1240Words :=
  Code.codeAt 144 b1240Words (by decide) (by decide +kernel)
shrincs_block b1240Sym := symRun {noAlias:=true} b1240Words 0x1240#64 7
abbrev b1240 (s : MachineState) := b1240Sym.res.toState s
theorem b1240_steps (s : MachineState) (p : s.pc=0x1240#64) (valid : b1240Sym.res.obligs s) :
    Steps keygenImage s 6 6 (b1240 s) :=
  symRun_sound b1240Sym b1240At s p valid

def b1258Words : List (BitVec 32) := [0x00000c13#32,0x00102cb7#32,0x00522d37#32,0x00001db7#32,0x00162537#32,0x0405041b#32,0x01800b13#32,0x42048b9b#32,0x00700493#32]
theorem b1258At : CodeAt keygenImage 0x1258#64 b1258Words :=
  Code.codeAt 150 b1258Words (by decide) (by decide +kernel)
shrincs_block b1258Sym := symRun {noAlias:=true} b1258Words 0x1258#64 10
abbrev b1258 (s : MachineState) := b1258Sym.res.toState s
theorem b1258_steps (s : MachineState) (p : s.pc=0x1258#64) (valid : b1258Sym.res.obligs s) :
    Steps keygenImage s 9 9 (b1258 s) :=
  symRun_sound b1258Sym b1258At s p valid
#print axioms b1194_steps
end ShrincsGolfCandidate.Caps2833.KG.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.ExpandCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F5_2871.Machine.Rv
open KG.Block
set_option autoImplicit false
set_option maxHeartbeats 260000
/-- The outer call performs the stride calculation and hands the exact arguments to expand_rank_group. -/
theorem first (s : MachineState) (p : s.pc=0x1194#64) (pool : s.getReg .x9=0x220000#64)
    (off : s.getReg .x13=0) (width : s.getReg .x22=24) :
  let t:=b1194 s
  Steps keygenImage s 6 9 t ∧ t.pc=0x1990#64 ∧ t.getReg .x10=0x160000#64 ∧ t.getReg .x11=512 ∧
  t.getReg .x12=0x220000#64 ∧ t.getReg .x1=0x11ac#64 ∧ t.getReg .x2=s.getReg .x2 ∧ ∀ x,t.getMem x=s.getMem x := by
  refine ⟨b1194_steps s p (by trivial),rfl,rfl,rfl,?_,rfl,rfl,fun _=>rfl⟩
  change s.getReg .x13*s.getReg .x22+s.getReg .x9=_;rw [off,width,pool];rfl
#print axioms first
end ShrincsGolfCandidate.Caps2833.KG.ExpandCall
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b127cWords : List (BitVec 32) := [0x039c0533#32,0x01550533#32,0x01a50533#32,0x04a13423#32,0x05213823#32,0x00003503#32,0x04a13c23#32,0x00803503#32,0x009c1693#32,0x06a13023#32,0x06013423#32,0x06013823#32]
theorem b127cAt : CodeAt keygenImage 0x127c#64 b127cWords :=
  Code.codeAt 159 b127cWords (by decide) (by decide +kernel)
shrincs_block b127cSym := symRun {noAlias:=true} b127cWords 0x127c#64 13
abbrev b127c (s : MachineState) := b127cSym.res.toState s
theorem b127c_steps (s : MachineState) (p : s.pc=0x127c#64) (valid : b127cSym.res.obligs s) :
    Steps keygenImage s 12 15 (b127c s) :=
  symRun_sound b127cSym b127cAt s p valid

def b12acWords : List (BitVec 32) := [0x06013c23#32,0x08013023#32,0x00160737#32]
theorem b12acAt : CodeAt keygenImage 0x12ac#64 b12acWords :=
  Code.codeAt 171 b12acWords (by decide) (by decide +kernel)
shrincs_block b12acSym := symRun {noAlias:=true} b12acWords 0x12ac#64 4
abbrev b12ac (s : MachineState) := b12acSym.res.toState s
theorem b12ac_steps (s : MachineState) (p : s.pc=0x12ac#64) (valid : b12acSym.res.obligs s) :
    Steps keygenImage s 3 3 (b12ac s) :=
  symRun_sound b12acSym b12acAt s p valid

def b12b8Words : List (BitVec 32) := [0x04810513#32,0x04000593#32,0x02810613#32,0x00000293#32]
theorem b12b8At : CodeAt keygenImage 0x12b8#64 b12b8Words :=
  Code.codeAt 174 b12b8Words (by decide) (by decide +kernel)
shrincs_block b12b8Sym := symRun {noAlias:=true} b12b8Words 0x12b8#64 5
abbrev b12b8 (s : MachineState) := b12b8Sym.res.toState s
theorem b12b8_steps (s : MachineState) (p : s.pc=0x12b8#64) (valid : b12b8Sym.res.obligs s) :
    Steps keygenImage s 4 4 (b12b8 s) :=
  symRun_sound b12b8Sym b12b8At s p valid

def b12c8Words : List (BitVec 32) := [0x00000073#32]
theorem b12c8At : CodeAt keygenImage 0x12c8#64 b12c8Words :=
  Code.codeAt 178 b12c8Words (by decide) (by decide +kernel)
theorem b12c8_fetch (s : MachineState) (p : s.pc=0x12c8#64) :
    fetch keygenImage s=some (.base .ECALL) := (CodeAt.fetch b12c8At s p).trans rfl

def b12ccWords : List (BitVec 32) := [0x04013503#32,0x00a73c23#32,0x03813503#32,0x00a73823#32,0x03013503#32,0x00a73423#32,0x02813503#32,0x00a73023#32,0x04813503#32,0x01b50533#32,0x02070713#32,0x04a13423#32]
theorem b12ccAt : CodeAt keygenImage 0x12cc#64 b12ccWords :=
  Code.codeAt 179 b12ccWords (by decide) (by decide +kernel)
shrincs_block b12ccSym := symRun {noAlias:=true} b12ccWords 0x12cc#64 13
abbrev b12cc (s : MachineState) := b12ccSym.res.toState s
theorem b12cc_steps (s : MachineState) (p : s.pc=0x12cc#64) (valid : b12ccSym.res.obligs s) :
    Steps keygenImage s 12 12 (b12cc s) :=
  symRun_sound b12ccSym b12ccAt s p valid

def b12fcWords : List (BitVec 32) := [0xfa871ee3#32]
theorem b12fcAt : CodeAt keygenImage 0x12fc#64 b12fcWords :=
  Code.codeAt 191 b12fcWords (by decide) (by decide +kernel)
shrincs_block b12fcSym := symRun {noAlias:=true} b12fcWords 0x12fc#64 2
abbrev b12fc (s : MachineState) := b12fcSym.res.toState s
theorem b12fc_steps (s : MachineState) (p : s.pc=0x12fc#64) (valid : b12fcSym.res.obligs s) :
    Steps keygenImage s 1 1 (b12fc s) :=
  symRun_sound b12fcSym b12fcAt s p valid

def b1300Words : List (BitVec 32) := [0x03668633#32,0x01760633#32,0x00160537#32,0x20000593#32,0x00000097#32,0x680080e7#32]
theorem b1300At : CodeAt keygenImage 0x1300#64 b1300Words :=
  Code.codeAt 192 b1300Words (by decide) (by decide +kernel)
shrincs_block b1300Sym := symRun {noAlias:=true} b1300Words 0x1300#64 7
abbrev b1300 (s : MachineState) := b1300Sym.res.toState s
theorem b1300_steps (s : MachineState) (p : s.pc=0x1300#64) (valid : b1300Sym.res.obligs s) :
    Steps keygenImage s 6 9 (b1300 s) :=
  symRun_sound b1300Sym b1300At s p valid

def b1318Words : List (BitVec 32) := [0x001c0c13#32,0xf69c10e3#32]
theorem b1318At : CodeAt keygenImage 0x1318#64 b1318Words :=
  Code.codeAt 198 b1318Words (by decide) (by decide +kernel)
shrincs_block b1318Sym := symRun {noAlias:=true} b1318Words 0x1318#64 3
abbrev b1318 (s : MachineState) := b1318Sym.res.toState s
theorem b1318_steps (s : MachineState) (p : s.pc=0x1318#64) (valid : b1318Sym.res.obligs s) :
    Steps keygenImage s 2 2 (b1318 s) :=
  symRun_sound b1318Sym b1318At s p valid
#print axioms b127c_steps
end ShrincsGolfCandidate.Caps2833.KG.Block
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.EndBlock
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1368Words : List (BitVec 32) := [0x04810513#32,0x04000593#32,0x02810613#32,0x00000293#32]
theorem b1368At : CodeAt keygenImage 0x1368#64 b1368Words :=
  Code.codeAt 218 b1368Words (by decide) (by decide +kernel)
shrincs_block b1368Sym := symRun {noAlias:=true} b1368Words 0x1368#64 5
abbrev b1368 (s : MachineState) := b1368Sym.res.toState s
theorem b1368_steps (s : MachineState) (p : s.pc=0x1368#64) (valid : b1368Sym.res.obligs s) :
    Steps keygenImage s 4 4 (b1368 s) :=
  symRun_sound b1368Sym b1368At s p valid

def b1378Words : List (BitVec 32) := [0x00000073#32]
theorem b1378At : CodeAt keygenImage 0x1378#64 b1378Words :=
  Code.codeAt 222 b1378Words (by decide) (by decide +kernel)
theorem b1378_fetch (s : MachineState) (p : s.pc=0x1378#64) :
    fetch keygenImage s=some (.base .ECALL) := (CodeAt.fetch b1378At s p).trans rfl

def b137cWords : List (BitVec 32) := [0x04013503#32,0x00a6bc23#32,0x03813503#32,0x00a6b823#32,0x03013503#32,0x00a6b423#32,0x02813503#32,0x00a6b023#32,0x04813503#32,0x00e50533#32,0x02068693#32,0x04a13423#32]
theorem b137cAt : CodeAt keygenImage 0x137c#64 b137cWords :=
  Code.codeAt 223 b137cWords (by decide) (by decide +kernel)
shrincs_block b137cSym := symRun {noAlias:=true} b137cWords 0x137c#64 13
abbrev b137c (s : MachineState) := b137cSym.res.toState s
theorem b137c_steps (s : MachineState) (p : s.pc=0x137c#64) (valid : b137cSym.res.obligs s) :
    Steps keygenImage s 12 12 (b137c s) :=
  symRun_sound b137cSym b137cAt s p valid

def b13acWords : List (BitVec 32) := [0xfaf69ee3#32]
theorem b13acAt : CodeAt keygenImage 0x13ac#64 b13acWords :=
  Code.codeAt 235 b13acWords (by decide) (by decide +kernel)
shrincs_block b13acSym := symRun {noAlias:=true} b13acWords 0x13ac#64 2
abbrev b13ac (s : MachineState) := b13acSym.res.toState s
theorem b13ac_steps (s : MachineState) (p : s.pc=0x13ac#64) (valid : b13acSym.res.obligs s) :
    Steps keygenImage s 1 1 (b13ac s) :=
  symRun_sound b13acSym b13acAt s p valid

end ShrincsGolfCandidate.Caps2833.KG.EndBlock
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.ClosureBlock
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b15a0Words : List (BitVec 32) := [0x080c4a63#32]
theorem b15a0At : CodeAt keygenImage 0x15a0#64 b15a0Words :=
  Code.codeAt 360 b15a0Words (by decide) (by decide +kernel)
shrincs_block b15a0Sym := symRun {noAlias:=true} b15a0Words 0x15a0#64 2
abbrev b15a0 (s : MachineState) := b15a0Sym.res.toState s
theorem b15a0_steps (s : MachineState) (p : s.pc=0x15a0#64) (valid : b15a0Sym.res.obligs s) :
    Steps keygenImage s 1 1 (b15a0 s) :=
  symRun_sound b15a0Sym b15a0At s p valid

def b1634Words : List (BitVec 32) := [0x0e813083#32,0x0e013403#32,0x0d813483#32,0x0d013903#32,0x0c813983#32,0x0c013a03#32,0x0b813a83#32,0x0b013b03#32,0x0a813b83#32,0x0a013c03#32,0x09813c83#32,0x09013d03#32]
theorem b1634At : CodeAt keygenImage 0x1634#64 b1634Words :=
  Code.codeAt 397 b1634Words (by decide) (by decide +kernel)
shrincs_block b1634Sym := symRun {noAlias:=true} b1634Words 0x1634#64 13
abbrev b1634 (s : MachineState) := b1634Sym.res.toState s
theorem b1634_steps (s : MachineState) (p : s.pc=0x1634#64) (valid : b1634Sym.res.obligs s) :
    Steps keygenImage s 12 12 (b1634 s) :=
  symRun_sound b1634Sym b1634At s p valid

def b1664Words : List (BitVec 32) := [0x08813d83#32,0x0f010113#32,0x00008067#32]
theorem b1664At : CodeAt keygenImage 0x1664#64 b1664Words :=
  Code.codeAt 409 b1664Words (by decide) (by decide +kernel)
shrincs_block b1664Sym := symRun {noAlias:=true} b1664Words 0x1664#64 4
abbrev b1664 (s : MachineState) := b1664Sym.res.toState s
theorem b1664_steps (s : MachineState) (p : s.pc=0x1664#64) (valid : b1664Sym.res.obligs s) :
    Steps keygenImage s 3 3 (b1664 s) :=
  symRun_sound b1664Sym b1664At s p valid
def b1518Words : List (BitVec 32) := [0x04013503#32,0x03813583#32,0x03013603#32,0x02813283#32,0x00a9bc23#32,0x00b9b823#32,0x00c9b423#32,0x0059b023#32,0x020f1513#32,0x02055513#32,0x03050533#32,0x01150533#32]
theorem b1518At : CodeAt keygenImage 0x1518#64 b1518Words :=
  Code.codeAt 326 b1518Words (by decide) (by decide +kernel)
shrincs_block b1518Sym := symRun {noAlias:=true} b1518Words 0x1518#64 13
abbrev b1518 (s : MachineState) := b1518Sym.res.toState s
theorem b1518_steps (s : MachineState) (p : s.pc=0x1518#64) (valid : b1518Sym.res.obligs s) :
    Steps keygenImage s 12 15 (b1518 s) :=
  symRun_sound b1518Sym b1518At s p valid

end ShrincsGolfCandidate.Caps2833.KG.ClosureBlock
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.ShortPacket
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option maxHeartbeats 600000

def seg12ccWords : List (BitVec 32) := [0x04013503#32, 0x00a73c23#32, 0x03813503#32, 0x00a73823#32, 0x03013503#32, 0x00a73423#32, 0x02813503#32, 0x00a73023#32]
theorem seg12ccAt : CodeAt keygenImage 0x12cc#64 seg12ccWords :=KG.Code.codeAt 179 seg12ccWords (by decide) (by decide +kernel)
shrincs_block seg12ccSym := symRun {noAlias:=true} seg12ccWords 0x12cc#64 9
abbrev seg12cc (s : MachineState) := seg12ccSym.res.toState s
theorem seg12cc_steps (s : MachineState) (p : s.pc=0x12cc#64) (valid : seg12ccSym.res.obligs s) : Steps keygenImage s 8 8 (seg12cc s) :=symRun_sound seg12ccSym seg12ccAt s p valid

def seg12ecWords : List (BitVec 32) := [0x04813503#32, 0x01b50533#32, 0x02070713#32, 0x04a13423#32]
theorem seg12ecAt : CodeAt keygenImage 0x12ec#64 seg12ecWords :=KG.Code.codeAt 187 seg12ecWords (by decide) (by decide +kernel)
shrincs_block seg12ecSym := symRun {noAlias:=true} seg12ecWords 0x12ec#64 5
abbrev seg12ec (s : MachineState) := seg12ecSym.res.toState s
theorem seg12ec_steps (s : MachineState) (p : s.pc=0x12ec#64) (valid : seg12ecSym.res.obligs s) : Steps keygenImage s 4 4 (seg12ec s) :=symRun_sound seg12ecSym seg12ecAt s p valid

def seg12fcWords : List (BitVec 32) := [0xfa871ee3#32]
theorem seg12fcAt : CodeAt keygenImage 0x12fc#64 seg12fcWords :=KG.Code.codeAt 191 seg12fcWords (by decide) (by decide +kernel)
shrincs_block seg12fcSym := symRun {noAlias:=true} seg12fcWords 0x12fc#64 2
abbrev seg12fc (s : MachineState) := seg12fcSym.res.toState s
theorem seg12fc_steps (s : MachineState) (p : s.pc=0x12fc#64) (valid : seg12fcSym.res.obligs s) : Steps keygenImage s 1 1 (seg12fc s) :=symRun_sound seg12fcSym seg12fcAt s p valid
end ShrincsGolfCandidate.Caps2833.KG.ShortPacket
end

section
namespace ShrincsGolfCandidate.Caps2833.KG.Block
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b1000Words : List (BitVec 32) := [0x00e00137#32,0x00000097#32,0x010080e7#32]
theorem b1000At : CodeAt keygenImage 0x1000#64 b1000Words :=
  Code.codeAt 0 b1000Words (by decide) (by decide +kernel)
shrincs_block b1000Sym := symRun {noAlias:=true} b1000Words 0x1000#64 4
abbrev b1000 (s : MachineState) := b1000Sym.res.toState s
theorem b1000_steps (s : MachineState) (p : s.pc=0x1000#64) (valid : b1000Sym.res.obligs s) :
    Steps keygenImage s 3 3 (b1000 s) :=
  symRun_sound b1000Sym b1000At s p valid

def b100cWords : List (BitVec 32) := [0x00100293#32]
theorem b100cAt : CodeAt keygenImage 0x100c#64 b100cWords :=
  Code.codeAt 3 b100cWords (by decide) (by decide +kernel)
shrincs_block b100cSym := symRun {noAlias:=true} b100cWords 0x100c#64 2
abbrev b100c (s : MachineState) := b100cSym.res.toState s
theorem b100c_steps (s : MachineState) (p : s.pc=0x100c#64) (valid : b100cSym.res.obligs s) :
    Steps keygenImage s 1 1 (b100c s) :=
  symRun_sound b100cSym b100cAt s p valid

def b1010Words : List (BitVec 32) := [0x00000073#32]
theorem b1010At : CodeAt keygenImage 0x1010#64 b1010Words :=
  Code.codeAt 4 b1010Words (by decide) (by decide +kernel)
theorem b1010_fetch (s : MachineState) (p : s.pc=0x1010#64) :
    fetch keygenImage s=some (.base .ECALL) := (CodeAt.fetch b1010At s p).trans rfl

def b1014Words : List (BitVec 32) := [0xfd010113#32,0x02113423#32,0x00810513#32,0x00300613#32,0xfff00713#32,0x00000593#32,0x00000693#32,0x00000097#32,0x064080e7#32]
theorem b1014At : CodeAt keygenImage 0x1014#64 b1014Words :=
  Code.codeAt 5 b1014Words (by decide) (by decide +kernel)
shrincs_block b1014Sym := symRun {noAlias:=true} b1014Words 0x1014#64 10
abbrev b1014 (s : MachineState) := b1014Sym.res.toState s
theorem b1014_steps (s : MachineState) (p : s.pc=0x1014#64) (valid : b1014Sym.res.obligs s) :
    Steps keygenImage s 9 9 (b1014 s) :=
  symRun_sound b1014Sym b1014At s p valid

def b1038Words : List (BitVec 32) := [0x01013503#32,0x00813583#32,0x01051513#32,0x01055513#32,0x01813603#32,0x02013683#32,0x00009737#32,0xcef7071b#32,0x02e67633#32,0x02e6f6b3#32,0x000057b7#32,0x6b17879b#32]
theorem b1038At : CodeAt keygenImage 0x1038#64 b1038Words :=
  Code.codeAt 14 b1038Words (by decide) (by decide +kernel)
shrincs_block b1038Sym := symRun {noAlias:=true} b1038Words 0x1038#64 13
abbrev b1038 (s : MachineState) := b1038Sym.res.toState s
theorem b1038_steps (s : MachineState) (p : s.pc=0x1038#64) (valid : b1038Sym.res.obligs s) :
    Steps keygenImage s 12 18 (b1038 s) :=
  symRun_sound b1038Sym b1038At s p valid

def b1068Words : List (BitVec 32) := [0x02f686b3#32,0x00c68633#32,0x02e67633#32]
theorem b1068At : CodeAt keygenImage 0x1068#64 b1068Words :=
  Code.codeAt 26 b1068Words (by decide) (by decide +kernel)
shrincs_block b1068Sym := symRun {noAlias:=true} b1068Words 0x1068#64 4
abbrev b1068 (s : MachineState) := b1068Sym.res.toState s
theorem b1068_steps (s : MachineState) (p : s.pc=0x1068#64) (valid : b1068Sym.res.obligs s) :
    Steps keygenImage s 3 9 (b1068 s) :=
  symRun_sound b1068Sym b1068At s p valid

def b1074Words : List (BitVec 32) := [0x02b03023#32,0x03061613#32,0x00a66533#32,0x02a03423#32]
theorem b1074At : CodeAt keygenImage 0x1074#64 b1074Words :=
  Code.codeAt 29 b1074Words (by decide) (by decide +kernel)
shrincs_block b1074Sym := symRun {noAlias:=true} b1074Words 0x1074#64 5
abbrev b1074 (s : MachineState) := b1074Sym.res.toState s
theorem b1074_steps (s : MachineState) (p : s.pc=0x1074#64) (valid : b1074Sym.res.obligs s) :
    Steps keygenImage s 4 4 (b1074 s) :=
  symRun_sound b1074Sym b1074At s p valid

def b1084Words : List (BitVec 32) := [0x00000513#32,0x02813083#32,0x03010113#32,0x00008067#32]
theorem b1084At : CodeAt keygenImage 0x1084#64 b1084Words :=
  Code.codeAt 33 b1084Words (by decide) (by decide +kernel)
shrincs_block b1084Sym := symRun {noAlias:=true} b1084Words 0x1084#64 5
abbrev b1084 (s : MachineState) := b1084Sym.res.toState s
theorem b1084_steps (s : MachineState) (p : s.pc=0x1084#64) (valid : b1084Sym.res.obligs s) :
    Steps keygenImage s 4 4 (b1084 s) :=
  symRun_sound b1084Sym b1084At s p valid
#print axioms b1000_steps
end ShrincsGolfCandidate.Caps2833.KG.Block
end
