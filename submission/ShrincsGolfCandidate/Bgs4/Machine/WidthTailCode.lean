import ShrincsGolfCandidate.Bgs4.Machine.Base
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def setupCode : List (BitVec 32) := [
  0x00001437#32, 0xbe04041b#32, 0x000204b7#32, 0x01d4849b#32, 0x0b800913#32, 0x00000993#32,
  0x00000a13#32, 0x00000a93#32, 0x00000b13#32]
def loopCode : List (BitVec 32) := [
  0xfff90913#32, 0x012482b3#32, 0x0002c283#32, 0x005032b3#32, 0x00395313#32, 0x00640333#32,
  0x00034303#32, 0x00797393#32, 0x00735333#32, 0x00137313#32, 0x005373b3#32, 0x007b6b33#32,
  0x0012c293#32, 0x03f9d393#32, 0x0053f3b3#32, 0x005a1a33#32, 0x007a6a33#32, 0x005999b3#32,
  0x0069e9b3#32, 0x005a8ab3#32, 0x00090463#32, 0xfadff06f#32]
def rankCode : List (BitVec 32) := [
  0x078ab293#32, 0x0012c293#32, 0x005b6b33#32, 0x00001337#32, 0x3503031b#32, 0x00033583#32,
  0x00833603#32, 0x01033683#32, 0x01833703#32, 0x02033783#32, 0x0195d293#32, 0x005b6b33#32,
  0x01365313#32, 0x0136d393#32, 0x006383b3#32, 0x00138393#32, 0x01375e13#32, 0x007e0e33#32,
  0x001e0e13#32, 0x0147de93#32, 0x01ce8eb3#32, 0x001e8e93#32, 0x010eb293#32, 0x0012c293#32,
  0x005b6b33#32, 0xfff38293#32, 0x027282b3#32, 0x0012d293#32, 0x00530833#32, 0xfffe0293#32,
  0x03c282b3#32, 0xffee0313#32, 0x026282b3#32, 0x00600313#32, 0x0262d2b3#32, 0x00580833#32,
  0xfffe8293#32, 0x03d282b3#32, 0xffee8313#32, 0x026282b3#32, 0xffde8313#32, 0x026282b3#32,
  0x01800313#32, 0x0262d2b3#32, 0x00580833#32]
def writeCode : List (BitVec 32) := [
  0x01343023#32, 0x03759293#32, 0x0142e2b3#32, 0x00543423#32, 0x0095d293#32, 0x02d61313#32,
  0x02d35313#32, 0x01031313#32, 0x0062e2b3#32, 0x02d69313#32, 0x02d35313#32, 0x02331313#32,
  0x0062e2b3#32, 0x03671313#32, 0x0062e2b3#32, 0x00543823#32, 0x02d71293#32, 0x0372d293#32,
  0x02c79313#32, 0x02c35313#32, 0x00931313#32, 0x0062e2b3#32, 0x01d81313#32, 0x0062e2b3#32,
  0x00542c23#32, 0x0202d293#32, 0x00540e23#32, 0x01603533#32, 0x00008067#32]
def code := setupCode++loopCode++rankCode++writeCode
shrincs_block setup := symRun {} setupCode 0x2a30 10
shrincs_block rankBlock := symRun {} rankCode 0x2aac 46
shrincs_block writeBlock := symRun {noAlias:=true} writeCode 0x2b60 30
def primed (i : Nat) : SymState :=
  { SymState.init with regs := (((RegFile.init.set .x8 (.c 3040)).set .x9 (.c 0x2001d)).set .x18 (.c (BitVec.ofNat 64 (i+1)))) }

def probe (i : Nat) := symRunAux {} loopCode 0x2a54 23 (primed i)

end ShrincsGolfCandidate.Bgs4.Machine.WidthTail
