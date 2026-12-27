-- Modified 2026-12-16 (Yukon, link P2): the 15-word muladd helper is moved from the
-- Base PiHiker PR 984 (3ea77afc) + prasincs PR 986 (b96fc37b).
import ShrincsGolf
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine
def hlpMuladdPre : List (BitVec 32) :=
  [0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x93030313#32, 0x00058393#32]
def hlpMuladdLoop : List (BitVec 32) :=
  [0x0002be03#32, 0x02ae0e33#32, 0x007e0e33#32, 0x020e1e93#32, 0x020ede93#32,
   0x01d2b023#32, 0x020e5393#32, 0x00828293#32, 0xfe62e0e3#32]
def hlpMuladd : List (BitVec 32) :=
  hlpMuladdPre ++ hlpMuladdLoop ++ [0x000f8067#32]
def hlpEmitVarHi : List (BitVec 32) :=
  [0x011592b3#32, 0x00586833#32, 0x00c888b3#32, 0x0408b293#32, 0x00029c63#32]
def hlpEmitVarLo : List (BitVec 32) :=
  [0x0107b023#32, 0x00878793#32, 0xfc088893#32, 0x411602b3#32, 0x0055d833#32]
def hlpEmitVar : List (BitVec 32) :=
  hlpEmitVarHi ++ hlpEmitVarLo ++ [0x000f8067#32]
def hlpPathLoop : List (BitVec 32) := [
  0x00194293#32, 0x00529293#32, 0x005482b3#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32,
  0x00a9b023#32, 0x00b9b423#32, 0x00c9b823#32, 0x02098993#32, 0x00195913#32, 0xfc791ae3#32,
  0x000a8067#32]
def hlpPathHead : List (BitVec 32) := [
  0x008a0a13#32, 0x00194293#32, 0x00529293#32, 0x005482b3#32, 0x0002b503#32, 0x5f40006f#32]
def hlpPathBody : List (BitVec 32) := [
  0x048bb483#32,
  0x000202b7#32,
  0x405484b3#32,
  0x0e8b3903#32,
  0x20090913#32,
  0x0000b6b7#32,
  0x7e068693#32,
  0x08c00aef#32,
  0x050bb483#32,
  0x000182b7#32,
  0x10028293#32,
  0x405484b3#32,
  0x0f0b3283#32,
  0x3c02b313#32,
  0x40600333#32,
  0x3e037313#32,
  0x02028913#32,
  0x00690933#32,
  0x0000e6b7#32,
  0xdb768693#32,
  0x05800aef#32,
  0x058bb483#32,
  0x000082b7#32,
  0x20028293#32,
  0x405484b3#32,
  0x0f8b3903#32,
  0x20090913#32,
  0x0000b6b7#32,
  0x7e068693#32,
  0x03400aef#32,
  0x000204b7#32,
  0x100b3283#32,
  0x1382b313#32,
  0x40600333#32,
  0x19c37313#32,
  0x06428913#32,
  0x00690933#32,
  0x0000d6b7#32,
  0x76368693#32,
  0x00c00aef#32,
  0x000022b7#32, -- 55: lui x5, 0x2 (Yukon R-e: the chains at 0x20f8)
  0x0f828067#32,
  0x00591293#32,
  0x005482b3#32,
  0x0182b303#32,
  0x006a3023#32,
  0x8fcff06f#32 -- 61: jal   x0, 0x1d00          -- Yukon R-g3: words 61..65 sit at 0x1d00 (`hlpPathHead`) (Yukon R-p2: re-encoded at 0x2c04)
]
theorem hlpPathLoop_length : hlpPathLoop.length = 13 := rfl
theorem hlpPathHead_length : hlpPathHead.length = 6 := rfl
theorem hlpPathBody_length : hlpPathBody.length = 47 := rfl
end ShrincsGolfCandidate.S2769.Machine
