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
  0x00a9b023#32, 0x00b9b423#32, 0x00c9b823#32, 0x006989b3#32, 0x00195913#32, 0xfc791ae3#32,
  0x000a8067#32]
def hlpPathHead : List (BitVec 32) := [
  0x008a0a13#32, 0x00194293#32, 0x00529293#32, 0x005482b3#32, 0x0002b503#32, 0x5f40006f#32]
def hlpPathBody : List (BitVec 32) := [
  0x00000c13#32, 0x003c1293#32, 0x005b0333#32, 0x0e833303#32, 0x005b82b3#32, 0x000a0c93#32, 0x0482ba03#32, 0x000c0293#32,
  0x67d0176f#32, 0x000c8a13#32, 0x00050493#32, 0x00030913#32, 0x000e0693#32, 0x07400aef#32, 0x001c0c13#32, 0x00400293#32,
  0xfc5c62e3#32, 0xd68ff06f#32, 0x00053703#32, 0x00853783#32, 0x01053803#32, 0x01853883#32, 0x09f70293#32, 0x09f2b313#32,
  0x00678eb3#32, 0x010282b3#32, 0x0102b333#32, 0x011e83b3#32, 0x00638eb3#32, 0x0113ea63#32, 0x007ee863#32, 0x09f2b313#32,
  0xf6128293#32, 0x406e8eb3#32, 0x00553023#32, 0x01d53423#32, 0x01050513#32, 0xfab51ae3#32, 0x7d50106f#32, 0x001f1293#32,
  0x01e282b3#32, 0x53c0106f#32, 0x00591293#32, 0x005482b3#32, 0x0182b303#32, 0x006a3023#32, 0x8fcff06f#32
]
theorem hlpPathLoop_length : hlpPathLoop.length = 13 := rfl
theorem hlpPathHead_length : hlpPathHead.length = 6 := rfl
theorem hlpPathBody_length : hlpPathBody.length = 47 := rfl
end ShrincsGolfCandidate.S2769.Machine
