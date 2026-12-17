-- Modified 2026-12-17 (Yukon, helper moves on PR 993): muladd and emit_var leave the packer for the never-executed padding at 0x651c and 0x1e94, as in PR 989; the packer is 25 words shorter.
-- Modified 2026-12-16 (Yukon, link P2): the 15-word muladd helper is moved from the
-- end of the signer packer into the 15-word dead nop hole of the route code at 0x651c.
-- Base PiHiker PR 984 (3ea77afc) + prasincs PR 986 (b96fc37b).
import ShrincsGolf

namespace ShrincsGolfCandidate.S2769.Machine

/-- The 15-word `muladd_limbs32` helper (`hlp_muladd_pre ++ hlp_muladd_loop ++ ret`). -/
def hlpMuladdPre : List (BitVec 32) :=
  [0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x93030313#32, 0x00058393#32]

def hlpMuladdLoop : List (BitVec 32) :=
  [0x0002be03#32, 0x02ae0e33#32, 0x007e0e33#32, 0x020e1e93#32, 0x020ede93#32,
   0x01d2b023#32, 0x020e5393#32, 0x00828293#32, 0xfe62e0e3#32]

def hlpMuladd : List (BitVec 32) :=
  hlpMuladdPre ++ hlpMuladdLoop ++ [0x000f8067#32]

/-- The 11-word `emit_var` helper (`hlp_emit_var_hi ++ hlp_emit_var_lo ++ ret`). -/
def hlpEmitVarHi : List (BitVec 32) :=
  [0x011592b3#32, 0x00586833#32, 0x00c888b3#32, 0x0408b293#32, 0x00029c63#32]

def hlpEmitVarLo : List (BitVec 32) :=
  [0x0107b023#32, 0x00878793#32, 0xfc088893#32, 0x411602b3#32, 0x0055d833#32]

def hlpEmitVar : List (BitVec 32) :=
  hlpEmitVarHi ++ hlpEmitVarLo ++ [0x000f8067#32]

end ShrincsGolfCandidate.S2769.Machine
