-- Modified 2026-12-18 (Yukon, R-d header part: the header block moves into the freed third `CODE_sort` copy at 0x3dc4; idea: iwantaname21, submission b2b61243; extended by Yukon): `hlpHeader` (the header block, 62 words, for 0x3dc4).
-- Modified 2026-12-18 (Yukon, R-b: packer and header tail in the freed `CODE_sort` copy at 0x19dc; idea: iwantaname21, submission b2b61243): `hlpTailStub` (7 words) and `hlpPackMain` (the packer, 52 words) for 0x19dc.
-- Modified 2026-12-18 (Yukon, X9: packer stage 3 dispatch in dead runtime words at 0x15ec and 0x25f8; packer pieces: iwantaname21, submission 733dc9e1): `hlpDispA`, `hlpDispB` (stage 3's moved dispatch).
-- Modified 2026-12-18 (Yukon, X7b: packer stage 3 setup and slot loop in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): `hlpSeg45` also holds stage 3's setup and slot loop (82 words).
-- Modified 2026-12-18 (Yukon, X7: packer stage 4 in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): `hlpSeg45` (the packer's moved stage 4, 73 words).
-- Modified 2026-12-18 (Yukon, X4b: packer `seg5` in two pieces in dead runtime words at 0x2414 and 0x25d8; packer-tail move: Sikloon-btc, submission f21e2a3d): `hlpSeg5a`, `hlpSeg5b` (the packer's moved last stage).
-- Modified 2026-12-18 (Yukon, X4a: packer `seg6` in dead runtime words at 0x2550; packer-tail move: Sikloon-btc, submission f21e2a3d): `hlpSeg6` (the packer's moved `seg6`, 34 words).
-- Modified 2026-12-18 (Yukon, X3: packer callees in the conversion pad): `hlpPackTail` (the packer's moved callees, 32 words).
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

/-- Yukon X3: the packer's `emit_pair` (7 words) and its jump to `emit_var` (0x1e94), then the quad
routine (23 words) and its jump into `muladd` (0x651c), placed in the conversion pad at 0x156c. -/
def hlpPackTail : List (BitVec 32) := [
  0x011512b3#32, 0x005862b3#32, 0x0057b023#32, 0x00878793#32, 0x00155813#32, 0xfff8c293#32,
  0x00585833#32, 0x10d0006f#32, 0x01863583#32, 0x07f57393#32, 0x00139393#32, 0x00138393#32,
  0x027585b3#32, 0x01063303#32, 0x006585b3#32, 0x00755513#32, 0x07f57293#32, 0x00828293#32,
  0x025585b3#32, 0x00863303#32, 0x006585b3#32, 0x025383b3#32, 0x00755513#32, 0x0ff57293#32,
  0x025585b3#32, 0x00063303#32, 0x006585b3#32, 0x025383b3#32, 0x00855513#32, 0x02750533#32,
  0xfe060613#32, 0x7350406f#32]

theorem hlpPackTail_length : hlpPackTail.length = 32 := rfl

/-- Yukon X4a (packer-tail move: Sikloon-btc, submission f21e2a3d): the packer's `seg6` (`unpack`,
falling into `pack_path_node`, and the jump to `emit_pair` at 0x156c), written at 0x2550. -/
def hlpSeg6 : List (BitVec 32) := [
  0x01655593#32, 0x00f5f593#32, 0x02e58593#32, 0x01755613#32, 0x1f867613#32, 0x47860613#32,
  0x00c55513#32, 0x3ff57513#32, 0x0006b303#32, 0x0086b383#32, 0x02068693#32, 0x02a3de33#32,
  0x02a3feb3#32, 0x020e9e93#32, 0x02035293#32, 0x005eeeb3#32, 0x02aed3b3#32, 0x02aefeb3#32,
  0x020e9e93#32, 0x02031293#32, 0x0202d293#32, 0x005eeeb3#32, 0x02aed2b3#32, 0x02039393#32,
  0x0053e533#32, 0x00be52b3#32, 0x00c70333#32, 0x00533023#32, 0x00058613#32, 0x04000293#32,
  0x40c282b3#32, 0x005e15b3#32, 0x0055d5b3#32, 0xf99fe06f#32]

theorem hlpSeg6_length : hlpSeg6.length = 34 := rfl

/-- Yukon X4b (packer-tail move: Sikloon-btc, submission f21e2a3d): the packer's `seg5_init`, its loop and the
jump to the second piece, written at 0x2414. -/
def hlpSeg5a : List (BitVec 32) := [
  0x00002637#32, 0x80060613#32, 0x000026b7#32, 0x92068693#32, 0x00063503#32, 0x00863303#32,
  0x02031313#32, 0x00656533#32, 0x011512b3#32, 0x005862b3#32, 0x0057b023#32, 0x00878793#32,
  0x00155813#32, 0xfff8c293#32, 0x00585833#32, 0x01060613#32, 0xfcd668e3#32, 0x1800006f#32]

theorem hlpSeg5a_length : hlpSeg5a.length = 18 := rfl

/-- Yukon X4b: `seg5_last`, the call of `emit_var` (0x1e94), the flush word and the return, at 0x25d8. -/
def hlpSeg5b : List (BitVec 32) := [
  0x00063583#32, 0x00863303#32, 0x02031313#32, 0x0065e5b3#32, 0x03300613#32, 0x8a9fffef#32,
  0x0107b023#32, 0x00008067#32]

theorem hlpSeg5b_length : hlpSeg5b.length = 8 := rfl

/-- Yukon X7/X7b (packer pieces: iwantaname21, submission 733dc9e1): the packer's stage 3 setup and slot
loop, stage 4 and the jump to stage 5's first piece, written at 0x1afc. -/
def hlpSeg45 : List (BitVec 32) := [
  0x12800293#32, 0x025302b3#32, 0x00fdff37#32, 0x005f0f33#32, 0x000f3503#32, 0x008f0f13#32,
  0x00050663#32, 0x23900fef#32, 0xff1ff06f#32, 0x000022b7#32, 0x80028293#32, 0x00002337#32,
  0x93030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x57870613#32, 0x21e1c537#32,
  0x3c350513#32, 0xa45fffef#32, 0x21c70537#32, 0xfc350513#32, 0xa39fffef#32, 0x21c28537#32,
  0xfc350513#32, 0xa2dfffef#32, 0x21c10537#32, 0xfc350513#32, 0xa21fffef#32, 0x21c18537#32,
  0xfc350513#32, 0xa15fffef#32, 0x21e20537#32, 0xfc350513#32, 0xa09fffef#32, 0x03e20537#32,
  0xfc350513#32, 0x9fdfffef#32, 0x21e20537#32, 0xfc350513#32, 0x9f1fffef#32, 0x06c15537#32,
  0x98050513#32, 0x9e5fffef#32, 0x02100f13#32, 0x21e20537#32, 0xfc350513#32, 0x9d5fffef#32,
  0xffff0f13#32, 0xfe0f18e3#32, 0x23d3b537#32, 0xb2850513#32, 0x9c1fffef#32, 0x03073583#32,
  0x1fe00293#32, 0x025585b3#32, 0x02873283#32, 0x005585b3#32, 0x00300293#32, 0x025585b3#32,
  0x02073283#32, 0x005585b3#32, 0x00500293#32, 0x025585b3#32, 0x01873283#32, 0x005585b3#32,
  0x00800293#32, 0x025585b3#32, 0x01073283#32, 0x005585b3#32, 0x00300293#32, 0x025585b3#32,
  0x00873283#32, 0x005585b3#32, 0x00800293#32, 0x025585b3#32, 0x00073283#32, 0x005585b3#32,
  0x083ac537#32, 0xd0050513#32, 0x0e104fef#32, 0x7d40006f#32]

theorem hlpSeg45_length : hlpSeg45.length = 82 := rfl

/-- Yukon X9 (packer pieces: iwantaname21, submission 733dc9e1): stage 3's dispatch, words 0..4 and the jump
to its second piece, written at 0x15ec. -/
def hlpDispA : List (BitVec 32) := [0x000012b7#32, 0x0f02b303#32, 0x1002b383#32, 0x3c033313#32, 0x00134313#32, 0x7f90006f#32]

theorem hlpDispA_length : hlpDispA.length = 6 := rfl

/-- Yukon X9: the dispatch's words 5..8 and the jump to stage 3's setup at 0x1afc, written at 0x25f8. -/
def hlpDispB : List (BitVec 32) := [0x1383b393#32, 0x0013c393#32, 0x00139393#32, 0x00736333#32, 0xcf4ff06f#32]

theorem hlpDispB_length : hlpDispB.length = 5 := rfl

/-- Yukon R-b (idea: iwantaname21, submission b2b61243): the header's last words, moved to 0x19dc: `add x11,x11,x6;
sd x11,0(x18); lui x2,0xfa0; jal ra,0x19f8` (the packer) and the success `HALT`. -/
def hlpTailStub : List (BitVec 32) := [
  0x006585b3#32, 0x00b93023#32, 0x00fa0137#32, 0x010000ef#32, 0x00100293#32, 0x00000513#32,
  0x00000073#32]

theorem hlpTailStub_length : hlpTailStub.length = 7 := rfl

/-- Yukon R-b: the packer's 52 words at 0x19f8. -/
def hlpPackMain : List (BitVec 32) := [
  0x00002737#32, 0xa2070713#32, 0x05000793#32, 0x00000813#32, 0x00000893#32, 0x000012b7#32,
  0x0602b503#32, 0x0682b583#32, 0x01b00613#32, 0xb51fffef#32, 0x000026b7#32, 0x00003e37#32,
  0x0a0e0e13#32, 0x05070e93#32, 0x0006b503#32, 0x0086b583#32, 0x0106b303#32, 0x0395d393#32,
  0x00731313#32, 0x0063e3b3#32, 0x007eb023#32, 0x00759593#32, 0x0075d593#32, 0x03900613#32,
  0xb15fffef#32, 0x02068693#32, 0x008e8e93#32, 0xfdc6e6e3#32, 0x00001eb7#32, 0x090eb503#32,
  0x098eb583#32, 0x0105d313#32, 0x02673423#32, 0x03059593#32, 0x0305d593#32, 0x01000613#32,
  0xae5fffef#32, 0x0a0e8e93#32, 0x040e8e13#32, 0x03070f13#32, 0x000eb503#32, 0x008eb583#32,
  0x0295d313#32, 0x006f3023#32, 0x01759593#32, 0x0175d593#32, 0x02900613#32, 0xab9fffef#32,
  0x010e8e93#32, 0x008f0f13#32, 0xfdceece3#32, 0xb29ff06f#32]

theorem hlpPackMain_length : hlpPackMain.length = 52 := rfl

def hlpPackStub : List (BitVec 32) := hlpTailStub ++ hlpPackMain

theorem hlpPackStub_length : hlpPackStub.length = 59 := rfl

/-- Yukon R-d (idea: iwantaname21, submission b2b61243; extended by Yukon): the signer's header block (`RvsHeader.headerCode`), written at 0x3dc4. -/
def hlpHeader : List (BitVec 32) := [
  0x0001a2b7#32, 0x0002b303#32, 0x0082b383#32, 0x000012b7#32, 0x0662b023#32, 0x0672b423#32,
  0x00003337#32, 0x52033383#32, 0x52833403#32, 0x0133d393#32, 0x02d41493#32, 0x009383b3#32,
  0x01345413#32, 0x000884b7#32, 0xc9948493#32, 0x02945533#32, 0x029475b3#32, 0x02059593#32,
  0x0203d613#32, 0x00c585b3#32, 0x0295d633#32, 0x0295f5b3#32, 0x02059593#32, 0x02039393#32,
  0x0203d393#32, 0x007585b3#32, 0x0295d5b3#32, 0x02061613#32, 0x00b605b3#32, 0x08b2b823#32,
  0x08a2bc23#32, 0x00001937#32, 0x50090913#32, 0x00fff637#32, 0xfb060613#32, 0x2c401fef#32,
  0x0615b313#32, 0x00134313#32, 0x006585b3#32, 0x07e5b313#32, 0x00134313#32, 0x006585b3#32,
  0x00b93023#32, 0x00890913#32, 0x00ffe637#32, 0x7b060613#32, 0x29801fef#32, 0x00b93023#32,
  0x00890913#32, 0x06090993#32, 0x00ffd637#32, 0xf8060613#32, 0x28001fef#32, 0x00b93023#32,
  0x00890913#32, 0xff3916e3#32, 0x00ffd637#32, 0x38060613#32, 0x26801fef#32, 0x06f5b313#32,
  0x00134313#32, 0xb25fd06f#32]

theorem hlpHeader_length : hlpHeader.length = 62 := rfl

end ShrincsGolfCandidate.S2769.Machine
